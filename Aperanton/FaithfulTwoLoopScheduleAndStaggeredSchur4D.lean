/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.UVPlanarSquareCumulantDischarge4D
import Aperanton.QuotientCoverAndUVEquiv4D
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.UVEntranceTwoLoopMatch4D

/-!
# Staggered-Mode Schur Separation, Faithful Two-Loop Schedule Covariance (`Spin(4k)` Slope Factor),
and `FaithfulGaugeCarrier` Hot-Wilson Guard
(`Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 28,
rows `FTS1`–`FTS5` (staked at `935c63dcc1` before this file existed).

`W = 0` on classical block-spin Schur-complement quadratic forms, Gross–Wilczek / Politzer (1973)
and Caswell / Jones (1974) universal two-loop running, and Lie-algebra Killing / Dynkin-index
proportionality. Zero `sorry`, zero custom `axiom`, zero `native_decide`.

## What this file holds

* **Re-exports from home modules (no duplicate definitions):**
  `killingCouplingRatio` (`UVOctaveScales4D`), `faithfulOneLoopSlope`,
  `faithfulTransmutedLambdaYM`, `faithfulTwoLoopBetaSchedule`
  (`GroundedYangMillsSimplyConnected4D`), and `aBlockUV` (`DressedBlockedTheory4D`).
* **`FTS1` (`staggeredTransverseMode`, `linRect1x2Curl`, `treeSchurQuadForm`,
  `fineStapledSchurQuadForm`, `staggeredTransverseMode_schur_lt_plaq_and_rect_zero`):**
  Compiles symbolically across every coarse side `{L_c : ℕ} [NeZero L_c]` on `boxFull4D L_c`
  (`2 * L_c` in all four axes, zero `decide +kernel`) the experiment of Sections 27.4–27.5: on the
  lattice-scale transverse mode `B := staggeredTransverseMode L_c`, the coarse link norm squared is
  `32 * L_c ^ 4`, the coarse plaquette curl sum is `512 * L_c ^ 4`, every `1 × 2` rectangle curl
  vanishes identically (`linRect1x2Curl B r = 0`), while both the full fine-link Schur complement
  `fineStapledSchurQuadForm` and the non-tree cell Schur complement `treeSchurQuadForm` at
  `aBlockUV = 8` are bounded above by `256 * L_c ^ 4`, leaving a strict `≥ 256 * β * L_c ^ 4` gap
  against the plaquette-plus-rectangle quadratic form for every `β > 0` and every `c_r : ℝ`.
* **`FTS2` (`faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule`,
  `spin4k_killingRatio_eq_two_mul_dirac_and_slope_half`):**
  Proves exact pointwise covariance between `faithfulTwoLoopBetaSchedule F_sc` and
  `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L`, and proves on `Spin4kGroup k` (`2 ≤ k`)
  that `killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk) =
  2 * (spin4kDiracFaithfulCarrier k hk).c_R`, `killingCouplingRatio = 1 / 2`, and
  `faithfulOneLoopSlope ≠ oneLoopBetaSlope4D` (chiral `S_+` has half the Frobenius trace of
  faithful `S_+ ⊕ S_-`).
* **`FTS3` (`faithfulTwoLoop_dyadic_subbox_shift_eq`, `faithfulTwoLoopTargetCenter`,
  `faithfulTwoLoop_step_drift_telescope`):**
  Proves the `r₀`-rung dyadic sub-box schedule shift and the representation-faithful `1 / √u`
  two-loop telescoping drift bound along `faithfulTwoLoopBetaSchedule F` (`2 * c₁ ≤ β_cross`).
* **`FTS4` (`faithful_cold_schedule_implies_cover_transfer_schedule`):**
  Rewrites coldness along `faithfulTwoLoopBetaSchedule F_sc` into the exact
  `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L` hypothesis `hcold_sc` of
  `CentralQuotientLocalEquiv4D.groundedYangMills4D_of_universalCover_transfer` **GIVEN** the cold
  schedule on `F_sc`.
* **`FTS5` (`faithfulCarrier_exp_swapDefect_ge`,
  `faithful_exists_threshold_wilsonTheory_notMem_of_defect_le`,
  `faithful_not_coldAt_of_unbounded_wilsonTheory_mem`):**
  Proves `c * √β ≤ exp(swapDefect4D G F.wilsonPlaq β M)` (`β ≥ 1`) for every
  `F : FaithfulGaugeCarrier G d` on `[CompactSpace G]` without `L.carrier` irreducibility or
  injectivity, and proves arbitrary-ceiling `C : ℝ` hot-Wilson exclusion for `SideTheory G`
  classes.

## What this file does not prove

* `FTS1` proves that a fixed-formula plaquette-plus-rectangle local model disagrees at `O(β)` with
  the leading Schur quadratic form of `stapledBlockKer`; it does not prove a bound on any blocked
  lattice remainder.
* `FTS2` and `FTS3` are algebraic and real-analytic schedule theorems; neither touches the lattice
  Haar measure.
* `FTS4` takes `hcold : ∀ m, swapDefect4D G_sc F_sc.wilsonPlaq ... ≤ 1 / 80` as an explicit
  hypothesis; no cold box at large coupling and no weak-to-strong crossover bridge is proved here.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.DressedBlockedTheory4D

export Aperanton.UVOctaveScales4D (killingCouplingRatio)
export Aperanton.GroundedYangMillsSimplyConnected4D
  (faithfulOneLoopSlope faithfulTransmutedLambdaYM faithfulTwoLoopBetaSchedule)
export Aperanton.DressedBlockedTheory4D (aBlockUV)

noncomputable section

/-! ## Section 1 (`FTS1`): Symbolic Staggered Transverse Mode Settling Sections 27.4–27.5 -/

section StaggeredSchur

local instance instNeZeroBoxFullFTS (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroTwoMulFTS (L_c : ℕ) [NeZero L_c] : NeZero (2 * L_c) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

private lemma boxFull4D_apply_eq (L : ℕ) (μ : Fin 4) : boxFull4D L μ = 2 * L := by
  fin_cases μ <;> rfl

/-- Alternating site parity `(-1) ^ (∑ ρ, (x ρ).val)` on `Site4D (boxFull4D L_c)`. -/
def stagSign {L_c : ℕ} (x : Site4D (boxFull4D L_c)) : ℝ :=
  (-1 : ℝ) ^ (∑ ρ : Fin 4, (x ρ).val)

/-- Transverse link polarization `(1, -1, 0, 0)` in `Fin 4 → ℝ`. -/
def stagPolarization : Fin 4 → ℝ :=
  ![1, -1, 0, 0]

/-- Staggered `(π, π, π, π)` transverse coarse mode on `Link4D (boxFull4D L_c)`. -/
def staggeredTransverseMode (L_c : ℕ) : Link4D (boxFull4D L_c) → ℝ :=
  fun ℓ ↦ stagSign ℓ.1 * stagPolarization ℓ.2

/-- Linearized `1 × 2` rectangular curl on `Rect1x2_4D N`, equal to the sum of the two adjacent
    oriented plaquette curls along `r.2.1.1`. -/
def linRect1x2Curl {E : Type*} [AddCommGroup E] {N : Fin 4 → ℕ}
    (A : Link4D N → E) (r : Rect1x2_4D N) : E :=
  linOrientedCurl A r.1 r.2.1.1 r.2.1.2 +
    linOrientedCurl A (shiftSite4D r.1 r.2.1.1) r.2.1.1 r.2.1.2

/-- Leading-order fine-link Schur complement quadratic form of `stapledBlockKer`
    at sharpness `a`. -/
def fineStapledSchurQuadForm {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a : ℝ) (B : Link4D Nc → ℝ) : ℝ :=
  sInf (Set.range fun A : Link4D Nf → ℝ ↦
    (∑ p : Plaquette4D Nf, (linPlaqCurl A p) ^ 2) +
      a * (∑ ℓ : Link4D Nc, (linStapledAvg A ℓ - B ℓ) ^ 2))

/-- Leading-order intra-cell non-tree Schur complement quadratic form of `stapledBlockKer`. -/
def treeSchurQuadForm {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (a : ℝ) (B : Link4D Nc → ℝ) : ℝ :=
  sInf (Set.range fun φ : Site4D Nc × CellNonTreeIdx → ℝ ↦
    (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) +
      a * (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ - B ℓ) ^ 2))

private lemma neg_one_pow_mod_two (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma stagSign_sq {L_c : ℕ} (x : Site4D (boxFull4D L_c)) :
    (stagSign x) ^ 2 = 1 := by
  unfold stagSign
  rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

private lemma stagSign_shift {L_c : ℕ} [NeZero L_c]
    (x : Site4D (boxFull4D L_c)) (ν : Fin 4) :
    stagSign (shiftSite4D x ν) = -stagSign x := by
  have hL : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  have hside : boxFull4D L_c ν = 2 * L_c := boxFull4D_apply_eq L_c ν
  have hgt1 : 1 < boxFull4D L_c ν := by rw [hside]; omega
  let : Fact (1 < boxFull4D L_c ν) := ⟨hgt1⟩
  have hval : (x ν + 1).val = ((x ν).val + 1) % (2 * L_c) := by
    rw [ZMod.val_add, ZMod.val_one]
    exact congrArg (fun M ↦ ((x ν).val + 1) % M) hside
  have hmod2 : ((x ν + 1).val) % 2 = ((x ν).val + 1) % 2 := by
    rw [hval]
    exact Nat.mod_mod_of_dvd ((x ν).val + 1) (dvd_mul_right 2 L_c)
  have hsum_mod : (∑ ρ : Fin 4, (shiftSite4D x ν ρ).val) % 2 =
      ((∑ ρ : Fin 4, (x ρ).val) + 1) % 2 := by
    have hsplit1 := (Finset.add_sum_erase Finset.univ
      (fun ρ : Fin 4 ↦ (shiftSite4D x ν ρ).val) (Finset.mem_univ ν)).symm
    have hsplit2 := (Finset.add_sum_erase Finset.univ
      (fun ρ : Fin 4 ↦ (x ρ).val) (Finset.mem_univ ν)).symm
    have herase : ∑ ρ ∈ Finset.univ.erase ν, (shiftSite4D x ν ρ).val =
        ∑ ρ ∈ Finset.univ.erase ν, (x ρ).val := by
      refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hne : ρ ≠ ν := Finset.ne_of_mem_erase hρ
      simp [shiftSite4D, Function.update_of_ne hne]
    rw [hsplit1, hsplit2, herase]
    have hself : (shiftSite4D x ν ν).val = (x ν + 1).val := by
      simp [shiftSite4D]
    rw [hself]
    set S := ∑ ρ ∈ Finset.univ.erase ν, (x ρ).val
    calc ((x ν + 1).val + S) % 2
        = ((x ν + 1).val % 2 + S % 2) % 2 := Nat.add_mod _ _ 2
      _ = (((x ν).val + 1) % 2 + S % 2) % 2 := by rw [hmod2]
      _ = (((x ν).val + 1) + S) % 2 := (Nat.add_mod _ _ 2).symm
      _ = (((x ν).val + S) + 1) % 2 := by ring_nf
  unfold stagSign
  rw [neg_one_pow_mod_two (∑ ρ : Fin 4, (shiftSite4D x ν ρ).val), hsum_mod,
    ← neg_one_pow_mod_two ((∑ ρ : Fin 4, (x ρ).val) + 1), pow_succ]
  ring

private lemma linOrientedCurl_staggered {L_c : ℕ} [NeZero L_c]
    (x : Site4D (boxFull4D L_c)) (μ ν : Fin 4) :
    linOrientedCurl (staggeredTransverseMode L_c) x μ ν =
      2 * stagSign x * (stagPolarization μ - stagPolarization ν) := by
  unfold linOrientedCurl staggeredTransverseMode
  dsimp only
  rw [stagSign_shift x μ, stagSign_shift x ν]
  ring

private lemma card_site4D_boxFull4D (L_c : ℕ) [NeZero L_c] :
    (Fintype.card (Site4D (boxFull4D L_c)) : ℝ) = 16 * (L_c : ℝ) ^ 4 := by
  rw [card_site4D]
  simp only [Fin.prod_univ_four, boxFull4D_apply_eq]
  push_cast
  ring

private lemma shiftSite4D_blockSite4D_cell_fts {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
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
          let : Fact (1 < Nc ρ) := ⟨hgt1⟩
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

private lemma extendTreeZero_blockSite4D_eq_cellVal_fts
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) (blockSite4D (Nf := Nf) x ξ, ρ) =
      cellVal φ x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · have hnot : (blockSite4D (Nf := Nf) x ξ, ρ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      intro hm
      have ht := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mp hm
      exact Bool.false_ne_true (h.symm.trans ht)
    rw [dite_eq_left h]
    unfold extendTreeZero
    rw [dite_eq_left hnot]
    change φ ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, ⟨(ξ, ρ), h⟩))) = _
    rw [Equiv.symm_apply_apply]
  · have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
    have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mpr ht
    rw [dite_eq_right h, extendTreeZero_mem_tree _ hmem]

private lemma condStepSite_blockSite4D_cell_false_fts
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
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
    rw [shiftSite4D_blockSite4D_cell_fts hNf x ζ ν]
    simp [shiftCellSite, shiftCellParity, hζ]

private lemma linStapledAvg_eq_cellStapledAvg_fts
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (ℓ : Link4D Nc) :
    linStapledAvg (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) ℓ =
      cellStapledAvg φ ℓ := by
  have hfwd : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
          (dblSite4D (Nf := Nf) z) η σ = cellFwdTrans φ z η σ := by
    intro z η σ
    have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hf1 : fwdMask1 η σ (σ 1) = false := by simp [fwdMask1, hne10]
    have hf2 : fwdMask2 η σ (σ 2) = false := by simp [fwdMask2, fwdMask1, hne21, hne20]
    have hy0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
      (blockSite4D_zeroParity z).symm
    have hy1 : condStepSite (dblSite4D (Nf := Nf) z) (σ 0) (η (σ 0)) =
        blockSite4D (Nf := Nf) z (fwdMask1 η σ) := by
      rw [hy0]; exact condStepSite_blockSite4D_cell_false_fts hNf z rfl (η (σ 0))
    have hy2 : condStepSite (blockSite4D (Nf := Nf) z (fwdMask1 η σ)) (σ 1) (η (σ 1)) =
        blockSite4D (Nf := Nf) z (fwdMask2 η σ) :=
      condStepSite_blockSite4D_cell_false_fts hNf z hf1 (η (σ 1))
    have hy3 : condStepSite (blockSite4D (Nf := Nf) z (fwdMask2 η σ)) (σ 2) (η (σ 2)) =
        blockSite4D (Nf := Nf) z (fwdMask3 η σ) :=
      condStepSite_blockSite4D_cell_false_fts hNf z hf2 (η (σ 2))
    unfold linFwdTrans cellFwdTrans
    dsimp only
    rw [hy1, hy2, hy3, hy0]
    have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
        linCondStep (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
            (blockSite4D (Nf := Nf) z ζ) ν b =
          (bif b then cellVal φ z ζ ν else 0) := by
      intro ζ ν b
      cases b <;> simp [linCondStep, extendTreeZero_blockSite4D_eq_cellVal_fts hNf φ]
    rw [hc, hc, hc, hc]
  unfold linStapledAvg cellStapledAvg
  rw [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hηf : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  unfold linStapledPath cellStapledPath linLongTwoStep
  rw [hfwd ℓ.1 η σ, hfwd (shiftSite4D ℓ.1 ℓ.2) η σ,
    shiftSite4D_blockSite4D_cell_fts hNf ℓ.1 η ℓ.2]
  simp only [shiftCellSite, shiftCellParity, hηf, Bool.cond_false, Bool.not_false,
    extendTreeZero_blockSite4D_eq_cellVal_fts hNf φ]

private lemma fineStapledSchur_le_treeSchur
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (B : Link4D Nc → ℝ) :
    0 ≤ fineStapledSchurQuadForm (Nf := Nf) a B ∧
    fineStapledSchurQuadForm (Nf := Nf) a B ≤ treeSchurQuadForm a B ∧
    treeSchurQuadForm a B ≤ a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
  let fFine : (Link4D Nf → ℝ) → ℝ := fun A ↦
    (∑ p : Plaquette4D Nf, (linPlaqCurl A p) ^ 2) +
      a * (∑ ℓ : Link4D Nc, (linStapledAvg A ℓ - B ℓ) ^ 2)
  let fCell : (Site4D Nc × CellNonTreeIdx → ℝ) → ℝ := fun φ ↦
    (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) +
      a * (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ - B ℓ) ^ 2)
  have hfFine_nn : ∀ A, 0 ≤ fFine A := fun A ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hbdd_fine : BddBelow (Set.range fFine) :=
    ⟨0, by rintro _ ⟨A, rfl⟩; exact hfFine_nn A⟩
  have h0_le : 0 ≤ fineStapledSchurQuadForm (Nf := Nf) a B :=
    le_csInf ⟨fFine 0, 0, rfl⟩ (by rintro _ ⟨A, rfl⟩; exact hfFine_nn A)
  have hcell_eq_fine : ∀ φ,
      fCell φ = fFine (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) := by
    intro φ
    let Aφ : Link4D Nf → ℝ := extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)
    have hP_eq :
        (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) =
          ∑ p : Plaquette4D Nf, (linPlaqCurl Aφ p) ^ 2 := by
      have hR : (∑ p : Plaquette4D Nf, (linPlaqCurl Aφ p) ^ 2) =
          ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool,
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              (linPlaqCurl Aφ (blockSite4D (Nf := Nf) x ξ, pq)) ^ 2 := by
        rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv hNf),
          Fintype.sum_prod_type]
        rfl
      rw [hR]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦
        Finset.sum_congr rfl fun pq _ ↦ ?_
      refine congrArg (· ^ 2) ?_
      symm
      unfold linPlaqCurl cellPlaqCurl
      dsimp only [Aφ]
      rw [shiftSite4D_blockSite4D_cell_fts hNf x ξ pq.1.1,
        shiftSite4D_blockSite4D_cell_fts hNf x ξ pq.1.2,
        extendTreeZero_blockSite4D_eq_cellVal_fts hNf φ,
        extendTreeZero_blockSite4D_eq_cellVal_fts hNf φ,
        extendTreeZero_blockSite4D_eq_cellVal_fts hNf φ,
        extendTreeZero_blockSite4D_eq_cellVal_fts hNf φ]
    have hS_eq :
        (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ - B ℓ) ^ 2) =
          ∑ ℓ : Link4D Nc, (linStapledAvg Aφ ℓ - B ℓ) ^ 2 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by
        dsimp only [Aφ]
        rw [linStapledAvg_eq_cellStapledAvg_fts hNf φ ℓ]
    change (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) +
        a * (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ - B ℓ) ^ 2) =
      (∑ p : Plaquette4D Nf, (linPlaqCurl Aφ p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, (linStapledAvg Aφ ℓ - B ℓ) ^ 2)
    rw [hP_eq, hS_eq]
  have hfine_le_tree : fineStapledSchurQuadForm (Nf := Nf) a B ≤ treeSchurQuadForm a B := by
    change sInf (Set.range fFine) ≤ sInf (Set.range fCell)
    refine le_csInf ⟨fCell 0, 0, rfl⟩ ?_
    rintro _ ⟨φ, rfl⟩
    rw [hcell_eq_fine φ]
    exact csInf_le hbdd_fine ⟨_, rfl⟩
  have hbdd_cell : BddBelow (Set.range fCell) :=
    ⟨0, by rintro _ ⟨φ, rfl⟩; rw [hcell_eq_fine φ]; exact hfFine_nn _⟩
  have hcell0 : fCell 0 = a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
    have hval0 : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4),
        cellVal (0 : Site4D Nc × CellNonTreeIdx → ℝ) x ξ ρ = 0 := by
      intro x ξ ρ; unfold cellVal; split_ifs <;> rfl
    have hplaq0 : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ ν : Fin 4),
        cellPlaqCurl (0 : Site4D Nc × CellNonTreeIdx → ℝ) x ξ μ ν = 0 := by
      intro x ξ μ ν; unfold cellPlaqCurl; simp [hval0]
    have hstap0 : ∀ ℓ : Link4D Nc,
        cellStapledAvg (0 : Site4D Nc × CellNonTreeIdx → ℝ) ℓ = 0 := by
      intro ℓ
      unfold cellStapledAvg cellStapledPath cellFwdTrans
      simp [hval0]
    dsimp [fCell]
    simp [hplaq0, hstap0]
  have htree_le : treeSchurQuadForm a B ≤ a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
    unfold treeSchurQuadForm
    rw [← hcell0]
    exact csInf_le hbdd_cell ⟨0, rfl⟩
  exact ⟨h0_le, hfine_le_tree, htree_le⟩

/-- **`FTS1` (`staggeredTransverseMode_schur_lt_plaq_and_rect_zero`):**
    Symbolic execution across every coarse side `{L_c : ℕ} [NeZero L_c]` on `boxFull4D L_c` of the
    quadratic-form experiment of Sections 27.4–27.5 (`0` `decide +kernel`). On
    `B := staggeredTransverseMode L_c`, the coarse plaquette quadratic form equals `512 * L_c ^ 4`
    and every `1 × 2` rectangle curl vanishes, while both `fineStapledSchurQuadForm` and
    `treeSchurQuadForm` at `aBlockUV = 8` are at most `256 * L_c ^ 4`, leaving a strict
    `≥ 256 * β * L_c ^ 4` discrepancy for every `β > 0` and every `c_r : ℝ`. -/
theorem staggeredTransverseMode_schur_lt_plaq_and_rect_zero (L_c : ℕ) [NeZero L_c] :
    let B := staggeredTransverseMode L_c
    (∑ ℓ : Link4D (boxFull4D L_c), (B ℓ) ^ 2 = 32 * (L_c : ℝ) ^ 4) ∧
    (∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2 = 512 * (L_c : ℝ) ^ 4) ∧
    (∀ r : Rect1x2_4D (boxFull4D L_c), linRect1x2Curl B r = 0) ∧
    0 ≤ fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) aBlockUV B ∧
    fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) aBlockUV B ≤
      treeSchurQuadForm aBlockUV B ∧
    treeSchurQuadForm aBlockUV B ≤ 256 * (L_c : ℝ) ^ 4 ∧
    ∀ {β : ℝ}, 0 < β → ∀ c_r : ℝ,
      256 * β * (L_c : ℝ) ^ 4 ≤
        β * ((∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2) +
              c_r * (∑ r : Rect1x2_4D (boxFull4D L_c), (linRect1x2Curl B r) ^ 2)) -
          β * treeSchurQuadForm aBlockUV B := by
  intro B
  have hnorm : ∑ ℓ : Link4D (boxFull4D L_c), (B ℓ) ^ 2 = 32 * (L_c : ℝ) ^ 4 := by
    rw [Fintype.sum_prod_type]
    have hsite : ∀ x : Site4D (boxFull4D L_c),
        (∑ μ : Fin 4, (B (x, μ)) ^ 2) = 2 := fun x ↦ by
      dsimp [B, staggeredTransverseMode]
      rw [Fin.sum_univ_four]
      have hsq := stagSign_sq x
      dsimp [stagPolarization]
      nlinarith [hsq]
    simp_rw [hsite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site4D_boxFull4D]
    ring
  have hplaq : ∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2 =
      512 * (L_c : ℝ) ^ 4 := by
    have hp_sq : ∀ (x : Site4D (boxFull4D L_c)) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        (linPlaqCurl B (x, pq)) ^ 2 =
          4 * (stagPolarization pq.1.1 - stagPolarization pq.1.2) ^ 2 := fun x pq ↦ by
      have hc : linPlaqCurl B (x, pq) = linOrientedCurl B x pq.1.1 pq.1.2 := rfl
      rw [hc, linOrientedCurl_staggered, show (2 * stagSign x *
          (stagPolarization pq.1.1 - stagPolarization pq.1.2)) ^ 2 =
          4 * (stagSign x) ^ 2 * (stagPolarization pq.1.1 - stagPolarization pq.1.2) ^ 2 by ring,
        stagSign_sq x, mul_one]
    have h6 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        4 * (stagPolarization pq.1.1 - stagPolarization pq.1.2) ^ 2) = 32 := by
      have hsub := Finset.sum_subtype
        (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
        (p := fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
        (F := inferInstance)
        (fun p ↦ by simp)
        (fun p : Fin 4 × Fin 4 ↦ 4 * (stagPolarization p.1 - stagPolarization p.2) ^ 2)
      rw [← hsub, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_four, stagPolarization]
      norm_num
    rw [Fintype.sum_prod_type]
    simp_rw [hp_sq, h6, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site4D_boxFull4D]
    ring
  have hrect : ∀ r : Rect1x2_4D (boxFull4D L_c), linRect1x2Curl B r = 0 := fun r ↦ by
    unfold linRect1x2Curl
    rw [linOrientedCurl_staggered, linOrientedCurl_staggered, stagSign_shift]
    ring
  have hNf : ∀ μ : Fin 4, boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ := fun μ ↦ by
    rw [boxFull4D_apply_eq, boxFull4D_apply_eq]
  have ha8 : (0 : ℝ) ≤ aBlockUV := by unfold aBlockUV; norm_num
  obtain ⟨h0_le, hfine_le, htree_le⟩ := fineStapledSchur_le_treeSchur hNf ha8 B
  have htree_256 : treeSchurQuadForm aBlockUV B ≤ 256 * (L_c : ℝ) ^ 4 := by
    have ha_val : aBlockUV = 8 := rfl
    rw [ha_val, hnorm] at htree_le
    rw [ha_val]
    linarith
  refine ⟨hnorm, hplaq, hrect, h0_le, hfine_le, htree_256, fun {β} hβ c_r ↦ ?_⟩
  have hrect_sum : ∑ r : Rect1x2_4D (boxFull4D L_c), (linRect1x2Curl B r) ^ 2 = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hrect r, sq, mul_zero]
  rw [hplaq, hrect_sum, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left htree_256 hβ.le]

end StaggeredSchur

/-! ## Section 2 (`FTS2`): Faithful Two-Loop Schedule Covariance & `Spin(4k)` Slope Factor -/

section FaithfulScheduleAndSpin4k

/-- **`FTS2a` (`faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule`):**
    Exact pointwise covariance of `faithfulTwoLoopBetaSchedule F_sc` with
    `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L` and equality of transmuted physical
    Yang–Mills scales `Λ_YM`. -/
theorem faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (M₀ : ℕ) (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) :
    let r := killingCouplingRatio F_sc L
    0 < r ∧
    faithfulOneLoopSlope F_sc = r * oneLoopBetaSlope4D G L ∧
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ (r * β_cross) =
      transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    faithfulTwoLoopBetaSchedule F_sc (r * β_cross) (fun k ↦ r * δβ k) m =
      r * twoLoopBetaSchedule G L β_cross δβ m := by
  intro r
  obtain ⟨hr_pos, hsl_eq, _, hsched⟩ :=
    killingCouplingRatio_pos_and_schedule_eq F_sc L (twoLoopSpacing ℓ_conf M₀) β_cross δβ m
  have hslope : faithfulOneLoopSlope F_sc = r * oneLoopBetaSlope4D G L := hsl_eq
  have hlam : faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ (r * β_cross) =
      transmutedLambdaYM G L ℓ_conf M₀ β_cross := by
    unfold faithfulTransmutedLambdaYM transmutedLambdaYM
    rw [hslope]
    congr 2
    have hk_pos : 0 < oneLoopBetaSlope4D G L := (oneLoopSlope_and_dyadicStep_pos G L).1
    have hr_ne : r ≠ 0 := hr_pos.ne'
    field_simp [hr_ne, hk_pos.ne']
  refine ⟨hr_pos, hslope, hlam, ?_⟩
  unfold faithfulTwoLoopBetaSchedule
  exact hsched.symm

private def spin4kEvenBlockLin (k : ℕ) (hk1 : 1 ≤ k) :
    Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ →ₗ[ℝ]
      Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ where
  toFun A := Matrix.of fun i j ↦
    A (bitsEquivFin k ((evenBitsEquiv k hk1).symm i).1)
      (bitsEquivFin k ((evenBitsEquiv k hk1).symm j).1)
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp

private lemma spin4kLieAlgebra_block_offdiag_zero (k : ℕ)
    {X : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hX : X ∈ spin4kLieAlgebra k) {x y : Bits4k k}
    (hdiff : chiralitySign x ≠ chiralitySign y) :
    X (bitsEquivFin k x) (bitsEquivFin k y) = 0 := by
  set i := bitsEquivFin k x
  set j := bitsEquivFin k y
  have hij : i ≠ j := by
    intro heq
    exact hdiff (congrArg chiralitySign ((bitsEquivFin k).injective heq))
  suffices h0 : ‖X i j‖ = 0 from norm_eq_zero.mp h0
  by_contra hne
  have hpos : 0 < ‖X i j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set C : ℝ := frobNorm X ^ 2 * Real.exp (frobNorm X) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set s : ℝ := min 1 (‖X i j‖ / (2 * C))
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hpos (by linarith))
  have hs_le1 : s ≤ 1 := min_le_left _ _
  have hexp_ij : (NormedSpace.exp (s • X)) i j = 0 :=
    spin4k_block_offdiag_zero k (spin4kExp k hX s) hdiff
  have hone_ij : (1 : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ) i j = 0 :=
    Matrix.one_apply_ne hij
  have hentry : ‖(NormedSpace.exp (s • X) - 1 - s • X) i j‖ = s * ‖X i j‖ := by
    simp only [Matrix.sub_apply, hexp_ij, hone_ij, sub_zero, zero_sub, Matrix.smul_apply,
      norm_neg, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs_pos]
  have hle1 : s * ‖X i j‖ ≤ frobNorm (NormedSpace.exp (s • X) - 1 - s • X) := by
    rw [← hentry]
    exact matrix_entry_norm_le_frobNorm _ i j
  have hle2 : frobNorm (NormedSpace.exp (s • X) - 1 - s • X) ≤ s ^ 2 * C := by
    have hb := exp_sub_one_sub_self_bound (s • X)
    rw [frobNorm_smul, abs_of_pos hs_pos] at hb
    have hsX : s * frobNorm X ≤ frobNorm X :=
      mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have hexp_le : Real.exp (s * frobNorm X) ≤ Real.exp (frobNorm X) :=
      Real.exp_le_exp.mpr hsX
    calc frobNorm (NormedSpace.exp (s • X) - 1 - s • X)
        ≤ (s * frobNorm X) ^ 2 * Real.exp (s * frobNorm X) := hb
      _ ≤ (s * frobNorm X) ^ 2 * Real.exp (frobNorm X) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X)) := by ring
      _ ≤ s ^ 2 * C := by dsimp [C]; nlinarith [sq_nonneg s]
  have hcontra : ‖X i j‖ ≤ s * C := by nlinarith [hle1.trans hle2]
  have hs_lt : s * C < ‖X i j‖ := by
    have hs2 : s ≤ ‖X i j‖ / (2 * C) := min_le_right _ _
    calc s * C ≤ (‖X i j‖ / (2 * C)) * C := mul_le_mul_of_nonneg_right hs2 hC_pos.le
      _ < (‖X i j‖ / (2 * C)) * (2 * C) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hpos (by linarith))
      _ = ‖X i j‖ := div_mul_cancel₀ _ (by linarith)
  linarith

private lemma spin4kEvenBlockLin_mul (k : ℕ) (hk1 : 1 ≤ k)
    {A B : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hA : ∀ {x y : Bits4k k}, chiralitySign x ≠ chiralitySign y →
      A (bitsEquivFin k x) (bitsEquivFin k y) = 0) :
    spin4kEvenBlockLin k hk1 (A * B) =
      spin4kEvenBlockLin k hk1 A * spin4kEvenBlockLin k hk1 B := by
  ext i j
  simp only [spin4kEvenBlockLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.mul_apply]
  rw [Fintype.sum_equiv (bitsEquivFin k).symm _
      (fun x : Bits4k k ↦
        A (bitsEquivFin k ((evenBitsEquiv k hk1).symm i).1) (bitsEquivFin k x) *
          B (bitsEquivFin k x) (bitsEquivFin k ((evenBitsEquiv k hk1).symm j).1))
      (fun l ↦ by simp),
    Fintype.sum_equiv (chiralSplitEquiv k).symm _
      (fun s : EvenBits4k k ⊕ OddBits4k k ↦
        A (bitsEquivFin k ((evenBitsEquiv k hk1).symm i).1)
            (bitsEquivFin k (chiralSplitEquiv k s)) *
          B (bitsEquivFin k (chiralSplitEquiv k s))
            (bitsEquivFin k ((evenBitsEquiv k hk1).symm j).1))
      (fun x ↦ by simp),
    Fintype.sum_sum_type]
  have hodd0 : ∑ y : OddBits4k k,
      A (bitsEquivFin k ((evenBitsEquiv k hk1).symm i).1) (bitsEquivFin k y.1) *
        B (bitsEquivFin k y.1) (bitsEquivFin k ((evenBitsEquiv k hk1).symm j).1) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      have hdiff : chiralitySign ((evenBitsEquiv k hk1).symm i).1 ≠ chiralitySign y.1 := by
        rw [((evenBitsEquiv k hk1).symm i).2, y.2]; norm_num
      rw [hA hdiff, zero_mul]
  simp only [chiralSplitEquiv, Equiv.coe_fn_mk]
  rw [hodd0, add_zero]
  exact Fintype.sum_equiv (evenBitsEquiv k hk1) _ _ fun e ↦ by simp

private lemma spin4kEvenBlockLin_exp (k : ℕ) (hk1 : 1 ≤ k)
    {X : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hX : X ∈ spin4kLieAlgebra k) (t : ℝ) :
    spin4kEvenBlockLin k hk1 (NormedSpace.exp (t • X)) =
      NormedSpace.exp (t • spin4kEvenBlockLin k hk1 X) := by
  have htX_mem : t • X ∈ spin4kLieAlgebra k := (spin4kLieAlgebra k).smul_mem t hX
  have hoff : ∀ {x y : Bits4k k}, chiralitySign x ≠ chiralitySign y →
      (t • X) (bitsEquivFin k x) (bitsEquivFin k y) = 0 := fun hdiff ↦
    spin4kLieAlgebra_block_offdiag_zero k htX_mem hdiff
  have hone : spin4kEvenBlockLin k hk1 1 = 1 := by
    ext i j
    simp only [spin4kEvenBlockLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, Subtype.ext_iff.symm]
  have hpow : ∀ n : ℕ, spin4kEvenBlockLin k hk1 ((t • X) ^ n) =
      (spin4kEvenBlockLin k hk1 (t • X)) ^ n := by
    intro n
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [pow_succ', pow_succ', spin4kEvenBlockLin_mul k hk1 hoff, ih]
  have hcont : Continuous (spin4kEvenBlockLin k hk1) :=
    LinearMap.continuous_of_finiteDimensional (spin4kEvenBlockLin k hk1)
  have hL := (matrix_exp_hasSum (t • X)).map (spin4kEvenBlockLin k hk1).toAddMonoidHom hcont
  have hR := matrix_exp_hasSum (t • spin4kEvenBlockLin k hk1 X)
  have hterms : ∀ n : ℕ,
      (spin4kEvenBlockLin k hk1) ((n.factorial : ℚ)⁻¹ • (t • X) ^ n) =
        (n.factorial : ℚ)⁻¹ • (t • spin4kEvenBlockLin k hk1 X) ^ n := fun n ↦ by
    have hq : ∀ (q : ℚ) (M : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ),
        q • M = (q : ℝ) • M := fun q M ↦ by
      ext a b; simp [Rat.smul_def, Complex.real_smul]
    have hq2 : ∀ (q : ℚ) (M : Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ),
        q • M = (q : ℝ) • M := fun q M ↦ by
      ext a b; simp [Rat.smul_def, Complex.real_smul]
    rw [hq, map_smul, hpow n, map_smul, hq2]
  exact (hL.congr_fun fun n ↦ (hterms n).symm).unique hR

/-- **`FTS2b` (`spin4k_killingRatio_eq_two_mul_dirac_and_slope_half`):**
    For every `2 ≤ k`, chiral `S_+` (`spin4kIsCompactConnectedSimpleLieGroup k hk`) has twice the
    Killing-to-Frobenius ratio of the faithful Dirac carrier `S_+ ⊕ S_-`
    (`spin4kDiracFaithfulCarrier k hk`), so `killingCouplingRatio = 1 / 2` and
    `faithfulOneLoopSlope` equals `(1 / 2) * oneLoopBetaSlope4D ≠ oneLoopBetaSlope4D` (with
    `Spin(8)` giving `killingRatio = 6` and `c_R = 3`). -/
theorem spin4k_killingRatio_eq_two_mul_dirac_and_slope_half (k : ℕ) (hk : 2 ≤ k) :
    let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
    let F_dir := spin4kDiracFaithfulCarrier k hk
    killingRatio L_sp = 2 * F_dir.c_R ∧
    killingCouplingRatio F_dir L_sp = 1 / 2 ∧
    faithfulOneLoopSlope F_dir = (1 / 2 : ℝ) * oneLoopBetaSlope4D (Spin4kGroup k) L_sp ∧
    faithfulOneLoopSlope F_dir ≠ oneLoopBetaSlope4D (Spin4kGroup k) L_sp := by
  intro L_sp F_dir
  have hk1 : 1 ≤ k := by omega
  set 𝔤_L := lieTangent (carrierRange L_sp) (isClosed_carrierRange L_sp)
  have hmem_L : ∀ X : F_dir.lieAlg, spin4kEvenBlockLin k hk1 X.1 ∈ 𝔤_L := fun X ↦ by
    have hX : X.1 ∈ spin4kLieAlgebra k := X.2
    have hskewX : X.1ᴴ = -X.1 := F_dir.hLie_skew X.1 X.2
    have hskew : (spin4kEvenBlockLin k hk1 X.1)ᴴ = -spin4kEvenBlockLin k hk1 X.1 := by
      ext i j
      have hij := congrFun (congrFun hskewX
        (bitsEquivFin k ((evenBitsEquiv k hk1).symm i).1))
        (bitsEquivFin k ((evenBitsEquiv k hk1).symm j).1)
      simpa [spin4kEvenBlockLin, Matrix.conjTranspose_apply] using hij
    refine ⟨hskew, fun t ↦ ?_⟩
    refine ⟨spin4kExp k hX t, ?_⟩
    apply Subtype.ext
    change L_sp.carrier.rep.ρ (spin4kExp k hX t) =
      NormedSpace.exp (t • spin4kEvenBlockLin k hk1 X.1)
    rw [← spin4kEvenBlockLin_exp k hk1 hX t]
    rfl
  let ψ : F_dir.lieAlg →ₗ[ℝ] 𝔤_L :=
    { toFun := fun X ↦ ⟨spin4kEvenBlockLin k hk1 X.1, hmem_L X⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (spin4kEvenBlockLin k hk1) X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (spin4kEvenBlockLin k hk1) c X.1) }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hXker
    have hzero : spin4kEvenBlockLin k hk1 X.1 = 0 := congrArg Subtype.val hXker
    have hX : X.1 ∈ spin4kLieAlgebra k := X.2
    have hker_mem : ∀ t : ℝ, spin4kExp k hX t ∈ (carrierHom L_sp).ker := fun t ↦ by
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      change spin4kEvenBlockLin k hk1 (NormedSpace.exp (t • X.1)) = 1
      rw [spin4kEvenBlockLin_exp k hk1 hX t, hzero, smul_zero, NormedSpace.exp_zero]
    have : Finite (carrierHom L_sp).ker := (finite_ker_carrierHom L_sp).to_subtype
    set c : ℝ := 1 / (10 * (frobNorm X.1 + 1))
    have hden_c : 0 < 10 * (frobNorm X.1 + 1) := by linarith [frobNorm_nonneg X.1]
    have hc_pos : 0 < c := one_div_pos.mpr hden_c
    let seq : ℕ → (carrierHom L_sp).ker :=
      fun n ↦ ⟨spin4kExp k hX (c / ((n : ℝ) + 1)), hker_mem _⟩
    obtain ⟨m, n, hmn, heq_mn⟩ := Finite.exists_ne_map_eq_of_infinite seq
    set δ : ℝ := c / ((m : ℝ) + 1) - c / ((n : ℝ) + 1)
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have heq_r : c / ((m : ℝ) + 1) = c / ((n : ℝ) + 1) := sub_eq_zero.mp h0
      have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
        field_simp [hc_pos.ne', hm_pos.ne', hn_pos.ne'] at heq_r
        linarith
      exact hmn (Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ)))
    have hδ_abs : |δ| ≤ c := by
      have hm_le : c / ((m : ℝ) + 1) ≤ c :=
        div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hn_le : c / ((n : ℝ) + 1) ≤ c :=
        div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hm_nn : 0 ≤ c / ((m : ℝ) + 1) := by positivity
      have hn_nn : 0 ≤ c / ((n : ℝ) + 1) := by positivity
      dsimp [δ]
      rw [abs_le]
      constructor <;> linarith
    have hexp_δ : NormedSpace.exp (δ • X.1) = 1 := by
      have hmat_eq : NormedSpace.exp ((c / ((m : ℝ) + 1)) • X.1) =
          NormedSpace.exp ((c / ((n : ℝ) + 1)) • X.1) :=
        congrArg (fun z : (carrierHom L_sp).ker ↦ z.1.1.1) heq_mn
      have hcomm : Commute ((c / ((m : ℝ) + 1)) • X.1) ((-(c / ((n : ℝ) + 1))) • X.1) :=
        Commute.smul_left (Commute.smul_right rfl _) _
      have hinv : NormedSpace.exp ((c / ((n : ℝ) + 1)) • X.1) *
          NormedSpace.exp ((-(c / ((n : ℝ) + 1))) • X.1) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _
            (Commute.smul_left (Commute.smul_right rfl _) _),
          ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
      have hsub : δ • X.1 =
          (c / ((m : ℝ) + 1)) • X.1 + (-(c / ((n : ℝ) + 1))) • X.1 := by
        dsimp [δ]; rw [← add_smul, sub_eq_add_neg]
      rw [hsub, Matrix.exp_add_of_commute _ _ hcomm, hmat_eq, hinv]
    set A := δ • X.1
    have hA_norm : frobNorm A ≤ 1 / 10 := by
      dsimp [A]
      rw [frobNorm_smul]
      calc |δ| * frobNorm X.1
          ≤ c * frobNorm X.1 := mul_le_mul_of_nonneg_right hδ_abs (frobNorm_nonneg X.1)
        _ ≤ 1 / 10 := by
            dsimp [c]
            rw [one_div_mul_eq_div, div_le_iff₀ hden_c]
            linarith [frobNorm_nonneg X.1]
    have hexp_bound := exp_sub_one_sub_self_bound A
    have hrem_eq : frobNorm (NormedSpace.exp A - 1 - A) = frobNorm A := by
      rw [hexp_δ, sub_self, zero_sub, frobNorm_neg]
    rw [hrem_eq] at hexp_bound
    have hexp_le_two : Real.exp (frobNorm A) ≤ 2 := by
      have h1 : Real.exp (frobNorm A) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact h1.trans h3
    have hA0 : frobNorm A = 0 := by
      have hle : frobNorm A ≤ 2 * frobNorm A ^ 2 := by
        calc frobNorm A ≤ frobNorm A ^ 2 * Real.exp (frobNorm A) := hexp_bound
          _ ≤ frobNorm A ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left hexp_le_two (sq_nonneg _)
          _ = 2 * frobNorm A ^ 2 := by ring
      nlinarith [frobNorm_nonneg A, hA_norm]
    have hX0 : X.1 = 0 :=
      (smul_eq_zero.mp (frobNorm_eq_zero.mp hA0)).resolve_left hδ_ne
    exact Subtype.ext hX0
  have hfin_eq : Module.finrank ℝ F_dir.lieAlg = Module.finrank ℝ 𝔤_L :=
    faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L_sp F_dir
  have hbij : Function.Bijective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hψ_inj |>
      fun hsurj ↦ ⟨hψ_inj, hsurj⟩
  let Φ : F_dir.lieAlg ≃ₗ[ℝ] 𝔤_L := LinearEquiv.ofBijective ψ hbij
  have hΦ_brack : ∀ A B : F_dir.lieAlg,
      (Φ ⟨A.1 * B.1 - B.1 * A.1, F_dir.hLie_brack A.1 A.2 B.1 B.2⟩).1 =
        (Φ A).1 * (Φ B).1 - (Φ B).1 * (Φ A).1 := fun A B ↦ by
    change spin4kEvenBlockLin k hk1 (A.1 * B.1 - B.1 * A.1) =
      spin4kEvenBlockLin k hk1 A.1 * spin4kEvenBlockLin k hk1 B.1 -
        spin4kEvenBlockLin k hk1 B.1 * spin4kEvenBlockLin k hk1 A.1
    rw [map_sub,
      spin4kEvenBlockLin_mul k hk1 (fun hdiff ↦ spin4kLieAlgebra_block_offdiag_zero k A.2 hdiff),
      spin4kEvenBlockLin_mul k hk1 (fun hdiff ↦ spin4kLieAlgebra_block_offdiag_zero k B.2 hdiff)]
  let a0 : Fin (4 * k) := ⟨0, by omega⟩
  let a1 : Fin (4 * k) := ⟨1, by omega⟩
  have h01 : a0 ≠ a1 := by
    intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  let p0 : BivectorIdx k := ⟨(a0, a1), show (0 : ℕ) < 1 by omega⟩
  let X0 : F_dir.lieAlg := ⟨spin4kBivector k p0, spin4kBivector_mem_lieAlg k p0⟩
  have hX0_sq : frobNorm X0.1 ^ 2 = 1 := by
    rw [← frobInner_self_eq_frobNorm_sq]
    simpa [X0] using spin4kBivector_frobInner k p0 p0
  let g0 : Spin4kGroup k := spin4kExp k (bivector_mem_spin4kLieAlgebra k h01) (Real.pi / 2)
  have hg0 : g0.1.1 = cliffordGamma k a0 * cliffordGamma k a1 := by
    change NormedSpace.exp ((Real.pi / 2) • _) = _
    rw [exp_smul_of_sq_eq_neg_one _ (bivector_skew_and_sq k h01).2 (Real.pi / 2)]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hΦX0_eq : (Φ X0).1 = (1 / (2 : ℝ) ^ k) • L_sp.carrier.rep.ρ g0 := by
    change spin4kEvenBlockLin k hk1 ((1 / (2 : ℝ) ^ k) •
      (cliffordGamma k a0 * cliffordGamma k a1)) = _
    rw [← hg0, map_smul]
    rfl
  have hU_sq : frobNorm (L_sp.carrier.rep.ρ g0) ^ 2 = (2 : ℝ) ^ (2 * k - 1) := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    rw [L_sp.carrier.rep.ρ_conjTranspose_mul g0, Matrix.trace_one, Fintype.card_fin]
    simp only [Complex.natCast_re]
    change ((2 ^ (2 * k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k - 1)
    exact Nat.cast_pow 2 (2 * k - 1)
  have hΦX0_sq : frobNorm (Φ X0).1 ^ 2 = 1 / 2 := by
    rw [hΦX0_eq, frobNorm_smul, abs_of_pos (by positivity), mul_pow, hU_sq]
    have hpow_k : ((2 : ℝ) ^ k) ^ 2 = 2 * (2 : ℝ) ^ (2 * k - 1) := by
      rw [← pow_mul, show k * 2 = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
    have hpos_k : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) := by positivity
    rw [_root_.one_div_pow, hpow_k]
    field_simp [hpos_k.ne']
  have hmatch := killingMatched_frobNorm_sq_eq F_dir L_sp Φ hΦ_brack X0
  rw [hX0_sq, hΦX0_sq] at hmatch
  have hk_eq : killingRatio L_sp = 2 * F_dir.c_R := by linarith
  have hcR_pos : 0 < F_dir.c_R := F_dir.hc_R_pos
  have hrat_eq : killingCouplingRatio F_dir L_sp = 1 / 2 := by
    unfold killingCouplingRatio
    rw [hk_eq]
    field_simp [hcR_pos.ne']
  have hsl_half : faithfulOneLoopSlope F_dir =
      (1 / 2 : ℝ) * oneLoopBetaSlope4D (Spin4kGroup k) L_sp := by
    have h1 := (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F_dir L_sp 1 1 1
      (fun _ ↦ 0) 0).2.1
    rwa [hrat_eq] at h1
  have hsl_pos : 0 < oneLoopBetaSlope4D (Spin4kGroup k) L_sp :=
    (oneLoopSlope_and_dyadicStep_pos (Spin4kGroup k) L_sp).1
  refine ⟨hk_eq, hrat_eq, hsl_half, ?_⟩
  intro heq_sl
  linarith [hsl_half, hsl_pos]

end FaithfulScheduleAndSpin4k

/-! ## Section 3 (`FTS3`): `r₀`-Rung Dyadic Sub-Box Shift & Faithful `1 / √u` Drift Telescope -/

section FaithfulScheduleShiftAndDrift

/-- **`FTS3a` (`faithfulTwoLoop_dyadic_subbox_shift_eq`):**
    Shifting the UV rung index by `r₀ : ℕ` (`m ↦ m + r₀`) simultaneously scales the physical
    confinement cell base `M₀ ↦ 2 ^ r₀ * M₀` and shifts `β_cross` by
    `(r₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2)`. -/
theorem faithfulTwoLoop_dyadic_subbox_shift_eq
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) (β_cross : ℝ) (δβ : ℕ → ℝ) (r₀ m : ℕ) :
    dyadicConfBase M₀ (m + r₀) = dyadicConfBase (2 ^ r₀ * M₀) m ∧
    faithfulTwoLoopBetaSchedule F β_cross δβ (m + r₀) =
      faithfulTwoLoopBetaSchedule F
        (β_cross + (r₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2))
        (fun j ↦ δβ (j + r₀)) m := by
  have hbase : dyadicConfBase M₀ (m + r₀) = dyadicConfBase (2 ^ r₀ * M₀) m := by
    unfold dyadicConfBase
    rw [pow_add]
    ring
  refine ⟨hbase, ?_⟩
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by
    unfold c₁ faithfulOneLoopSlope
    have hcR : 0 < F.c_R := F.hc_R_pos
    positivity
  unfold faithfulTwoLoopBetaSchedule
  dsimp only
  have harg : (β_cross + (r₀ : ℝ) * (c₁ * Real.log 2)) / c₁ + (m : ℝ) * Real.log 2 =
      β_cross / c₁ + ((m + r₀ : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    field_simp [hc₁.ne']
    ring
  rw [harg]
  push_cast
  ring

/-- `m`-independent IR target center `faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) 0`. -/
def faithfulTwoLoopTargetCenter
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β_cross : ℝ) : ℝ :=
  faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) 0

private lemma log_two_bounds_fts : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hlo : (1 / 2 : ℝ) < Real.log 2 := by
    rw [lt_iff_not_ge]
    intro hle
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    have h1 : (9 / 16 : ℝ) ≤ Real.exp (-7 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-7 / 16 : ℝ)]
    have h2 : (13 / 16 : ℝ) ≤ Real.exp (-3 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-3 / 16 : ℝ)]
    have h3 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hprod :
        Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hmul : (9 / 16 : ℝ) * (15 / 16 : ℝ) ≤
        Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) :=
      mul_le_mul h1 h3 (by norm_num) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hhi : Real.log 2 < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have hpow : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) ha 2
      have hexp2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp2] at hpow
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1
  exact ⟨hlo, hhi⟩

private lemma log_le_two_mul_sqrt_fts {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; ring
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsx
  linarith

private lemma log_step_sub_div_bounds_fts {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    0 ≤ Real.log (u + d) - Real.log u - d / (u + d) ∧
    Real.log (u + d) - Real.log u - d / (u + d) ≤ d ^ 2 / (u * (u + d)) := by
  have hu' : 0 < u + d := by linarith
  have hlog_upper : Real.log (u + d) - Real.log u ≤ d / u := by
    rw [← Real.log_div hu'.ne' hu.ne']
    have hdiv : (u + d) / u = 1 + d / u := by field_simp [hu.ne']
    rw [hdiv]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + d / u)
    linarith
  have hlog_lower : d / (u + d) ≤ Real.log (u + d) - Real.log u := by
    have h1 : Real.log (u / (u + d)) ≤ u / (u + d) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hu hu')
    rw [Real.log_div hu.ne' hu'.ne'] at h1
    have hsub : u / (u + d) - 1 = -(d / (u + d)) := by field_simp [hu'.ne']; ring
    rw [hsub] at h1
    linarith
  refine ⟨by linarith, ?_⟩
  have hdiff : d / u - d / (u + d) = d ^ 2 / (u * (u + d)) := by
    field_simp [hu.ne', hu'.ne']; ring
  linarith

private lemma rates_le_four_inv_sqrt_diff_of_two_le {u : ℝ} (hu2 : 2 ≤ u) :
    let d := Real.log 2
    let Δs := 1 / Real.sqrt u - 1 / Real.sqrt (u + d)
    d ^ 2 / (u * (u + d)) ≤ 4 * Δs ∧
    (d * Real.log (u + d)) / (u + d) ^ 2 ≤ 4 * Δs ∧
    1 / (u + d) ^ 2 ≤ 4 * Δs := by
  intro d Δs
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds_fts
  have hd_pos : 0 < d := by linarith
  have hu_pos : 0 < u := by linarith
  have hu' : 0 < u + d := by linarith
  set su := Real.sqrt u
  set sv := Real.sqrt (u + d)
  have hsu : 0 < su := Real.sqrt_pos.mpr hu_pos
  have hsv : 0 < sv := Real.sqrt_pos.mpr hu'
  have hsv_sq : sv ^ 2 = u + d := Real.sq_sqrt hu'.le
  have hsu_sq : su ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hbase : d / (2 * (u + d) * sv) ≤ Δs := by
    have hd_eq : (sv - su) * (sv + su) = d := by nlinarith [hsv_sq, hsu_sq]
    have hden_pos : 0 < su * sv * (sv + su) := by positivity
    have hden_le : su * sv * (sv + su) ≤ 2 * (u + d) * sv := by
      have hle_sv : su ≤ sv := Real.sqrt_le_sqrt (by linarith)
      have h1 : su * sv ≤ u + d := by nlinarith [hsv_sq, mul_le_mul_of_nonneg_right hle_sv hsv.le]
      have h2 : sv + su ≤ 2 * sv := by linarith
      nlinarith
    have hdiv_le : d / (2 * (u + d) * sv) ≤ d / (su * sv * (sv + su)) :=
      div_le_div_of_nonneg_left hd_pos.le hden_pos hden_le
    have hident : d / (su * sv * (sv + su)) = 1 / su - 1 / sv := by
      have hsum_ne : sv + su ≠ 0 := (add_pos hsv hsu).ne'
      rw [← hd_eq]
      field_simp [hsu.ne', hsv.ne', hsum_ne]
    have hΔs_eq : 1 / su - 1 / sv = Δs := rfl
    linarith
  have hsv_le_u : sv ≤ u := by
    rw [← Real.sqrt_sq hu_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 : d ^ 2 / (u * (u + d)) ≤ 4 * Δs := by
    have hnum : d ^ 2 ≤ 2 * d := by nlinarith
    have hden : (u + d) * sv ≤ u * (u + d) :=
      (mul_le_mul_of_nonneg_left hsv_le_u hu'.le).trans_eq (mul_comm _ _)
    have hstep : d ^ 2 / (u * (u + d)) ≤ (2 * d) / ((u + d) * sv) :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have heq4 : (2 * d) / ((u + d) * sv) = 4 * (d / (2 * (u + d) * sv)) := by
      field_simp [hu'.ne', hsv.ne']; ring
    linarith
  have h2 : (d * Real.log (u + d)) / (u + d) ^ 2 ≤ 4 * Δs := by
    have hln : Real.log (u + d) ≤ 2 * sv := log_le_two_mul_sqrt_fts hu'
    have hstep : (d * Real.log (u + d)) / (u + d) ^ 2 ≤ (d * (2 * sv)) / (u + d) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hln hd_pos.le) (by positivity)
    have heq4 : (d * (2 * sv)) / (u + d) ^ 2 = 4 * (d / (2 * (u + d) * sv)) := by
      rw [← hsv_sq]; field_simp [hsv.ne']; ring
    linarith
  have h3 : 1 / (u + d) ^ 2 ≤ 4 * Δs := by
    have hsv_ge1 : 1 ≤ sv := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hden : 2 * (u + d) * sv ≤ 4 * d * (u + d) ^ 2 := by
      have h_sv_le_sq : sv ≤ u + d := by nlinarith [hsv_sq, hsv_ge1]
      have h_2le4d : (2 : ℝ) ≤ 4 * d := by linarith
      calc 2 * (u + d) * sv ≤ 2 * (u + d) * (u + d) :=
            mul_le_mul_of_nonneg_left h_sv_le_sq (by positivity)
        _ = 2 * (u + d) ^ 2 := by ring
        _ ≤ 4 * d * (u + d) ^ 2 := mul_le_mul_of_nonneg_right h_2le4d (sq_nonneg _)
    have hstep : 1 / (u + d) ^ 2 ≤ (4 * d) / (2 * (u + d) * sv) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have heq4 : (4 * d) / (2 * (u + d) * sv) = 4 * (d / (2 * (u + d) * sv)) := by ring
    linarith
  exact ⟨h1, h2, h3⟩

/-- **`FTS3b` (`faithfulTwoLoop_step_drift_telescope`):**
    Representation-faithful `1 / √u` two-loop step-defect and `m`-step telescoping drift bound
    along `faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0)` for every
    `β_cross ≥ 2 * faithfulOneLoopSlope F`. -/
theorem faithfulTwoLoop_step_drift_telescope
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross) (m : ℕ) :
    let c₁ := faithfulOneLoopSlope F
    let u := fun n : ℕ ↦ β_cross / c₁ + (n : ℝ) * Real.log 2
    let B := fun n : ℕ ↦ faithfulTwoLoopBetaSchedule F β_cross (fun _ ↦ 0) n
    (∀ j : ℕ,
      |B (j + 1) - B j - c₁ * Real.log 2 -
          ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / B (j + 1)| ≤
        4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)))) ∧
    (∑ j ∈ Finset.range m,
      |B (j + 1) - B j - c₁ * Real.log 2 -
          ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / B (j + 1)| ≤
        4 * c₁ / Real.sqrt (β_cross / c₁)) ∧
    ∀ {C_rem : ℝ} (βseq : ℕ → ℝ),
      (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) /
          Real.sqrt (β_cross / c₁) ≤ (1 / 2 : ℝ) * c₁ →
      βseq 0 = B m →
      (∀ k < m,
        (1 / 2 : ℝ) * B (m - k) ≤ βseq k →
        |βseq (k + 1) - (βseq k - c₁ * Real.log 2 -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / βseq k)| ≤
          max C_rem 0 / (βseq k) ^ 2) →
      |βseq m - faithfulTwoLoopTargetCenter F β_cross| ≤
        (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) / Real.sqrt (β_cross / c₁) := by
  intro c₁ u B
  have hc₁ : 0 < c₁ := by
    unfold c₁ faithfulOneLoopSlope
    have hcR : 0 < F.c_R := F.hc_R_pos
    positivity
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds_fts
  have hd_pos : 0 < Real.log 2 := lt_trans (by norm_num) hd_lo
  have hd_nn : 0 ≤ Real.log 2 := hd_pos.le
  have hu0_ge2 : 2 ≤ u 0 := by
    dsimp [u]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (le_div_iff₀ hc₁).mpr hβc
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hd_nn
    have h0 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    linarith
  have hB_eq : ∀ n : ℕ,
      B n = c₁ * u n + c₁ * (51 / 121 : ℝ) * Real.log (u n) := fun n ↦ by
    dsimp [B, u]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    rw [add_zero]
    have h1 : β_cross + (n : ℝ) * (c₁ * Real.log 2) =
        c₁ * (β_cross / c₁ + (n : ℝ) * Real.log 2) := by
      field_simp [hc₁.ne']
    linarith
  have hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n := fun n ↦ by
    rw [hB_eq n]
    have hln : 0 < Real.log (u n) := Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u n) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    linarith
  have href : ∀ j : ℕ,
      |B (j + 1) - B j - c₁ * Real.log 2 -
          ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / B (j + 1)| ≤
        4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) := fun j ↦ by
    set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
    have huj2 : 2 ≤ u j := hu_ge2 j
    have huj1_eq : u (j + 1) = u j + Real.log 2 := by dsimp [u]; push_cast; ring
    have huj1_pos : 0 < u (j + 1) := by linarith
    have hln_uj1 : 0 < Real.log (u (j + 1)) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 (j + 1)))
    have hBj1_ge : c₁ * u (j + 1) ≤ B (j + 1) := hB_ge (j + 1)
    have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) hBj1_ge
    have hsplit : B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1) =
        c₁ * (51 / 121 : ℝ) *
          (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) +
        c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) := by
      have hlin_step : B (j + 1) - B j - c₁ * Real.log 2 =
          c₁ * (51 / 121 : ℝ) * (Real.log (u (j + 1)) - Real.log (u j)) := by
        rw [hB_eq (j + 1), hB_eq j]
        have hcu : c₁ * u (j + 1) = c₁ * u j + c₁ * Real.log 2 := by rw [huj1_eq]; ring
        linarith
      have hc2_div : c₂ * (1 / (c₁ * u (j + 1))) =
          c₁ * (51 / 121 : ℝ) * (Real.log 2 / u (j + 1)) := by
        dsimp [c₂]; field_simp [hc₁.ne', huj1_pos.ne']
      have hc2_sub : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) =
          c₂ * (1 / (c₁ * u (j + 1))) - c₂ / B (j + 1) := by ring
      rw [hlin_step]; linarith [hc2_div, hc2_sub]
    obtain ⟨hp1_nn, hp1_ub⟩ := log_step_sub_div_bounds_fts (by linarith : 0 < u j) hd_nn
    rw [← huj1_eq] at hp1_nn hp1_ub
    have hp2_nn : 0 ≤ 1 / (c₁ * u (j + 1)) - 1 / B (j + 1) := by
      have hle := one_div_le_one_div_of_le (mul_pos hc₁ huj1_pos) hBj1_ge
      linarith
    have hp2_ub : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) ≤
        c₁ * (51 / 121 : ℝ) ^ 2 *
          ((Real.log 2 * Real.log (u (j + 1))) / u (j + 1) ^ 2) := by
      have hdiff : B (j + 1) - c₁ * u (j + 1) =
          c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)) := by rw [hB_eq (j + 1)]; ring
      have hfrac : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) =
          (c₂ * (c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)))) /
            (c₁ * u (j + 1) * B (j + 1)) := by
        have h1 : 1 / (c₁ * u (j + 1)) - 1 / B (j + 1) =
            (B (j + 1) - c₁ * u (j + 1)) / (c₁ * u (j + 1) * B (j + 1)) := by
          field_simp [hc₁.ne', huj1_pos.ne', hBj1_pos.ne']
        rw [h1, hdiff, ← mul_div_assoc]
      rw [hfrac]
      have hden_ge : (c₁ * u (j + 1)) ^ 2 ≤ c₁ * u (j + 1) * B (j + 1) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hBj1_ge (mul_pos hc₁ huj1_pos).le
      have hstep : (c₂ * (c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)))) /
            (c₁ * u (j + 1) * B (j + 1)) ≤
          (c₂ * (c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)))) / (c₁ * u (j + 1)) ^ 2 :=
        div_le_div_of_nonneg_left (by dsimp [c₂]; positivity) (by positivity) hden_ge
      refine hstep.trans (le_of_eq ?_)
      dsimp [c₂]
      field_simp [hc₁.ne', huj1_pos.ne']
    obtain ⟨hr1, hr2, _⟩ := rates_le_four_inv_sqrt_diff_of_two_le huj2
    rw [← huj1_eq] at hr1 hr2
    have hnn_tot : 0 ≤ B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1) := by
      rw [hsplit]
      have ha : 0 ≤ c₁ * (51 / 121 : ℝ) *
          (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) :=
        mul_nonneg (by positivity) hp1_nn
      have hb : 0 ≤ c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) :=
        mul_nonneg (by dsimp [c₂]; positivity) hp2_nn
      linarith
    rw [abs_of_nonneg hnn_tot, hsplit]
    have hub1 : c₁ * (51 / 121 : ℝ) *
          (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) ≤
        c₁ * (51 / 121 : ℝ) * (4 * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)))) :=
      mul_le_mul_of_nonneg_left (hp1_ub.trans hr1) (by positivity)
    have hub2 : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) ≤
        c₁ * (51 / 121 : ℝ) ^ 2 * (4 * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)))) :=
      hp2_ub.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
    have hΔs_nn : 0 ≤ 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)) := by
      have h1 : 0 ≤ Real.log 2 ^ 2 / (u j * u (j + 1)) := by positivity
      linarith [hr1]
    nlinarith [mul_nonneg hc₁.le hΔs_nn]
  have htel_sum : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1)))) =
        1 / Real.sqrt (u 0) - 1 / Real.sqrt (u n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hu0_eq : u 0 = β_cross / c₁ := by dsimp [u]; simp
  have hsum_bd : ∑ j ∈ Finset.range m,
      |B (j + 1) - B j - c₁ * Real.log 2 -
          ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / B (j + 1)| ≤
        4 * c₁ / Real.sqrt (β_cross / c₁) := by
    have h1 : ∑ j ∈ Finset.range m,
        |B (j + 1) - B j - c₁ * Real.log 2 -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / B (j + 1)| ≤
        ∑ j ∈ Finset.range m,
          4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) :=
      Finset.sum_le_sum fun j _ ↦ href j
    rw [← Finset.mul_sum, htel_sum m, hu0_eq] at h1
    have hpos_um : 0 ≤ 1 / Real.sqrt (u m) := by
      have hum2 := hu_ge2 m
      positivity
    have h2 : 4 * c₁ * (1 / Real.sqrt (β_cross / c₁) - 1 / Real.sqrt (u m)) ≤
        4 * c₁ * (1 / Real.sqrt (β_cross / c₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h1.trans (h2.trans_eq (mul_one_div _ _))
  refine ⟨href, hsum_bd, fun {C_rem} βseq hcap h0 hstep ↦ ?_⟩
  set M_err := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  have hind : ∀ k ≤ m,
      |βseq k - B (m - k)| ≤ M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [h0]
    | succ k ih =>
      intro hk1
      have hkm : k < m := Nat.lt_of_succ_le hk1
      have hprev := ih hkm.le
      set j := m - (k + 1)
      have hmj1 : m - k = j + 1 := by dsimp [j]; omega
      rw [hmj1] at hprev
      have hu_le : u 0 ≤ u (j + 1) := by
        dsimp [u]
        have : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
        linarith
      have hinv_le : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
          1 / Real.sqrt (β_cross / c₁) := by
        have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hu0_ge2]))
            (Real.sqrt_le_sqrt hu_le)
        have h2 : 0 ≤ 1 / Real.sqrt (u m) := by
          have hum2 := hu_ge2 m; positivity
        rw [← hu0_eq]
        linarith
      have herr_half_c1 : |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ := by
        calc |βseq k - B (j + 1)|
            ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
          _ ≤ M_err * (1 / Real.sqrt (β_cross / c₁)) :=
              mul_le_mul_of_nonneg_left hinv_le hM_nn
          _ = M_err / Real.sqrt (β_cross / c₁) := mul_one_div _ _
          _ ≤ (1 / 2 : ℝ) * c₁ := hcap
      have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
        have h1 : c₁ * 2 ≤ c₁ * u (j + 1) :=
          mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
        linarith [hB_ge (j + 1)]
      have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
        linarith [hBj1_ge2c, (abs_le.mp herr_half_c1).1]
      have hβ_half_mk : (1 / 2 : ℝ) * B (m - k) ≤ βseq k := by rwa [hmj1]
      have hrk := hstep k hkm hβ_half_mk
      set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
      set Δs := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
      have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
      have hBj1_pos : 0 < B (j + 1) := by linarith
      have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ βseq k :=
        (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (by norm_num)).trans hβ_half
      have hβ_pos : 0 < βseq k := by linarith [mul_pos hc₁ huj1_pos]
      obtain ⟨_, _, hr3⟩ := rates_le_four_inv_sqrt_diff_of_two_le (hu_ge2 j)
      have huj1_eq : u (j + 1) = u j + Real.log 2 := by dsimp [u]; push_cast; ring
      rw [← huj1_eq] at hr3
      have hlip : |c₂ * (1 / B (j + 1) - 1 / βseq k)| ≤ 4 * c₁ * Δs := by
        have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / βseq k) =
            c₂ * (βseq k - B (j + 1)) / (B (j + 1) * βseq k) := by
          field_simp [hBj1_pos.ne', hβ_pos.ne']
        rw [hdiff_eq, abs_div, abs_mul,
          abs_of_pos (by dsimp [c₂]; positivity : 0 < c₂),
          abs_of_pos (mul_pos hBj1_pos hβ_pos)]
        have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * βseq k := by
          have hm := mul_le_mul (hB_ge (j + 1)) hβ_cu (by positivity) hBj1_pos.le
          linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
            (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
        have hnum : c₂ * |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
          have hc2_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
            dsimp [c₂]
            have hm1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤
                (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
            have hm2 : (51 / 121 : ℝ) * c₁ ^ 2 * 1 ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg c₁)
            exact hm1.trans hm2
          have herr_c1 : |βseq k - B (j + 1)| ≤ c₁ := by linarith
          calc c₂ * |βseq k - B (j + 1)|
              ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
                mul_le_mul hc2_le herr_c1 (abs_nonneg _) (by positivity)
            _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
        have hstep1 : c₂ * |βseq k - B (j + 1)| / (B (j + 1) * βseq k) ≤
            ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
            c₁ * (1 / u (j + 1) ^ 2) := by
          field_simp [hc₁.ne', huj1_pos.ne']
        rw [hsimp] at hstep1
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
      have hrem_bd : max C_rem 0 / (βseq k) ^ 2 ≤
          (16 * max C_rem 0 / c₁ ^ 2) * Δs := by
        have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ (βseq k) ^ 2 := by
          have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
          linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
            (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
        have hstep1 : max C_rem 0 / (βseq k) ^ 2 ≤
            max C_rem 0 / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hsq
        have hsimp : max C_rem 0 / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
            (4 * max C_rem 0 / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by
          field_simp [hc₁.ne', huj1_pos.ne']
        rw [hsimp] at hstep1
        have hmul := mul_le_mul_of_nonneg_left hr3
          (by positivity : 0 ≤ 4 * max C_rem 0 / c₁ ^ 2)
        exact hstep1.trans (hmul.trans_eq (by ring))
      have hδB := href j
      set r_step := βseq (k + 1) - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)
      set δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
      have hdecomp : βseq (k + 1) - B j =
          (βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k) + r_step + δ_ref := by
        dsimp [r_step, δ_ref]; ring
      have htri : |βseq (k + 1) - B j| ≤
          |βseq k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / βseq k)| +
            |r_step| + |δ_ref| := by
        rw [hdecomp]
        linarith [abs_add_le
            ((βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k) + r_step) δ_ref,
          abs_add_le ((βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k)) r_step,
          abs_add_le (βseq k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / βseq k))]
      have hinc : |c₂ * (1 / B (j + 1) - 1 / βseq k)| + |r_step| + |δ_ref| ≤ M_err * Δs := by
        dsimp [M_err, Δs]
        linarith [hlip, hrk, hrem_bd, hδB]
      calc |βseq (k + 1) - B j|
          ≤ |βseq k - B (j + 1)| + M_err * Δs := by linarith [htri, hinc]
        _ ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
            linarith [hprev]
        _ = M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by dsimp [Δs]; ring
  have hm_bd := hind m le_rfl
  simp only [Nat.sub_self, hu0_eq] at hm_bd
  have hpos_um : 0 ≤ 1 / Real.sqrt (u m) := by
    have hum2 := hu_ge2 m; positivity
  calc |βseq m - faithfulTwoLoopTargetCenter F β_cross|
      = |βseq m - B 0| := rfl
    _ ≤ M_err * (1 / Real.sqrt (β_cross / c₁) - 1 / Real.sqrt (u m)) := hm_bd
    _ ≤ M_err * (1 / Real.sqrt (β_cross / c₁)) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nn
    _ = M_err / Real.sqrt (β_cross / c₁) := mul_one_div _ _

end FaithfulScheduleShiftAndDrift

/-! ## Section 4 (`FTS4`): Faithful-to-Universal-Cover Cold Schedule Bridge -/

section CoverTransferBridge

/-- **`FTS4` (`faithful_cold_schedule_implies_cover_transfer_schedule`):**
    Given coldness of `F_sc : FaithfulGaugeCarrier G_sc d_sc` along
    `faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m` on `dyadicConfBase M₀ m`, produces the
    rescaled quotient parameters `(β_cross, δβ)` satisfying all schedule hypotheses and the exact
    `hcold_sc` hypothesis of
    `CentralQuotientLocalEquiv4D.groundedYangMills4D_of_universalCover_transfer`. -/
theorem faithful_cold_schedule_implies_cover_transfer_schedule
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (M₀ : ℕ) {β_sc : ℝ} (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80) :
    let r := killingCouplingRatio F_sc L
    let β_cross := β_sc / r
    let δβ := fun m : ℕ ↦ δβ_sc m / r
    2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) ∧
    Tendsto δβ atTop (𝓝 0) ∧
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (r * twoLoopBetaSchedule G L β_cross δβ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80) := by
  intro r β_cross δβ
  obtain ⟨hr_pos, hsl_eq, _, _⟩ :=
    faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F_sc L 1 M₀ 0 (fun _ ↦ 0) 0
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross := by
    dsimp [β_cross]
    rw [le_div_iff₀ hr_pos]
    linarith [hsl_eq]
  have hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m := fun m ↦ by
    dsimp [δβ]
    rw [le_div_iff₀ hr_pos]
    have hm := hδ_sc_lo m
    linarith [hsl_eq]
  have hδ_zero : Tendsto δβ atTop (𝓝 0) := by
    have hmul := hδ_sc_zero.mul_const r⁻¹
    rw [zero_mul] at hmul
    exact hmul.congr fun m ↦ (div_eq_mul_inv (δβ_sc m) r).symm
  refine ⟨hβc, hδ_lo, hδ_zero, fun m ↦ ?_⟩
  have hid :=
    (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F_sc L 1 M₀ β_cross δβ m).2.2.2
  have hrβ : r * β_cross = β_sc := mul_div_cancel₀ β_sc hr_pos.ne'
  have hrδ : (fun k : ℕ ↦ r * δβ k) = δβ_sc := by
    funext k
    exact mul_div_cancel₀ (δβ_sc k) hr_pos.ne'
  rw [← hid, hrβ, hrδ]
  exact hcold m

end CoverTransferBridge

/-! ## Section 5 (`FTS5`): Universal `FaithfulGaugeCarrier` Hot Growth & Arbitrary-Ceiling Guard -/

section FaithfulHotGuard

private lemma swapDefect4D_eq_faithfulRange
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ) (M : ℕ) :
    swapDefect4D G F.wilsonPlaq β M =
      swapDefect4D (faithfulRange F)
        (charPlaq (faithfulRange F) (subUnitaryRep (faithfulRange F))) β M := by
  let ontoF : G →* faithfulRange F := (repToUnitaryHom F.rep).rangeRestrict
  have hcont : Continuous ontoF := (continuous_repToUnitaryHom F.rep).subtype_mk _
  have hsurj : Function.Surjective ontoF := (repToUnitaryHom F.rep).rangeRestrict_surjective
  have : SecondCountableTopology (faithfulRange F) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  have hpart : ∀ (γ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      wilsonPartition4D G F.wilsonPlaq γ N =
        wilsonPartition4D (faithfulRange F)
          (charPlaq (faithfulRange F) (subUnitaryRep (faithfulRange F))) γ N := by
    intro γ N _
    unfold wilsonPartition4D
    rw [← linkHaar4D_map_of_continuous_surjective ontoF hcont hsurj N]
    have hm : Measurable (fun (U : Link4D N → G) (e : Link4D N) ↦ ontoF (U e)) :=
      (continuous_pi fun e ↦ hcont.comp (continuous_apply e)).measurable
    have hc : Continuous (wilsonBoltzmann4D
        (charPlaq (faithfulRange F) (subUnitaryRep (faithfulRange F))) γ :
          (Link4D N → faithfulRange F) → ℝ) :=
      continuous_wilsonBoltzmann4D (faithfulRange F)
        (continuous_charPlaq (faithfulRange F) (subUnitaryRep (faithfulRange F))) γ
    rw [MeasureTheory.integral_map hm.aemeasurable
      (by
        rw [linkHaar4D_map_of_continuous_surjective ontoF hcont hsurj N]
        exact hc.aestronglyMeasurable)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_map_hom ontoF U p]
    rfl
  unfold swapDefect4D
  split_ifs with hM
  · let : NeZero M := ⟨hM.ne'⟩
    rw [hpart (max β 0) (boxHalf4D M), hpart (max β 0) (boxFull4D M)]
  · rfl

/-- **`FTS5a` (`faithfulCarrier_exp_swapDefect_ge`):**
    Universal quantitative weak-coupling hot swap-defect growth `c * √β ≤ exp(swapDefect4D)`
    for every `F : FaithfulGaugeCarrier G d` on `[CompactSpace G]` and every `M > 0`, requiring
    zero irreducibility or injectivity of any separate `L.carrier`. -/
theorem faithfulCarrier_exp_swapDefect_ge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * Real.sqrt β ≤ Real.exp (swapDefect4D G F.wilsonPlaq β M) := by
  have hm3 :
      3 ≤ Module.finrank ℝ (lieTangent (faithfulRange F) (isClosed_faithfulRange F)) := by
    rw [← faithfulGaugeCarrier_lieAlg_eq_lieTangent F]
    exact F.hLie_dim
  have hm1 :
      1 ≤ Module.finrank ℝ (lieTangent (faithfulRange F) (isClosed_faithfulRange F)) := by
    omega
  obtain ⟨c, hc, hbound⟩ :=
    closedSubgroup_exp_swapDefect_ge (faithfulRange F) (isClosed_faithfulRange F) hm1 hM
  refine ⟨c, hc, fun β hβ1 ↦ ?_⟩
  rw [swapDefect4D_eq_faithfulRange F β M]
  exact hbound β hβ1

/-- **`FTS5b` (`faithful_exists_threshold_wilsonTheory_notMem_of_defect_le`):**
    For every `F : FaithfulGaugeCarrier G d`, every side `[NeZero M]`, and **any** real ceiling
    `C : ℝ`, any class `𝒜 : Set (SideTheory G)` satisfying
    `∀ T ∈ 𝒜, theoryDefect G T M ≤ C` excludes `wilsonTheory G F.continuous_wilsonPlaq β`
    above a finite coupling threshold `b`. -/
theorem faithful_exists_threshold_wilsonTheory_notMem_of_defect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} [NeZero M]
    {C : ℝ} {𝒜 : Set (SideTheory G)}
    (hceil : ∀ T ∈ 𝒜, theoryDefect G T M ≤ C) :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      wilsonTheory G F.continuous_wilsonPlaq β ∉ 𝒜 := by
  obtain ⟨c, hc, hbnd⟩ :=
    faithfulCarrier_exp_swapDefect_ge F (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨max 1 ((Real.exp C / c) ^ 2), fun β hβ hβ0 hmem ↦ ?_⟩
  have h1 : 1 ≤ β := le_trans (le_max_left _ _) hβ.le
  have ht : (Real.exp C / c) ^ 2 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have hs : Real.exp C / c < Real.sqrt β := (Real.lt_sqrt (by positivity)).mpr ht
  have hlt : Real.exp C < c * Real.sqrt β := by rwa [div_lt_iff₀' hc] at hs
  have hhot : C < swapDefect4D G F.wilsonPlaq β M :=
    Real.exp_lt_exp.mp (lt_of_lt_of_le hlt (hbnd β h1))
  have hdef : theoryDefect G (wilsonTheory G F.continuous_wilsonPlaq β) M ≤ C := hceil _ hmem
  rw [theoryDefect_wilsonTheory G F.continuous_wilsonPlaq hβ0 M] at hdef
  exact absurd hdef (not_le.mpr hhot)

/-- **`FTS5c` (`faithful_not_coldAt_of_unbounded_wilsonTheory_mem`):**
    Specializing `faithful_exists_threshold_wilsonTheory_notMem_of_defect_le` to `C = 1 / 80`:
    any class `𝒜 : Set (SideTheory G)` containing `wilsonTheory G F.continuous_wilsonPlaq β`
    on an unbounded set of couplings is cold at no side `M`. -/
theorem faithful_not_coldAt_of_unbounded_wilsonTheory_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} [NeZero M]
    {𝒜 : Set (SideTheory G)}
    (hunb : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      wilsonTheory G F.continuous_wilsonPlaq β ∈ 𝒜) :
    ¬ ColdAt G 𝒜 M := by
  intro hcold
  obtain ⟨b, hb⟩ :=
    faithful_exists_threshold_wilsonTheory_notMem_of_defect_le F (C := 1 / 80) hcold
  obtain ⟨β, hBβ, hβ0, hmem⟩ := hunb (b + 1)
  exact hb β (by linarith) hβ0 hmem

end FaithfulHotGuard

end

end Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
