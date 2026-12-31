/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrustrationFreeNormalFormEveryLevelRates4D
import Aperanton.MovingTimeDefectOneSidedRatesRung4D
import Aperanton.RungFromOneSidedRatesNoBudget4D
import Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
import Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D

/-!
# Affine One-Sided Rayleigh Defect Slope, Frustration-Free Normal-Form Conversion, Moving-Time
# No-Budget Affine Rung, and Harmonic-Ladder Statement-Two Weld

## What it binds

The finite-sum one-sided Rayleigh defect-derivative inequality, the spatial transfer-matrix Gram
slice and its truncated defect, Root 821's frustration-free normal-form and affine normal-form
operator inequalities, Root 810's moving-time real-exponent defect path and no-budget rung, Root
812's logarithmic harmonic-schedule ladder, Root 1018's truncation-free global affine Gram-slice
rate and infrared-window reduction, the four-dimensional swap defect, the last-cold coupling, and
Root 958's one-cold-box entrance form of statement two.

## What this file proves

1. **Section 1 — Exact Renyi-half ratio floor, affine weighted defect-derivative inequality, and
   non-zero shift omission foil**
   (`renyiHalf_ratio_le_defect`, `affine_oneSided_weighted_defect_slope_le`,
   `affine_oneSided_omitting_shift_fails_foil`, `GramSliceAffineOneSidedRates`,
   `gramSliceAffineOneSidedRates_global_unconditional`, `gramDefectDeriv_le_of_affineOneSided`):
   - **Proves**: bounds the half-time excited ratio above by the doubled-time Renyi-half defect
     whenever the full-time excited sum does not exceed the half-time sum
     (`renyiHalf_ratio_le_defect`), extends the finite-sum one-sided weighted defect-slope
     inequality to affine level rates with an exact four-times-time shift times the doubled-time
     defect (`affine_oneSided_weighted_defect_slope_le`), proves on an explicit single-mode foil
     that the four-times-time shift term cannot be omitted when the affine shift is positive
     (`affine_oneSided_omitting_shift_fails_foil`), defines `GramSliceAffineOneSidedRates`,
     instantiates it unconditionally at every positive coupling and truncation degree from Root
     1018 (`gramSliceAffineOneSidedRates_global_unconditional`), and bounds the Gram-slice defect
     derivative under affine rates (`gramDefectDeriv_le_of_affineOneSided`).
   - **Domain**: arbitrary finite index sets for the scalar inequalities; all compact
     second-countable groups and unitary representations on arbitrary 3D spatial tori at positive
     coupling for the Gram-slice theorems.

2. **Section 2 — Frustration-free normal-form conversion and moving-time no-budget affine rung**
   (`gramSliceOneSidedRates_of_normalForm`, `gramSliceAffineOneSidedRates_of_normalForm`,
   `pathDefect_gap_floor_of_le_log_three_halves`, `pathDefect_one_le_zero_of_affine`,
   `polyAxis0Defect_moving_le_of_affineOneSided`,
   `swapDefect4D_rung_of_affine_oneSided_rates_no_budget`):
   - **Proves**: converts Root 821's pure and affine frustration-free normal-form operator bounds
     on unit eigenmodes into one-sided and affine one-sided Gram-slice rates with constants
     independent of spatial volume and truncation degree (`gramSliceOneSidedRates_of_normalForm`,
     `gramSliceAffineOneSidedRates_of_normalForm`); proves that at every point of the moving-time
     bootstrap where the real-exponent defect is below log of three halves, every positive excited
     eigenvalue satisfies an intrinsic log-two spectral-gap floor automatically
     (`pathDefect_gap_floor_of_le_log_three_halves`); uses this intrinsic bootstrap gap floor to
     extend the moving-time path theorem and no-budget swap-defect doubling rung to affine
     one-sided rates with zero half-time defect hypothesis (`pathDefect_one_le_zero_of_affine`,
     `polyAxis0Defect_moving_le_of_affineOneSided`,
     `swapDefect4D_rung_of_affine_oneSided_rates_no_budget`).
   - **Domain**: arbitrary real inner-product spaces and finite Hermitian matrix paths for the
     operator and path theorems; all compact second-countable groups and unitary representations on
     4D boxes of side at least three for the no-budget doubling rung.

3. **Section 3 — Harmonic-ladder affine unbounded-cold and statement-two weld, pinched
   infrared-band conversion, and five-dimensional geometric-rate stagnation foil**
   (`unboundedCold_of_affine_rates_ladder_log`, `oneColdBox_S2_of_affine_rates_ladder_log`,
   `gramSliceLowWindow_of_pinchedBand_affine`, `foil_5d_geometric_rate_schedule_bounded`):
   - **Proves**: welds the no-budget affine doubling rung along the harmonic schedule on dyadic
     slices so any affine remainder decaying inversely with the spatial side up to a linear rung
     factor yields unbounded coldness and both forms of statement two with zero half-time budget
     (`unboundedCold_of_affine_rates_ladder_log`, `oneColdBox_S2_of_affine_rates_ladder_log`),
     converts affine rates on a pinched infrared band into low-window one-sided rates
     (`gramSliceLowWindow_of_pinchedBand_affine`), and proves that any 5D area-scaled geometric
     rate lower bound traps every step-admissible coupling schedule below a finite ceiling
     (`foil_5d_geometric_rate_schedule_bounded`).
   - **Domain**: every compact non-abelian gauge carrier and every compact connected simple Lie
     group in four dimensions; arbitrary real sequences for the 5D stagnation foil.

GRADE AT ENTRY: NormalFormPinchedBandAndAffineSlopeS24D

Written by hand on 2026-12-10 at 02:15 EST, on the operator's order to settle the four staged
modules. The text is the concurrent session's, staged on 2026-12-10 at 00:22 (975 lines,
digest 1842068385 57956), its records LEAN_RC=0 (module), LEAN_RC=0 (probe), LEAN_RC=1
(control). It was compiled again beside the library at HEAD a07d37ecfc with the library's
linter set: LEAN_RC=0, no warning.

READ AT THE LETTER: the header; the statement of every public declaration; the proofs of
gramSliceAffineOneSidedRates_global_unconditional, gramSliceOneSidedRates_of_normalForm,
gramSliceAffineOneSidedRates_of_normalForm,
swapDefect4D_rung_of_affine_oneSided_rates_no_budget and the whole of Section 3 (lines 742
to 975); the control and the probe. The proofs of the scalar inequalities of Section 1 and
of the moving-time path of Section 2 were not read line by line: the kernel's record is the
reading of them.

WHAT IT PROVES, with no named hypothesis:
  1. (NFAS1) Scalar inequalities of the half-time ratio and of the weighted defect slope
     under affine level rates, with the term 4 L a_aff defect(2L) that cannot be left out
     (a one-mode bed). The predicate GramSliceAffineOneSidedRates (the excess of a positive
     excited mode at most a_aff + b_aff log(top / eig)) and its instance at every beta > 0
     and every truncation degree with a_aff = gramAffineVolConst M d, THE VOLUME CONSTANT OF
     THE SLICE, and b_aff = 1 / (beta log 2) (root 1018). The bound of the derivative of
     the Gram-slice defect under affine rates.
  2. (NFAS2) Where the moving-time defect is at most log(3/2), every positive excited level
     has t log(top / level) >= log 2. FROM affine rates on [b, b + delta] with
     2 (b_aff + (2N / log 2) a_aff) delta <= 1 and the swap defect at most 1/900 at (b, N):
     the swap defect at most 1/80 at (b + delta, 2N), with no budget of the half time.
  3. (NFAS3) The pinched band: affine rates and a floor E_min of the gaps below a cut give
     the low-window one-sided rates a_aff / E_min + b_aff. A bed on sequences: a schedule
     whose steps obey 2 gamma_j (beta_(j+1) - beta_j) <= 1 with gamma_j >= c 32^j is
     bounded.

WHAT IT PROVES FROM HYPOTHESES OF THE STATEMENT:
  4. (NFAS2) FROM a frustration-free normal form presented on an inner product space with
     unit eigenvectors of the excited modes (root 821's FF4 and FF6; every operator, the
     eigenvector relation and the rate relation are hypotheses): one-sided rates
     (kappa + B) / (1 - A), and affine rates with the shift
     ((kappa + B) / (1 - A)) delta_0 + delta_1.
  5. (NFAS3) FROM affine rates along the harmonic ladder with the shift
     c_a (j + 1) / (16 * 32^j) and the slope c_b (j + 1): (UNB) and the two forms of S2.

ITS STRENGTH. Item 5 asks a shift that falls like (j + 1) over the side of the slice; item
1's instance with no hypothesis has the volume constant of the slice as its shift. The
distance between the two is the content of the line of S2 in this form; the normal form of
the pair-tensor page's section 34 is the statement that would supply item 4's input. The
count read from root 961 stays seven.

DEGENERATE INSTANCES READ: c_a = 0 in item 5 (the affine ladder is root 812's ladder with
the rate c_b (j + 1)); a_aff = 0 in item 2 (root 811's rung with no budget); A = 0 and
B = 0 in item 4 (the rate kappa).

THE CONTROL WORKS: its claim (the constant sequence 1 tends to infinity) is false as typed,
the module's bed on sequences proves its negation, and it is rejected with a type mismatch
at the claim. The probe's eighteen axiom sets are inside propext, Classical.choice,
Quot.sound.

RELATION TO THE LIBRARY: roots 810 to 812 (the moving-time path, the rung with no budget,
the harmonic ladder), root 821 (the normal form), root 958 (one cold box), root 1018 (the
affine rate with the volume constant, the low window).
-/

set_option autoImplicit false

namespace Aperanton.NormalFormPinchedBandAndAffineSlopeS24D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.KleinSandwichAndSpectralSumDerivative4D
open Aperanton.MovingTimeDefectOneSidedRatesRung4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
open Aperanton.RungFromOneSidedRatesNoBudget4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D
open Aperanton.FrustrationFreeNormalFormEveryLevelRates4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D

noncomputable section

/-! ## Section 1 (`NFAS1`): Exact Renyi-Half Ratio Floor and Affine Defect-Derivative Law -/

/-- **`NFAS1` (`renyiHalf_ratio_le_defect`).**
    Whenever `0 ≤ S₂`, `0 ≤ S₄`, and `S₄ ≤ S₂` (which holds in particular whenever `0 ≤ S₄ ≤ S₂^2`
    and `S₂ ≤ 1`), `S₂ / (1 + S₂) ≤ 2 * Real.log (1 + S₂) - Real.log (1 + S₄)`. -/
theorem renyiHalf_ratio_le_defect {S₂ S₄ : ℝ}
    (hS₂_nn : 0 ≤ S₂) (hS₄_nn : 0 ≤ S₄) (hS₄_le : S₄ ≤ S₂) :
    S₂ / (1 + S₂) ≤ 2 * Real.log (1 + S₂) - Real.log (1 + S₄) := by
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have h1S₄ : 0 < 1 + S₄ := by linarith
  have hlow := Real.one_sub_inv_le_log_of_pos h1S₂
  have hrew : 1 - (1 + S₂)⁻¹ = S₂ / (1 + S₂) := by
    field_simp [h1S₂.ne']
    ring
  rw [hrew] at hlow
  have hlog_mono : Real.log (1 + S₄) ≤ Real.log (1 + S₂) :=
    Real.log_le_log h1S₄ (by linarith)
  linarith

/-- **`NFAS1` (`affine_oneSided_weighted_defect_slope_le`).**
    Extension of `oneSided_weighted_defect_slope_le` (`OS0`) to affine one-sided level rates
    `δ i ≤ a_aff + b_aff * Real.log (1 / q i)` (`0 ≤ a_aff`, `0 ≤ b_aff`, `1 ≤ L`,
    `∑_{i ∈ E} (q i)^(2 * L) ≤ 1`). -/
theorem affine_oneSided_weighted_defect_slope_le {I : Type*} (E : Finset I) (q δ : I → ℝ)
    {a_aff b_aff : ℝ} (ha : 0 ≤ a_aff) (hb : 0 ≤ b_aff) {L : ℕ} (hL : 1 ≤ L)
    (hq0 : ∀ i ∈ E, 0 < q i) (hq1 : ∀ i ∈ E, q i ≤ 1)
    (hS : ∑ i ∈ E, (q i) ^ (2 * L) ≤ 1)
    (hδ : ∀ i ∈ E, δ i ≤ a_aff + b_aff * Real.log (1 / q i)) :
    (4 * (L : ℝ) / (1 + ∑ i ∈ E, (q i) ^ (2 * L))) * ∑ i ∈ E, (q i) ^ (2 * L) * δ i -
        (4 * (L : ℝ) / (1 + ∑ i ∈ E, (q i) ^ (4 * L))) * ∑ i ∈ E, (q i) ^ (4 * L) * δ i ≤
      2 * b_aff * (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ L) -
          Real.log (1 + ∑ i ∈ E, (q i) ^ (2 * L))) +
        4 * (L : ℝ) * a_aff * (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ (2 * L)) -
          Real.log (1 + ∑ i ∈ E, (q i) ^ (4 * L))) := by
  let δ₀ : I → ℝ := fun i ↦ δ i - a_aff
  have hδ₀ : ∀ i ∈ E, δ₀ i ≤ b_aff * Real.log (1 / q i) := fun i hi ↦ by
    dsimp [δ₀]; linarith [hδ i hi]
  have hos := oneSided_weighted_defect_slope_le E q δ₀ hb hL hq0 hq1 hS hδ₀
  set S₂ : ℝ := ∑ i ∈ E, (q i) ^ (2 * L)
  set S₄ : ℝ := ∑ i ∈ E, (q i) ^ (4 * L)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le _
  have hS₄_nn : 0 ≤ S₄ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le _
  have hS₄_le : S₄ ≤ S₂ :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (hq0 i hi).le (hq1 i hi) (by omega)
  have hsum2 : (∑ i ∈ E, (q i) ^ (2 * L) * δ i) =
      (∑ i ∈ E, (q i) ^ (2 * L) * δ₀ i) + S₂ * a_aff := by
    have hpt : ∀ i, (q i) ^ (2 * L) * δ i = (q i) ^ (2 * L) * δ₀ i + (q i) ^ (2 * L) * a_aff :=
      fun i ↦ by dsimp [δ₀]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have hsum4 : (∑ i ∈ E, (q i) ^ (4 * L) * δ i) =
      (∑ i ∈ E, (q i) ^ (4 * L) * δ₀ i) + S₄ * a_aff := by
    have hpt : ∀ i, (q i) ^ (4 * L) * δ i = (q i) ^ (4 * L) * δ₀ i + (q i) ^ (4 * L) * a_aff :=
      fun i ↦ by dsimp [δ₀]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have hsplit :
      (4 * (L : ℝ) / (1 + S₂)) * (∑ i ∈ E, (q i) ^ (2 * L) * δ i) -
          (4 * (L : ℝ) / (1 + S₄)) * (∑ i ∈ E, (q i) ^ (4 * L) * δ i) =
        ((4 * (L : ℝ) / (1 + S₂)) * (∑ i ∈ E, (q i) ^ (2 * L) * δ₀ i) -
          (4 * (L : ℝ) / (1 + S₄)) * (∑ i ∈ E, (q i) ^ (4 * L) * δ₀ i)) +
        (4 * (L : ℝ) * a_aff) * (S₂ / (1 + S₂) - S₄ / (1 + S₄)) := by
    rw [hsum2, hsum4]
    ring
  have h4La_nn : 0 ≤ 4 * (L : ℝ) * a_aff := by positivity
  have hS₄_div_nn : 0 ≤ S₄ / (1 + S₄) := div_nonneg hS₄_nn (by linarith)
  have hren := renyiHalf_ratio_le_defect hS₂_nn hS₄_nn hS₄_le
  have haff_term :
      (4 * (L : ℝ) * a_aff) * (S₂ / (1 + S₂) - S₄ / (1 + S₄)) ≤
        (4 * (L : ℝ) * a_aff) * (2 * Real.log (1 + S₂) - Real.log (1 + S₄)) :=
    mul_le_mul_of_nonneg_left (by linarith) h4La_nn
  rw [hsplit]
  linarith

/-- **`NFAS1` (`affine_oneSided_omitting_shift_fails_foil`).**
    Foil 1A: when `a_aff > 0` (`a_aff = 1, b_aff = 0, L = 1, q = 1 / 2, δ = 1`), all hypotheses of
    `affine_oneSided_weighted_defect_slope_le` hold, yet the pure `2 * b_aff * defect(L)` bound
    without the `4 * L * a_aff * defect(2 * L)` term fails strictly (`48 / 85 > 0`). -/
theorem affine_oneSided_omitting_shift_fails_foil :
    let E : Finset Unit := {()}
    let q : Unit → ℝ := fun _ ↦ 1 / 2
    let δ : Unit → ℝ := fun _ ↦ 1
    (∀ i ∈ E, δ i ≤ (1 : ℝ) + (0 : ℝ) * Real.log (1 / q i)) ∧
    (∑ i ∈ E, (q i) ^ (2 * 1) ≤ 1) ∧
    ¬ ((4 * (1 : ℝ) / (1 + ∑ i ∈ E, (q i) ^ (2 * 1))) * ∑ i ∈ E, (q i) ^ (2 * 1) * δ i -
        (4 * (1 : ℝ) / (1 + ∑ i ∈ E, (q i) ^ (4 * 1))) * ∑ i ∈ E, (q i) ^ (4 * 1) * δ i ≤
      2 * (0 : ℝ) * (2 * Real.log (1 + ∑ i ∈ E, (q i) ^ 1) -
        Real.log (1 + ∑ i ∈ E, (q i) ^ (2 * 1)))) := by
  simp
  norm_num

/-- **`NFAS1` (`GramSliceAffineOneSidedRates`).**
    Affine one-sided Rayleigh rate predicate on `gramSlice G M R β (K := K)` with shift `a_aff`
    and logarithmic gap slope `b_aff`. -/
def GramSliceAffineOneSidedRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (a_aff b_aff : ℝ) : Prop :=
  ∃ i₀ : SliceMode M d K,
    gramEig G M R β K i₀ = gramTopEig G M R β K ∧
    ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          a_aff + b_aff * Real.log (gramTopEig G M R β K / gramEig G M R β K i)

/-- **`NFAS1` (`gramSliceAffineOneSidedRates_global_unconditional`).**
    Unconditional instantiation of `GramSliceAffineOneSidedRates` at every `0 < β` and `K : ℕ`
    from Root 1018 (`gramSlice_global_affine_oneSidedRate`). -/
theorem gramSliceAffineOneSidedRates_global_unconditional
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) (K : ℕ) :
    GramSliceAffineOneSidedRates G M R β K
      (gramAffineVolConst M d) (1 / (β * Real.log 2)) := by
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have hmem := hi
  unfold gramExcitedPosModes excitedPosModes at hmem
  have hpos : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hmem).2
  exact (gramSlice_global_affine_oneSidedRate G M R hβ K).2 hpos hi₀

private lemma polyPartition4D_eq_gramSlice_trace_pow_nfas {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n] [hdec : DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R (K := K) hb0 m M

/-- **`NFAS1` (`gramDefectDeriv_le_of_affineOneSided`).**
    Binds `affine_oneSided_weighted_defect_slope_le` directly to `gramSlice` and `polyAxis0Defect`:
    whenever `polyAxis0Defect G R β K (2 * L) M ≤ Real.log 2` and `GramSliceAffineOneSidedRates`
    holds with `0 ≤ a_aff`, `0 ≤ b_aff`, `gramDefectDeriv G M R β K L i₀` is at most
    `2 * b_aff * polyAxis0Defect ... L M + 4 * (L : ℝ) * a_aff * polyAxis0Defect ... (2 * L) M`. -/
theorem gramDefectDeriv_le_of_affineOneSided
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    {i₀ : SliceMode M d K} (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K)
    {a_aff b_aff : ℝ} (ha : 0 ≤ a_aff) (hb : 0 ≤ b_aff)
    (hD2 : polyAxis0Defect G R β K (2 * L) M ≤ Real.log 2)
    (haff : GramSliceAffineOneSidedRates G M R β K a_aff b_aff) :
    gramDefectDeriv G M R β K L i₀ ≤
      2 * b_aff * polyAxis0Defect G R β K L M +
        4 * (L : ℝ) * a_aff * polyAxis0Defect G R β K (2 * L) M := by
  let hdec : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (NeZero.pos L)
  obtain ⟨j₀, hj₀_top, haff_dn⟩ := haff
  have heq_ij : gramDefectDeriv G M R β K L i₀ = gramDefectDeriv G M R β K L j₀ :=
    (gramSlice_hasDerivAt_polyAxis0Defect G M R hβ K L hi₀).1.unique
      (gramSlice_hasDerivAt_polyAxis0Defect G M R hβ K L hj₀_top).1
  rw [heq_ij]
  set hT := gramSlice_isHermitian G M R β (K := K)
  have htop_pos : 0 < gramTopEig G M R β K := gramTopEig_pos G R hβ.le M K
  have hj₀_pos : 0 < hT.eigenvalues j₀ := by
    change 0 < gramEig G M R β K j₀; rwa [hj₀_top]
  have hnn : ∀ i : SliceMode M d K, 0 ≤ hT.eigenvalues i := fun i ↦ gramEig_nonneg G M R β K i
  have hj₀_max : ∀ i : SliceMode M d K, hT.eigenvalues i ≤ hT.eigenvalues j₀ := fun i ↦ by
    change gramEig G M R β K i ≤ gramEig G M R β K j₀
    rw [hj₀_top]; exact gramEig_le_top G M R β K i
  have hentry := (hasDerivAt_gramSlice_entry G M R (K := K) hβ).2
  obtain ⟨-, -, hdef_L, hdef_2L, -⟩ :=
    @hasDerivAt_log_trace_pow_and_vacuum_cancel ℝ _ (SliceMode M d K)
      inferInstance hdec (fun b ↦ gramSlice G M R b (K := K))
      (gramSliceDeriv G M R β (K := K)) β hentry hT hnn j₀ hj₀_pos L hL1
  have htr_eq :
      polyAxis0Defect G R β K L M =
        @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
          (gramSlice G M R β (K := K)) L ∧
      polyAxis0Defect G R β K (2 * L) M =
        @tracePowDefect ℝ _ (SliceMode M d K) inferInstance hdec
          (gramSlice G M R β (K := K)) (2 * L) := by
    have : NeZero (2 * (2 * L)) := ⟨by omega⟩
    have hpL := polyPartition4D_eq_gramSlice_trace_pow_nfas (M := M) (K := K) R hβ.le L
      (hdec := hdec)
    have hp2 := polyPartition4D_eq_gramSlice_trace_pow_nfas (M := M) (K := K) R hβ.le (2 * L)
      (hdec := hdec)
    have hp4 := polyPartition4D_eq_gramSlice_trace_pow_nfas (M := M) (K := K) R hβ.le
      (2 * (2 * L)) (hdec := hdec)
    refine ⟨?_, ?_⟩
    · unfold polyAxis0Defect tracePowDefect
      rw [hpL, hp2, RCLike.re_to_real, RCLike.re_to_real]
    · unfold polyAxis0Defect tracePowDefect
      rw [hp2, hp4, RCLike.re_to_real, RCLike.re_to_real]
  set E := @excitedPosModes ℝ _ (SliceMode M d K) inferInstance hdec
    (gramSlice G M R β (K := K)) hT j₀
  have hq0 : ∀ i ∈ E, 0 < hT.eigenvalues i / hT.eigenvalues j₀ :=
    fun i hi ↦ div_pos (Finset.mem_filter.mp hi).2 hj₀_pos
  have hq1 : ∀ i ∈ E, hT.eigenvalues i / hT.eigenvalues j₀ ≤ 1 :=
    fun i _ ↦ (div_le_one hj₀_pos).mpr (hj₀_max i)
  have hS2nn : 0 ≤ @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * L) :=
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le _
  have hS4nn : 0 ≤ @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (4 * L) :=
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le _
  have hS4le : @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (4 * L) ≤
      @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * L) :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (hq0 i hi).le (hq1 i hi) (by omega)
  have hS2_le1 : @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * L) ≤ 1 := by
    have h1 : Real.log (1 + @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (4 * L)) ≤
        Real.log (1 + @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * L)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hD2' : 2 * Real.log (1 + @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * L)) -
        Real.log (1 + @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (4 * L)) ≤ Real.log 2 := by
      rw [← hdef_2L, ← htr_eq.2]; exact hD2
    have h2 : Real.log (1 + @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * L)) ≤
        Real.log 2 := by linarith
    have h3 := (Real.log_le_log_iff (by linarith) (by norm_num)).mp h2
    linarith
  have hδ : ∀ i ∈ E,
      @rayleighDiag ℝ _ (SliceMode M d K) inferInstance hdec _ hT
          (gramSliceDeriv G M R β (K := K)) i / hT.eigenvalues i -
        @rayleighDiag ℝ _ (SliceMode M d K) inferInstance hdec _ hT
          (gramSliceDeriv G M R β (K := K)) j₀ / hT.eigenvalues j₀ ≤
      a_aff + b_aff * Real.log (1 / (hT.eigenvalues i / hT.eigenvalues j₀)) := by
    intro i hi
    rw [one_div_div]
    have h := haff_dn i hi
    change gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K j₀ / gramEig G M R β K j₀ ≤
      a_aff + b_aff * Real.log (gramEig G M R β K j₀ / gramEig G M R β K i)
    rwa [hj₀_top]
  have hmain := affine_oneSided_weighted_defect_slope_le E
    (fun i ↦ hT.eigenvalues i / hT.eigenvalues j₀)
    (fun i ↦ @rayleighDiag ℝ _ (SliceMode M d K) inferInstance hdec _ hT
        (gramSliceDeriv G M R β (K := K)) i / hT.eigenvalues i -
      @rayleighDiag ℝ _ (SliceMode M d K) inferInstance hdec _ hT
        (gramSliceDeriv G M R β (K := K)) j₀ / hT.eigenvalues j₀)
    ha hb hL1 hq0 hq1 hS2_le1 hδ
  rw [htr_eq.1, htr_eq.2, hdef_L, hdef_2L]
  exact hmain

/-! ## Section 2 (`NFAS2`): Frustration-Free Normal-Form Conversion & No-Budget Affine Rung -/

/-- **`NFAS2` (`gramSliceOneSidedRates_of_normalForm`).**
    Welds Root 821's `normalForm_rate_of_eigenvector` (`FF4`) onto `GramSliceOneSidedRates`:
    a pure frustration-free normal-form decomposition with `A < 1` and `0 ≤ κ + B` on unit
    eigenmodes delivers `GramSliceOneSidedRates G M R β K ((κ + B) / (1 - A))` with rate constant
    free of spatial volume and truncation degree. -/
theorem gramSliceOneSidedRates_of_normalForm
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hA1 : A < 1) (hκB : 0 ≤ κ + B)
    (i₀ : SliceMode M d K) (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (v : SliceMode M d K → E)
    (hunit : ∀ i ∈ gramExcitedPosModes G M R β K i₀, inner ℝ (v i) (v i) = 1)
    (heig : ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      (∑ l, h l + ∑ X, φ X) (v i) =
        Real.log (gramTopEig G M R β K / gramEig G M R β K i) • (v i))
    (hrate : ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          -inner ℝ (v i) ((H0d + ∑ X, φd X) (v i))) :
    GramSliceOneSidedRates G M R β K ((κ + B) / (1 - A)) := by
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have hff := normalForm_rate_of_eigenvector reg h H0d φ φd a b
    hh hκ ha hb hA hB hA1 hκB (heig i hi)
  rw [hunit i hi, mul_one] at hff
  have hr := hrate i hi
  linarith

/-- **`NFAS2` (`gramSliceAffineOneSidedRates_of_normalForm`).**
    Welds Root 821's `normalForm_affine_rate_of_eigenvector` (`FF6`) onto
    `GramSliceAffineOneSidedRates`: an affine frustration-free normal-form decomposition with
    remainders `Δ, Δd` bounded below by `-δ₀, -δ₁` gives `GramSliceAffineOneSidedRates` with
    `a_aff = ((κ + B) / (1 - A)) * δ₀ + δ₁` and `b_aff = (κ + B) / (1 - A)`. -/
theorem gramSliceAffineOneSidedRates_of_normalForm
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d Δ Δd : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ δ₀ δ₁ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hΔ : ∀ x, -(δ₀ * inner ℝ x x) ≤ inner ℝ x (Δ x))
    (hΔd : ∀ x, -(δ₁ * inner ℝ x x) ≤ inner ℝ x (Δd x))
    (hA1 : A < 1) (hκB : 0 ≤ κ + B)
    (i₀ : SliceMode M d K) (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (v : SliceMode M d K → E)
    (hunit : ∀ i ∈ gramExcitedPosModes G M R β K i₀, inner ℝ (v i) (v i) = 1)
    (heig : ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      (∑ l, h l + ∑ X, φ X + Δ) (v i) =
        Real.log (gramTopEig G M R β K / gramEig G M R β K i) • (v i))
    (hrate : ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          -inner ℝ (v i) ((H0d + ∑ X, φd X + Δd) (v i))) :
    GramSliceAffineOneSidedRates G M R β K
      (((κ + B) / (1 - A)) * δ₀ + δ₁) ((κ + B) / (1 - A)) := by
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have hff := normalForm_affine_rate_of_eigenvector reg h H0d Δ Δd φ φd a b
    hh hκ ha hb hA hB hΔ hΔd hA1 hκB (heig i hi)
  rw [hunit i hi, mul_one] at hff
  have hr := hrate i hi
  linarith

/-- **`NFAS2` (`pathDefect_gap_floor_of_le_log_three_halves`).**
    Intrinsic moving-time bootstrap spectral-gap floor: whenever `pathDefect hH N s₀ ≤ log(3 / 2)`
    at `t = N * (1 + s₀) > 0`, every positive excited level `l ≠ i₀` automatically satisfies
    `Real.log 2 ≤ (N * (1 + s₀)) * Real.log (lam i₀ / lam l)` with zero external gap hypothesis. -/
theorem pathDefect_gap_floor_of_le_log_three_halves
    {I : Type*} [Fintype I] [DecidableEq I]
    {S : ℝ → Matrix I I ℝ} (hH : ∀ s, (S s).IsHermitian)
    (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {N s₀ : ℝ} (ht_pos : 0 < N * (1 + s₀))
    {i₀ : I} (h0 : 0 < (hH s₀).eigenvalues i₀)
    (htop : ∀ l, (hH s₀).eigenvalues l ≤ (hH s₀).eigenvalues i₀)
    (hcold : pathDefect hH N s₀ ≤ Real.log (3 / 2))
    {l : I} (hl : l ≠ i₀) (hl_pos : 0 < (hH s₀).eigenvalues l) :
    Real.log 2 ≤ (N * (1 + s₀)) * Real.log ((hH s₀).eigenvalues i₀ / (hH s₀).eigenvalues l) := by
  classical
  set t : ℝ := N * (1 + s₀)
  let p : I → ℝ := fun k ↦ ((hH s₀).eigenvalues k) ^ t
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ Real.rpow_nonneg (hpsd s₀ k) t
  have hple : ∀ k, p k ≤ p i₀ := fun k ↦ Real.rpow_le_rpow (hpsd s₀ k) (htop k) ht_pos.le
  have hpi₀ : 0 < p i₀ := Real.rpow_pos_of_pos h0 t
  have hpl_pos : 0 < p l := Real.rpow_pos_of_pos hl_pos t
  have hu₁ := pathPowSum_pos hH hpsd h0 N
  have hu₂ := pathPowSum_pos hH hpsd h0 (2 * N)
  have hcold' : pathPowSum hH N s₀ ^ 2 ≤ (3 / 2 : ℝ) * pathPowSum hH (2 * N) s₀ := by
    have h1 : Real.log (pathPowSum hH N s₀ ^ 2) ≤
        Real.log ((3 / 2 : ℝ) * pathPowSum hH (2 * N) s₀) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) hu₂.ne']
      unfold pathDefect at hcold
      push_cast
      linarith
    exact (Real.log_le_log_iff (pow_pos hu₁ 2) (mul_pos (by norm_num) hu₂)).mp h1
  have hu₂_eq : pathPowSum hH (2 * N) s₀ = ∑ k, (p k) ^ 2 := by
    unfold pathPowSum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he : 2 * N * (1 + s₀) = t * 2 := by dsimp [t]; ring
    rw [he, Real.rpow_mul (hpsd s₀ k), Real.rpow_two]
  have hu₁_eq : pathPowSum hH N s₀ = ∑ k, p k := rfl
  have hu₂_le : pathPowSum hH (2 * N) s₀ ≤ p i₀ * pathPowSum hH N s₀ := by
    rw [hu₂_eq, hu₁_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hple k) (hp0 k)
  have hu₁_le : pathPowSum hH N s₀ ≤ (3 / 2 : ℝ) * p i₀ := by
    nlinarith [hcold', hu₂_le, hu₁]
  have hpair : p l + p i₀ ≤ pathPowSum hH N s₀ := by
    rw [hu₁_eq]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := p)
      (Finset.subset_univ ({l, i₀} : Finset I)) (fun k _ _ ↦ hp0 k)
    rwa [Finset.sum_pair hl] at hs
  have h2pl : 2 * p l ≤ p i₀ := by linarith
  have hrat_ge2 : (2 : ℝ) ≤ ((hH s₀).eigenvalues i₀ / (hH s₀).eigenvalues l) ^ t := by
    rw [Real.div_rpow (hpsd s₀ i₀) (hpsd s₀ l) t]
    exact (le_div_iff₀ hpl_pos).mpr h2pl
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hrat_ge2
  rwa [Real.log_rpow (div_pos h0 hl_pos) t] at hlog

/-- **`NFAS2` (`pathDefect_one_le_zero_of_affine`).**
    Extension of `pathDefect_one_le_zero` (`C3`) to affine one-sided rates along `[0, 1]`:
    whenever `3 ≤ N`, `0 ≤ a_s`, `0 ≤ b_s`, `2 * (b_s + (2 * N / Real.log 2) * a_s) ≤ 1`, and
    `pathDefect hH N 0 < Real.log (3 / 2)`, `pathDefect hH N 1 ≤ pathDefect hH N 0` with zero
    half-time defect hypothesis. -/
theorem pathDefect_one_le_zero_of_affine
    {I : Type*} [Fintype I] [DecidableEq I]
    {S S' : ℝ → Matrix I I ℝ}
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun x ↦ S x i j) (S' s i j) s)
    (hH : ∀ s, (S s).IsHermitian) (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {N a_s b_s : ℝ} (hN : 3 ≤ N) (ha : 0 ≤ a_s) (hb : 0 ≤ b_s)
    (hg : 2 * (b_s + (2 * N / Real.log 2) * a_s) ≤ 1)
    (hrates : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i₀ : I, 0 < (hH s).eigenvalues i₀ ∧
      (∀ l, (hH s).eigenvalues l ≤ (hH s).eigenvalues i₀) ∧
      ∀ l, l ≠ i₀ → 0 < (hH s).eigenvalues l →
        rayleighDiag (hH s) (S' s) l / (hH s).eigenvalues l -
          rayleighDiag (hH s) (S' s) i₀ / (hH s).eigenvalues i₀ ≤
          a_s + b_s * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l))
    (hcold0 : pathDefect hH N 0 < Real.log (3 / 2)) :
    pathDefect hH N 1 ≤ pathDefect hH N 0 := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set g_eff : ℝ := b_s + (2 * N / Real.log 2) * a_s
  have hgeff_nn : 0 ≤ g_eff := by dsimp [g_eff]; positivity
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (pathDefect hH N)
      (2 * (pathPowSumSlope hH (S' s) N s / pathPowSum hH N s) -
        pathPowSumSlope hH (S' s) (2 * N) s / pathPowSum hH (2 * N) s) s := by
    intro s hs
    obtain ⟨i₀, h0, -, -⟩ := hrates s hs
    have hNs : 0 ≤ N * s := mul_nonneg hN0 hs.1
    exact hasDerivAt_pathDefect (hS s hs) hH hpsd (by linarith) (by linarith) h0
  have key : ∀ ε : ℝ, 0 < ε → pathDefect hH N 0 + ε ≤ Real.log (3 / 2) →
      pathDefect hH N 1 ≤ pathDefect hH N 0 + ε := by
    intro ε hε hεle
    have hBd : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ pathDefect hH N 0 + ε * s) ε x := fun x ↦ by
      simpa using ((hasDerivAt_id x).const_mul ε).const_add (pathDefect hH N 0)
    have h := image_le_of_deriv_right_lt_deriv_boundary'
      (f := pathDefect hH N)
      (f' := fun s ↦ 2 * (pathPowSumSlope hH (S' s) N s / pathPowSum hH N s) -
        pathPowSumSlope hH (S' s) (2 * N) s / pathPowSum hH (2 * N) s)
      (a := 0) (b := 1)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (B := fun s : ℝ ↦ pathDefect hH N 0 + ε * s) (B' := fun _ ↦ ε)
      (by simp)
      (fun s _ ↦ (hBd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hBd s).hasDerivWithinAt)
      (by
        intro x hx heq
        obtain ⟨i₀, h0, htop, hrate⟩ := hrates x ⟨hx.1, hx.2.le⟩
        have hNx : 0 ≤ N * x := mul_nonneg hN0 hx.1
        have hcoldx : pathDefect hH N x ≤ Real.log (3 / 2) := by
          have hεx : ε * x ≤ ε := by nlinarith [hx.2, hx.1]
          linarith
        have htg : N * (1 + x) * g_eff ≤ N := by
          have h1 : N * g_eff * (1 + x) ≤ N * g_eff * 2 :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hN0 hgeff_nn)
          have h2 : N * (2 * g_eff) ≤ N * 1 := mul_le_mul_of_nonneg_left hg hN0
          linarith
        have hrate_lin : ∀ l, l ≠ i₀ → 0 < (hH x).eigenvalues l →
            rayleighDiag (hH x) (S' x) l / (hH x).eigenvalues l -
              rayleighDiag (hH x) (S' x) i₀ / (hH x).eigenvalues i₀ ≤
            g_eff * Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l) := by
          intro l hl hl_pos
          have hgap := pathDefect_gap_floor_of_le_log_three_halves hH hpsd
            (by linarith : 0 < N * (1 + x)) h0 htop hcoldx hl hl_pos
          have hlog_nn : 0 ≤ Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l) :=
            Real.log_nonneg ((one_le_div hl_pos).mpr (htop l))
          have htx_le : N * (1 + x) ≤ 2 * N := by nlinarith [hx.2]
          have hgap2 : Real.log 2 ≤
              (2 * N) * Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l) :=
            hgap.trans (mul_le_mul_of_nonneg_right htx_le hlog_nn)
          have h1_le : 1 ≤ (2 * N / Real.log 2) *
              Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l) := by
            have hd := (div_le_div_iff_of_pos_right hlog2).mpr hgap2
            rw [div_self hlog2.ne'] at hd
            linarith [show ((2 * N) *
                Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l)) / Real.log 2 =
              (2 * N / Real.log 2) *
                Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l) by ring]
          have ha_le : a_s ≤ ((2 * N / Real.log 2) * a_s) *
              Real.log ((hH x).eigenvalues i₀ / (hH x).eigenvalues l) := by
            have hm := mul_le_mul_of_nonneg_left h1_le ha
            linarith
          have hraw := hrate l hl hl_pos
          dsimp [g_eff]
          linarith
        have hslope := pathDefect_slope_nonpos (S' := S' x) hH hpsd (by linarith) htg h0 htop
          hrate_lin hcoldx
        linarith)
    have h1 := h (Set.right_mem_Icc.mpr zero_le_one)
    simpa using h1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgap : 0 < Real.log (3 / 2) - pathDefect hH N 0 := sub_pos.mpr hcold0
  let δ_ε : ℝ := min ε (Real.log (3 / 2) - pathDefect hH N 0)
  have hmin : 0 < δ_ε := lt_min hε hgap
  have h := key δ_ε hmin (by
    dsimp [δ_ε]
    linarith [min_le_right ε (Real.log (3 / 2) - pathDefect hH N 0)])
  have hle_ε : δ_ε ≤ ε := min_le_left _ _
  linarith

/-- **`NFAS2` (`polyAxis0Defect_moving_le_of_affineOneSided`).**
    Gram-slice specialization of `pathDefect_one_le_zero_of_affine`: whenever `3 ≤ n`,
    `0 ≤ a_aff`, `0 ≤ b_aff`, `2 * ((b_aff + (2 * (n : ℝ) / Real.log 2) * a_aff) * δ) ≤ 1`,
    `polyAxis0Defect G R b K n M < Real.log (3 / 2)`, and `GramSliceAffineOneSidedRates` holds on
    `[b, b + δ]`, `polyAxis0Defect G R (b + δ) K (2 * n) M ≤ polyAxis0Defect G R b K n M`. -/
theorem polyAxis0Defect_moving_le_of_affineOneSided
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    {b δ a_aff b_aff : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (ha : 0 ≤ a_aff) (hb_aff : 0 ≤ b_aff)
    (K : ℕ) {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n)
    (hγδ : 2 * ((b_aff + (2 * (n : ℝ) / Real.log 2) * a_aff) * δ) ≤ 1)
    (hrates : ∀ β ∈ Set.Icc b (b + δ), GramSliceAffineOneSidedRates G M R β K a_aff b_aff)
    (hcold : polyAxis0Defect G R b K n M < Real.log (3 / 2)) :
    polyAxis0Defect G R (b + δ) K (2 * n) M ≤ polyAxis0Defect G R b K n M := by
  let _ : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hβpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < b + s * δ := fun s hs ↦ by
    have := mul_nonneg hs.1 hδ; linarith
  have hβmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, b + s * δ ∈ Set.Icc b (b + δ) := fun s hs ↦ by
    have h1 := mul_nonneg hs.1 hδ
    have h2 := mul_le_mul_of_nonneg_right hs.2 hδ
    exact ⟨by linarith, by linarith⟩
  have hH : ∀ s : ℝ, (gramSlice G M R (b + s * δ) (K := K)).IsHermitian := fun s ↦
    gramSlice_isHermitian G M R (b + s * δ) (K := K)
  have hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : SliceMode M d K,
      HasDerivAt (fun x : ℝ ↦ gramSlice G M R (b + x * δ) (K := K) i j)
        ((δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i j) s := by
    intro s hs i j
    have hin : HasDerivAt (fun x : ℝ ↦ b + x * δ) δ s := by
      simpa using ((hasDerivAt_id s).mul_const δ).const_add b
    have hout := (hasDerivAt_gramSlice_entry G M R (K := K) (hβpos s hs)).2 i j
    have hval : gramSliceDeriv G M R (b + s * δ) (K := K) i j * δ =
        (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i j := by
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact (hout.comp s hin).congr_deriv hval
  have hr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i₀ : SliceMode M d K, 0 < (hH s).eigenvalues i₀ ∧
      (∀ l, (hH s).eigenvalues l ≤ (hH s).eigenvalues i₀) ∧
      ∀ l, l ≠ i₀ → 0 < (hH s).eigenvalues l →
        rayleighDiag (hH s) (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) l /
            (hH s).eigenvalues l -
          rayleighDiag (hH s) (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
            (hH s).eigenvalues i₀ ≤
          (δ * a_aff) + (δ * b_aff) *
            Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := by
    intro s hs
    obtain ⟨i₀, htopeq, hdn⟩ := hrates (b + s * δ) (hβmem s hs)
    have htop_pos : 0 < gramTopEig G M R (b + s * δ) K :=
      gramTopEig_pos G R (hβpos s hs).le M K
    refine ⟨i₀, ?_, ?_, ?_⟩
    · change 0 < gramEig G M R (b + s * δ) K i₀; rwa [htopeq]
    · intro l; change gramEig G M R (b + s * δ) K l ≤ gramEig G M R (b + s * δ) K i₀
      rw [htopeq]; exact gramEig_le_top G M R (b + s * δ) K l
    · intro l hl hpos
      have hmem : l ∈ gramExcitedPosModes G M R (b + s * δ) K i₀ := by
        unfold gramExcitedPosModes excitedPosModes
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩, hpos⟩
      have h := hdn l hmem
      rw [← htopeq] at h
      have h2 : rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
            (hH s).eigenvalues l -
          rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
            (hH s).eigenvalues i₀ ≤
          a_aff + b_aff * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := h
      have h3 := mul_le_mul_of_nonneg_left h2 hδ
      rw [rayleighDiag_smul, rayleighDiag_smul]
      linarith [show δ * rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
              (hH s).eigenvalues l -
            δ * rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
              (hH s).eigenvalues i₀ =
          δ * (rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
              (hH s).eigenvalues l -
            rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
              (hH s).eigenvalues i₀) by ring]
  have hpow : ∀ (s c : ℝ) (m : ℕ), c * (1 + s) = (m : ℝ) →
      pathPowSum hH c s = ∑ i, gramEig G M R (b + s * δ) K i ^ m := by
    intro s c m hcm; unfold pathPowSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcm, Real.rpow_natCast]; rfl
  have hpoly : ∀ (β : ℝ), 0 ≤ β → ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)],
      polyAxis0Defect G R β K m M =
        2 * Real.log (∑ i, gramEig G M R β K i ^ m) -
          Real.log (∑ i, gramEig G M R β K i ^ (2 * m)) := by
    intro β hβ m _ _
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h1 := polyPartition4D_eq_sum_gramEig G R hβ M m hm (K := K)
    have h2 := polyPartition4D_eq_sum_gramEig G R hβ M (2 * m) (by omega) (K := K)
    rw [← h1, ← h2]; rfl
  have hstart : pathDefect hH (n : ℝ) 0 = polyAxis0Defect G R b K n M := by
    rw [hpoly b hb.le n]; unfold pathDefect
    rw [hpow 0 n n (by simp), hpow 0 (2 * n) (2 * n) (by push_cast; ring)]
    simp
  have h4n : NeZero (2 * (2 * n)) := ⟨by omega⟩
  have hend : pathDefect hH (n : ℝ) 1 = polyAxis0Defect G R (b + δ) K (2 * n) M := by
    rw [hpoly (b + δ) (by linarith) (2 * n)]; unfold pathDefect
    rw [hpow 1 n (2 * n) (by push_cast; ring),
      hpow 1 (2 * n) (2 * (2 * n)) (by push_cast; ring)]
    ring_nf
  have hg_scaled : 2 * ((δ * b_aff) + (2 * (n : ℝ) / Real.log 2) * (δ * a_aff)) ≤ 1 := by
    linarith [show 2 * ((δ * b_aff) + (2 * (n : ℝ) / Real.log 2) * (δ * a_aff)) =
      2 * ((b_aff + (2 * (n : ℝ) / Real.log 2) * a_aff) * δ) by ring]
  have hmain := pathDefect_one_le_zero_of_affine
    (S := fun s ↦ gramSlice G M R (b + s * δ) (K := K))
    (S' := fun s ↦ δ • gramSliceDeriv G M R (b + s * δ) (K := K))
    hS hH (fun s k ↦ gramSlice_eigenvalues_nonneg G M R (b + s * δ) k)
    (N := (n : ℝ)) (a_s := δ * a_aff) (b_s := δ * b_aff)
    (by exact_mod_cast hn) (mul_nonneg hδ ha) (mul_nonneg hδ hb_aff)
    hg_scaled hr (by rw [hstart]; exact hcold)
  rw [hstart, hend] at hmain
  exact hmain

/-- **`NFAS2` (`swapDefect4D_rung_of_affine_oneSided_rates_no_budget`).**
    No-budget `swapDefect4D` doubling rung from `GramSliceAffineOneSidedRates`: whenever
    `3 ≤ N`, `swapDefect4D G (charPlaq G R) b N ≤ 1 / 900` at `b > 0`, and on `[b, b + δ]` at all
    large truncations `GramSliceAffineOneSidedRates` holds with
    `2 * ((b_aff + (2 * N / log 2) * a_aff) * δ) ≤ 1`, then
    `swapDefect4D G (charPlaq G R) (b + δ) (2 * N) ≤ 1 / 80` with zero half-time budget. -/
theorem swapDefect4D_rung_of_affine_oneSided_rates_no_budget
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {b δ a_aff b_aff : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (ha : 0 ≤ a_aff) (hb_aff : 0 ≤ b_aff)
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hγδ : 2 * ((b_aff + (2 * (N : ℝ) / Real.log 2) * a_aff) * δ) ≤ 1)
    (hA : swapDefect4D G (charPlaq G R) b N ≤ 1 / 900)
    (hrates : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
      GramSliceAffineOneSidedRates G (slice4 N) R β K a_aff b_aff) :
    swapDefect4D G (charPlaq G R) (b + δ) (2 * N) ≤ 1 / 80 := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN0
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hb' : 0 ≤ b + δ := by linarith
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hb' N
  obtain ⟨hexact, -⟩ := halfTime_trace_eventually_le_of_bar_nine_hundred G R hb.le N hA
  have hstart : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R b K N (slice4 N) < 1 / 80 :=
    (tendsto_polyAxis0Defect G R hb.le N (slice4 N)).eventually
      (eventually_lt_nhds (lt_of_le_of_lt hexact (by norm_num)))
  have hlog : (1 : ℝ) / 80 < Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 : (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 := by norm_num
    rw [h3] at h; linarith
  have hev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R (b + δ) K (2 * N) (slice4 N) ≤ 1 / 80 := by
    filter_upwards [hstart, hrates] with K hK hr
    exact (polyAxis0Defect_moving_le_of_affineOneSided G R (slice4 N)
      hb hδ ha hb_aff K hN hγδ hr (hK.trans hlog)).trans hK.le
  rw [hdbl]
  exact le_of_tendsto (tendsto_polyAxis0Defect G R hb' (2 * N) (slice4 N)) hev

/-! ## Section 3 (`NFAS3`): Harmonic-Ladder Affine `(UNB)` + `S2` Weld, Pinched Band, & 5D Foil -/

/-- **`NFAS3` (`unboundedCold_of_affine_rates_ladder_log`).**
    Extension of `LD4` (`unboundedCold_of_oneSided_rates_ladder_log`) to affine one-sided rates
    with `O((j + 1) / (16 * 32^j))` remainder and `O(j + 1)` logarithmic gap slope along the
    harmonic schedule, requiring zero half-time budget. -/
theorem unboundedCold_of_affine_rates_ladder_log
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {c_a c_b : ℝ}
    (hca : 0 ≤ c_a) (hcb : 0 ≤ c_b)
    (hc_pos : 0 < c_b + (2 / Real.log 2) * c_a)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)],
      swapDefect4D G C.wilsonPlaq
        (harmonicSchedule (1 / (430 * (d : ℝ))) (c_b + (2 / Real.log 2) * c_a) j)
        (16 * 32 ^ j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        ∀ β ∈ Set.Icc
          (harmonicSchedule (1 / (430 * (d : ℝ))) (c_b + (2 / Real.log 2) * c_a) j)
          (harmonicSchedule (1 / (430 * (d : ℝ))) (c_b + (2 / Real.log 2) * c_a) (j + 1)),
          GramSliceAffineOneSidedRates G (slice4 (16 * 32 ^ j)) C.rep β K
            (c_a * ((j : ℝ) + 1) / ((16 * 32 ^ j : ℕ) : ℝ))
            (c_b * ((j : ℝ) + 1))) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  set c : ℝ := c_b + (2 / Real.log 2) * c_a
  let βs : ℕ → ℝ := harmonicSchedule (1 / (430 * (d : ℝ))) c
  let S : ℕ → ℕ := fun j ↦ 32 ^ j
  have hd : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim; exact_mod_cast (by omega : 0 < d)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hSpos : ∀ j : ℕ, 0 < S j := fun j ↦ pow_pos (by decide) j
  have hβpos : ∀ j : ℕ, 0 < βs j := fun j ↦ by
    induction j with
    | zero => dsimp [βs]; rw [harmonicSchedule_zero]; positivity
    | succ k ih =>
        have hst := harmonicSchedule_succ (1 / (430 * (d : ℝ))) c k
        have hnn : 0 ≤ 1 / (2 * c) * (1 / ((k : ℝ) + 1)) := by positivity
        dsimp [βs] at ih ⊢; linarith
  have hcold_all : ∀ j : ℕ, swapDefect4D G C.wilsonPlaq (βs j) (S j) ≤ 1 / 80 := by
    intro j
    induction j with
    | zero =>
        change swapDefect4D G C.wilsonPlaq
          (harmonicSchedule (1 / (430 * (d : ℝ))) c 0) (32 ^ 0) ≤ 1 / 80
        rw [harmonicSchedule_zero, pow_zero]
        exact Aperanton.Psychrotes.carrier_cold_side_one C
          (le_refl (1 / (430 * (d : ℝ))))
    | succ k ih =>
        have hNk_pos : 0 < 16 * S k := Nat.mul_pos (by decide) (hSpos k)
        let _ : NeZero (16 * S k) := ⟨hNk_pos.ne'⟩
        have h16 : swapDefect4D G C.wilsonPlaq (βs k) (2 ^ 4 * S k) ≤ W9Walk.aW 4 :=
          W9Walk.lemma_W1 C.interfaceICrit_swapDefect4D (βs k) (S k) ih 4
        have e16 : (2 : ℕ) ^ 4 * S k = 16 * S k := by norm_num
        rw [e16] at h16
        have h900 : swapDefect4D G C.wilsonPlaq (βs k) (16 * S k) ≤ 1 / 900 :=
          h16.trans aW_four_le
        have hstep := harmonicSchedule_succ (1 / (430 * (d : ℝ))) c k
        have hδ_nn : 0 ≤ βs (k + 1) - βs k := by
          dsimp [βs]; rw [hstep]; positivity
        have hNk_R_ne : ((16 * S k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNk_pos.ne'
        have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hγδ : 2 * (((c_b * ((k : ℝ) + 1)) +
              (2 * ((16 * S k : ℕ) : ℝ) / Real.log 2) *
                (c_a * ((k : ℝ) + 1) / ((16 * S k : ℕ) : ℝ))) *
              (βs (k + 1) - βs k)) ≤ 1 := by
          dsimp [βs]
          rw [hstep]
          have heq : 2 * (((c_b * ((k : ℝ) + 1)) +
                (2 * ((16 * S k : ℕ) : ℝ) / Real.log 2) *
                  (c_a * ((k : ℝ) + 1) / ((16 * S k : ℕ) : ℝ))) *
                (1 / (2 * c) * (1 / ((k : ℝ) + 1)))) = 1 := by
            have h1 : (2 * ((16 * S k : ℕ) : ℝ) / Real.log 2) *
                (c_a * ((k : ℝ) + 1) / ((16 * S k : ℕ) : ℝ)) =
                ((2 / Real.log 2) * c_a) * ((k : ℝ) + 1) := by
              field_simp [hlog2.ne', hNk_R_ne]
            rw [h1]
            have h2 : c_b * ((k : ℝ) + 1) + ((2 / Real.log 2) * c_a) * ((k : ℝ) + 1) =
                c * ((k : ℝ) + 1) := by
              dsimp [c]; ring
            rw [h2]
            field_simp [hk1_ne, hc_pos.ne']
          rw [heq]
        have hrk : ∀ᶠ K : ℕ in atTop,
            ∀ β ∈ Set.Icc (βs k) (βs k + (βs (k + 1) - βs k)),
              GramSliceAffineOneSidedRates G (slice4 (16 * S k)) C.rep β K
                (c_a * ((k : ℝ) + 1) / ((16 * S k : ℕ) : ℝ))
                (c_b * ((k : ℝ) + 1)) := by
          have he : βs k + (βs (k + 1) - βs k) = βs (k + 1) := by ring
          rw [he]
          exact hrates k h16
        have h3 : 3 ≤ 16 * S k :=
          le_trans (by decide : 3 ≤ 16 * 1) (Nat.mul_le_mul_left 16 (hSpos k))
        have hrung := swapDefect4D_rung_of_affine_oneSided_rates_no_budget G C.rep
          (hβpos k) hδ_nn (by positivity) (by positivity) (16 * S k) h3 hγδ h900 hrk
        have he1 : βs k + (βs (k + 1) - βs k) = βs (k + 1) := by ring
        have he2 : 2 * (16 * S k) = S (k + 1) := by dsimp [S]; rw [pow_succ']; ring
        rw [he1, he2] at hrung
        exact hrung
  intro B
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp (tendsto_harmonicSchedule _ hc_pos) B).exists
  exact ⟨βs J, hJ, S J, hSpos J, hcold_all J⟩

/-- **`NFAS3` (`oneColdBox_S2_of_affine_rates_ladder_log`).**
    Discharges both forms of `S2` (Root 958's one cold box at `uvTwoLoopEntranceThreshold` and
    Root 961's dyadic anchor `β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor`) from
    `unboundedCold_of_affine_rates_ladder_log` with zero half-time budget. -/
theorem oneColdBox_S2_of_affine_rates_ladder_log
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (C_rem β_uv : ℝ)
    {c_a c_b : ℝ} (hca : 0 ≤ c_a) (hcb : 0 ≤ c_b)
    (hc_pos : 0 < c_b + (2 / Real.log 2) * c_a)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)],
      swapDefect4D G L.carrier.wilsonPlaq
        (harmonicSchedule (1 / (430 * (L.repDim : ℝ))) (c_b + (2 / Real.log 2) * c_a) j)
        (16 * 32 ^ j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        ∀ β ∈ Set.Icc
          (harmonicSchedule (1 / (430 * (L.repDim : ℝ))) (c_b + (2 / Real.log 2) * c_a) j)
          (harmonicSchedule (1 / (430 * (L.repDim : ℝ))) (c_b + (2 / Real.log 2) * c_a) (j + 1)),
          GramSliceAffineOneSidedRates G (slice4 (16 * 32 ^ j)) L.carrier.rep β K
            (c_a * ((j : ℝ) + 1) / ((16 * 32 ^ j : ℕ) : ℝ))
            (c_b * ((j : ℝ) + 1))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃ N₁ : ℕ, 0 < N₁ ∧ uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁) ∧
    (∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor) := by
  have hunb := unboundedCold_of_affine_rates_ladder_log G L.carrier hca hcb hc_pos hrates
  have htend_N := (unboundedCold_iff_tendsto_lastColdOf G L).mp hunb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_atTop.mp htend_N (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem))
  have htend_dyad : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop := by
    unfold dyadicLastColdSchedule
    have h2_ge : ∀ m : ℕ, m ≤ 2 ^ m * M₀ := fun m ↦
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_right _ hM₀)
    exact htend_N.comp (tendsto_atTop_mono h2_ge tendsto_id)
  obtain ⟨m_anchor, hm⟩ := (tendsto_atTop.mp htend_dyad β_uv).exists
  exact ⟨hunb, ⟨max 1 N₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀),
    hN₀ (max 1 N₀) (le_max_right 1 N₀)⟩, ⟨m_anchor, hm⟩⟩

/-- **`NFAS3` (`gramSliceLowWindow_of_pinchedBand_affine`).**
    Pinched infrared-band conversion into Root 1018's `GramSliceLowWindowOneSidedRates`:
    whenever every positive excited mode below `E_cut` satisfies `E_min ≤ log(top / eig)`
    (`0 < E_min`) and the affine bound `≤ a_aff + b_aff * log(top / eig)` (`0 ≤ a_aff`),
    `GramSliceLowWindowOneSidedRates G M R β K E_cut (a_aff / E_min + b_aff)` holds. -/
theorem gramSliceLowWindow_of_pinchedBand_affine
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) {E_min E_cut a_aff b_aff : ℝ}
    (hE_min : 0 < E_min) (ha : 0 ≤ a_aff)
    (i₀ : SliceMode M d K) (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (hgap : ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      Real.log (gramTopEig G M R β K / gramEig G M R β K i) < E_cut →
      E_min ≤ Real.log (gramTopEig G M R β K / gramEig G M R β K i))
    (haff : ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      Real.log (gramTopEig G M R β K / gramEig G M R β K i) < E_cut →
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          a_aff + b_aff * Real.log (gramTopEig G M R β K / gramEig G M R β K i)) :
    GramSliceLowWindowOneSidedRates G M R β K E_cut (a_aff / E_min + b_aff) := by
  refine ⟨i₀, hi₀, fun i hi hlt ↦ ?_⟩
  have hg := hgap i hi hlt
  have h1 : a_aff ≤ (a_aff / E_min) *
      Real.log (gramTopEig G M R β K / gramEig G M R β K i) := by
    have hd : 1 ≤ Real.log (gramTopEig G M R β K / gramEig G M R β K i) / E_min :=
      (one_le_div hE_min).mpr hg
    have hm := mul_le_mul_of_nonneg_left hd ha
    linarith [show a_aff * (Real.log (gramTopEig G M R β K / gramEig G M R β K i) / E_min) =
      (a_aff / E_min) * Real.log (gramTopEig G M R β K / gramEig G M R β K i) by ring]
  have hr := haff i hi hlt
  linarith

/-- **`NFAS3` (`foil_5d_geometric_rate_schedule_bounded`).**
    Foil 3A (5D area-rate stagnation vs 4D logarithmic harmonic divergence): whenever the rate
    sequence satisfies a geometric lower bound `c₅ * 32^j ≤ γs j` (`0 < c₅`), any nondecreasing
    coupling schedule `βs` satisfying the step constraint `2 * (γs j * (βs (j + 1) - βs j)) ≤ 1`
    is trapped below `βs 0 + 16 / (31 * c₅)` for all `n : ℕ` and fails `Tendsto βs atTop atTop`. -/
theorem foil_5d_geometric_rate_schedule_bounded
    {βs γs : ℕ → ℝ} {c₅ : ℝ} (hc₅ : 0 < c₅)
    (hmono : ∀ j : ℕ, βs j ≤ βs (j + 1))
    (hgeom : ∀ j : ℕ, c₅ * (32 : ℝ) ^ j ≤ γs j)
    (hstep : ∀ j : ℕ, 2 * (γs j * (βs (j + 1) - βs j)) ≤ 1) :
    (∀ n : ℕ, βs n ≤ βs 0 + 16 / (31 * c₅)) ∧ ¬ Tendsto βs atTop atTop := by
  have hdiff : ∀ j : ℕ, βs (j + 1) - βs j ≤ (1 / (2 * c₅)) * (1 / 32 : ℝ) ^ j := by
    intro j
    have hδ_nn : 0 ≤ βs (j + 1) - βs j := sub_nonneg.mpr (hmono j)
    have hlo : 2 * ((c₅ * (32 : ℝ) ^ j) * (βs (j + 1) - βs j)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hgeom j) hδ_nn) (by norm_num)).trans (hstep j)
    have hpos : 0 < 2 * (c₅ * (32 : ℝ) ^ j) := by positivity
    have hdiv : βs (j + 1) - βs j ≤ 1 / (2 * (c₅ * (32 : ℝ) ^ j)) := by
      rw [le_div_iff₀ hpos]; linarith
    refine hdiv.trans_eq ?_
    rw [_root_.one_div_pow]
    field_simp [hc₅.ne']
  have hsum_geom : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, (1 / 32 : ℝ) ^ j) = (32 / 31 : ℝ) * (1 - (1 / 32 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  have hbd : ∀ n : ℕ, βs n ≤ βs 0 + 16 / (31 * c₅) := by
    intro n
    have htel : βs n - βs 0 = ∑ j ∈ Finset.range n, (βs (j + 1) - βs j) := by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hle1 : βs n - βs 0 ≤ (1 / (2 * c₅)) * ∑ j ∈ Finset.range n, (1 / 32 : ℝ) ^ j := by
      rw [htel, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hdiff j
    rw [hsum_geom n] at hle1
    have hpow_nn : (0 : ℝ) ≤ (1 / 32 : ℝ) ^ n := by positivity
    have h1_sub : 1 - (1 / 32 : ℝ) ^ n ≤ 1 := by linarith
    have hle2 : (1 / (2 * c₅)) * ((32 / 31 : ℝ) * (1 - (1 / 32 : ℝ) ^ n)) ≤
        (1 / (2 * c₅)) * (32 / 31 : ℝ) := by
      have hc_nn : 0 ≤ 1 / (2 * c₅) := by positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 32 / 31) h1_sub) hc_nn
    have heq : (1 / (2 * c₅)) * (32 / 31 : ℝ) = 16 / (31 * c₅) := by
      field_simp [hc₅.ne']; ring
    linarith [hle1, hle2, heq]
  refine ⟨hbd, fun htend ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend (βs 0 + 16 / (31 * c₅) + 1)).exists
  linarith [hbd N]

end

end Aperanton.NormalFormPinchedBandAndAffineSlopeS24D
