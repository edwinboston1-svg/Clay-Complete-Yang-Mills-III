/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneSidedRayleighRatesUnboundedCold4D
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
import Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

/-!
# Truncation-Free Global Affine Gram-Slice Rate and Infrared-Window Reduction of `S2` and `(UNB)`
(`Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D`, `GSGA1`--`GSGA3`)

Proves an unconditional, truncation-free (`K`-independent) global affine one-sided Rayleigh slope
bound across every positive eigenmode of the finite-rank spatial transfer matrix of a 3D slice at
positive coupling, and combines it with the 4D half-time exponential filter to eliminate all
excited modes above the vanishing infrared gap cutoff `4 * log(N + 2) / N`:

1. **Truncation-free degree moment and unit top-eigenvalue floor (`GSGA1`:
   `one_le_gramTopEig`, `gramRayleighDiag_eq_gramFactoredRayleigh`,
   `gramModeDegMean_exp2_moment_le`, `gramModeDegMean_le_truncationFree`)**:
   * Proves `1 <= gramTopEig` at every nonnegative coupling and polynomial truncation degree via
     the zero-degree spatial slice mode.
   * Identifies the trace-derivative Rayleigh numerator with the factored electric-magnetic
     Rayleigh numerator at every positive coupling.
   * Replaces the truncation-dependent `K * card(Link3D M)` degree bound by a `K`-independent
     exponential-moment + Jensen inequality using the character square sum at doubled coupling,
     bounding the expected temporal degree by an explicit `O(beta * V_3 + log(top / eig))` term.

2. **Unconditional global affine one-sided Rayleigh rate on the Gram slice (`GSGA2`:
   `gramAffineVolConst`, `gramSlice_global_affine_oneSidedRate`,
   `gramSlice_degZero_and_su2_su3_affine_beds`)**:
   * Proves with zero hypotheses on the measure that at every positive coupling and every
     truncation degree, every positive mode has nonnegative Rayleigh ratio and satisfies the
     `K`-independent affine one-sided rate bound with spatial constant `gramAffineVolConst M d`
     (free of the coupling and free of `K`) and gap slope `1 / (beta * log 2)`.
   * Evaluates the degenerate degree-zero bed (`K = 0`) and instantiates the unconditional affine
     bound on `SU(2)` and `SU(3)`.

3. **Unconditional half-time exponential filter above `irGapCutoff4D` and low-window `S2` / `(UNB)`
   reduction (`GSGA3`: `irGapCutoff4D`, `gramHighModeShiftConst`,
   `GramSliceLowWindowOneSidedRates`, `LowWindowStretchOn`,
   `LowWindowOneSidedRatesAtLastColdHyp`, `gramDefectDeriv_le_of_lowWindowOneSided`,
   `swapDefect4D_step_of_eventually_lowWindowOneSided`,
   `unboundedCold_iff_lowWindowOneSidedRates_at_lastCold`,
   `oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold`)**:
   * Whenever the half-time truncated defect on `(4 N) ^ 3` is at most `1 / 2` (which holds
     automatically whenever the box of side `N` has defect at most `1 / 45`), every excited mode
     with gap at least `irGapCutoff4D N = 4 * log(N + 2) / N` is crushed by `(N + 2) ^ (-4)`
     against `N ^ 4`, folding the entire high-energy Hilbert space (`K -> infty`) into the fixed
     rate shift `gramHighModeShiftConst d` (free of `N`, free of `K`, and free of `beta`).
   * Proves exact equivalence between unbounded coldness and `LowWindowOneSidedRatesAtLastColdHyp`
     (which asks the one-sided rate solely on infrared modes below `4 * log(N + 2) / N`), and
     deduces the `S2` one-cold-box entrance statement from `LowWindowOneSidedRatesAtLastColdHyp`.

## Hypotheses and domain

Sections 1 and 2 (`GSGA1`--`GSGA2`) and `gramDefectDeriv_le_of_lowWindowOneSided` carry zero custom
`...Hyp` wrappers and hold for all compact second-countable groups and unitary representations on
arbitrary 3D spatial tori. Section 3 (`GSGA3`) binds `swapDefect4D`, `polyAxis0Defect`,
`exactAxis0Defect`, `lastColdOf`, `UnboundedCold`, `dyadicLastColdSchedule`, and
`uvTwoLoopEntranceThreshold` across all compact connected simple Lie groups.
GRADE AT ENTRY (2026-12-09, the desk; root 1018; the text read has the digest
904492225 84614). THE MODULE IS THE OTHER SESSION'S, ON THE LINE OF STATEMENT S2: AN AFFINE
ONE-SIDED RATE OF THE GRAM SLICE WITH NO HYPOTHESIS, WHOSE CONSTANT IS THE VOLUME OF THE
SLICE, AND A REDUCTION OF (UNB) TO THE ONE-SIDED RATES ON THE MODES OF THE LOW WINDOW. NO
STATEMENT OF IT IS S2 WITH NO HYPOTHESIS.

WHAT IT BINDS. The Gram slice of the three-dimensional transfer matrix with its modes,
eigenvalues gramEig, top eigenvalue gramTopEig and Rayleigh numerators gramRayleighDiag
(the Gram-slice factorization on file), the truncated defect polyAxis0Defect on the slices
slice4 N, the one-sided rates of root 811's line, the swap defect swapDefect4D, the last
cold coupling lastColdOf, the statement UnboundedCold, and the one-cold-box statement of S2
(uvTwoLoopEntranceThreshold, dyadicLastColdSchedule).

WHAT IT PROVES.
(1) GSGA1 (one_le_gramTopEig, gramRayleighDiag_eq_gramFactoredRayleigh,
    gramModeDegMean_exp2_moment_le, gramModeDegMean_le_truncationFree): the top eigenvalue
    of the Gram slice is at least 1 at every coupling and truncation degree; the Rayleigh
    numerator is the factored electric-magnetic one; the mean temporal degree of a positive
    mode is bounded with no reading of the truncation degree.
(2) GSGA2 (gramAffineVolConst, gramSlice_global_affine_oneSidedRate,
    gramSlice_degZero_and_su2_su3_affine_beds): for every unitary representation, every
    beta > 0 and every truncation degree K: every positive mode has a nonnegative Rayleigh
    ratio, and its ratio minus the top mode's is at most
    gramAffineVolConst M d + (1 / (beta log 2)) log(top / eig). THE CONSTANT IS THE VOLUME
    OF THE SLICE: gramAffineVolConst M d = (2 d + 1) (#plaquettes + (#plaquettes +
    2 #links) / log 2) of the three-dimensional slice M; it reads neither beta nor K.
    The beds at the degree zero and on SU(2), SU(3).
(3) GSGA3 (irGapCutoff4D, gramHighModeShiftConst, GramSliceLowWindowOneSidedRates,
    LowWindowStretchOn, LowWindowOneSidedRatesAtLastColdHyp,
    gramDefectDeriv_le_of_lowWindowOneSided,
    swapDefect4D_step_of_eventually_lowWindowOneSided,
    unboundedCold_iff_lowWindowOneSidedRates_at_lastCold,
    oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold): with the cutoff
    irGapCutoff4D N = 4 log(N + 2) / N and the shift gramHighModeShiftConst d =
    768 (1 + 3 / log 2)(2 d + 1): FROM the one-sided rates on the modes with a gap below
    the cutoff, the derivative of the defect is bounded and the swap defect steps on an
    interval of couplings; (UNB) HOLDS IF AND ONLY IF LowWindowOneSidedRatesAtLastColdHyp
    holds: for every level B there are gamma, S_max, delta with S_max delta <= 1/1950 such
    that, frequently in k, the last cold coupling at the side 2^k (2 M) is at least B or
    the low-window stretch holds at the side 2^k M on the window of width delta above it;
    FROM that statement: (UNB), one cold box above the entrance threshold and a dyadic
    anchor (the one-cold-box statement of S2).

HOW IT MEETS THE OTHER ROOTS. Root 811's statement OneSidedRatesWindowHyp asks the
one-sided rates of every mode on a window; (3) asks them on the modes of the low window
only: the modes with a gap above 4 log(N + 2) / N are removed by the half-time filter with
a fixed shift. (2)'s affine rate holds with no hypothesis and with the volume of the slice
as its constant: it is not the affine rate with a constant free of the size that the line
asks. The direction of the equivalence from (UNB) is read at the first disjunct of the
named statement (the last cold coupling above B). The count read from root 961 stays
seven: the low-window rates are a hypothesis of the reduction. The named statement is not
named a target of the plan by this entry.

ITS STRENGTH. (1) and (2) take no named hypothesis. (3)'s reductions take the low-window
rates by name. READ AT THE DESK AT ENTRY: the statement of (2) and the three constants in
full; the three definitions of (3) and its two last statements in full; (1) and the two
middle statements of (3) at the header and their names; the 13 private declarations at
their names.

THE DOMAIN OF THE THEOREMS. (1), (2) for every group with a unitary representation, every
three-dimensional slice with nonzero sides, every beta >= 0 or > 0 as written and every
truncation degree; (3) for every compact connected simple Lie group on the slices
slice4 N and the boxes of side 2^k M.

THE CONTROL WORKS: the false claim (the cutoff irGapCutoff4D 2 at most 0; the module's law
gives it positive) is rejected with a type mismatch at the claim, after the positive
statement is taken from the module's law. The probe takes instances of the module's
statements on SU(2) and SU(3). The probe's first run (the module absent) is on record in
the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

noncomputable section

/-! ## Section 1 (`GSGA1`): Unit Top-Eigenvalue Floor & Truncation-Free Degree Moment -/

private instance siteHaar3D_isProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : IsProbabilityMeasure (siteHaar3D G M) := by
  unfold siteHaar3D
  infer_instance

private instance sliceHaar3D_isProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : IsProbabilityMeasure (sliceHaar3D G M) := by
  unfold sliceHaar3D
  infer_instance

private lemma finset_prod_nonneg_and_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    0 ≤ (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ g a := h1 a (Finset.mem_insert_self a t)
    obtain ⟨ht0, ht1⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact ⟨mul_nonneg ha0 ht0, mul_le_mul ha1 ht1 ht0 (le_trans ha0 ha1)⟩

private lemma exp_sub_one_le_two_mul_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  nlinarith

private lemma eigenvectorUnitary_eq_gramEigVec (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) [inst : DecidableEq (SliceMode M d K)]
    (i Γ : SliceMode M d K) :
    ((gramSlice_isHermitian G M R β (K := K)).eigenvectorUnitary :
      Matrix (SliceMode M d K) (SliceMode M d K) ℝ) Γ i =
      gramEigVec G M R β K i Γ := by
  have h : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst h
  rfl

private lemma gramEig_def_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) [inst : DecidableEq (SliceMode M d K)] :
    (gramSlice_isHermitian G M R β (K := K)).eigenvalues = gramEig G M R β K := by
  have h : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst h
  rfl

private lemma gramEigVec_row_norm_sq_eq_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (Γ : SliceMode M d K) :
    ∑ i : SliceMode M d K, (gramEigVec G M R β K i Γ) ^ 2 = 1 := by
  classical
  set hT := gramSlice_isHermitian G M R β (K := K)
  let U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_apply : ∀ a b : SliceMode M d K, U a b = gramEigVec G M R β K b a :=
    fun a b ↦ eigenvectorUnitary_eq_gramEigVec G M R β K b a
  have hU_mem := Unitary.mem_iff.mp hT.eigenvectorUnitary.2
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using hU_mem.2
  have hΓΓ := congrFun (congrFun hUUt Γ) Γ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hΓΓ
  rw [← hΓΓ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hU_apply Γ i, sq]

private lemma gramSlice_entry_eq_sum_eig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (Γ Δ : SliceMode M d K) :
    gramSlice G M R β (K := K) Γ Δ =
      ∑ i : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramEig G M R β K i * gramEigVec G M R β K i Δ := by
  classical
  set hT := gramSlice_isHermitian G M R β (K := K)
  let U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_apply : ∀ a b : SliceMode M d K, U a b = gramEigVec G M R β K b a :=
    fun a b ↦ eigenvectorUnitary_eq_gramEigVec G M R β K b a
  have hspec : gramSlice G M R β (K := K) =
      U * Matrix.diagonal hT.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hT.spectral_theorem
  have hentry := congrFun (congrFun hspec Γ) Δ
  rw [hentry, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, hU_apply Γ i, hU_apply Δ i,
    gramEig_def_eq G M R β K]

private lemma gramSlice_mul_gramEigVec_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (i Γ : SliceMode M d K) :
    (∑ Δ : SliceMode M d K, gramSlice G M R β (K := K) Γ Δ * gramEigVec G M R β K i Δ) =
      gramEig G M R β K i * gramEigVec G M R β K i Γ := by
  classical
  set hT := gramSlice_isHermitian G M R β (K := K)
  let U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_apply : ∀ a b : SliceMode M d K, U a b = gramEigVec G M R β K b a :=
    fun a b ↦ eigenvectorUnitary_eq_gramEigVec G M R β K b a
  have hspec : gramSlice G M R β (K := K) =
      U * Matrix.diagonal hT.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hT.spectral_theorem
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  have hTU : gramSlice G M R β (K := K) * U = U * Matrix.diagonal hT.eigenvalues := by
    calc gramSlice G M R β (K := K) * U
        = (U * Matrix.diagonal hT.eigenvalues * Uᵀ) * U := congrArg (· * U) hspec
      _ = U * Matrix.diagonal hT.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hT.eigenvalues := by rw [hUtU, Matrix.mul_one]
  have hentry := congrFun (congrFun hTU Γ) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hentry
  have hlhs : (∑ Δ : SliceMode M d K,
      gramSlice G M R β (K := K) Γ Δ * gramEigVec G M R β K i Δ) =
      ∑ Δ : SliceMode M d K, gramSlice G M R β (K := K) Γ Δ * U Δ i :=
    Finset.sum_congr rfl fun Δ _ ↦ by rw [hU_apply Δ i]
  rw [hlhs, hentry, hU_apply Γ i, gramEig_def_eq G M R β K, mul_comm]

private lemma gramEigVec_col_norm_sq_eq_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (i : SliceMode M d K) :
    ∑ Γ : SliceMode M d K, (gramEigVec G M R β K i Γ) ^ 2 = 1 := by
  classical
  set hT := gramSlice_isHermitian G M R β (K := K)
  let U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_apply : ∀ a b : SliceMode M d K, U a b = gramEigVec G M R β K b a :=
    fun a b ↦ eigenvectorUnitary_eq_gramEigVec G M R β K b a
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  have hii := congrFun (congrFun hUtU i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hii
  rw [← hii]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [hU_apply Γ i, sq]

/-- **`GSGA1a` (`one_le_gramTopEig`).**
    At every nonnegative coupling `0 ≤ β` and truncation degree `K : ℕ`, the top eigenvalue of
    `gramSlice G M R β (K := K)` is at least `1`. -/
theorem one_le_gramTopEig (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) :
    1 ≤ gramTopEig G M R β K := by
  let Γ₀ : SliceMode M d K := fun _ ↦ default
  have hpm0 : ∀ g : G, polyModeFn G R β (default : PolyMode d K) g = 1 := fun g ↦ by
    change Real.sqrt (β ^ 0 / (Nat.factorial 0 : ℝ)) *
      (∏ r : Fin 0, baseModeFn G R (Fin.elim0 r) g) = 1
    simp
  have hsp1 : ∀ W : Link3D M → G, 1 ≤ halfSpat3D G R β K W := fun W ↦ by
    unfold halfSpat3D
    rw [Real.one_le_sqrt]
    calc (1 : ℝ) = ∏ _p : Plaquette3D M, (1 : ℝ) := by simp
      _ ≤ ∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D W p) :=
        (finset_prod_nonneg_and_le Finset.univ (fun _ _ ↦ zero_le_one)
          (fun p _ ↦ (wPoly_bounds G R hβ K (plaquetteHolonomy3D W p)).1)).2
  have hraw1 : ∀ W : Link3D M → G, 1 ≤ rawSliceFeat G R β Γ₀ W := fun W ↦ by
    unfold rawSliceFeat
    have hp : (∏ e : Link3D M, polyModeFn G R β (Γ₀ e) (W e)) = 1 := by
      simp [Γ₀, hpm0]
    rw [hp, mul_one]
    exact hsp1 W
  have havg1 : ∀ V : Link3D M → G, 1 ≤ avgSliceFeat G R β Γ₀ V := fun V ↦ by
    unfold avgSliceFeat
    have hcont : Continuous (fun g : Site3D M → G ↦ rawSliceFeat G R β Γ₀ (gauge3D g V)) :=
      (continuous_rawSliceFeat G R β Γ₀).comp
        ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const))
    have hint : Integrable (fun g : Site3D M → G ↦ rawSliceFeat G R β Γ₀ (gauge3D g V))
        (siteHaar3D G M) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono (integrable_const (1 : ℝ)) hint (fun g ↦ hraw1 (gauge3D g V))
    simpa using hm
  have hdiag1 : 1 ≤ gramSlice G M R β (K := K) Γ₀ Γ₀ := by
    unfold gramSlice
    have hcont : Continuous (fun V : Link3D M → G ↦
        avgSliceFeat G R β Γ₀ V * avgSliceFeat G R β Γ₀ V) :=
      (continuous_avgSliceFeat G R β Γ₀).mul (continuous_avgSliceFeat G R β Γ₀)
    have hint : Integrable
        (fun V : Link3D M → G ↦ avgSliceFeat G R β Γ₀ V * avgSliceFeat G R β Γ₀ V)
        (sliceHaar3D G M) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono (integrable_const (1 : ℝ)) hint fun V ↦ by
      have hv := havg1 V
      nlinarith
    simpa using hm
  calc (1 : ℝ) ≤ gramSlice G M R β (K := K) Γ₀ Γ₀ := hdiag1
    _ = ∑ i : SliceMode M d K,
          (gramEigVec G M R β K i Γ₀) ^ 2 * gramEig G M R β K i := by
        rw [gramSlice_entry_eq_sum_eig G M R β K Γ₀ Γ₀]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : SliceMode M d K,
          (gramEigVec G M R β K i Γ₀) ^ 2 * gramTopEig G M R β K :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (gramEig_le_top G M R β K i) (sq_nonneg _)
    _ = gramTopEig G M R β K := by
        rw [← Finset.sum_mul, gramEigVec_row_norm_sq_eq_one G M R β K Γ₀, one_mul]

/-- **`GSGA1b` (`gramRayleighDiag_eq_gramFactoredRayleigh`).**
    At every `0 < β`, `gramSliceDeriv` and `gramFactoredDeriv` agree entrywise and
    `gramRayleighDiag` equals `gramFactoredRayleigh` on every eigenmode `i`. -/
theorem gramRayleighDiag_eq_gramFactoredRayleigh (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    gramSliceDeriv G M R β (K := K) = gramFactoredDeriv G M R β K ∧
    ∀ i : SliceMode M d K,
      gramRayleighDiag G M R β K i = gramFactoredRayleigh G M R β K i := by
  have hmat : gramSliceDeriv G M R β (K := K) = gramFactoredDeriv G M R β K := by
    ext Γ Δ
    exact ((hasDerivAt_gramSlice_entry G M R (K := K) hβ).2 Γ Δ).unique
      ((avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.2.2 Γ Δ)
  refine ⟨hmat, fun i ↦ ?_⟩
  classical
  set hT := gramSlice_isHermitian G M R β (K := K)
  let U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := (hT.eigenvectorUnitary : Matrix _ _ ℝ)
  have hU_apply : ∀ a b : SliceMode M d K, U a b = gramEigVec G M R β K b a :=
    fun a b ↦ eigenvectorUnitary_eq_gramEigVec G M R β K b a
  have hray_eq : gramRayleighDiag G M R β K i =
      rayleighDiag hT (gramSliceDeriv G M R β (K := K)) i := by
    unfold gramRayleighDiag
    congr
  rw [hray_eq]
  change RCLike.re ((star U * gramSliceDeriv G M R β (K := K) * U) i i) =
    gramFactoredRayleigh G M R β K i
  unfold gramFactoredRayleigh
  rw [hmat, RCLike.re_to_real]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Δ _ ↦ ?_
  rw [hU_apply Γ i, hU_apply Δ i]

/-- **`GSGA1c` (`gramModeDegMean_exp2_moment_le`).**
    Base-`2` exponential degree moment bound on `gramEigVec` for any eigenmode `i`:
    `gramEig i * ∑_Γ 2^(sliceModeDeg Γ) * (gramEigVec i Γ)^2 ≤
    exp(β * (2d + 1) * (|Plaquette3D M| + 2 * |Link3D M|))`, completely independent of `K`. -/
theorem gramModeDegMean_exp2_moment_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (i : SliceMode M d K) :
    gramEig G M R β K i *
        (∑ Γ : SliceMode M d K,
          (2 : ℝ) ^ (sliceModeDeg Γ) * (gramEigVec G M R β K i Γ) ^ 2) ≤
      Real.exp (β * (2 * (d : ℝ) + 1) *
        ((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ))) := by
  let ψ : (Link3D M → G) → ℝ := fun V ↦
    ∑ Δ : SliceMode M d K, gramEigVec G M R β K i Δ * avgSliceFeat G R β Δ V
  have hψ_cont : Continuous ψ :=
    continuous_finsetSum Finset.univ fun Δ _ ↦
      continuous_const.mul (continuous_avgSliceFeat G R β Δ)
  have hpair : ∀ Γ : SliceMode M d K,
      (∫ V : Link3D M → G, avgSliceFeat G R β Γ V * ψ V ∂(sliceHaar3D G M)) =
        gramEig G M R β K i * gramEigVec G M R β K i Γ := fun Γ ↦ by
    have hint_fn : ∀ Δ : SliceMode M d K,
        Integrable (fun V : Link3D M → G ↦
          (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * gramEigVec G M R β K i Δ)
          (sliceHaar3D G M) := fun Δ ↦
      (((continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Δ)).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ V : Link3D M → G, avgSliceFeat G R β Γ V * ψ V ∂(sliceHaar3D G M)) =
        ∫ V : Link3D M → G,
          (∑ Δ : SliceMode M d K,
            (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * gramEigVec G M R β K i Δ)
          ∂(sliceHaar3D G M) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      dsimp only [ψ]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Δ _ ↦ by ring
    have h2 : (∑ Δ : SliceMode M d K,
        ∫ V : Link3D M → G,
          (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * gramEigVec G M R β K i Δ
          ∂(sliceHaar3D G M)) =
        ∫ V : Link3D M → G,
          (∑ Δ : SliceMode M d K,
            (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * gramEigVec G M R β K i Δ)
          ∂(sliceHaar3D G M) :=
      (MeasureTheory.integral_finsetSum Finset.univ fun Δ _ ↦ hint_fn Δ).symm
    rw [h1, ← h2]
    have hterm : ∀ Δ : SliceMode M d K,
        (∫ V : Link3D M → G,
          (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * gramEigVec G M R β K i Δ
            ∂(sliceHaar3D G M)) =
        gramSlice G M R β (K := K) Γ Δ * gramEigVec G M R β K i Δ := fun Δ ↦ by
      rw [MeasureTheory.integral_mul_const]
      rfl
    simp_rw [hterm]
    exact gramSlice_mul_gramEigVec_eq G M R β K i Γ
  have hψ_sq : (∫ V : Link3D M → G, (ψ V) ^ 2 ∂(sliceHaar3D G M)) = gramEig G M R β K i := by
    have hint_fn : ∀ Γ : SliceMode M d K,
        Integrable (fun V : Link3D M → G ↦
          gramEigVec G M R β K i Γ * (avgSliceFeat G R β Γ V * ψ V))
          (sliceHaar3D G M) := fun Γ ↦
      (continuous_const.mul ((continuous_avgSliceFeat G R β Γ).mul
        hψ_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ V : Link3D M → G, (ψ V) ^ 2 ∂(sliceHaar3D G M)) =
        ∫ V : Link3D M → G,
          (∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * (avgSliceFeat G R β Γ V * ψ V))
          ∂(sliceHaar3D G M) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun Γ _ ↦ by ring
    have h2 : (∑ Γ : SliceMode M d K,
        ∫ V : Link3D M → G,
          gramEigVec G M R β K i Γ * (avgSliceFeat G R β Γ V * ψ V) ∂(sliceHaar3D G M)) =
        ∫ V : Link3D M → G,
          (∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * (avgSliceFeat G R β Γ V * ψ V))
          ∂(sliceHaar3D G M) :=
      (MeasureTheory.integral_finsetSum Finset.univ fun Γ _ ↦ hint_fn Γ).symm
    rw [h1, ← h2]
    have hterm : ∀ Γ : SliceMode M d K,
        (∫ V : Link3D M → G,
          gramEigVec G M R β K i Γ * (avgSliceFeat G R β Γ V * ψ V) ∂(sliceHaar3D G M)) =
        gramEig G M R β K i * (gramEigVec G M R β K i Γ) ^ 2 := fun Γ ↦ by
      rw [MeasureTheory.integral_const_mul, hpair Γ]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, gramEigVec_col_norm_sq_eq_one G M R β K i, mul_one]
  -- Pointwise Cauchy-Schwarz via `2 u Φ ψ ≤ Φ^2 + u^2 ψ^2`
  have hcs_Γ : ∀ Γ : SliceMode M d K,
      gramEig G M R β K i * (gramEigVec G M R β K i Γ) ^ 2 ≤
        ∫ V : Link3D M → G, (avgSliceFeat G R β Γ V) ^ 2 ∂(sliceHaar3D G M) := fun Γ ↦ by
    set u := gramEigVec G M R β K i Γ
    have hpt_le : ∀ V : Link3D M → G,
        2 * u * (avgSliceFeat G R β Γ V * ψ V) ≤
          (avgSliceFeat G R β Γ V) ^ 2 + u ^ 2 * (ψ V) ^ 2 := fun V ↦ by
      nlinarith [sq_nonneg (avgSliceFeat G R β Γ V - u * ψ V)]
    have hintL : Integrable (fun V ↦ 2 * u * (avgSliceFeat G R β Γ V * ψ V))
        (sliceHaar3D G M) :=
      (continuous_const.mul ((continuous_avgSliceFeat G R β Γ).mul
        hψ_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintR1 : Integrable (fun V ↦ (avgSliceFeat G R β Γ V) ^ 2) (sliceHaar3D G M) :=
      ((continuous_avgSliceFeat G R β Γ).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR2 : Integrable (fun V ↦ u ^ 2 * (ψ V) ^ 2) (sliceHaar3D G M) :=
      (continuous_const.mul (hψ_cont.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR : Integrable (fun V ↦ (avgSliceFeat G R β Γ V) ^ 2 + u ^ 2 * (ψ V) ^ 2)
        (sliceHaar3D G M) := hintR1.add hintR2
    have hm := integral_mono hintL hintR hpt_le
    rw [MeasureTheory.integral_add hintR1 hintR2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hpair Γ, hψ_sq] at hm
    nlinarith
  -- Gauge-average Jensen `(avgSliceFeat Γ V)^2 ≤ ∫_g (rawSliceFeat Γ (gauge3D g V))^2 dg`
  have havg_sq_le : ∀ (Γ : SliceMode M d K) (V : Link3D M → G),
      (avgSliceFeat G R β Γ V) ^ 2 ≤
        ∫ g : Site3D M → G, (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2 ∂(siteHaar3D G M) := by
    intro Γ V
    set m := avgSliceFeat G R β Γ V
    have hpt_le : ∀ g : Site3D M → G,
        2 * m * rawSliceFeat G R β Γ (gauge3D g V) ≤
          (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2 + m ^ 2 := fun g ↦ by
      nlinarith [sq_nonneg (rawSliceFeat G R β Γ (gauge3D g V) - m)]
    have hrc : Continuous (fun g : Site3D M → G ↦ rawSliceFeat G R β Γ (gauge3D g V)) :=
      (continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const))
    have hintL : Integrable (fun g : Site3D M → G ↦ 2 * m * rawSliceFeat G R β Γ (gauge3D g V))
        (siteHaar3D G M) :=
      (continuous_const.mul hrc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR1 : Integrable (fun g : Site3D M → G ↦ (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2)
        (siteHaar3D G M) :=
      (hrc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintR2 : Integrable (fun _ : Site3D M → G ↦ m ^ 2) (siteHaar3D G M) :=
      integrable_const (m ^ 2)
    have hintR : Integrable (fun g ↦ (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2 + m ^ 2)
        (siteHaar3D G M) := hintR1.add hintR2
    have hm := integral_mono hintL hintR hpt_le
    rw [MeasureTheory.integral_add hintR1 hintR2, MeasureTheory.integral_const_mul] at hm
    have hm_def : (∫ g : Site3D M → G, rawSliceFeat G R β Γ (gauge3D g V) ∂(siteHaar3D G M)) = m :=
      rfl
    have hconst_m : (∫ _ : Site3D M → G, m ^ 2 ∂(siteHaar3D G M)) = m ^ 2 := by
      simp
    rw [hm_def, hconst_m] at hm
    nlinarith
  -- Pointwise sum over `Γ : SliceMode M d K` at any `W : Link3D M → G` via `wPoly (2 * β)`
  set B_exp : ℝ := Real.exp (β * (2 * (d : ℝ) + 1) *
    ((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ)))
  have hraw_sum_le : ∀ W : Link3D M → G,
      (∑ Γ : SliceMode M d K, (2 : ℝ) ^ (sliceModeDeg Γ) * (rawSliceFeat G R β Γ W) ^ 2) ≤
        B_exp := fun W ↦ by
    have hmode_2β : ∀ (γ : PolyMode d K) (u : G),
        (2 : ℝ) ^ γ.deg.1 * (polyModeFn G R β γ u) ^ 2 =
          (polyModeFn G R (2 * β) γ u) ^ 2 := fun γ u ↦ by
      unfold polyModeFn
      have h1 : 0 ≤ β ^ γ.deg.1 / (γ.deg.1.factorial : ℝ) :=
        div_nonneg (pow_nonneg hβ _) (Nat.cast_nonneg _)
      have h2 : 0 ≤ (2 * β) ^ γ.deg.1 / (γ.deg.1.factorial : ℝ) :=
        div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      rw [mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_pow 2 β γ.deg.1]
      ring
    have hlink_sum : ∀ u : G,
        (∑ γ : PolyMode d K, (2 : ℝ) ^ γ.deg.1 * (polyModeFn G R β γ u) ^ 2) =
          wPoly G R (2 * β) K 1 := fun u ↦ by
      simp_rw [hmode_2β _ u, sq]
      have hw := wPoly_mul_inv_eq_sum G R (K := K) (by linarith : 0 ≤ 2 * β) u u
      rw [mul_inv_cancel] at hw
      exact hw.symm
    have hpt : ∀ Γ : SliceMode M d K,
        (2 : ℝ) ^ (sliceModeDeg Γ) * (rawSliceFeat G R β Γ W) ^ 2 =
          spatWeight3D G R β K W *
            ∏ e : Link3D M, ((2 : ℝ) ^ (Γ e).deg.1 * (polyModeFn G R β (Γ e) (W e)) ^ 2) := by
      intro Γ
      unfold rawSliceFeat sliceModeDeg
      have hpow2 : (2 : ℝ) ^ (∑ e : Link3D M, (Γ e).deg.1) =
          ∏ e : Link3D M, (2 : ℝ) ^ (Γ e).deg.1 := by
        induction (Finset.univ : Finset (Link3D M)) using Finset.induction_on with
        | empty => simp
        | @insert a s has ih => rw [Finset.sum_insert has, pow_add, Finset.prod_insert has, ih]
      rw [mul_pow, sq (halfSpat3D G R β K W), halfSpat3D_sq G R hβ K W,
        ← Finset.prod_pow, hpow2, ← mul_assoc, mul_comm _ (spatWeight3D G R β K W),
        mul_assoc, Finset.prod_mul_distrib]
    simp_rw [hpt, ← Finset.mul_sum]
    have hfub : (∑ Γ : SliceMode M d K,
        ∏ e : Link3D M, ((2 : ℝ) ^ (Γ e).deg.1 * (polyModeFn G R β (Γ e) (W e)) ^ 2)) =
        ∏ e : Link3D M,
          ∑ γ : PolyMode d K, ((2 : ℝ) ^ γ.deg.1 * (polyModeFn G R β γ (W e)) ^ 2) :=
      (Fintype.prod_sum (fun (e : Link3D M) (γ : PolyMode d K) ↦
        (2 : ℝ) ^ γ.deg.1 * (polyModeFn G R β γ (W e)) ^ 2)).symm
    rw [hfub]
    simp_rw [hlink_sum]
    have hsp_ub : spatWeight3D G R β K W ≤
        Real.exp (β * (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)) := by
      unfold spatWeight3D
      calc (∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D W p))
          ≤ ∏ _p : Plaquette3D M, Real.exp (β * (2 * (d : ℝ) + 1)) :=
            (finset_prod_nonneg_and_le Finset.univ
              (fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
              (fun p _ ↦ (wPoly_bounds G R hβ K _).2)).2
        _ = (Real.exp (β * (2 * (d : ℝ) + 1))) ^ (Fintype.card (Plaquette3D M)) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ = Real.exp (β * (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)) := by
            rw [← Real.exp_nat_mul, mul_comm (Fintype.card (Plaquette3D M) : ℝ)]
    have hlk_ub : (∏ _e : Link3D M, wPoly G R (2 * β) K (1 : G)) ≤
        Real.exp (2 * β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ)) := by
      calc (∏ _e : Link3D M, wPoly G R (2 * β) K (1 : G))
          ≤ ∏ _e : Link3D M, Real.exp (2 * β * (2 * (d : ℝ) + 1)) :=
            (finset_prod_nonneg_and_le Finset.univ
              (fun _ _ ↦ le_trans zero_le_one
                (wPoly_bounds G R (by linarith : 0 ≤ 2 * β) K 1).1)
              (fun _ _ ↦ (wPoly_bounds G R (by linarith : 0 ≤ 2 * β) K 1).2)).2
        _ = (Real.exp (2 * β * (2 * (d : ℝ) + 1))) ^ (Fintype.card (Link3D M)) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ = Real.exp (2 * β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ)) := by
            rw [← Real.exp_nat_mul, mul_comm (Fintype.card (Link3D M) : ℝ)]
    have hsp_nn : 0 ≤ spatWeight3D G R β K W :=
      Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1
    have hlk_nn : 0 ≤ ∏ _e : Link3D M, wPoly G R (2 * β) K (1 : G) :=
      Finset.prod_nonneg fun _ _ ↦
        le_trans zero_le_one (wPoly_bounds G R (by linarith : 0 ≤ 2 * β) K 1).1
    calc spatWeight3D G R β K W * (∏ _e : Link3D M, wPoly G R (2 * β) K (1 : G))
        ≤ Real.exp (β * (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)) *
            Real.exp (2 * β * (2 * (d : ℝ) + 1) * (Fintype.card (Link3D M) : ℝ)) :=
          mul_le_mul hsp_ub hlk_ub hlk_nn (Real.exp_pos _).le
      _ = B_exp := by
          dsimp only [B_exp]
          rw [← Real.exp_add]
          congr 1
          ring
  -- Integrate over `g` and `V` (both probability measures)
  have havg_sum_le : ∀ V : Link3D M → G,
      (∑ Γ : SliceMode M d K, (2 : ℝ) ^ (sliceModeDeg Γ) * (avgSliceFeat G R β Γ V) ^ 2) ≤
        B_exp := fun V ↦ by
    have h1 : (∑ Γ : SliceMode M d K,
        (2 : ℝ) ^ (sliceModeDeg Γ) * (avgSliceFeat G R β Γ V) ^ 2) ≤
        ∑ Γ : SliceMode M d K,
          ∫ g : Site3D M → G,
            (2 : ℝ) ^ (sliceModeDeg Γ) * (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2
              ∂(siteHaar3D G M) := by
      refine Finset.sum_le_sum fun Γ _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (havg_sq_le Γ V) (by positivity)
    have h2 : (∑ Γ : SliceMode M d K,
        ∫ g : Site3D M → G,
          (2 : ℝ) ^ (sliceModeDeg Γ) * (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2
            ∂(siteHaar3D G M)) =
        ∫ g : Site3D M → G,
          (∑ Γ : SliceMode M d K,
            (2 : ℝ) ^ (sliceModeDeg Γ) * (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2)
            ∂(siteHaar3D G M) := by
      symm
      refine MeasureTheory.integral_finsetSum Finset.univ fun Γ _ ↦ ?_
      have hrc : Continuous (fun g : Site3D M → G ↦ rawSliceFeat G R β Γ (gauge3D g V)) :=
        (continuous_rawSliceFeat G R β Γ).comp
          ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const))
      exact (continuous_const.mul (hrc.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine h1.trans (h2.trans_le ?_)
    have hint_sum : Integrable (fun g : Site3D M → G ↦
        ∑ Γ : SliceMode M d K,
          (2 : ℝ) ^ (sliceModeDeg Γ) * (rawSliceFeat G R β Γ (gauge3D g V)) ^ 2)
        (siteHaar3D G M) := by
      refine MeasureTheory.integrable_finsetSum Finset.univ fun Γ _ ↦ ?_
      have hrc : Continuous (fun g : Site3D M → G ↦ rawSliceFeat G R β Γ (gauge3D g V)) :=
        (continuous_rawSliceFeat G R β Γ).comp
          ((continuous_gauge3D_pair G).comp (continuous_id.prodMk continuous_const))
      exact (continuous_const.mul (hrc.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono hint_sum (integrable_const B_exp) fun g ↦ hraw_sum_le (gauge3D g V)
    simpa [integral_const] using hm
  calc gramEig G M R β K i *
        (∑ Γ : SliceMode M d K,
          (2 : ℝ) ^ (sliceModeDeg Γ) * (gramEigVec G M R β K i Γ) ^ 2)
      = ∑ Γ : SliceMode M d K,
          (2 : ℝ) ^ (sliceModeDeg Γ) *
            (gramEig G M R β K i * (gramEigVec G M R β K i Γ) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Γ _ ↦ by ring
    _ ≤ ∑ Γ : SliceMode M d K,
          ∫ V : Link3D M → G,
            (2 : ℝ) ^ (sliceModeDeg Γ) * (avgSliceFeat G R β Γ V) ^ 2 ∂(sliceHaar3D G M) := by
        refine Finset.sum_le_sum fun Γ _ ↦ ?_
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hcs_Γ Γ) (by positivity)
    _ = ∫ V : Link3D M → G,
          (∑ Γ : SliceMode M d K,
            (2 : ℝ) ^ (sliceModeDeg Γ) * (avgSliceFeat G R β Γ V) ^ 2) ∂(sliceHaar3D G M) := by
        symm
        exact MeasureTheory.integral_finsetSum Finset.univ fun Γ _ ↦
          (continuous_const.mul ((continuous_avgSliceFeat G R β Γ).pow
            2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ ≤ B_exp := by
        have hint_V : Integrable (fun V : Link3D M → G ↦
            ∑ Γ : SliceMode M d K,
              (2 : ℝ) ^ (sliceModeDeg Γ) * (avgSliceFeat G R β Γ V) ^ 2)
            (sliceHaar3D G M) :=
          MeasureTheory.integrable_finsetSum Finset.univ fun Γ _ ↦
            (continuous_const.mul ((continuous_avgSliceFeat G R β Γ).pow
              2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hm := integral_mono hint_V (integrable_const B_exp) havg_sum_le
        simpa [integral_const] using hm

/-- **`GSGA1d` (`gramModeDegMean_le_truncationFree`).**
    Truncation-free (`K`-independent) upper bound on `gramModeDegMean G M R β K i` for every
    positive eigenmode `i` (`0 < gramEig G M R β K i`). -/
theorem gramModeDegMean_le_truncationFree (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {i : SliceMode M d K} (hi : 0 < gramEig G M R β K i) :
    gramModeDegMean G M R β K i ≤
      (β * (2 * (d : ℝ) + 1) *
        ((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ)) +
        Real.log (gramTopEig G M R β K / gramEig G M R β K i)) / Real.log 2 := by
  set μ_deg := gramModeDegMean G M R β K i
  set c := Real.log 2
  have hc_pos : 0 < c := Real.log_pos one_lt_two
  -- Elementary Jensen: `exp (log 2 * μ_deg) ≤ ∑_Γ 2^(sliceModeDeg Γ) * u_Γ^2`
  have hjensen : Real.exp (c * μ_deg) ≤
      ∑ Γ : SliceMode M d K,
        (2 : ℝ) ^ (sliceModeDeg Γ) * (gramEigVec G M R β K i Γ) ^ 2 := by
    have hpt : ∀ Γ : SliceMode M d K,
        (1 + c * ((sliceModeDeg Γ : ℝ) - μ_deg)) * (gramEigVec G M R β K i Γ) ^ 2 ≤
          Real.exp (-(c * μ_deg)) *
            ((2 : ℝ) ^ (sliceModeDeg Γ) * (gramEigVec G M R β K i Γ) ^ 2) := fun Γ ↦ by
      have h1 := Real.add_one_le_exp (c * ((sliceModeDeg Γ : ℝ) - μ_deg))
      have hexp_eq : Real.exp (c * ((sliceModeDeg Γ : ℝ) - μ_deg)) =
          Real.exp (-(c * μ_deg)) * (2 : ℝ) ^ (sliceModeDeg Γ) := by
        have hsub : c * ((sliceModeDeg Γ : ℝ) - μ_deg) =
            -(c * μ_deg) + (sliceModeDeg Γ : ℝ) * c := by ring
        rw [hsub, Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos]
      rw [hexp_eq] at h1
      have hlin : 1 + c * ((sliceModeDeg Γ : ℝ) - μ_deg) =
          c * ((sliceModeDeg Γ : ℝ) - μ_deg) + 1 := by ring
      rw [hlin]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
    have hsum := Finset.sum_le_sum fun Γ (_ : Γ ∈ Finset.univ) ↦ hpt Γ
    rw [← Finset.mul_sum] at hsum
    have hlhs : (∑ Γ : SliceMode M d K,
        (1 + c * ((sliceModeDeg Γ : ℝ) - μ_deg)) * (gramEigVec G M R β K i Γ) ^ 2) = 1 := by
      have hexp_l : ∀ Γ : SliceMode M d K,
          (1 + c * ((sliceModeDeg Γ : ℝ) - μ_deg)) * (gramEigVec G M R β K i Γ) ^ 2 =
            (gramEigVec G M R β K i Γ) ^ 2 +
              c * ((sliceModeDeg Γ : ℝ) * (gramEigVec G M R β K i Γ) ^ 2) -
              (c * μ_deg) * (gramEigVec G M R β K i Γ) ^ 2 := fun _ ↦ by ring
      simp_rw [hexp_l, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [gramEigVec_col_norm_sq_eq_one G M R β K i]
      have hdeg_eq : (∑ Γ : SliceMode M d K,
          (sliceModeDeg Γ : ℝ) * (gramEigVec G M R β K i Γ) ^ 2) = μ_deg := rfl
      rw [hdeg_eq]
      ring
    rw [hlhs] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (c * μ_deg)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    exact hm
  have hmom := gramModeDegMean_exp2_moment_le G M R hβ i
  have htop1 := one_le_gramTopEig G M R hβ K
  have htop_pos : 0 < gramTopEig G M R β K := lt_of_lt_of_le zero_lt_one htop1
  set E_vol : ℝ := β * (2 * (d : ℝ) + 1) *
    ((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ))
  have hexp_le : Real.exp (c * μ_deg) ≤
      (gramTopEig G M R β K / gramEig G M R β K i) * Real.exp E_vol := by
    calc Real.exp (c * μ_deg)
        ≤ ∑ Γ : SliceMode M d K,
            (2 : ℝ) ^ (sliceModeDeg Γ) * (gramEigVec G M R β K i Γ) ^ 2 := hjensen
      _ ≤ Real.exp E_vol / gramEig G M R β K i := by
          rw [le_div_iff₀ hi]
          simpa only [mul_comm (gramEig G M R β K i)] using hmom
      _ ≤ (gramTopEig G M R β K * Real.exp E_vol) / gramEig G M R β K i := by
          refine div_le_div_of_nonneg_right ?_ hi.le
          calc Real.exp E_vol = 1 * Real.exp E_vol := (one_mul _).symm
            _ ≤ gramTopEig G M R β K * Real.exp E_vol :=
              mul_le_mul_of_nonneg_right htop1 (Real.exp_pos _).le
      _ = (gramTopEig G M R β K / gramEig G M R β K i) * Real.exp E_vol :=
          mul_div_right_comm _ _ _
  have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul (div_pos htop_pos hi).ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlog_le
  rw [le_div_iff₀ hc_pos]
  linarith

/-! ## Section 2 (`GSGA2`): Unconditional Global Affine One-Sided Rate on `gramSlice` -/

/-- Coupling-free and truncation-free spatial volume constant in the global affine one-sided
    Rayleigh rate of `gramSlice G M R β (K := K)`. -/
def gramAffineVolConst (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) : ℝ :=
  (2 * (d : ℝ) + 1) *
    ((Fintype.card (Plaquette3D M) : ℝ) +
      ((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ)) / Real.log 2)

lemma gramAffineVolConst_nonneg (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) :
    0 ≤ gramAffineVolConst M d := by
  unfold gramAffineVolConst
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 ≤ (2 * (d : ℝ) + 1) := by positivity
  have hp : 0 ≤ (Fintype.card (Plaquette3D M) : ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ (Fintype.card (Link3D M) : ℝ) := Nat.cast_nonneg _
  exact mul_nonneg hc1 (add_nonneg hp (div_nonneg (by linarith) hlog2.le))

/-- **`GSGA2a` (`gramSlice_global_affine_oneSidedRate`).**
    Unconditional global affine one-sided Rayleigh slope bound on `gramSlice G M R β (K := K)` at
    every `0 < β` and every polynomial truncation `K : ℕ` (`0` hypotheses on the measure):
    1. For every positive mode `i`, `0 ≤ gramRayleighDiag i / gramEig i`, and
    2. For every positive mode `i` and top mode `i₀` (`gramEig i₀ = gramTopEig`),
       `gramRayleighDiag i / gramEig i - gramRayleighDiag i₀ / gramTopEig ≤
       gramAffineVolConst M d + (1 / (β * log 2)) * log(gramTopEig / gramEig i)`. -/
theorem gramSlice_global_affine_oneSidedRate (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (K : ℕ) :
    (∀ {i : SliceMode M d K}, 0 < gramEig G M R β K i →
      0 ≤ gramRayleighDiag G M R β K i / gramEig G M R β K i) ∧
    (∀ {i i₀ : SliceMode M d K},
      0 < gramEig G M R β K i →
      gramEig G M R β K i₀ = gramTopEig G M R β K →
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
          gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
        gramAffineVolConst M d +
          (1 / (β * Real.log 2)) *
            Real.log (gramTopEig G M R β K / gramEig G M R β K i)) := by
  obtain ⟨_, hray_eq⟩ := gramRayleighDiag_eq_gramFactoredRayleigh G M R (K := K) hβ
  have hsp_bnds : ∀ {j : SliceMode M d K}, 0 < gramEig G M R β K j →
      0 ≤ gramModeSpatialMean G M R β K j ∧
      gramModeSpatialMean G M R β K j ≤
        (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) := fun {j} hj ↦ by
    obtain ⟨hp_nn, -, hp_cont, hp_int, -⟩ :=
      gramModeDensity_prob_and_orthogonality G M R hβ.le hj
    have hsc_props :=
      (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.1
    have hsc_cont : Continuous (spatSliceScore G R β K : (Link3D M → G) → ℝ) := by
      unfold spatSliceScore wPolyScore wPolyDerivGSFD shiftedChar
      refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
      have hhol : Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
        (((continuous_apply (p.1, p.2.1.1)).mul
          (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
          (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
          (continuous_apply (p.1, p.2.1.2)).inv
      have hnum : Continuous (fun V : Link3D M → G ↦
          ∑ n ∈ Finset.range (K + 1),
            ((n : ℝ) * (β * ((d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy3D V p))) ^ (n - 1) *
              ((d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy3D V p))) / (n.factorial : ℝ)) := by
        refine continuous_finsetSum _ fun n _ ↦ ?_
        have hc : Continuous (fun V : Link3D M → G ↦
            (d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy3D V p)) :=
          (continuous_const.add (continuous_charPlaq G R)).comp hhol
        exact (((continuous_const.mul ((continuous_const.mul hc).pow (n - 1))).mul hc).div_const _)
      exact hnum.div ((continuous_wPoly G R β K).comp hhol) fun V ↦
        (lt_of_lt_of_le zero_lt_one (wPoly_bounds G R hβ.le K _).1).ne'
    have hint1 : Integrable
        (fun V ↦ spatSliceScore G R β K V * gramModeDensity G M R β K j V) (sliceHaar3D G M) :=
      (hsc_cont.mul hp_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (gramModeDensity G M R β K j) (sliceHaar3D G M) :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨integral_nonneg fun V ↦ mul_nonneg (hsc_props V 1).1 (hp_nn V), ?_⟩
    have hm := integral_mono hint1
      (hint2.const_mul ((2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)))
      fun V ↦ mul_le_mul_of_nonneg_right (hsc_props V 1).2.1 (hp_nn V)
    rw [integral_const_mul, hp_int, mul_one] at hm
    exact hm
  have hdeg_nn : ∀ j : SliceMode M d K, 0 ≤ gramModeDegMean G M R β K j := fun j ↦
    ((gramModeDegMean_bounds_and_exact_trace_sum G M R hβ K).1 j).1
  have hsplit : ∀ {j : SliceMode M d K}, 0 < gramEig G M R β K j →
      gramFactoredRayleigh G M R β K j / gramEig G M R β K j =
        gramModeSpatialMean G M R β K j + gramModeDegMean G M R β K j / β :=
    fun {j} hj ↦ (gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg G M R (K := K) hβ).2.1 hj
  have hpos_ray : ∀ {j : SliceMode M d K}, 0 < gramEig G M R β K j →
      0 ≤ gramRayleighDiag G M R β K j / gramEig G M R β K j := fun {j} hj ↦ by
    rw [hray_eq j, hsplit hj]
    exact add_nonneg (hsp_bnds hj).1 (div_nonneg (hdeg_nn j) hβ.le)
  refine ⟨hpos_ray, fun {i i₀} hi hi₀_top ↦ ?_⟩
  have htop_pos : 0 < gramTopEig G M R β K :=
    lt_of_lt_of_le zero_lt_one (one_le_gramTopEig G M R hβ.le K)
  have hi₀ : 0 < gramEig G M R β K i₀ := by rwa [hi₀_top]
  have h0_nn : 0 ≤ gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K := by
    rw [← hi₀_top]; exact hpos_ray hi₀
  have hi_val : gramRayleighDiag G M R β K i / gramEig G M R β K i =
      gramModeSpatialMean G M R β K i + gramModeDegMean G M R β K i / β := by
    rw [hray_eq i, hsplit hi]
  have hdeg_tf := gramModeDegMean_le_truncationFree G M R hβ.le hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdeg_div : gramModeDegMean G M R β K i / β ≤
      (2 * (d : ℝ) + 1) *
        (((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ)) / Real.log 2) +
        (1 / (β * Real.log 2)) * Real.log (gramTopEig G M R β K / gramEig G M R β K i) := by
    calc gramModeDegMean G M R β K i / β
        ≤ ((β * (2 * (d : ℝ) + 1) *
            ((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ)) +
            Real.log (gramTopEig G M R β K / gramEig G M R β K i)) / Real.log 2) / β :=
          div_le_div_of_nonneg_right hdeg_tf hβ.le
      _ = (2 * (d : ℝ) + 1) *
            (((Fintype.card (Plaquette3D M) : ℝ) + 2 * (Fintype.card (Link3D M) : ℝ)) /
              Real.log 2) +
            (1 / (β * Real.log 2)) *
              Real.log (gramTopEig G M R β K / gramEig G M R β K i) := by
          field_simp [hβ.ne', hlog2_pos.ne']
  have hsp_i := (hsp_bnds hi).2
  unfold gramAffineVolConst
  linarith [hi_val, h0_nn, hdeg_div, hsp_i]

/-- **`GSGA2b` (`gramSlice_degZero_and_su2_su3_affine_beds`).**
    Degenerate `K = 0` vanishing bed (`gramRayleighDiag = 0` at every `0 < β`) and unconditional
    `SU(2)` and `SU(3)` instantiations of `one_le_gramTopEig` and
    `gramSlice_global_affine_oneSidedRate`. -/
theorem gramSlice_degZero_and_su2_su3_affine_beds
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {β : ℝ} (hβ : 0 < β) (K : ℕ) :
    (∀ i : SliceMode M 2 0,
      gramRayleighDiag SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β 0 i = 0) ∧
    1 ≤ gramTopEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K ∧
    1 ≤ gramTopEig (SUNGroup 3) M
      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.rep β K ∧
    (∀ {i i₀ : SliceMode M 2 K},
      0 < gramEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K i →
      gramEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K i₀ =
        gramTopEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K →
      gramRayleighDiag SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K i /
          gramEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K i -
        gramRayleighDiag SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K i₀ /
          gramTopEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K ≤
        gramAffineVolConst M 2 +
          (1 / (β * Real.log 2)) *
            Real.log (gramTopEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K /
              gramEig SU2Group M su2IsCompactConnectedSimpleLieGroup.carrier.rep β K i)) := by
  let R₂ : ContUnitaryRep SU2Group 2 := su2IsCompactConnectedSimpleLieGroup.carrier.rep
  let R₃ := (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.rep
  refine ⟨fun i ↦ ?_, one_le_gramTopEig SU2Group M R₂ hβ.le K,
    one_le_gramTopEig (SUNGroup 3) M R₃ hβ.le K,
    (gramSlice_global_affine_oneSidedRate SU2Group M R₂ hβ K).2⟩
  have hderiv0 : gramSliceDeriv SU2Group M R₂ β (K := 0) = 0 := by
    ext Γ Δ
    have hconst : (fun b : ℝ ↦ gramSlice SU2Group M R₂ b (K := 0) Γ Δ) = fun _ ↦ 1 := by
      funext b
      have hw0 : ∀ g : SU2Group, wPoly SU2Group R₂ b 0 g = 1 := fun g ↦ by simp [wPoly]
      have hsp0 : ∀ W : Link3D M → SU2Group, halfSpat3D SU2Group R₂ b 0 W = 1 := fun W ↦ by
        simp [halfSpat3D, spatWeight3D, hw0]
      have hpm0 : ∀ (γ : PolyMode 2 0) (g : SU2Group), polyModeFn SU2Group R₂ b γ g = 1 := by
        intro γ g
        have hd0 : γ.deg.1 = 0 := Nat.lt_one_iff.mp γ.deg.2
        rcases γ with ⟨⟨n, hn⟩, modes⟩
        dsimp only at hd0
        subst hd0
        simp [polyModeFn]
      have hraw0 : ∀ (Ξ : SliceMode M 2 0) (W : Link3D M → SU2Group),
          rawSliceFeat SU2Group R₂ b Ξ W = 1 := fun Ξ W ↦ by
        simp [rawSliceFeat, hsp0, hpm0]
      have havg0 : ∀ (Ξ : SliceMode M 2 0) (V : Link3D M → SU2Group),
          avgSliceFeat SU2Group R₂ b Ξ V = 1 := fun Ξ V ↦ by
        unfold avgSliceFeat
        simp_rw [hraw0]
        simp
      unfold gramSlice
      simp_rw [havg0]
      simp
    have hd1 := (hasDerivAt_gramSlice_entry SU2Group M R₂ (K := 0) hβ).2 Γ Δ
    rw [hconst] at hd1
    exact hd1.unique (hasDerivAt_const β (1 : ℝ))
  have hray_zero : ∀ (hA : (gramSlice SU2Group M R₂ β (K := 0)).IsHermitian),
      @rayleighDiag ℝ _ (SliceMode M 2 0) inferInstance (Classical.decEq _)
        (gramSlice SU2Group M R₂ β (K := 0)) hA (0 : Matrix (SliceMode M 2 0) (SliceMode M 2 0) ℝ)
        i = 0 := fun _ ↦ by
    unfold rayleighDiag
    rw [Matrix.mul_zero, Matrix.zero_mul]
    rfl
  unfold gramRayleighDiag
  change @rayleighDiag ℝ _ (SliceMode M 2 0) inferInstance (Classical.decEq _)
    (gramSlice SU2Group M R₂ β (K := 0)) (gramSlice_isHermitian SU2Group M R₂ β (K := 0))
    (gramSliceDeriv SU2Group M R₂ β (K := 0)) i = 0
  rw [hderiv0]
  exact hray_zero (gramSlice_isHermitian SU2Group M R₂ β (K := 0))

/-! ## Section 3 (`GSGA3`): Unconditional Half-Time Filter Above `4 * log(N + 2) / N` & `S2` -/

/-- Vanishing infrared spectral-gap cutoff `4 * log(N + 2) / N` on `(4N) ^ 3` spatial slices. -/
def irGapCutoff4D (N : ℕ) : ℝ :=
  4 * Real.log ((N : ℝ) + 2) / (N : ℝ)

lemma irGapCutoff4D_pos {N : ℕ} (hN : 0 < N) : 0 < irGapCutoff4D N := by
  unfold irGapCutoff4D
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  exact div_pos (mul_pos (by norm_num) hlog_pos) hN_pos

/-- Universal `(N, K, β)`-free rate shift `768 * (1 + 3 / log 2) * (2d + 1)` absorbing the entire
    excited spectrum at or above `irGapCutoff4D N`. -/
def gramHighModeShiftConst (d : ℕ) : ℝ :=
  768 * (1 + 3 / Real.log 2) * (2 * (d : ℝ) + 1)

lemma gramHighModeShiftConst_pos (d : ℕ) : 0 < gramHighModeShiftConst d := by
  unfold gramHighModeShiftConst
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

private lemma card_plaquette3D_and_link3D_slice4 (N : ℕ) [NeZero N] :
    Fintype.card (Link3D (slice4 N)) = 192 * N ^ 3 ∧
    Fintype.card (Plaquette3D (slice4 N)) = 192 * N ^ 3 := by
  have hsite : Fintype.card (Site3D (slice4 N)) = 64 * N ^ 3 := by
    have : NeZero (4 * N) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne N)⟩
    change Fintype.card (Fin 3 → ZMod (4 * N)) = 64 * N ^ 3
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  have hpair3 : Fintype.card { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } = 3 := by decide
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_prod, hsite, Fintype.card_fin]
    ring
  · rw [Fintype.card_prod, hsite, hpair3]
    ring

private lemma four_mul_gramAffineVolConst_slice4_eq (N : ℕ) [NeZero N] (d : ℕ) :
    4 * (N : ℝ) * gramAffineVolConst (slice4 N) d =
      gramHighModeShiftConst d * (N : ℝ) ^ 4 := by
  obtain ⟨hlk, hpl⟩ := card_plaquette3D_and_link3D_slice4 N
  unfold gramAffineVolConst gramHighModeShiftConst
  rw [hlk, hpl]
  push_cast
  ring

/-- Infrared-window one-sided Rayleigh rate predicate: asks the one-sided rate `≤ γ * log(λ_0/λ_i)`
    **exclusively** on excited modes below `E_cut` (`log(gramTopEig / gramEig i) < E_cut`). -/
def GramSliceLowWindowOneSidedRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (E_cut γ : ℝ) : Prop :=
  ∃ i₀ : SliceMode M d K,
    gramEig G M R β K i₀ = gramTopEig G M R β K ∧
    ∀ i ∈ gramExcitedPosModes G M R β K i₀,
      Real.log (gramTopEig G M R β K / gramEig G M R β K i) < E_cut →
      gramRayleighDiag G M R β K i / gramEig G M R β K i -
        gramRayleighDiag G M R β K i₀ / gramTopEig G M R β K ≤
          γ * Real.log (gramTopEig G M R β K / gramEig G M R β K i)

theorem gramSliceLowWindowOneSidedRates_of_oneSided (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (E_cut : ℝ) {γ : ℝ} (h : GramSliceOneSidedRates G M R β K γ) :
    GramSliceLowWindowOneSidedRates G M R β K E_cut γ := by
  obtain ⟨i₀, htop, hdn⟩ := h
  exact ⟨i₀, htop, fun i hi _ ↦ hdn i hi⟩

private lemma polyPartition4D_eq_gramSlice_trace_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n] [hdec : DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R (K := K) hb0 m M

/-- **`GSGA3a` (`gramDefectDeriv_le_of_lowWindowOneSided`).**
    Unconditional elimination of all excited modes at or above `irGapCutoff4D N`: whenever the
    full-time defect `polyAxis0Defect ... (2 * N) (slice4 N)` is at most `log 2` and the half-time
    defect `polyAxis0Defect ... N (slice4 N)` is at most `1 / 2`, `GramSliceLowWindowOneSidedRates`
    below `irGapCutoff4D N` bounds `gramDefectDeriv` over the **entire** Hilbert space (`K : ℕ`) by
    `2 * (max γ (1 / (β * log 2)) + gramHighModeShiftConst d)` times
    `polyAxis0Defect ... N (slice4 N)`. -/
theorem gramDefectDeriv_le_of_lowWindowOneSided (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (K N : ℕ)
    [NeZero N] [NeZero (2 * N)]
    {i₀ : SliceMode (slice4 N) d K}
    (hi₀ : gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hD2 : polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ Real.log 2)
    (hD1 : polyAxis0Defect G R β K N (slice4 N) ≤ 1 / 2)
    (hlow : GramSliceLowWindowOneSidedRates G (slice4 N) R β K (irGapCutoff4D N) γ) :
    gramDefectDeriv G (slice4 N) R β K N i₀ ≤
      2 * (max γ (1 / (β * Real.log 2)) + gramHighModeShiftConst d) *
        polyAxis0Defect G R β K N (slice4 N) := by
  let hdec : DecidableEq (SliceMode (slice4 N) d K) := Classical.decEq _
  have hN_pos : 0 < N := NeZero.pos N
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h2NR_ne : (2 * (N : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hNR_pos.ne'
  obtain ⟨j₀, hj₀_top, hlow_dn⟩ := hlow
  have heq_ij : gramDefectDeriv G (slice4 N) R β K N i₀ =
      gramDefectDeriv G (slice4 N) R β K N j₀ :=
    (gramSlice_hasDerivAt_polyAxis0Defect G (slice4 N) R hβ K N hi₀).1.unique
      (gramSlice_hasDerivAt_polyAxis0Defect G (slice4 N) R hβ K N hj₀_top).1
  rw [heq_ij]
  set hT := gramSlice_isHermitian G (slice4 N) R β (K := K)
  have htop_pos : 0 < gramTopEig G (slice4 N) R β K :=
    gramTopEig_pos G R hβ.le (slice4 N) K
  have hj₀_pos : 0 < hT.eigenvalues j₀ := by
    change 0 < gramEig G (slice4 N) R β K j₀
    rwa [hj₀_top]
  have hnn : ∀ i : SliceMode (slice4 N) d K, 0 ≤ hT.eigenvalues i :=
    fun i ↦ gramEig_nonneg G (slice4 N) R β K i
  have hj₀_max : ∀ i : SliceMode (slice4 N) d K, hT.eigenvalues i ≤ hT.eigenvalues j₀ := by
    intro i
    change gramEig G (slice4 N) R β K i ≤ gramEig G (slice4 N) R β K j₀
    rw [hj₀_top]
    exact gramEig_le_top G (slice4 N) R β K i
  have hentry := (hasDerivAt_gramSlice_entry G (slice4 N) R (K := K) hβ).2
  obtain ⟨-, -, hdef_N, hdef_2N, -⟩ :=
    @hasDerivAt_log_trace_pow_and_vacuum_cancel ℝ _ (SliceMode (slice4 N) d K)
      inferInstance hdec (fun b ↦ gramSlice G (slice4 N) R b (K := K))
      (gramSliceDeriv G (slice4 N) R β (K := K)) β hentry hT hnn j₀ hj₀_pos N hN1
  have htr_eq :
      polyAxis0Defect G R β K N (slice4 N) =
        @tracePowDefect ℝ _ (SliceMode (slice4 N) d K) inferInstance hdec
          (gramSlice G (slice4 N) R β (K := K)) N ∧
      polyAxis0Defect G R β K (2 * N) (slice4 N) =
        @tracePowDefect ℝ _ (SliceMode (slice4 N) d K) inferInstance hdec
          (gramSlice G (slice4 N) R β (K := K)) (2 * N) := by
    have : NeZero (2 * (2 * N)) := ⟨by omega⟩
    have hpN := polyPartition4D_eq_gramSlice_trace_pow (M := slice4 N) (K := K) R hβ.le N
      (hdec := hdec)
    have hp2N := polyPartition4D_eq_gramSlice_trace_pow (M := slice4 N) (K := K) R hβ.le (2 * N)
      (hdec := hdec)
    have hp4N := polyPartition4D_eq_gramSlice_trace_pow (M := slice4 N) (K := K) R hβ.le
      (2 * (2 * N)) (hdec := hdec)
    refine ⟨?_, ?_⟩
    · unfold polyAxis0Defect tracePowDefect
      rw [hpN, hp2N, RCLike.re_to_real, RCLike.re_to_real]
    · unfold polyAxis0Defect tracePowDefect
      rw [hp2N, hp4N, RCLike.re_to_real, RCLike.re_to_real]
  set E := @excitedPosModes ℝ _ (SliceMode (slice4 N) d K) inferInstance hdec
    (gramSlice G (slice4 N) R β (K := K)) hT j₀
  set q : SliceMode (slice4 N) d K → ℝ := fun i ↦ hT.eigenvalues i / hT.eigenvalues j₀
  set δ : SliceMode (slice4 N) d K → ℝ := fun i ↦
    @rayleighDiag ℝ _ (SliceMode (slice4 N) d K) inferInstance hdec _ hT
        (gramSliceDeriv G (slice4 N) R β (K := K)) i / hT.eigenvalues i -
      @rayleighDiag ℝ _ (SliceMode (slice4 N) d K) inferInstance hdec _ hT
        (gramSliceDeriv G (slice4 N) R β (K := K)) j₀ / hT.eigenvalues j₀
  have hq0 : ∀ i ∈ E, 0 < q i := fun i hi ↦ div_pos (Finset.mem_filter.mp hi).2 hj₀_pos
  have hq1 : ∀ i ∈ E, q i ≤ 1 := fun i _ ↦ (div_le_one hj₀_pos).mpr (hj₀_max i)
  set S₁ : ℝ := @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ N
  set S₂ : ℝ := @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (2 * N)
  set S₄ : ℝ := @excitedNormSum ℝ _ _ inferInstance hdec _ hT j₀ (4 * N)
  have hS₁nn : 0 ≤ S₁ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le N
  have hS₂nn : 0 ≤ S₂ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le (2 * N)
  have hS₄nn : 0 ≤ S₄ := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi).le (4 * N)
  have hS₄_le_S₂ : S₄ ≤ S₂ :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (hq0 i hi).le (hq1 i hi) (by omega)
  have hS₂_le_S₁ : S₂ ≤ S₁ :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one (hq0 i hi).le (hq1 i hi) (by omega)
  have hS₂_le1 : S₂ ≤ 1 := by
    have h1 : Real.log (1 + S₄) ≤ Real.log (1 + S₂) :=
      Real.log_le_log (by linarith) (by linarith)
    have hD2' : 2 * Real.log (1 + S₂) - Real.log (1 + S₄) ≤ Real.log 2 := by
      rw [← hdef_2N, ← htr_eq.2]; exact hD2
    have h2 : Real.log (1 + S₂) ≤ Real.log 2 := by linarith
    have h3 := (Real.log_le_log_iff (by linarith) two_pos).mp h2
    linarith
  -- Also `S₁ ≤ 2 * polyAxis0Defect ... N (slice4 N)` from `hD1 ≤ 1 / 2`
  have hDN_eq : polyAxis0Defect G R β K N (slice4 N) =
      2 * Real.log (1 + S₁) - Real.log (1 + S₂) := by
    rw [htr_eq.1, hdef_N]
  have hDN_nn : 0 ≤ polyAxis0Defect G R β K N (slice4 N) := by
    have h1 : Real.log (1 + S₂) ≤ Real.log (1 + S₁) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : 0 ≤ Real.log (1 + S₁) := Real.log_nonneg (by linarith)
    linarith [hDN_eq]
  have hS₁_le_2D : S₁ ≤ 2 * polyAxis0Defect G R β K N (slice4 N) := by
    have hlog_le : Real.log (1 + S₁) ≤ polyAxis0Defect G R β K N (slice4 N) := by
      have h1 : Real.log (1 + S₂) ≤ Real.log (1 + S₁) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith [hDN_eq]
    have h1S : 1 + S₁ ≤ Real.exp (polyAxis0Defect G R β K N (slice4 N)) := by
      calc 1 + S₁ = Real.exp (Real.log (1 + S₁)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (polyAxis0Defect G R β K N (slice4 N)) := Real.exp_le_exp.mpr hlog_le
    have hexp2 := exp_sub_one_le_two_mul_of_le_half hDN_nn hD1
    linarith
  -- Weight nonnegativity `0 ≤ w i ≤ (q i)^(2N) / (1 + S₂)` for all `i ∈ E`
  have h1S₂ : 0 < 1 + S₂ := by linarith
  have h1S₄ : 0 < 1 + S₄ := by linarith
  have hsq4 : ∀ i, (q i) ^ (4 * N) = ((q i) ^ (2 * N)) ^ 2 := fun _ ↦ by ring
  have hS₄_eq : S₄ = ∑ i ∈ E, ((q i) ^ (2 * N)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ hsq4 i
  have hc0 : ∀ i ∈ E,
      0 ≤ (q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄) := fun i hi ↦ by
    rw [hsq4 i]
    have hu : 0 < (q i) ^ (2 * N) := pow_pos (hq0 i hi) _
    have hS₄ge : ((q i) ^ (2 * N)) ^ 2 ≤ S₄ := by
      rw [hS₄_eq]
      exact Finset.single_le_sum (f := fun j ↦ ((q j) ^ (2 * N)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hi
    have hkey : (q i) ^ (2 * N) * (1 + S₂) ≤ 1 + S₄ := by
      nlinarith [sq_nonneg (1 - (q i) ^ (2 * N)), hS₄ge,
        mul_nonneg hu.le (sub_nonneg.mpr hS₂_le1)]
    rw [sub_nonneg, div_le_div_iff₀ h1S₄ h1S₂]
    nlinarith [mul_le_mul_of_nonneg_left hkey hu.le]
  set γ_eff : ℝ := max γ (1 / (β * Real.log 2))
  have hγ_eff_nn : 0 ≤ γ_eff := le_trans hγ (le_max_left _ _)
  -- Unified per-mode bound across BOTH low and high modes
  have hper_mode : ∀ i ∈ E,
      4 * (N : ℝ) * (((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) * δ i) ≤
        4 * (N : ℝ) * (((q i) ^ (2 * N) / (1 + S₂)) * (γ_eff * Real.log (1 / q i))) +
          gramHighModeShiftConst d * (q i) ^ N := by
    intro i hi
    have hwi_nn := hc0 i hi
    have hwi_le_div : (q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄) ≤
        (q i) ^ (2 * N) / (1 + S₂) :=
      sub_le_self _ (div_nonneg (pow_nonneg (hq0 i hi).le _) h1S₄.le)
    have hwi_le_q2 : (q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄) ≤
        (q i) ^ (2 * N) :=
      hwi_le_div.trans (div_le_self (pow_nonneg (hq0 i hi).le _) (by linarith))
    have hlog_nn : 0 ≤ Real.log (1 / q i) :=
      Real.log_nonneg ((one_le_div (hq0 i hi)).mpr (hq1 i hi))
    have hlog_eq : Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) =
        Real.log (1 / q i) := by
      dsimp only [q]
      rw [one_div_div]
      change Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) =
        Real.log (gramEig G (slice4 N) R β K j₀ / gramEig G (slice4 N) R β K i)
      rw [hj₀_top]
    have hδ_eq : δ i =
        gramRayleighDiag G (slice4 N) R β K i / gramEig G (slice4 N) R β K i -
          gramRayleighDiag G (slice4 N) R β K j₀ / gramTopEig G (slice4 N) R β K := by
      dsimp only [δ]
      change gramRayleighDiag G (slice4 N) R β K i / gramEig G (slice4 N) R β K i -
          gramRayleighDiag G (slice4 N) R β K j₀ / gramEig G (slice4 N) R β K j₀ = _
      rw [hj₀_top]
    have hextra_nn : 0 ≤ gramHighModeShiftConst d * (q i) ^ N :=
      mul_nonneg (gramHighModeShiftConst_pos d).le (pow_nonneg (hq0 i hi).le N)
    by_cases hlt : Real.log (gramTopEig G (slice4 N) R β K / gramEig G (slice4 N) R β K i) <
        irGapCutoff4D N
    · have h1 : δ i ≤ γ_eff * Real.log (1 / q i) := by
        rw [hδ_eq, ← hlog_eq]
        exact (hlow_dn i hi hlt).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by rwa [hlog_eq]))
      have h2 : ((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) * δ i ≤
          ((q i) ^ (2 * N) / (1 + S₂)) * (γ_eff * Real.log (1 / q i)) :=
        (mul_le_mul_of_nonneg_left h1 hwi_nn).trans
          (mul_le_mul_of_nonneg_right hwi_le_div (mul_nonneg hγ_eff_nn hlog_nn))
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (N : ℝ))
      linarith
    · have hge : irGapCutoff4D N ≤ Real.log (1 / q i) := by
        rw [← hlog_eq]; exact not_lt.mp hlt
      have hpos_i : 0 < gramEig G (slice4 N) R β K i := (Finset.mem_filter.mp hi).2
      have h1 : δ i ≤ gramAffineVolConst (slice4 N) d + γ_eff * Real.log (1 / q i) := by
        rw [hδ_eq]
        have ha := (gramSlice_global_affine_oneSidedRate G (slice4 N) R hβ K).2 hpos_i hj₀_top
        rw [hlog_eq] at ha
        have hmax : (1 / (β * Real.log 2)) * Real.log (1 / q i) ≤ γ_eff * Real.log (1 / q i) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn
        linarith
      -- Exponential decay `(q i)^N * (N + 2)^4 ≤ 1` from `irGapCutoff4D N ≤ log(1 / q i)`
      have hqN_decay : (q i) ^ N * ((N : ℝ) + 2) ^ 4 ≤ 1 := by
        unfold irGapCutoff4D at hge
        have hmulN := (div_le_iff₀ hNR_pos).mp hge
        have hlhs_log : 4 * Real.log ((N : ℝ) + 2) = Real.log (((N : ℝ) + 2) ^ 4) := by
          rw [Real.log_pow]; norm_num
        have hrhs_log : Real.log (1 / q i) * (N : ℝ) = Real.log (1 / (q i) ^ N) := by
          rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_pow]
          ring
        rw [hlhs_log, hrhs_log] at hmulN
        have hle_inv := (Real.log_le_log_iff (by positivity)
          (one_div_pos.mpr (pow_pos (hq0 i hi) N))).mp hmulN
        have hm := (le_div_iff₀ (pow_pos (hq0 i hi) N)).mp hle_inv
        linarith
      have hvol_term :
          4 * (N : ℝ) * ((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) *
            gramAffineVolConst (slice4 N) d ≤
          gramHighModeShiftConst d * (q i) ^ N := by
        have hw1 : ((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) *
            gramAffineVolConst (slice4 N) d ≤
            (q i) ^ (2 * N) * gramAffineVolConst (slice4 N) d :=
          mul_le_mul_of_nonneg_right hwi_le_q2 (gramAffineVolConst_nonneg _ _)
        have hw2 := mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ 4 * (N : ℝ))
        have heq_v : 4 * (N : ℝ) * ((q i) ^ (2 * N) * gramAffineVolConst (slice4 N) d) =
            (4 * (N : ℝ) * gramAffineVolConst (slice4 N) d) * ((q i) ^ N * (q i) ^ N) := by
          have hp2 : (q i) ^ (2 * N) = (q i) ^ N * (q i) ^ N := by ring
          rw [hp2]; ring
        rw [heq_v, four_mul_gramAffineVolConst_slice4_eq N d] at hw2
        have hN4_le : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 2) ^ 4 :=
          pow_le_pow_left₀ hNR_pos.le (by linarith) 4
        have hstep1 : gramHighModeShiftConst d * (N : ℝ) ^ 4 * ((q i) ^ N * (q i) ^ N) ≤
            gramHighModeShiftConst d * (((N : ℝ) + 2) ^ 4 * (q i) ^ N) * (q i) ^ N := by
          have hnn_r : 0 ≤ (q i) ^ N * (q i) ^ N := mul_nonneg (pow_nonneg (hq0 i hi).le N)
            (pow_nonneg (hq0 i hi).le N)
          calc gramHighModeShiftConst d * (N : ℝ) ^ 4 * ((q i) ^ N * (q i) ^ N)
              ≤ gramHighModeShiftConst d * ((N : ℝ) + 2) ^ 4 * ((q i) ^ N * (q i) ^ N) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hN4_le (gramHighModeShiftConst_pos d).le) hnn_r
            _ = gramHighModeShiftConst d * (((N : ℝ) + 2) ^ 4 * (q i) ^ N) * (q i) ^ N := by
                ring
        have hstep2 : gramHighModeShiftConst d * (((N : ℝ) + 2) ^ 4 * (q i) ^ N) * (q i) ^ N ≤
            gramHighModeShiftConst d * 1 * (q i) ^ N := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hq0 i hi).le N)
          refine mul_le_mul_of_nonneg_left ?_ (gramHighModeShiftConst_pos d).le
          linarith [hqN_decay]
        have hmul_assoc : 4 * (N : ℝ) *
            ((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) *
            gramAffineVolConst (slice4 N) d =
            4 * (N : ℝ) * (((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) *
              gramAffineVolConst (slice4 N) d) := by ring
        rw [hmul_assoc]
        exact (hw2.trans hstep1).trans (by simpa only [mul_one] using hstep2)
      have hgap_term :
          4 * (N : ℝ) * ((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) *
            (γ_eff * Real.log (1 / q i)) ≤
          4 * (N : ℝ) * (((q i) ^ (2 * N) / (1 + S₂)) * (γ_eff * Real.log (1 / q i))) := by
        have hm := mul_le_mul_of_nonneg_right hwi_le_div (mul_nonneg hγ_eff_nn hlog_nn)
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * (N : ℝ))
        linarith
      have hcomb := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by positivity : 0 ≤ 4 * (N : ℝ)) hwi_nn)
      linarith
  -- Sum over `E` and combine Rényi-1/2 with `S₁ ≤ 2 * D_N`
  have hderiv_form :
      gramDefectDeriv G (slice4 N) R β K N j₀ =
        ∑ i ∈ E, 4 * (N : ℝ) *
          (((q i) ^ (2 * N) / (1 + S₂) - (q i) ^ (4 * N) / (1 + S₄)) * δ i) := by
    unfold gramDefectDeriv rayleighDefectDeriv
    dsimp only [E, q, δ, S₂, S₄]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_le := Finset.sum_le_sum hper_mode
  rw [Finset.sum_add_distrib] at hsum_le
  -- Bound the first sum via `renyiHalf_weighted_log_le`
  have hkl := (renyiHalf_weighted_log_le E (fun i ↦ (q i) ^ N)
    (fun i hi ↦ pow_pos (hq0 i hi) N)).2
  have hhalf_sq : ∀ i, ((q i) ^ N) ^ 2 = (q i) ^ (2 * N) := fun _ ↦ by ring
  have hS₂_rw : (∑ i ∈ E, ((q i) ^ N) ^ 2) = S₂ :=
    Finset.sum_congr rfl fun i _ ↦ hhalf_sq i
  rw [hS₂_rw] at hkl
  have hfirst_sum :
      (∑ i ∈ E, 4 * (N : ℝ) * (((q i) ^ (2 * N) / (1 + S₂)) * (γ_eff * Real.log (1 / q i)))) ≤
        2 * γ_eff * polyAxis0Defect G R β K N (slice4 N) := by
    have hent : (∑ i ∈ E, 4 * (N : ℝ) *
        (((q i) ^ (2 * N) / (1 + S₂)) * (γ_eff * Real.log (1 / q i)))) =
        (2 * γ_eff / (1 + S₂)) * ∑ i ∈ E, ((q i) ^ N) ^ 2 * Real.log (1 / ((q i) ^ N) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlog : Real.log (1 / ((q i) ^ N) ^ 2) = 2 * (N : ℝ) * Real.log (1 / q i) := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [hlog, hhalf_sq i]
      field_simp [h1S₂.ne', hNR_pos.ne']
      ring
    rw [hent]
    have hcoef_nn : 0 ≤ 2 * γ_eff / (1 + S₂) := div_nonneg (by positivity) h1S₂.le
    calc (2 * γ_eff / (1 + S₂)) * ∑ i ∈ E, ((q i) ^ N) ^ 2 * Real.log (1 / ((q i) ^ N) ^ 2)
        ≤ (2 * γ_eff / (1 + S₂)) * ((1 + S₂) * (2 * Real.log (1 + S₁) - Real.log (1 + S₂))) :=
          mul_le_mul_of_nonneg_left hkl hcoef_nn
      _ = 2 * γ_eff * polyAxis0Defect G R β K N (slice4 N) := by
          rw [hDN_eq]
          field_simp [h1S₂.ne']
  have hsecond_sum :
      (∑ i ∈ E, gramHighModeShiftConst d * (q i) ^ N) ≤
        2 * gramHighModeShiftConst d * polyAxis0Defect G R β K N (slice4 N) := by
    rw [← Finset.mul_sum]
    have heq_S₁ : (∑ i ∈ E, (q i) ^ N) = S₁ := rfl
    rw [heq_S₁]
    have hm := mul_le_mul_of_nonneg_left hS₁_le_2D (gramHighModeShiftConst_pos d).le
    linarith
  have hdistrib :
      2 * (γ_eff + gramHighModeShiftConst d) * polyAxis0Defect G R β K N (slice4 N) =
        2 * γ_eff * polyAxis0Defect G R β K N (slice4 N) +
          2 * gramHighModeShiftConst d * polyAxis0Defect G R β K N (slice4 N) := by
    ring
  rw [hderiv_form, hdistrib]
  exact hsum_le.trans (add_le_add hfirst_sum hsecond_sum)

/-- Low-window stretch predicate at side `N`: asks only `polyAxis0Defect ... N ≤ 1 / 2`,
    `2 * (max γ (1 / (b * log 2)) + gramHighModeShiftConst d) * polyAxis0Defect ... N ≤ S_max`,
    and `GramSliceLowWindowOneSidedRates` below `irGapCutoff4D N`. -/
def LowWindowStretchOn (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (N : ℕ) (β₀ β₁ γ S_max : ℝ) : Prop :=
  ∀ [NeZero N],
    haveI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        polyAxis0Defect G R b K N (slice4 N) ≤ 1 / 2 ∧
        2 * (max γ (1 / (b * Real.log 2)) + gramHighModeShiftConst d) *
          polyAxis0Defect G R b K N (slice4 N) ≤ S_max ∧
        GramSliceLowWindowOneSidedRates G (slice4 N) R b K (irGapCutoff4D N) γ

/-- **`GSGA3b` (`swapDefect4D_step_of_eventually_lowWindowOneSided`).**
    Interval coupling step on `swapDefect4D ... (2 * N)` from `LowWindowStretchOn` alone. -/
theorem swapDefect4D_step_of_eventually_lowWindowOneSided (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ β₁ γ S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (hγ : 0 ≤ γ) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 1 / 1950) (N : ℕ) [NeZero N]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 80)
    (hsub : LowWindowStretchOn G R N β₀ β₁ γ S_max) :
    swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 75 := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  obtain ⟨hdbl₀, -, -⟩ := kernel_box_facts G R hβ₀.le N
  rw [hdbl₀] at hA₀
  have h0_ev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β₀ K (2 * N) (slice4 N) ≤ 1 / 78 :=
    (tendsto_polyAxis0Defect G R hβ₀.le (2 * N) (slice4 N)).eventually
      (Iic_mem_nhds (lt_of_le_of_lt hA₀ (by norm_num)))
  have hlog2 : (1 / 75 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num : (1 / 75 : ℝ) ≤ 0.6931471803) Real.log_two_gt_d9.le
  unfold LowWindowStretchOn at hsub
  have hev_end : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R β₁ K (2 * N) (slice4 N) ≤ 1 / 75 := by
    filter_upwards [h0_ev, hsub] with K h0K hsubK
    set i₀_of : ℝ → SliceMode (slice4 N) d K := fun b ↦
      Classical.choose (exists_gramEig_eq_top G (slice4 N) R b K)
    have hi₀_of : ∀ b : ℝ,
        gramEig G (slice4 N) R b K (i₀_of b) = gramTopEig G (slice4 N) R b K := fun b ↦
      Classical.choose_spec (exists_gramEig_eq_top G (slice4 N) R b K)
    have hstretch := sublevel_stretch_Icc hS hβ (by norm_num : (1 / 78 : ℝ) ≤ 1 / 75)
      (le_trans hstep (by norm_num))
      (f := fun b ↦ polyAxis0Defect G R b K (2 * N) (slice4 N))
      (f' := fun b ↦ gramDefectDeriv G (slice4 N) R b K N (i₀_of b))
      (fun b hb ↦ (gramSlice_hasDerivAt_polyAxis0Defect G (slice4 N) R
        (lt_of_lt_of_le hβ₀ hb.1) K N (hi₀_of b)).1)
      h0K
      (fun b hb hfb ↦ by
        have hb_pos : 0 < b := lt_of_lt_of_le hβ₀ hb.1
        obtain ⟨hD1, hbud, hlw⟩ := hsubK b hb hfb
        exact (gramDefectDeriv_le_of_lowWindowOneSided G R hb_pos K N (hi₀_of b) hγ
          (le_trans hfb hlog2) hD1 hlw).trans hbud)
    exact hstretch β₁ ⟨hβ, le_rfl⟩
  have hexact : exactAxis0Defect G R β₁ (2 * N) (slice4 N) ≤ 1 / 75 :=
    le_of_tendsto (tendsto_polyAxis0Defect G R (lt_of_lt_of_le hβ₀ hβ).le (2 * N) (slice4 N))
      hev_end
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R (lt_of_lt_of_le hβ₀ hβ).le N
  rwa [hdbl]

/-- Low-window form of `OneSidedRatesAtLastColdHyp`: asks one-sided rates exclusively on infrared
    modes below `irGapCutoff4D (2 ^ k * M) = 4 * log(2 ^ k * M + 2) / (2 ^ k * M)`. -/
def LowWindowOneSidedRatesAtLastColdHyp (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) : Prop :=
  ∀ {B : ℝ}, 0 < B →
    ∃ γ S_max δ : ℝ, 0 ≤ γ ∧ 0 < S_max ∧ 0 < δ ∧ S_max * δ ≤ 1 / 1950 ∧
      ∃ᶠ k : ℕ in atTop,
        B ≤ lastColdOf G L (2 ^ k * (2 * M)) ∨
          LowWindowStretchOn G L.carrier.rep (2 ^ k * M)
            (lastColdOf G L (2 ^ k * (2 * M))) (lastColdOf G L (2 ^ k * (2 * M)) + δ)
            γ S_max

/-- **`GSGA3c` (`unboundedCold_iff_lowWindowOneSidedRates_at_lastCold`).**
    Exact equivalence `(UNB) ↔ LowWindowOneSidedRatesAtLastColdHyp`: eliminates all excited modes
    above `4 * log(2 ^ k * M + 2) / (2 ^ k * M)` from `(UNB)`. -/
theorem unboundedCold_iff_lowWindowOneSidedRates_at_lastCold (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      LowWindowOneSidedRatesAtLastColdHyp G L M := by
  refine ⟨fun hunb ↦ ?_, fun hlow ↦ ?_⟩
  · intro B _
    have htend : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * (2 * M))) atTop atTop := by
      have h2_ge : ∀ k : ℕ, k ≤ 2 ^ k * (2 * M) := fun k ↦
        (Nat.le_of_lt Nat.lt_two_pow_self).trans
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos hM))
      exact ((unboundedCold_iff_tendsto_lastColdOf G L).mp hunb).comp
        (tendsto_atTop_mono h2_ge tendsto_id)
    exact ⟨0, 1, 1 / 1950, le_rfl, one_pos, by norm_num, by norm_num,
      ((tendsto_atTop.mp htend B).mono fun k hk ↦ Or.inl hk).frequently⟩
  · refine (unboundedCold_iff_frequent_compact_ceiling_step G L (Nat.mul_pos two_pos hM)).mpr
      fun {B} hB ↦ ?_
    obtain ⟨γ, S_max, δ, hγ, hS, hδ, hSδ, hfreq⟩ := hlow hB
    refine ⟨δ, hδ, hfreq.mono fun k hk ↦ ?_⟩
    rcases hk with hk | hk
    · exact Or.inl hk
    · refine Or.inr ?_
      have hN : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
      have hNN : 0 < 2 ^ k * (2 * M) :=
        Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos hM)
      have : NeZero (2 ^ k * M) := ⟨hN.ne'⟩
      have hside : 2 ^ k * (2 * M) = 2 * (2 ^ k * M) := by ring
      have hpos : 0 < lastColdOf G L (2 ^ k * (2 * M)) := lastColdOf_pos G L hNN
      have hcold : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 ^ k * (2 * M)))
          (2 ^ k * (2 * M)) ≤ 1 / 80 := lastColdOf_mem G L hNN
      generalize lastColdOf G L (2 ^ k * (2 * M)) = β₀ at hcold hk hpos ⊢
      rw [hside] at hcold ⊢
      have hlen : S_max * (β₀ + δ - β₀) ≤ 1 / 1950 := by
        have e : β₀ + δ - β₀ = δ := by ring
        rw [e]; exact hSδ
      exact swapDefect4D_step_of_eventually_lowWindowOneSided G L.carrier.rep hpos
        (le_add_of_nonneg_right hδ.le) hγ hS hlen (2 ^ k * M) hcold hk

/-- **`GSGA3d` (`oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold`).**
    Discharges both forms of `S2` (Root 958's one cold box at `uvTwoLoopEntranceThreshold` and
    Root 961's dyadic anchor `β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor`) from
    `LowWindowOneSidedRatesAtLastColdHyp`. -/
theorem oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M M₀ : ℕ} (hM : 0 < M) (hM₀ : 0 < M₀) (C_rem β_uv : ℝ)
    (hlow : LowWindowOneSidedRatesAtLastColdHyp G L M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    (∃ N₁ : ℕ, 0 < N₁ ∧ uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁) ∧
    (∃ m_anchor : ℕ, β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor) := by
  have hunb := (unboundedCold_iff_lowWindowOneSidedRates_at_lastCold G L hM).mpr hlow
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

end

end Aperanton.GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D
