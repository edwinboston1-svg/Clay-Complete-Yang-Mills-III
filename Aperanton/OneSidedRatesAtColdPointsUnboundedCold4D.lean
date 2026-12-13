/-
  Aperanton/OneSidedRatesAtColdPointsUnboundedCold4D.lean -- THE ONE-SIDED RATES ASKED ONLY AT
  COLD POINTS, WITH NO HALF-TIME BUDGET, AND (UNB) FROM ONE IMPLICATION AT EACH POINT OF THE PLANE
  OF COUPLING AND SIDE (CP1, CP2, RC1 TO RC4).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 32 (staked before the first compile of this module, commit 8326d26b12).

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  This module proves the rates on no lattice at any
  coupling.  It weakens the hypothesis that stands for (UNB).

  ON FILE BEFORE IT, never together: root 798 (`OneSidedStretchOn`) asks the rates only at the
  couplings where the truncated defect at the time `2 N` is at most `1 / 75`, and asks a bound of
  the defect at the half time beside them; roots 810 to 812 ask no bound at the half time, and ask
  the rates at EVERY coupling of a stretch.  In the proof of root 809 the rates enter at one
  place, the points where the moving defect touches its barrier, and there the moving defect is
  below `log (3/2)`.

    CP1 `pathDefect_le_start_of_rates_at_cold`: the path theorem of root 809 with the rates asked
        only at the parameters where the moving defect is below `log (3/2)`; its conclusion holds
        at every parameter of `[0, 1]`.
    CP2 `constPathDefect_le_of_cold`, `rpowDefect_le_of_cold`: for ONE matrix, a defect below
        `log (3/2)` at the real time `t ≥ 3` is no larger at every time of `[t, 2 t]`.
    RC1 `polyAxis0Defect_moving_le_of_oneSided_at_cold`: RNB1 of root 810 with the rates asked
        only at the couplings where the truncated defect at the time `2 n` is below `log (3/2)`.
    RC2 `swapDefect4D_rung_of_oneSided_rates_at_cold`, `cold_next_of_oneSided_rates_at_cold`.
    RC3 `cold_of_oneSided_rates_ladder_at_cold`: the ladder of root 812 at cold points.
    RC4 `ColdPointRatesHyp`, `unboundedCold_of_coldPointRates`: THE POINTWISE FORM.  If for every
        `j`, every bound `B`, every large truncation and every coupling `1 / (430 d) ≤ β ≤ B` at
        which the truncated defect of the slice of the side `16 * 32 ^ j` at the time
        `2 * (16 * 32 ^ j)` is below `log (3/2)`, the one-sided rates hold with the constant
        `c (j + 1)`, then (UNB).  No schedule, no stretch and no anchor are in the hypothesis.
        (REPAIRED after its first landing: the first text asked the rates down to the coupling
        zero, where they are expected to fail for every constant; page, section 32.8.)

  WHAT THIS IS NOT.  `ColdPointRatesHyp` is proved for no carrier.  It is a statement about cold
  boxes alone; it is not known to follow from (UNB).
  Technique: a comparison of a function with a barrier at their touching points (classical;
  W = 0), on the objects of roots 808 to 812.  No proof holes, no added postulates, no
  kernel-bypass evaluators.
-/
import Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
open Aperanton.KleinSandwichAndSpectralSumDerivative4D
open Aperanton.MovingTimeDefectOneSidedRatesRung4D
open Aperanton.RungFromOneSidedRatesNoBudget4D
open Aperanton.OneSidedRatesWindowNoBudgetUnboundedCold4D
open Aperanton.OneSidedRatesLadderLogOfSideUnboundedCold4D

namespace Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D

noncomputable section

/-! ## Part 1. CP1: the path theorem with the rates at cold points -/

section Path

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **CP1 (`pathDefect_le_start_of_rates_at_cold`).** Along a path of real symmetric matrices
    with non-negative eigenvalues, entrywise differentiable on `[0, 1]`, one eigenvalue positive at
    every parameter: if the one-sided rates of constant `g`, `2 g ≤ 1`, hold at every parameter
    where the defect at the moving time `N (1 + s)` is below `log (3/2)`, and the path starts
    below `log (3/2)`, then the defect at the moving time is at most its value at the start, at
    every parameter of `[0, 1]`. -/
theorem pathDefect_le_start_of_rates_at_cold {S S' : ℝ → Matrix I I ℝ}
    (hS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun x ↦ S x i j) (S' s i j) s)
    (hH : ∀ s, (S s).IsHermitian) (hpsd : ∀ s k, 0 ≤ (hH s).eigenvalues k)
    {N g : ℝ} (hN : 3 ≤ N) (hg : 2 * g ≤ 1)
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i₀ : I, 0 < (hH s).eigenvalues i₀)
    (hrates : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDefect hH N s < Real.log (3 / 2) →
      ∃ i₀ : I, 0 < (hH s).eigenvalues i₀ ∧
        (∀ l, (hH s).eigenvalues l ≤ (hH s).eigenvalues i₀) ∧
        ∀ l, l ≠ i₀ → 0 < (hH s).eigenvalues l →
          rayleighDiag (hH s) (S' s) l / (hH s).eigenvalues l -
            rayleighDiag (hH s) (S' s) i₀ / (hH s).eigenvalues i₀ ≤
            g * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l))
    (hcold0 : pathDefect hH N 0 < Real.log (3 / 2)) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDefect hH N s ≤ pathDefect hH N 0 := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (pathDefect hH N)
      (2 * (pathPowSumSlope hH (S' s) N s / pathPowSum hH N s) -
        pathPowSumSlope hH (S' s) (2 * N) s / pathPowSum hH (2 * N) s) s := by
    intro s hs
    obtain ⟨i₀, h0⟩ := hpos s hs
    have hNs : 0 ≤ N * s := mul_nonneg hN0 hs.1
    exact hasDerivAt_pathDefect (hS s hs) hH hpsd (by linarith) (by linarith) h0
  have key : ∀ ε : ℝ, 0 < ε → pathDefect hH N 0 + ε < Real.log (3 / 2) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDefect hH N s ≤ pathDefect hH N 0 + ε := by
    intro ε hε hεlt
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
        have hNx : 0 ≤ N * x := mul_nonneg hN0 hx.1
        have hεx : ε * x ≤ ε := by nlinarith [hx.2, hx.1]
        have heq' : pathDefect hH N x = pathDefect hH N 0 + ε * x := heq
        have hcoldx : pathDefect hH N x < Real.log (3 / 2) := by linarith
        obtain ⟨i₀, h0, htop, hrate⟩ := hrates x ⟨hx.1, hx.2.le⟩ hcoldx
        have htg : N * (1 + x) * g ≤ N := by
          rcases le_or_gt 0 g with hg0 | hg0
          · have h1 : N * g * (1 + x) ≤ N * g * 2 :=
              mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hN0 hg0)
            have h2 : N * (2 * g) ≤ N * 1 := mul_le_mul_of_nonneg_left hg hN0
            linarith
          · have h1 : N * (1 + x) * g ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN0 (by linarith [hx.1])) hg0.le
            linarith
        have hslope := pathDefect_slope_nonpos (S' := S' x) hH hpsd (by linarith) htg h0 htop
          hrate hcoldx.le
        linarith)
    intro s hs
    have h1 : pathDefect hH N s ≤ pathDefect hH N 0 + ε * s := h hs
    have hεs : ε * s ≤ ε := by nlinarith [hs.2, hs.1]
    linarith
  intro s hs
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgap : 0 < Real.log (3 / 2) - pathDefect hH N 0 := sub_pos.mpr hcold0
  have hmin : 0 < min ε ((Real.log (3 / 2) - pathDefect hH N 0) / 2) :=
    lt_min hε (by linarith)
  have h := key _ hmin
    (by linarith [min_le_right ε ((Real.log (3 / 2) - pathDefect hH N 0) / 2)]) s hs
  linarith [min_le_left ε ((Real.log (3 / 2) - pathDefect hH N 0) / 2)]

/-! ## Part 2. CP2: at one matrix, a cold defect does not rise with the time -/

/-- The defect of the constant path, in the letters of sums. -/
lemma pathDefect_const_eq {T : Matrix I I ℝ} (hT : T.IsHermitian) (c σ : ℝ) :
    pathDefect (S := fun _ : ℝ ↦ T) (fun _ ↦ hT) c σ =
      2 * Real.log (∑ k, hT.eigenvalues k ^ (c * (1 + σ))) -
        Real.log (∑ k, hT.eigenvalues k ^ (2 * c * (1 + σ))) := rfl

/-- **CP2 (`constPathDefect_le_of_cold`).** For one real symmetric matrix with non-negative
    eigenvalues, one of them positive: if the defect at the real time `c ≥ 3` is below
    `log (3/2)`, the defect at every time `c (1 + σ)`, `σ ∈ [0, 1]`, is at most the defect at the
    time `c`.  It is CP1 on the constant path, where the rates are `0 ≤ 0`. -/
theorem constPathDefect_le_of_cold {T : Matrix I I ℝ} (hT : T.IsHermitian)
    (hpsd : ∀ k, 0 ≤ hT.eigenvalues k) {i₁ : I} (hpos : 0 < hT.eigenvalues i₁)
    {c : ℝ} (hc : 3 ≤ c)
    (hcold : pathDefect (S := fun _ : ℝ ↦ T) (fun _ ↦ hT) c 0 < Real.log (3 / 2)) :
    ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      pathDefect (S := fun _ : ℝ ↦ T) (fun _ ↦ hT) c σ ≤
        pathDefect (S := fun _ : ℝ ↦ T) (fun _ ↦ hT) c 0 := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k ↦ hT.eigenvalues k)
    ⟨i₁, Finset.mem_univ _⟩
  have hi₀pos : 0 < hT.eigenvalues i₀ := lt_of_lt_of_le hpos (hmax i₁ (Finset.mem_univ _))
  have hz : ∀ l, rayleighDiag hT (0 : Matrix I I ℝ) l = 0 := fun l ↦ by
    rw [rayleighDiag_eq_entry]
    simp
  refine pathDefect_le_start_of_rates_at_cold (S := fun _ : ℝ ↦ T)
    (S' := fun _ : ℝ ↦ (0 : Matrix I I ℝ)) (fun s _ i j ↦ ?_) (fun _ ↦ hT) (fun _ k ↦ hpsd k)
    (N := c) (g := 0) hc (by norm_num) (fun _ _ ↦ ⟨i₁, hpos⟩)
    (fun s _ _ ↦ ⟨i₀, hi₀pos, fun l ↦ hmax l (Finset.mem_univ _), fun l _ _ ↦ ?_⟩) hcold
  · change HasDerivAt (fun _ : ℝ ↦ T i j) 0 s
    exact hasDerivAt_const s (T i j)
  · rw [hz l, hz i₀]
    simp

/-- **CP2 in the letters of sums (`rpowDefect_le_of_cold`).** For `3 ≤ t ≤ t' ≤ 2 t`: a defect
    `2 log ∑ λ^t - log ∑ λ^(2t)` below `log (3/2)` is no larger at the time `t'`. -/
theorem rpowDefect_le_of_cold {T : Matrix I I ℝ} (hT : T.IsHermitian)
    (hpsd : ∀ k, 0 ≤ hT.eigenvalues k) {i₁ : I} (hpos : 0 < hT.eigenvalues i₁)
    {t t' : ℝ} (ht : 3 ≤ t) (htt' : t ≤ t') (ht'2 : t' ≤ 2 * t)
    (hcold : 2 * Real.log (∑ k, hT.eigenvalues k ^ t) -
      Real.log (∑ k, hT.eigenvalues k ^ (2 * t)) < Real.log (3 / 2)) :
    2 * Real.log (∑ k, hT.eigenvalues k ^ t') - Real.log (∑ k, hT.eigenvalues k ^ (2 * t')) ≤
      2 * Real.log (∑ k, hT.eigenvalues k ^ t) - Real.log (∑ k, hT.eigenvalues k ^ (2 * t)) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hσ : t' / t - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [sub_nonneg, le_div_iff₀ ht0]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ ht0]
      linarith
  have e0 : pathDefect (S := fun _ : ℝ ↦ T) (fun _ ↦ hT) t 0 =
      2 * Real.log (∑ k, hT.eigenvalues k ^ t) -
        Real.log (∑ k, hT.eigenvalues k ^ (2 * t)) := by
    rw [pathDefect_const_eq]
    simp only [add_zero, mul_one]
  have e1 : pathDefect (S := fun _ : ℝ ↦ T) (fun _ ↦ hT) t (t' / t - 1) =
      2 * Real.log (∑ k, hT.eigenvalues k ^ t') -
        Real.log (∑ k, hT.eigenvalues k ^ (2 * t')) := by
    rw [pathDefect_const_eq]
    have ea : t * (1 + (t' / t - 1)) = t' := by
      field_simp
      ring
    have eb : 2 * t * (1 + (t' / t - 1)) = 2 * t' := by
      field_simp
      ring
    rw [ea, eb]
  have h := constPathDefect_le_of_cold hT hpsd hpos ht (by rw [e0]; exact hcold) (t' / t - 1) hσ
  rw [e0, e1] at h
  exact h

end Path

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 3. RC1: the Gram slice, the rates at cold points -/

/-- **RC1 (`polyAxis0Defect_moving_le_of_oneSided_at_cold`).** The truncated defect of the Gram
    slice at the doubled time and the coupling `b + δ` is at most the truncated defect at the time
    `n` and the coupling `b`, from the one-sided rates at those couplings of `[b, b + δ]` where
    the truncated defect at the time `2 n` is below `log (3/2)`. -/
theorem polyAxis0Defect_moving_le_of_oneSided_at_cold {d : ℕ} (R : ContUnitaryRep G d)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {b δ γ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hγδ : 2 * (γ * δ) ≤ 1) (K n : ℕ) [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n)
    (hrates : ∀ β ∈ Set.Icc b (b + δ),
      polyAxis0Defect G R β K (2 * n) M < Real.log (3 / 2) →
        GramSliceOneSidedRates G M R β K γ)
    (hcold : polyAxis0Defect G R b K n M < Real.log (3 / 2)) :
    polyAxis0Defect G R (b + δ) K (2 * n) M ≤ polyAxis0Defect G R b K n M := by
  let _ : DecidableEq (SliceMode M d K) := Classical.decEq _
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h4n : NeZero (2 * (2 * n)) := ⟨by omega⟩
  have hβpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < b + s * δ := fun s hs ↦ by
    have := mul_nonneg hs.1 hδ
    linarith
  have hβmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, b + s * δ ∈ Set.Icc b (b + δ) := fun s hs ↦ by
    have h1 := mul_nonneg hs.1 hδ
    have h2 := mul_le_mul_of_nonneg_right hs.2 hδ
    exact ⟨by linarith, by linarith⟩
  have hH : ∀ s : ℝ, (gramSlice G M R (b + s * δ) (K := K)).IsHermitian := fun s ↦
    gramSlice_isHermitian G M R (b + s * δ) (K := K)
  have hpsd : ∀ (s : ℝ) (k : SliceMode M d K), 0 ≤ (hH s).eigenvalues k := fun s k ↦
    gramSlice_eigenvalues_nonneg G M R (b + s * δ) k
  -- the path is entrywise differentiable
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
  -- a positive level at every parameter
  have hposTop : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i₀ : SliceMode M d K,
      0 < (hH s).eigenvalues i₀ := by
    intro s hs
    obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R (b + s * δ) K
    refine ⟨i₀, ?_⟩
    change 0 < gramEig G M R (b + s * δ) K i₀
    rw [hi₀]
    exact gramTopEig_pos G R (hβpos s hs).le M K
  -- the truncated defect in the letters of the levels
  have hpoly : ∀ (β : ℝ), 0 ≤ β → ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)],
      polyAxis0Defect G R β K m M =
        2 * Real.log (∑ i, gramEig G M R β K i ^ m) -
          Real.log (∑ i, gramEig G M R β K i ^ (2 * m)) := by
    intro β hβ m _ _
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h1 : polyPartition4D G R β K (cons4 m M) = ∑ i, gramEig G M R β K i ^ m :=
      polyPartition4D_eq_sum_gramEig G R hβ M m hm
    have h2 : polyPartition4D G R β K (cons4 (2 * m) M) =
        ∑ i, gramEig G M R β K i ^ (2 * m) :=
      polyPartition4D_eq_sum_gramEig G R hβ M (2 * m) (by omega)
    rw [← h1, ← h2]
    rfl
  -- the rates along the path, at its cold parameters
  have hr : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDefect hH (n : ℝ) s < Real.log (3 / 2) →
      ∃ i₀ : SliceMode M d K, 0 < (hH s).eigenvalues i₀ ∧
      (∀ l, (hH s).eigenvalues l ≤ (hH s).eigenvalues i₀) ∧
      ∀ l, l ≠ i₀ → 0 < (hH s).eigenvalues l →
        rayleighDiag (hH s) (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) l /
            (hH s).eigenvalues l -
          rayleighDiag (hH s) (δ • gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
            (hH s).eigenvalues i₀ ≤
          γ * δ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := by
    intro s hs hcs
    -- cold at the moving time gives cold at the time `2 n`, at the same coupling
    have hcoldβ : polyAxis0Defect G R (b + s * δ) K (2 * n) M < Real.log (3 / 2) := by
      obtain ⟨i₁, hi₁⟩ := hposTop s hs
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have ht : (3 : ℝ) ≤ (n : ℝ) * (1 + s) := by nlinarith [hs.1]
      have htt' : (n : ℝ) * (1 + s) ≤ ((2 * n : ℕ) : ℝ) := by
        push_cast
        nlinarith [hs.2]
      have ht'2 : ((2 * n : ℕ) : ℝ) ≤ 2 * ((n : ℝ) * (1 + s)) := by
        push_cast
        nlinarith [hs.1]
      have hstartc : 2 * Real.log (∑ k, (hH s).eigenvalues k ^ ((n : ℝ) * (1 + s))) -
          Real.log (∑ k, (hH s).eigenvalues k ^ (2 * ((n : ℝ) * (1 + s)))) <
          Real.log (3 / 2) := by
        have e : 2 * ((n : ℝ) * (1 + s)) = 2 * (n : ℝ) * (1 + s) := by ring
        rw [e]
        exact hcs
      have hmono := rpowDefect_le_of_cold (hH s) (hpsd s) hi₁ ht htt' ht'2 hstartc
      have e2 : (2 : ℝ) * ((2 * n : ℕ) : ℝ) = ((2 * (2 * n) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e2] at hmono
      simp only [Real.rpow_natCast] at hmono
      rw [hpoly (b + s * δ) (hβpos s hs).le (2 * n)]
      exact lt_of_le_of_lt hmono hstartc
    obtain ⟨i₀, htopeq, hdn⟩ := hrates (b + s * δ) (hβmem s hs) hcoldβ
    have htop_pos : 0 < gramTopEig G M R (b + s * δ) K :=
      gramTopEig_pos G R (hβpos s hs).le M K
    refine ⟨i₀, ?_, ?_, ?_⟩
    · change 0 < gramEig G M R (b + s * δ) K i₀
      rw [htopeq]
      exact htop_pos
    · intro l
      change gramEig G M R (b + s * δ) K l ≤ gramEig G M R (b + s * δ) K i₀
      rw [htopeq]
      exact gramEig_le_top G M R (b + s * δ) K l
    · intro l hl hposl
      have hmem : l ∈ gramExcitedPosModes G M R (b + s * δ) K i₀ := by
        unfold gramExcitedPosModes excitedPosModes
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩, hposl⟩
      have h := hdn l hmem
      rw [← htopeq] at h
      have h2 : rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
            (hH s).eigenvalues l -
          rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
            (hH s).eigenvalues i₀ ≤
          γ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := h
      have h3 := mul_le_mul_of_nonneg_left h2 hδ
      rw [rayleighDiag_smul, rayleighDiag_smul]
      calc δ * rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
              (hH s).eigenvalues l -
            δ * rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
              (hH s).eigenvalues i₀
          = δ * (rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) l /
              (hH s).eigenvalues l -
            rayleighDiag (hH s) (gramSliceDeriv G M R (b + s * δ) (K := K)) i₀ /
              (hH s).eigenvalues i₀) := by ring
        _ ≤ δ * (γ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l)) := h3
        _ = γ * δ * Real.log ((hH s).eigenvalues i₀ / (hH s).eigenvalues l) := by ring
  -- the power sums at the ends of the path, in the library's letters
  have hpow : ∀ (s c : ℝ) (m : ℕ), c * (1 + s) = (m : ℝ) →
      pathPowSum hH c s = ∑ i, gramEig G M R (b + s * δ) K i ^ m := by
    intro s c m hcm
    unfold pathPowSum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcm, Real.rpow_natCast]
    rfl
  have e0 : b + (0 : ℝ) * δ = b := by ring
  have e1 : b + (1 : ℝ) * δ = b + δ := by ring
  have hstart : pathDefect hH (n : ℝ) 0 = polyAxis0Defect G R b K n M := by
    rw [hpoly b hb.le n]
    unfold pathDefect
    rw [hpow 0 n n (by simp), hpow 0 (2 * n) (2 * n) (by push_cast; ring), e0]
  have hend : pathDefect hH (n : ℝ) 1 = polyAxis0Defect G R (b + δ) K (2 * n) M := by
    rw [hpoly (b + δ) (by linarith) (2 * n)]
    unfold pathDefect
    rw [hpow 1 n (2 * n) (by push_cast; ring), hpow 1 (2 * n) (2 * (2 * n)) (by push_cast; ring),
      e1]
  have hmain := pathDefect_le_start_of_rates_at_cold
    (S := fun s ↦ gramSlice G M R (b + s * δ) (K := K))
    (S' := fun s ↦ δ • gramSliceDeriv G M R (b + s * δ) (K := K)) hS hH hpsd
    (N := (n : ℝ)) (g := γ * δ) (by exact_mod_cast hn) hγδ hposTop hr
    (by rw [hstart]; exact hcold) 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [hstart, hend] at hmain
  exact hmain

/-! ## Part 4. RC2: the rung -/

/-- **RC2 (`swapDefect4D_rung_of_oneSided_rates_at_cold`).** A box of the side `N ≥ 3` at most
    `1/900` at the coupling `b > 0`, and the one-sided rates of the Gram slice of that side at
    every large truncation at those couplings of `[b, b + δ]` where the truncated defect at the
    time `2 N` is below `log (3/2)`, with `2 γ δ ≤ 1`, give a cold box of the side `2 N` at the
    coupling `b + δ`.  No bound at the half time is asked, and no rate at a coupling that is not
    cold. -/
theorem swapDefect4D_rung_of_oneSided_rates_at_cold {d : ℕ} (R : ContUnitaryRep G d)
    {b δ γ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hγδ : 2 * (γ * δ) ≤ 1) (N : ℕ) [NeZero N]
    [NeZero (2 * N)] (hN : 3 ≤ N)
    (hA : swapDefect4D G (charPlaq G R) b N ≤ 1 / 900)
    (hrates : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
      polyAxis0Defect G R β K (2 * N) (slice4 N) < Real.log (3 / 2) →
        GramSliceOneSidedRates G (slice4 N) R β K γ) :
    swapDefect4D G (charPlaq G R) (b + δ) (2 * N) ≤ 1 / 80 := by
  have hb' : 0 ≤ b + δ := by linarith
  obtain ⟨hdbl, -, -⟩ := kernel_box_facts G R hb' N
  obtain ⟨hexact, -⟩ := halfTime_trace_eventually_le_of_bar_nine_hundred G R hb.le N hA
  have hstart : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R b K N (slice4 N) < 1 / 80 :=
    (tendsto_polyAxis0Defect G R hb.le N (slice4 N)).eventually
      (eventually_lt_nhds (lt_of_le_of_lt hexact (by norm_num)))
  have hlog : (1 : ℝ) / 80 < Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have h3 : (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 := by norm_num
    rw [h3] at h
    linarith
  have hev : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R (b + δ) K (2 * N) (slice4 N) ≤ 1 / 80 := by
    filter_upwards [hstart, hrates] with K hK hr
    have h := polyAxis0Defect_moving_le_of_oneSided_at_cold G R (slice4 N) hb hδ hγδ K N hN hr
      (hK.trans hlog)
    linarith
  rw [hdbl]
  exact le_of_tendsto (tendsto_polyAxis0Defect G R hb' (2 * N) (slice4 N)) hev

/-- **RC2 in the letters of a carrier (`cold_next_of_oneSided_rates_at_cold`).** -/
theorem cold_next_of_oneSided_rates_at_cold
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b δ γ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hγδ : 2 * (γ * δ) ≤ 1) (N : ℕ) [NeZero N] [NeZero (2 * N)] (hN : 3 ≤ N)
    (hA : swapDefect4D G C.wilsonPlaq b N ≤ W9Walk.aW 4)
    (hrates : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + δ),
      polyAxis0Defect G C.rep β K (2 * N) (slice4 N) < Real.log (3 / 2) →
        GramSliceOneSidedRates G (slice4 N) C.rep β K γ) :
    swapDefect4D G C.wilsonPlaq (b + δ) (2 * N) ≤ 1 / 80 :=
  swapDefect4D_rung_of_oneSided_rates_at_cold G C.rep hb hδ hγδ N hN
    (le_trans hA aW_four_le) hrates

/-! ## Part 5. RC3: the ladder at cold points -/

/-- **RC3 (`cold_of_oneSided_rates_ladder_at_cold`).** LD1 of root 812 with the rates asked only
    at the couplings of the step where the truncated defect of the step's slice at the time
    `2 * (16 * S j)` is below `log (3/2)`. -/
theorem cold_of_oneSided_rates_ladder_at_cold
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (βs γs : ℕ → ℝ) (S : ℕ → ℕ)
    (hS0 : 0 < S 0) (hS : ∀ j, S (j + 1) = 32 * S j)
    (hβ0 : 0 < βs 0) (hmono : ∀ j, βs j ≤ βs (j + 1))
    (hγδ : ∀ j, 2 * (γs j * (βs (j + 1) - βs j)) ≤ 1)
    (hanchor : swapDefect4D G C.wilsonPlaq (βs 0) (S 0) ≤ 1 / 80)
    (hrates : ∀ j : ℕ, ∀ [NeZero (16 * S j)] [NeZero (2 * (16 * S j))],
      swapDefect4D G C.wilsonPlaq (βs j) (16 * S j) ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc (βs j) (βs (j + 1)),
        polyAxis0Defect G C.rep β K (2 * (16 * S j)) (slice4 (16 * S j)) < Real.log (3 / 2) →
          GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j)) :
    ∀ j : ℕ, swapDefect4D G C.wilsonPlaq (βs j) (S j) ≤ 1 / 80 := by
  have hpos : ∀ j : ℕ, 0 < βs j := fun j ↦ by
    induction j with
    | zero => exact hβ0
    | succ j ih => exact lt_of_lt_of_le ih (hmono j)
  have hSpos : ∀ j : ℕ, 0 < S j := fun j ↦ by
    induction j with
    | zero => exact hS0
    | succ j ih =>
      rw [hS j]
      exact Nat.mul_pos (by norm_num) ih
  intro j
  induction j with
  | zero => exact hanchor
  | succ j ih =>
    have hN : 0 < 16 * S j := Nat.mul_pos (by norm_num) (hSpos j)
    have : NeZero (16 * S j) := ⟨hN.ne'⟩
    have : NeZero (2 * (16 * S j)) := ⟨by omega⟩
    have h16 : swapDefect4D G C.wilsonPlaq (βs j) (2 ^ 4 * S j) ≤ W9Walk.aW 4 :=
      W9Walk.lemma_W1 C.interfaceICrit_swapDefect4D (βs j) (S j) ih 4
    have e16 : (2 : ℕ) ^ 4 * S j = 16 * S j := by norm_num
    rw [e16] at h16
    have hδ : 0 ≤ βs (j + 1) - βs j := sub_nonneg.mpr (hmono j)
    have e1 : βs j + (βs (j + 1) - βs j) = βs (j + 1) := by ring
    have hr : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc (βs j) (βs j + (βs (j + 1) - βs j)),
        polyAxis0Defect G C.rep β K (2 * (16 * S j)) (slice4 (16 * S j)) < Real.log (3 / 2) →
          GramSliceOneSidedRates G (slice4 (16 * S j)) C.rep β K (γs j) := by
      rw [e1]
      exact hrates j h16
    have h3 : 3 ≤ 16 * S j :=
      le_trans (by norm_num : 3 ≤ 16 * 1) (Nat.mul_le_mul_left 16 (hSpos j))
    have h := cold_next_of_oneSided_rates_at_cold G C (hpos j) hδ (hγδ j) (16 * S j) h3 h16 hr
    have e2 : 2 * (16 * S j) = S (j + 1) := by
      rw [hS j]
      ring
    rw [e1, e2] at h
    exact h

/-! ## Part 6. RC4: the pointwise form -/

/-- **The pointwise statement that stands in the place of (UNB) (`ColdPointRatesHyp`).** For
    every `j`, every bound `B`, every large truncation `K` and every coupling `β₁ ≤ β ≤ B`: if the
    truncated defect of the slice of the side `16 * 32 ^ j` at the time `2 * (16 * 32 ^ j)` is
    below `log (3/2)` at `β`, the one-sided rates of that slice hold at `β` with the constant
    `c (j + 1)`.  A statement about cold boxes alone.  NOT PROVED for any carrier.
    THE LOWER END `β₁` IS NEEDED: asked down to the coupling zero the statement is expected FALSE
    for every constant (a positive excited level behaves like `a β ^ k` there, so its relative
    rate is about `k / β` against a gap of about `k log (1 / β)`; argued on the page, section
    32.8, not proved here). -/
def ColdPointRatesHyp {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β₁ c : ℝ) : Prop :=
  ∀ j : ℕ, ∀ [NeZero (16 * 32 ^ j)] [NeZero (2 * (16 * 32 ^ j))], ∀ B : ℝ,
    ∀ᶠ K : ℕ in atTop, ∀ β : ℝ, β₁ ≤ β → β ≤ B →
      polyAxis0Defect G C.rep β K (2 * (16 * 32 ^ j)) (slice4 (16 * 32 ^ j)) <
          Real.log (3 / 2) →
        GramSliceOneSidedRates G (slice4 (16 * 32 ^ j)) C.rep β K (c * ((j : ℝ) + 1))

/-- **RC4 (`unboundedCold_of_coldPointRates`).** (UNB) from the rates at the cold points above
    the coupling `1 / (430 d)`, with a constant times the logarithm of the side.  The harmonic
    schedule from `1 / (430 d)` and the library's anchor there are inside the proof. -/
theorem unboundedCold_of_coldPointRates
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {c : ℝ} (hc : 0 < c)
    (h : ColdPointRatesHyp G C (1 / (430 * (d : ℝ))) c) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hd : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hstep : ∀ j : ℕ, harmonicSchedule (1 / (430 * (d : ℝ))) c (j + 1) -
      harmonicSchedule (1 / (430 * (d : ℝ))) c j = 1 / (2 * c) * (1 / ((j : ℝ) + 1)) :=
    harmonicSchedule_succ _ c
  have hmono : ∀ j : ℕ, harmonicSchedule (1 / (430 * (d : ℝ))) c j ≤
      harmonicSchedule (1 / (430 * (d : ℝ))) c (j + 1) := fun j ↦ by
    have h1 := hstep j
    have hnn : 0 ≤ 1 / (2 * c) * (1 / ((j : ℝ) + 1)) := by positivity
    linarith
  have hβ0 : 0 < harmonicSchedule (1 / (430 * (d : ℝ))) c 0 := by
    rw [harmonicSchedule_zero]
    positivity
  have hge : ∀ j : ℕ, 1 / (430 * (d : ℝ)) ≤ harmonicSchedule (1 / (430 * (d : ℝ))) c j :=
    fun j ↦ by
      induction j with
      | zero => rw [harmonicSchedule_zero]
      | succ j ih => exact le_trans ih (hmono j)
  have hcold : ∀ j : ℕ, swapDefect4D G C.wilsonPlaq
      (harmonicSchedule (1 / (430 * (d : ℝ))) c j) (32 ^ j) ≤ 1 / 80 := by
    refine cold_of_oneSided_rates_ladder_at_cold G C (harmonicSchedule (1 / (430 * (d : ℝ))) c)
      (fun j ↦ c * ((j : ℝ) + 1)) (fun j ↦ 32 ^ j) (by norm_num) (fun j ↦ pow_succ' 32 j)
      hβ0 hmono ?_ ?_ ?_
    · intro j
      rw [hstep j]
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have e : 2 * (c * ((j : ℝ) + 1) * (1 / (2 * c) * (1 / ((j : ℝ) + 1)))) = 1 := by
        field_simp
      rw [e]
    · rw [harmonicSchedule_zero]
      have h1 := Aperanton.Psychrotes.carrier_cold_side_one C (le_refl (1 / (430 * (d : ℝ))))
      simpa using h1
    · intro j _ _ _
      filter_upwards [h j (harmonicSchedule (1 / (430 * (d : ℝ))) c (j + 1))] with K hK β hβ hcβ
      exact hK β (le_trans (hge j) hβ.1) hβ.2 hcβ
  intro B
  obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp (tendsto_harmonicSchedule (1 / (430 * (d : ℝ))) hc)
    B).exists
  exact ⟨harmonicSchedule (1 / (430 * (d : ℝ))) c J, hJ, 32 ^ J, by positivity, hcold J⟩

end

end Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D
