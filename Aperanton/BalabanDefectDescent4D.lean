/-
  Aperanton/BalabanDefectDescent4D.lean

  SINGLE-STEP 13-ARY RG DEFECT CONTRACT TO MULTI-SCALE `Stage1_FixedBetaCurvatureDescent` (`ε_RG ≤ 31 / 2800`)
  VIA REGULAR-SET TELESCOPING (`ExitROperation`) AND ASYMPTOTIC-FREEDOM GEOMETRIC POLYMER CARRY.

  Serves: `DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-A-CONCAVE-WINDOW-AT-STRONG-COUPLING-AND-WHAT-STANDS-PAST-IT-AND-WHY-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md`
  (Section 28, staked at `30749df5b4` strictly before this module).  Seat agy-r2, 2026-11-17.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES (`0 sorry`, `0 custom axiom`, `0 native_decide`).
    BDD1 `log_inv_one_sub_le_two_mul` and `regular_restricted_defect_one_sided_bound`:
         For `0 ≤ θ₁ ≤ 1 / 2` and `0 ≤ θ₂ < 1`, `Real.log (1 / (1 - θ₁)) ≤ 2 * θ₁` and `-Real.log (1 / (1 - θ₂)) ≤ 0`,
         so in `ExitROperation.blocking_defect_regular_restricted` the double-box large-field tail `θ₂` has a strictly
         favorable sign (`≤ 0`) and each 13-ary blocking step increases the swap defect by at most `4 * θ₁ + η_poly`.
    BDD2 `multi_step_blocking_defect_telescope`:
         Telescoping `ExitROperation.blocking_defect_regular_restricted` across `r` blocking scales (`k = 0 .. r - 1`)
         cancels all `r` extensive bulk free-energy constants `c_k` identically (`n₂(k) = 2 * n₁(k)`) and bounds the
         bare-to-effective defect difference by `∑_{k < r} (4 * θ₁(k) + η_poly(k))`, uniformly in the box side `N`.
    BDD3 `backward_coupling_floor_of_erosion` and `exp_decay_sum_along_erosion_le`:
         Along any trajectory `B : ℕ → ℝ` satisfying `B (k + 1) ≤ B k - δ_step` (`0 < δ_step`) and `β_UV ≤ B k` for
         all `k < r`, `B k ≥ β_UV + (r - 1 - k) * δ_step` for every `k < r`, so
           `∑_{k < r} C_step * exp(-κ * B k) ≤ C_step * exp(-κ * β_UV) / (1 - exp(-κ * δ_step))`
         for EVERY `r : ℕ`, with ZERO linear growth as `r → ∞` (`β → ∞`)!
    BDD4 `SingleStep13AryRGContract` and `stage1_of_singleStep_13ary_contract`:
         Reduces the multi-scale hypothesis `VerticalCurvatureConstruct.Stage1_FixedBetaCurvatureDescent` (`ε_RG ≤ 31 / 2800`
         across all `r ∼ β / δ_step` scales) to a SINGLE-STEP 13-ary decimation contract on `(β_UV, ∞)` whenever
         `C_step * exp(-κ * β_UV) / (1 - exp(-κ * δ_step)) ≤ 31 / 2800`, and welds directly to `UnboundedCold` via
         `unboundedCold_of_twoStage_vertical_construct`.

  WHAT THIS IS NOT (LAW 51).  `SingleStep13AryRGContract` and `Stage2_FiniteMeshWindowCert` (past `1 / (430 * d)`)
  are not proved unconditionally on `wilsonPartition4D` here; `(UNB)` and the four-dimensional continuum Yang–Mills
  mass gap remain open.
-/
import Aperanton.VerticalCurvatureConstruct4D
import Aperanton.ExitROperation
import Aperanton.BalabanUVMultiscale

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

namespace Aperanton.BalabanDefectDescent4D

open Finset Real Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.UnboundedCold Aperanton.VerticalCurvatureConstruct
open Aperanton.SwapDefectEnlargement

noncomputable section

/-! ### BDD1: Favorable sign of `θ₂` and algebraic `2 θ₁` bound on `[0, 1/2]` -/

/-- Elementary rational-exponential inequality: for `0 ≤ θ ≤ 1 / 2`, `Real.log (1 / (1 - θ)) ≤ 2 * θ`
because `(1 - θ) * (1 + 2 θ + 2 θ²) = 1 + θ * (1 - 2 θ²) ≥ 1`. -/
theorem log_inv_one_sub_le_two_mul {θ : ℝ} (h0 : 0 ≤ θ) (hhalf : θ ≤ 1 / 2) :
    Real.log (1 / (1 - θ)) ≤ 2 * θ := by
  have h1m : 0 < 1 - θ := by linarith
  have hdiv_pos : 0 < 1 / (1 - θ) := div_pos one_pos h1m
  rw [← Real.exp_le_exp, Real.exp_log hdiv_pos, div_le_iff₀ h1m]
  -- `1 + u + u² / 2 ≤ exp u` for `u = 2 * θ ≥ 0`:
  have hu_nn : 0 ≤ 2 * θ := by linarith
  have hquad : 1 + 2 * θ + (2 * θ) ^ 2 / 2 ≤ Real.exp (2 * θ) := by
    have hsum := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    linarith
  have halg : 1 ≤ (1 + 2 * θ + (2 * θ) ^ 2 / 2) * (1 - θ) := by
    have hsq : 2 * θ ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  exact halg.trans (mul_le_mul_of_nonneg_right hquad h1m.le)

/-- For `0 ≤ θ₂ < 1`, `0 ≤ Real.log (1 / (1 - θ₂))` (favorable negative sign in `2 log Z₁ - log Z₂`). -/
theorem log_inv_one_sub_nonneg {θ₂ : ℝ} (h0 : 0 ≤ θ₂) (h1 : θ₂ < 1) :
    0 ≤ Real.log (1 / (1 - θ₂)) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **BDD1 (`regular_restricted_defect_one_sided_bound`).**
Combining `ExitROperation.blocking_defect_regular_restricted` with `BDD1`: when `W₁ = e^{c n₁} (1 - θ₁) Z₁ e^{δ₁}`
and `W₂ = e^{c (2 n₁)} (1 - θ₂) Z₂ e^{δ₂}` (`0 ≤ θ₁ ≤ 1/2`, `0 ≤ θ₂ < 1`, `|2 δ₁ - δ₂| ≤ η_poly`),
`2 log Z₁ - log Z₂ ≤ (2 log W₁ - log W₂) + 4 θ₁ + η_poly`. -/
theorem regular_restricted_defect_one_sided_bound
    {Z1 Z2 W1 W2 θ1 θ2 c n1 n2 δ1 δ2 η_poly : ℝ}
    (hZ1 : 0 < Z1) (hZ2 : 0 < Z2)
    (hθ1_nn : 0 ≤ θ1) (hθ1_half : θ1 ≤ 1 / 2)
    (hθ2_nn : 0 ≤ θ2) (hθ2_lt1 : θ2 < 1)
    (hn : n2 = 2 * n1)
    (hpoly : |2 * δ1 - δ2| ≤ η_poly)
    (hW1 : W1 = Real.exp (c * n1) * ((1 - θ1) * (Z1 * Real.exp δ1)))
    (hW2 : W2 = Real.exp (c * n2) * ((1 - θ2) * (Z2 * Real.exp δ2))) :
    2 * Real.log Z1 - Real.log Z2 ≤
      (2 * Real.log W1 - Real.log W2) + 4 * θ1 + η_poly := by
  have hZ1' : 0 < Z1 * Real.exp δ1 := mul_pos hZ1 (Real.exp_pos δ1)
  have hZ2' : 0 < Z2 * Real.exp δ2 := mul_pos hZ2 (Real.exp_pos δ2)
  have hblk := blocking_defect_regular_restricted hZ1' hZ2' (by linarith) hθ2_lt1 hn hW1 hW2
  rw [Real.log_mul hZ1.ne' (Real.exp_pos δ1).ne', Real.log_mul hZ2.ne' (Real.exp_pos δ2).ne',
    Real.log_exp, Real.log_exp] at hblk
  have h1 := log_inv_one_sub_le_two_mul hθ1_nn hθ1_half
  have h2 := log_inv_one_sub_nonneg hθ2_nn hθ2_lt1
  have hp := (neg_abs_le (2 * δ1 - δ2))
  linarith

/-! ### BDD2: Multi-step regular-set & polymer defect telescoping across `r` blocking scales -/

/-- **BDD2 (`multi_step_blocking_defect_telescope`).**
Across `r` renormalization steps (`k = 0 .. r - 1`), extensive free-energy constants `c k` cancel identically
at every step and the total defect growth is bounded by `∑ k ∈ range r, (4 * θ1 k + η_poly k)`. -/
theorem multi_step_blocking_defect_telescope
    (r : ℕ) (Z1 Z2 θ1 θ2 c n1 n2 δ1 δ2 η_poly : ℕ → ℝ)
    (hZ1 : ∀ k ≤ r, 0 < Z1 k)
    (hZ2 : ∀ k ≤ r, 0 < Z2 k)
    (hθ1 : ∀ k < r, 0 ≤ θ1 k ∧ θ1 k ≤ 1 / 2)
    (hθ2 : ∀ k < r, 0 ≤ θ2 k ∧ θ2 k < 1)
    (hn : ∀ k < r, n2 k = 2 * n1 k)
    (hpoly : ∀ k < r, |2 * δ1 k - δ2 k| ≤ η_poly k)
    (hstep1 : ∀ k < r, Z1 (k + 1) = Real.exp (c k * n1 k) * ((1 - θ1 k) * (Z1 k * Real.exp (δ1 k))))
    (hstep2 : ∀ k < r, Z2 (k + 1) = Real.exp (c k * n2 k) * ((1 - θ2 k) * (Z2 k * Real.exp (δ2 k)))) :
    2 * Real.log (Z1 0) - Real.log (Z2 0) ≤
      (2 * Real.log (Z1 r) - Real.log (Z2 r)) +
        ∑ k ∈ Finset.range r, (4 * θ1 k + η_poly k) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hih := ih
      (fun k hk ↦ hZ1 k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hZ2 k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hθ1 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hθ2 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hn k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hpoly k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep1 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep2 k (Nat.lt_succ_of_lt hk))
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have hlast := regular_restricted_defect_one_sided_bound
      (hZ1 m (Nat.le_succ m)) (hZ2 m (Nat.le_succ m))
      (hθ1 m hm_lt).1 (hθ1 m hm_lt).2
      (hθ2 m hm_lt).1 (hθ2 m hm_lt).2
      (hn m hm_lt) (hpoly m hm_lt) (hstep1 m hm_lt) (hstep2 m hm_lt)
    rw [Finset.sum_range_succ]
    linarith

/-! ### BDD3: Backward coupling floor & uniform geometric polymer bound (`r → ∞` independent!) -/

/-- **BDD3a (`backward_coupling_floor_of_erosion`).**
If `B (k + 1) ≤ B k - δ_step` for all `k < r` and `β_UV ≤ B (r - 1)` when `0 < r`, then
`β_UV + ((r - 1 - k : ℕ) : ℝ) * δ_step ≤ B k` for every `k < r`. -/
theorem backward_coupling_floor_of_erosion
    {B : ℕ → ℝ} {β_UV δ_step : ℝ} {r : ℕ}
    (herode : ∀ k < r, B (k + 1) ≤ B k - δ_step)
    (hlast : 0 < r → β_UV ≤ B (r - 1)) :
    ∀ k < r, β_UV + ((r - 1 - k : ℕ) : ℝ) * δ_step ≤ B k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  · have hbase := hlast hr_pos
    intro k hk
    -- Induction on `j = r - 1 - k`:
    suffices hgen : ∀ j ≤ r - 1, β_UV + (j : ℝ) * δ_step ≤ B (r - 1 - j) by
      have hj_le : r - 1 - k ≤ r - 1 := Nat.sub_le _ _
      have hk_eq : r - 1 - (r - 1 - k) = k := by omega
      have h := hgen (r - 1 - k) hj_le
      rwa [hk_eq] at h
    intro j
    induction j with
    | zero =>
      intro _; simp [hbase]
    | succ m ihm =>
      intro hm_le
      have hm_lt : m < r - 1 := Nat.lt_of_succ_le hm_le
      have hprev := ihm (Nat.le_of_lt hm_lt)
      have hidx_lt : r - 1 - (m + 1) < r := by omega
      have hidx_succ : r - 1 - (m + 1) + 1 = r - 1 - m := by omega
      have hstep := herode (r - 1 - (m + 1)) hidx_lt
      rw [hidx_succ] at hstep
      push_cast
      linarith

/-- **BDD3b (`exp_decay_sum_along_erosion_le`).**
Along any `r`-step coupling descent `B (k + 1) ≤ B k - δ_step` (`0 < δ_step`, `0 < κ`, `0 ≤ C_step`) with
`β_UV ≤ B k` for all `k < r`,
  `∑ k ∈ range r, C_step * exp(-κ * B k) ≤ C_step * exp(-κ * β_UV) / (1 - exp(-κ * δ_step))`,
uniformly for ALL `r : ℕ`! -/
theorem exp_decay_sum_along_erosion_le
    {B : ℕ → ℝ} {β_UV δ_step κ C_step : ℝ} (r : ℕ)
    (hδ : 0 < δ_step) (hκ : 0 < κ) (hC : 0 ≤ C_step)
    (herode : ∀ k < r, B (k + 1) ≤ B k - δ_step)
    (habove : ∀ k < r, β_UV ≤ B k) :
    (∑ k ∈ Finset.range r, C_step * Real.exp (-κ * B k)) ≤
      C_step * Real.exp (-κ * β_UV) / (1 - Real.exp (-κ * δ_step)) := by
  set q : ℝ := Real.exp (-κ * δ_step)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (mul_nonneg hC (Real.exp_pos _).le) h1mq_pos.le
  · have hfloor := backward_coupling_floor_of_erosion herode (fun _ ↦ habove (r - 1) (by omega))
    have hterm : ∀ k ∈ Finset.range r,
        C_step * Real.exp (-κ * B k) ≤
          (C_step * Real.exp (-κ * β_UV)) * q ^ (r - 1 - k) := by
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      have hBk := hfloor k hk_lt
      have hexp_le : Real.exp (-κ * B k) ≤ Real.exp (-κ * (β_UV + ((r - 1 - k : ℕ) : ℝ) * δ_step)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp_eq : Real.exp (-κ * (β_UV + ((r - 1 - k : ℕ) : ℝ) * δ_step)) =
          Real.exp (-κ * β_UV) * q ^ (r - 1 - k) := by
        dsimp [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp_eq] at hexp_le
      calc C_step * Real.exp (-κ * B k)
          ≤ C_step * (Real.exp (-κ * β_UV) * q ^ (r - 1 - k)) := mul_le_mul_of_nonneg_left hexp_le hC
        _ = (C_step * Real.exp (-κ * β_UV)) * q ^ (r - 1 - k) := by ring
    -- Reindex `j = r - 1 - k` on `Finset.range r`:
    have hsum_q : (∑ k ∈ Finset.range r, q ^ (r - 1 - k)) = ∑ j ∈ Finset.range r, q ^ j := by
      refine Finset.sum_bij (fun k _ ↦ r - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨r - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intros; rfl
    have hgeom_le : (∑ j ∈ Finset.range r, q ^ j) ≤ 1 / (1 - q) := by
      have hq_ne1 : q ≠ 1 := by linarith
      have hne : q - 1 ≠ 0 := by linarith
      rw [geom_sum_eq hq_ne1]
      have hpos_qm1 : 1 - q ^ r ≤ 1 := by linarith [pow_pos hq_pos r]
      have heq_geom : (q ^ r - 1) / (q - 1) = (1 - q ^ r) / (1 - q) := by
        rw [div_eq_div_iff hne h1mq_pos.ne']; ring
      rw [heq_geom]
      exact div_le_div_of_nonneg_right hpos_qm1 h1mq_pos.le
    calc (∑ k ∈ Finset.range r, C_step * Real.exp (-κ * B k))
        ≤ ∑ k ∈ Finset.range r, (C_step * Real.exp (-κ * β_UV)) * q ^ (r - 1 - k) :=
          Finset.sum_le_sum hterm
      _ = (C_step * Real.exp (-κ * β_UV)) * ∑ k ∈ Finset.range r, q ^ (r - 1 - k) := by
          rw [← Finset.mul_sum]
      _ = (C_step * Real.exp (-κ * β_UV)) * ∑ j ∈ Finset.range r, q ^ j := by rw [hsum_q]
      _ ≤ (C_step * Real.exp (-κ * β_UV)) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hgeom_le (mul_nonneg hC (Real.exp_pos _).le)
      _ = C_step * Real.exp (-κ * β_UV) / (1 - q) := by ring

/-! ### BDD4: `SingleStep13AryRGContract` implies `Stage1_FixedBetaCurvatureDescent` (`ε_RG ≤ 31 / 2800`) -/

/-- **BDD4a (`SingleStep13AryRGContract`).**
Single-step 13-ary RG step contract above `β_UV`: for every coupling `b > β_UV`, there exists a renormalized
coupling `bNext b ∈ [0, b - δ_step]` such that for every positive side `M > 0`,
`swapDefect4D b (13 * M) ≤ swapDefect4D (bNext b) M + C_step * exp(-κ * b)`, with polymer tail budget `≤ 27 / 2800`
(`27 / 2800 + 1 / 700 = 31 / 2800`). -/
structure SingleStep13AryRGContract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β_UV : ℝ) where
  hβ_UV_nn : 0 ≤ β_UV
  δ_step : ℝ
  hδ_pos : 0 < δ_step
  κ : ℝ
  hκ_pos : 0 < κ
  C_step : ℝ
  hC_nn : 0 ≤ C_step
  hmargin_27_2800 :
    C_step * Real.exp (-κ * β_UV) / (1 - Real.exp (-κ * δ_step)) ≤ 27 / 2800
  bNext : ℝ → ℝ
  hbNext_nn : ∀ b : ℝ, β_UV < b → 0 ≤ bNext b
  hbNext_erode : ∀ b : ℝ, β_UV < b → bNext b ≤ b - δ_step
  hone_step_defect : ∀ b : ℝ, β_UV < b → ∀ M : ℕ, 0 < M →
    swapDefect4D G C.wilsonPlaq b (13 * M) ≤
      swapDefect4D G C.wilsonPlaq (bNext b) M + C_step * Real.exp (-κ * b)

/-- Iterated effective coupling trajectory `iterCoupling S β r` halting once `≤ β_UV`. -/
def iterCoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV) (β : ℝ) : ℕ → ℝ
  | 0 => max β 0
  | r + 1 =>
    let cur := iterCoupling S β r
    if β_UV < cur then S.bNext cur else cur

/-- Multi-step active-prefix bound: if `β_UV < iterCoupling S β k` for all `k < r₀`, then for any `M₀ > 0`,
`swapDefect4D β (13^r₀ * M₀) ≤ swapDefect4D (iterCoupling S β r₀) M₀ + ∑_{k < r₀} C_step * exp(-κ * iterCoupling S β k)`. -/
theorem iterCoupling_prefix_defect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV) (β : ℝ) (hβ_nn : 0 ≤ β)
    (r₀ : ℕ) (hact : ∀ k < r₀, β_UV < iterCoupling S β k)
    {M₀ : ℕ} (hM₀ : 0 < M₀) :
    swapDefect4D G C.wilsonPlaq β (13 ^ r₀ * M₀) ≤
      swapDefect4D G C.wilsonPlaq (iterCoupling S β r₀) M₀ +
        ∑ k ∈ Finset.range r₀, S.C_step * Real.exp (-S.κ * iterCoupling S β k) := by
  induction r₀ generalizing M₀ with
  | zero =>
    have h0_eq : iterCoupling S β 0 = β := max_eq_left hβ_nn
    simp [h0_eq]
  | succ m ih =>
    have hm_act : ∀ k < m, β_UV < iterCoupling S β k := fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
    have hlast_gt : β_UV < iterCoupling S β m := hact m (Nat.lt_succ_self m)
    have hpow : 13 ^ (m + 1) * M₀ = 13 ^ m * (13 * M₀) := by rw [pow_succ]; ring
    have hih := @ih hm_act (13 * M₀) (Nat.mul_pos (by decide) hM₀)
    have h1 : swapDefect4D G C.wilsonPlaq (iterCoupling S β m) (13 * M₀) ≤
        swapDefect4D G C.wilsonPlaq (iterCoupling S β (m + 1)) M₀ +
          S.C_step * Real.exp (-S.κ * iterCoupling S β m) := by
      dsimp [iterCoupling]
      simp only [hlast_gt, ↓reduceIte]
      exact S.hone_step_defect _ hlast_gt M₀ hM₀
    rw [hpow, Finset.sum_range_succ]
    linarith

/-- **BDD4b (`stage1_of_singleStep_13ary_contract`).**
Given a `SingleStep13AryRGContract C β_UV` and a `Stage2_FiniteMeshWindowCert C β_UV`, constructs
`Stage1_FixedBetaCurvatureDescent C (Set.Ici 0) β_UV` across all bare couplings `β ≥ 0` and arbitrarily many
13-ary scales `r` with uniform `ε_RG ≤ 31 / 2800` (`27 / 2800 + 1 / 700 = 31 / 2800`). -/
def stage1_of_singleStep_13ary_contract
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV)
    (S2 : Stage2_FiniteMeshWindowCert C β_UV) :
    Stage1_FixedBetaCurvatureDescent C (Set.Ici 0) β_UV where
  δ_step := S.δ_step
  hδ_pos := S.hδ_pos
  ε_RG := S.C_step * Real.exp (-S.κ * β_UV) / (1 - Real.exp (-S.κ * S.δ_step)) + 1 / 700
  hε_nn := by
    have hq_lt1 : Real.exp (-S.κ * S.δ_step) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [S.hκ_pos, S.hδ_pos])
    have hd : 0 ≤ S.C_step * Real.exp (-S.κ * β_UV) / (1 - Real.exp (-S.κ * S.δ_step)) :=
      div_nonneg (mul_nonneg S.hC_nn (Real.exp_pos _).le) (by linarith)
    linarith
  hε_le := by linarith [S.hmargin_27_2800]
  N_seed := fun _ ↦ 64 * S2.N_0
  hN_seed := fun _ _ ↦ Nat.mul_pos (by decide) S2.hN_0
  B_eff := iterCoupling S
  hbase := fun _ _ ↦ le_rfl
  herode := by
    intro β _ r hgt
    dsimp [iterCoupling]
    simp only [hgt, ↓reduceIte]
    exact S.hbNext_erode _ hgt
  htransfer := by
    classical
    intro β hβ_nn r hr_le
    have hnn : ∀ k : ℕ, 0 ≤ iterCoupling S β k := by
      intro k; induction k with
      | zero => exact le_max_right β 0
      | succ j ih =>
        dsimp [iterCoupling]
        split_ifs with hgt
        · exact S.hbNext_nn _ hgt
        · exact ih
    -- Choose `b_eff := 0 ∈ [0, β_UV]`, where `swapDefect4D 0 N = 0`!
    refine ⟨0, ⟨le_rfl, S.hβ_UV_nn⟩, fun N hN ↦ ?_⟩
    rw [swapDefect4D_beta_zero, zero_add]
    -- Let `r₀ ≤ r` be the least index where `iterCoupling S β r₀ ≤ β_UV`:
    have hex : ∃ k : ℕ, iterCoupling S β k ≤ β_UV := ⟨r, hr_le⟩
    let r₀ : ℕ := Nat.find hex
    have hr₀_le_UV : iterCoupling S β r₀ ≤ β_UV := Nat.find_spec hex
    have hr₀_le_r : r₀ ≤ r := Nat.find_min' hex hr_le
    have hact : ∀ k < r₀, β_UV < iterCoupling S β k := fun k hk ↦ not_le.mp (Nat.find_min hex hk)
    set M₀ : ℕ := 13 ^ (r - r₀) * (64 * S2.N_0) * N
    have hM₀_pos : 0 < M₀ :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (by decide) S2.hN_0)) hN
    have hpow_eq : 13 ^ r * (64 * S2.N_0) * N = 13 ^ r₀ * M₀ := by
      dsimp [M₀]
      have hr_split : r = r₀ + (r - r₀) := (Nat.add_sub_of_le hr₀_le_r).symm
      conv_lhs => rw [hr_split, pow_add]
      ring
    rw [hpow_eq]
    have hpref := iterCoupling_prefix_defect_le S β hβ_nn r₀ hact hM₀_pos
    -- Bound the `r₀`-step sum by `exp_decay_sum_along_erosion_le`:
    have herode_r₀ : ∀ k < r₀, iterCoupling S β (k + 1) ≤ iterCoupling S β k - S.δ_step := by
      intro k hk
      have hgt := hact k hk
      dsimp [iterCoupling]; simp only [hgt, ↓reduceIte]
      exact S.hbNext_erode _ hgt
    have habove_r₀ : ∀ k < r₀, β_UV ≤ iterCoupling S β k := fun k hk ↦ (hact k hk).le
    have hsum_le := exp_decay_sum_along_erosion_le r₀ S.hδ_pos S.hκ_pos S.hC_nn herode_r₀ habove_r₀
    -- Bound `swapDefect4D (iterCoupling S β r₀) M₀ ≤ 1 / 700` via `S2` and `carrier_far`:
    have hall80 := (stage2_implies_compact_window_cold S2).1 (iterCoupling S β r₀) ⟨hnn r₀, hr₀_le_UV⟩
    have h32_le : 32 * (2 * S2.N_0) ≤ M₀ := by
      dsimp [M₀]
      have h13_ge : 1 ≤ 13 ^ (r - r₀) := Nat.one_le_pow _ 13 (by decide)
      calc 32 * (2 * S2.N_0)
          = 1 * (64 * S2.N_0) * 1 := by ring
        _ ≤ 13 ^ (r - r₀) * (64 * S2.N_0) * N :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h13_ge) hN
    have h700 : swapDefect4D G C.wilsonPlaq (iterCoupling S β r₀) M₀ ≤ 1 / 700 :=
      (carrier_far C (iterCoupling S β r₀) (Nat.mul_pos (by decide) S2.hN_0) hall80 h32_le).2
    linarith

/-- **BDD4c (`unboundedCold_of_singleStep_13ary_and_stage2`).**
End-to-end weld: a single-step 13-ary RG contract above `β_UV` together with a Stage-2 finite mesh certificate on
`[0, β_UV]` implies `UnboundedCold (swapDefect4D G C.wilsonPlaq)`. -/
theorem unboundedCold_of_singleStep_13ary_and_stage2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S : SingleStep13AryRGContract C β_UV)
    (S2 : Stage2_FiniteMeshWindowCert C β_UV) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hcof : IsCofinalBareSet (Set.Ici (0 : ℝ)) := fun B ↦ ⟨max B 0, le_max_right B 0, le_max_left B 0⟩
  exact unboundedCold_of_twoStage_vertical_construct hcof (stage1_of_singleStep_13ary_contract S S2) S2

end

end Aperanton.BalabanDefectDescent4D

#print axioms Aperanton.BalabanDefectDescent4D.log_inv_one_sub_le_two_mul
#print axioms Aperanton.BalabanDefectDescent4D.regular_restricted_defect_one_sided_bound
#print axioms Aperanton.BalabanDefectDescent4D.multi_step_blocking_defect_telescope
#print axioms Aperanton.BalabanDefectDescent4D.backward_coupling_floor_of_erosion
#print axioms Aperanton.BalabanDefectDescent4D.exp_decay_sum_along_erosion_le
#print axioms Aperanton.BalabanDefectDescent4D.stage1_of_singleStep_13ary_contract
#print axioms Aperanton.BalabanDefectDescent4D.unboundedCold_of_singleStep_13ary_and_stage2
