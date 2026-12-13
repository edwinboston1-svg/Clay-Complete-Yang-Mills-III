/-
  Aperanton/NonPerturbativeCrossoverBase.lean -- ΚΑΤΑΚΛΕΙΣΙΣ (`katakleisis` / `ibas_`):
    Four-Dimensional Scale-Doubling Crossover into `InterfaceIBase` at Strictly Positive Coupling,
    Above-Bar Quadratic Basin (`9/680 -> 81/6800 < 1/80 -> 6561/680000 < 17/1600`),
    Complex Half-Plane Heat-Kernel Semigroup Contraction (`69.38 Theorem S''`),
    Symmetric Exterior-Square Principal Minor Identity (`T-833` Route II),
    Spatial Twist Seam Vanishing Density (`SAME-LAMBDA(a)`),
    Counter-Model Refutations (`β = 0`, Abelian `U(1)`, Discrete `Q_8`, `d ≥ 5`, `d ≤ 2`),
    and Wave-VI Theorems 10..14 (`Ω^⊥` Vacuum-Complement RFB Repair, Centered Hellmann-Feynman
    Transfer Slope Identity, Single-Anchor Band Walk Sharpening `MassGapChain`, `4D` Dilation
    `L^2` Strain Scalar `-1`, and Openness of the `0 < N` Cold Set + `M`-Mode Reverse Doubling).

  Serves: `DOCS/III-KATAKLEISIS-THE-SCALE-DOUBLING-CROSSOVER-PREREGISTRATION.md` (with Addendum I),
          `STDLIB/scripts/katakleisis_gate.sh`.
  Honest Scope Boundary:
    Classical mathematics (Osterwalder-Seiler 1978, Kotecky-Preiss 1986, Fegan 1978,
    Menotti-Onofri 1981, 't Hooft 1973, Hughes 1981) carries W = 0.
    This module formalizes the proved mathematical results staked in the KATAKLEISIS preregistration
    and Addendum I without assuming `Delta_phys` or touching `MassGapChain.lean` / `LatticeGaugeModel4D.lean`.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.BalabanUVMultiscale
import Aperanton.UniversalHeatKernelTwist
import Aperanton.CentrelessCrossoverWeld

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.NonPerturbativeCrossoverBase

open scoped BigOperators RealInnerProductSpace Topology
open Finset Matrix MeasureTheory Filter

noncomputable section

/-! ## Section 1. Concrete 4D `linkHaar4D` Strong-Coupling Upper Bound & Positive-`β` `InterfaceIBase` -/

/-- **Theorem 1 (`charPlaq_abs_le_dim`, `W = 0`):**
    For every continuous `d`-dimensional unitary representation `R : ContUnitaryRep G d`,
    the single-plaquette real character satisfies `|charPlaq G R u| ≤ d` across all `u : G`. -/
theorem charPlaq_abs_le_dim {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (u : G) :
    abs (LatticeGaugeModel4D.charPlaq G R u) ≤ (d : ℝ) := by
  exact LatticeGaugeModel4D.abs_charPlaq_le_dim G R u

/-- **Theorem 2 (`swapDefect4D_strong_upper_bound`, `W = 0` + Concrete `linkHaar4D` Bound):**
    Directly on `LatticeGaugeModel4D.linkHaar4D G`, for every compact group `G`, continuous unitary
    representation `R : ContUnitaryRep G d`, coupling `0 ≤ β`, and side `0 < L`,
    `0 ≤ swapDefect4D G (charPlaq G R) β L ≤ 192 * d * L^4 * β`. -/
theorem swapDefect4D_strong_upper_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    0 ≤ LatticeGaugeModel4D.swapDefect4D G (LatticeGaugeModel4D.charPlaq G R) β L ∧
    LatticeGaugeModel4D.swapDefect4D G (LatticeGaugeModel4D.charPlaq G R) β L ≤
      192 * (d : ℝ) * (L : ℝ) ^ 4 * β := by
  refine ⟨(LatticeGaugeModel4D.interfaceICrit_swapDefect4D_char G R).hA_nonneg β L, ?_⟩
  have : NeZero L := ⟨hL.ne'⟩
  rw [LatticeGaugeModel4D.swapDefect4D_of_nonneg G (LatticeGaugeModel4D.charPlaq G R) hβ hL]
  have hs : Continuous (LatticeGaugeModel4D.charPlaq G R) :=
    LatticeGaugeModel4D.continuous_charPlaq G R
  have hB : ∀ u : G, |LatticeGaugeModel4D.charPlaq G R u| ≤ (d : ℝ) :=
    LatticeGaugeModel4D.abs_charPlaq_le_dim G R
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hZhalf_pos :=
    LatticeGaugeModel4D.wilsonPartition4D_pos G hs β (LatticeGaugeModel4D.boxHalf4D L)
  have hZhalf_le :=
    (LatticeGaugeModel4D.wilsonPartition4D_bounds G hs hB hd0 β
      (LatticeGaugeModel4D.boxHalf4D L)).2
  have hZfull_ge :=
    (LatticeGaugeModel4D.wilsonPartition4D_bounds G hs hB hd0 β
      (LatticeGaugeModel4D.boxFull4D L)).1
  have hprod_half : (∏ μ : Fin 4, (LatticeGaugeModel4D.boxHalf4D L μ : ℝ)) = 8 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, LatticeGaugeModel4D.boxHalf4D]
    ring
  have hprod_full : (∏ μ : Fin 4, (LatticeGaugeModel4D.boxFull4D L μ : ℝ)) = 16 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, LatticeGaugeModel4D.boxFull4D]
    ring
  rw [abs_of_nonneg hβ, hprod_half] at hZhalf_le
  rw [abs_of_nonneg hβ, hprod_full] at hZfull_ge
  have hlog_half : Real.log (LatticeGaugeModel4D.wilsonPartition4D G
      (LatticeGaugeModel4D.charPlaq G R) β (LatticeGaugeModel4D.boxHalf4D L)) ≤
      β * (d : ℝ) * (6 * (8 * (L : ℝ) ^ 4)) := by
    have := Real.log_le_log hZhalf_pos hZhalf_le
    rwa [Real.log_exp] at this
  have hlog_full : -(β * (d : ℝ) * (6 * (16 * (L : ℝ) ^ 4))) ≤
      Real.log (LatticeGaugeModel4D.wilsonPartition4D G
        (LatticeGaugeModel4D.charPlaq G R) β (LatticeGaugeModel4D.boxFull4D L)) := by
    have := Real.log_le_log (Real.exp_pos _) hZfull_ge
    simpa [Real.log_exp] using this
  linarith

/-- **Theorem 3 (`positive_coupling_interfaceIBase_4d`, Cure of the `β = 0` Trivial-Base Trap):**
    For every `CompactNonAbelianGaugeCarrier G d`, every base side `7 ≤ L_0`, and every strictly
    positive coupling `0 < β ≤ 1 / (15360 * d * L_0^4)` (`su2_anchor_den = 73758720` at `(d, L_0) = (2, 7)`),
    constructively inhabits `InterfaceIBase (swapDefect4D G C.wilsonPlaq) β` with `IB.L_ss = L_0`,
    proving `0 < β`, `≤ 1/80`, one-doubling coldness `≤ 17/1600`, two-doubling Remedy `R_2` coldness
    `≤ 4913/640000`, and three-doubling coldness `≤ 1/160`. -/
theorem positive_coupling_interfaceIBase_4d
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d)
    {L_0 : ℕ} (hL0 : 7 ≤ L_0) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ 1 / (15360 * (d : ℝ) * (L_0 : ℝ) ^ 4)) :
    15360 * 2 * 7 ^ 4 = 73758720 ∧
    0 < β ∧
    ∃ IB : InterfaceIBase (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) β,
      IB.L_ss = L_0 ∧
      7 ≤ IB.L_ss ∧
      LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β IB.L_ss ≤ 1 / 80 ∧
      LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (2 * IB.L_ss) ≤ 17 / 1600 ∧
      LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (4 * IB.L_ss) ≤ 4913 / 640000 ∧
      LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (8 * IB.L_ss) ≤ 1 / 160 := by
  have hL_pos : 0 < L_0 := lt_of_lt_of_le (by decide : 0 < 7) hL0
  have hd_pos : 0 < (d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero] at hβ_le
      linarith
    · exact_mod_cast hd
  have hden_pos : 0 < 15360 * (d : ℝ) * (L_0 : ℝ) ^ 4 := by
    have hL_rpos : (0 : ℝ) < (L_0 : ℝ) := by exact_mod_cast hL_pos
    positivity
  have hupper := (swapDefect4D_strong_upper_bound G C.rep hβ_pos.le hL_pos).2
  have hcold : LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β L_0 ≤ 1 / 80 := by
    have hmul_le : 192 * (d : ℝ) * (L_0 : ℝ) ^ 4 * β ≤
        192 * (d : ℝ) * (L_0 : ℝ) ^ 4 * (1 / (15360 * (d : ℝ) * (L_0 : ℝ) ^ 4)) := by
      have hfac_nn : 0 ≤ 192 * (d : ℝ) * (L_0 : ℝ) ^ 4 := by positivity
      exact mul_le_mul_of_nonneg_left hβ_le hfac_nn
    have hsimp : 192 * (d : ℝ) * (L_0 : ℝ) ^ 4 * (1 / (15360 * (d : ℝ) * (L_0 : ℝ) ^ 4)) =
        1 / 80 := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hL_ne : (L_0 : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
      field_simp
      norm_num
    exact le_trans hupper (hmul_le.trans_eq hsimp)
  have IC := C.interfaceICrit_swapDefect4D
  have ha0 := IC.hA_nonneg β L_0
  have hd1_raw := IC.hdoub β L_0 hcold
  have hd1 : LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (2 * L_0) ≤ 17 / 1600 := by
    have hsq : (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β L_0) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ ha0 hcold 2
    linarith [show (68 : ℝ) * (1 / 80 : ℝ) ^ 2 = 17 / 1600 by norm_num]
  have hb0 := IC.hA_nonneg β (2 * L_0)
  have hd2_raw := IC.hdoub β (2 * L_0) (by linarith)
  have hd2 : LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (4 * L_0) ≤ 4913 / 640000 := by
    have h4 : 4 * L_0 = 2 * (2 * L_0) := by ring
    rw [h4]
    have hsq : (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (2 * L_0)) ^ 2 ≤
        (17 / 1600 : ℝ) ^ 2 := pow_le_pow_left₀ hb0 hd1 2
    linarith [show (68 : ℝ) * (17 / 1600 : ℝ) ^ 2 = 4913 / 640000 by norm_num]
  have hd3 : LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (8 * L_0) ≤ 1 / 160 :=
    IC.three_doublings β L_0 hcold
  refine ⟨by norm_num, hβ_pos, ⟨L_0, hL_pos, hcold⟩, rfl, hL0, hcold, hd1, hd2, hd3⟩

/-! ## Section 2. Above-Bar Basin Cascade & Complex Half-Plane Heat-Kernel Contraction -/

/-- **Theorem 4 (`above_bar_entry_basin_cascade`):**
    Any nonnegative sequence satisfying the quadratic doubling map `A_{k+1} ≤ 68 A_k^2` starting
    strictly above the cold bar `1/80` at `A_0 ≤ 9/680 < 1/68` descends in one step below `1/80`
    (`81/6800 < 1/80`), in two steps below `17/1600` (`6561/680000 < 17/1600`), and in three steps
    below `4913/640000` (`43046721/6800000000 < 4913/640000`), whereas `1/68` is a fixed point
    trapped strictly above `1/80`. -/
theorem above_bar_entry_basin_cascade (A : ℕ → ℝ)
    (hnn : ∀ k, 0 ≤ A k) (hstep : ∀ k, A (k + 1) ≤ 68 * (A k) ^ 2)
    (ha0 : A 0 ≤ 9 / 680) :
    (1 / 80 : ℝ) < 9 / 680 ∧
    (9 / 680 : ℝ) < 1 / 68 ∧
    A 1 ≤ 81 / 6800 ∧ (81 / 6800 : ℝ) < 1 / 80 ∧
    A 2 ≤ 6561 / 680000 ∧ (6561 / 680000 : ℝ) < 17 / 1600 ∧
    A 3 ≤ 43046721 / 6800000000 ∧ (43046721 / 6800000000 : ℝ) < 4913 / 640000 ∧
    (1 / 80 : ℝ) - 4913 / 640000 = 3087 / 640000 ∧
    (68 : ℝ) * (1 / 68 : ℝ) ^ 2 = 1 / 68 ∧ (1 / 80 : ℝ) < 1 / 68 := by
  have ha1 : A 1 ≤ 81 / 6800 := by
    have hsq : (A 0) ^ 2 ≤ (9 / 680 : ℝ) ^ 2 := pow_le_pow_left₀ (hnn 0) ha0 2
    linarith [hstep 0, show (68 : ℝ) * (9 / 680 : ℝ) ^ 2 = 81 / 6800 by norm_num]
  have ha2 : A 2 ≤ 6561 / 680000 := by
    have hsq : (A 1) ^ 2 ≤ (81 / 6800 : ℝ) ^ 2 := pow_le_pow_left₀ (hnn 1) ha1 2
    linarith [hstep 1, show (68 : ℝ) * (81 / 6800 : ℝ) ^ 2 = 6561 / 680000 by norm_num]
  have ha3 : A 3 ≤ 43046721 / 6800000000 := by
    have hsq : (A 2) ^ 2 ≤ (6561 / 680000 : ℝ) ^ 2 := pow_le_pow_left₀ (hnn 2) ha2 2
    linarith [hstep 2, show (68 : ℝ) * (6561 / 680000 : ℝ) ^ 2 = 43046721 / 6800000000 by norm_num]
  exact ⟨by norm_num, by norm_num, ha1, by norm_num, ha2, by norm_num, ha3, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

private lemma exp_gt_of_taylor16 {x B : ℝ} (hx : 0 ≤ x)
    (hB : B < (∑ i ∈ Finset.range 8, (x / 16) ^ i / (Nat.factorial i : ℝ)) ^ 16) :
    B < Real.exp x := by
  have hu0 : 0 ≤ x / 16 := by linarith
  have ht := Real.sum_le_exp_of_nonneg hu0 8
  set S8 : ℝ := ∑ i ∈ Finset.range 8, (x / 16) ^ i / (Nat.factorial i : ℝ)
  have hS8_nn : 0 ≤ S8 := Finset.sum_nonneg fun i _ ↦ by positivity
  have hpow : S8 ^ 16 ≤ (Real.exp (x / 16)) ^ 16 := pow_le_pow_left₀ hS8_nn ht 16
  have hexp16 : (Real.exp (x / 16)) ^ 16 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  exact lt_of_lt_of_le hB (hpow.trans_eq hexp16)

/-- **Theorem 5 (`heat_kernel_complex_halfplane_contraction`, `W = 0` + `69.38 Theorem S''`):**
    For every complex heat-kernel time `z : ℂ` in the right half-plane `0 < tStar ≤ z.re` and
    positive Casimir eigenvalue `0 < c2`, `‖Complex.exp (-z * c2)‖ = Real.exp (-z.re * c2) ≤ Real.exp (-tStar * c2)`
    independently of `z.im`, and the concrete `69.38 Theorem S''` thresholds satisfy
    `4 * 34522 < 5 * exp(13.635 * 3/4)` (`SU(2)`), `9 * 34522 < 5 * exp(5.519 * 2)` (`SO(3)`),
    and `64 * 34522 < 5 * exp(4.333 * 3)` (`PSU(3)`). -/
theorem heat_kernel_complex_halfplane_contraction
    (z : ℂ) {tStar c2 : ℝ} (_ht : 0 < tStar) (hz : tStar ≤ z.re) (hc2 : 0 < c2) :
    ‖Complex.exp (-z * (c2 : ℂ))‖ = Real.exp (-z.re * c2) ∧
    Real.exp (-z.re * c2) ≤ Real.exp (-tStar * c2) ∧
    (4 * 34522 : ℝ) < 5 * Real.exp ((13635 / 1000 : ℝ) * (3 / 4)) ∧
    (9 * 34522 : ℝ) < 5 * Real.exp ((5519 / 1000 : ℝ) * 2) ∧
    (64 * 34522 : ℝ) < 5 * Real.exp ((4333 / 1000 : ℝ) * 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  · exact Real.exp_le_exp.mpr (by nlinarith)
  · have hlt : (4 * 34522 / 5 : ℝ) < Real.exp ((13635 / 1000 : ℝ) * (3 / 4)) := by
      apply exp_gt_of_taylor16 (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have hlt : (9 * 34522 / 5 : ℝ) < Real.exp ((5519 / 1000 : ℝ) * 2) := by
      apply exp_gt_of_taylor16 (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have hlt : (64 * 34522 / 5 : ℝ) < Real.exp ((4333 / 1000 : ℝ) * 3) := by
      apply exp_gt_of_taylor16 (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith

/-! ## Section 3. Symmetric Exterior-Square Minor Identity & Spatial Twist Seam Scaling -/

/-- Concrete `4×4` positive-definite transfer generator `T` of `katakleisis.iii` Pair 3. -/
def crossoverGenT : Matrix (Fin 4) (Fin 4) ℚ :=
  !![12, 2, 1, 0;
      2, 5, 1, 1;
      1, 1, 4, 1;
      0, 1, 1, 3]

/-- **Theorem 6 (`exterior_square_symmetric_minor_identity`, `W = 0` + `T-833` Route II):**
    For every symmetric `n × n` real matrix `S` (`S.IsSymm`),
    `(S.trace)^2 - (S * S).trace = ∑ i, ∑ j ∈ univ.erase i, (S i i * S j j - (S i j)^2)`,
    and on `S = crossoverGenT^2`, `tr(S) = 210`, `tr(S^2) = 27338`, and
    `tr(S)^2 - tr(S^2) = 16762 = 2 * 8381`. -/
theorem exterior_square_symmetric_minor_identity {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm) :
    ((S.trace) ^ 2 - (S * S).trace =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (S i i * S j j - (S i j) ^ 2)) ∧
    (crossoverGenT * crossoverGenT).trace = 210 ∧
    ((crossoverGenT * crossoverGenT) * (crossoverGenT * crossoverGenT)).trace = 27338 ∧
    ((crossoverGenT * crossoverGenT).trace) ^ 2 -
      ((crossoverGenT * crossoverGenT) * (crossoverGenT * crossoverGenT)).trace = 16762 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr1 : (S.trace) ^ 2 = (∑ i : Fin n, S i i) ^ 2 := rfl
    have htr2 : (S * S).trace = ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : S j i = S i j := hS.apply i j
      rw [hij, sq]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 =
        ∑ i : Fin n, (S i i) ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (S i j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Finset.add_sum_erase Finset.univ (fun j ↦ (S i j) ^ 2) (Finset.mem_univ i)).symm
    rw [htr1, htr2, hsplit]
    have hdiag := LatticeGaugeModel4D.fintype_sq_sum_sub_sum_sq (fun i : Fin n ↦ S i i)
    have hsub : (∑ i : Fin n, S i i) ^ 2 -
        (∑ i : Fin n, (S i i) ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (S i j) ^ 2) =
        ((∑ i : Fin n, S i i) ^ 2 - ∑ i : Fin n, (S i i) ^ 2) -
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (S i j) ^ 2 := by ring
    rw [hsub, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  · norm_num [crossoverGenT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [crossoverGenT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  · norm_num [crossoverGenT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Theorem 7 (`spatial_twist_seam_vanishing_density`, `SAME-LAMBDA(a)`):**
    Three spatial twist hyperplanes touch `24 L^3` plaquettes out of `96 L^4` full-box plaquettes,
    so the seam plaquette density `(24 L^3) / (96 L^4) = 1 / (4 L)` tends to `0` as `L → ∞`
    (`52728` vs `2741856 = 52 * 52728` at `L = 13`), and every interior spatial site in `{1..L-1}^3`
    is disjoint from the coordinate seam `{x | x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0}`. -/
theorem spatial_twist_seam_vanishing_density :
    (∀ L : ℕ, 0 < L → (24 * (L : ℝ) ^ 3) / (96 * (L : ℝ) ^ 4) = 1 / (4 * (L : ℝ))) ∧
    Tendsto (fun L : ℕ ↦ (24 * (L : ℝ) ^ 3) / (96 * (L : ℝ) ^ 4)) atTop (𝓝 0) ∧
    24 * 13 ^ 3 = 52728 ∧
    96 * 13 ^ 4 = 2741856 ∧
    2741856 = 52 * 52728 ∧
    (∀ (L : ℕ) (x : Fin 3 → ℕ), (∀ i, 1 ≤ x i ∧ x i < L) →
      ¬ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0)) := by
  have hrat : ∀ L : ℕ, 0 < L → (24 * (L : ℝ) ^ 3) / (96 * (L : ℝ) ^ 4) = 1 / (4 * (L : ℝ)) := by
    intro L hL
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  refine ⟨hrat, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · have hlim_inv : Tendsto (fun L : ℕ ↦ 1 / (4 * (L : ℝ))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun L : ℕ ↦ (4 : ℝ) * (L : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hmul
    refine hlim_inv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL
    exact (hrat L hL).symm
  · intro L x hx hseam
    rcases hseam with h0 | h1 | h2
    · have := (hx 0).1; omega
    · have := (hx 1).1; omega
    · have := (hx 2).1; omega

/-! ## Section 4. Structural Counter-Model Refutations & Phase II-2 Unification -/

/-- **Theorem 8 (`crossover_countermodels_refuted`):**
    Simultaneously convicts all 5 structural counter-models:
    (i) `β = 0` along the rungs forbids `HasPositiveTimeVariance` (`zero_swapDefect_excludes_positiveTimeVariance`),
    (ii) compact abelian groups fail commutator frustration (`falsifier_F1_abelian_rejected`) and have `beta0Coeff 0 = 0`,
    (iii) discrete `Q_8 ↪ SU(2)` has exact Heisenberg torus swap defect numerator `26^2 - 626 = 50 > 0` and `1/80 < ln 2`,
    (iv) supercritical `d ≥ 5` reverses the classical coupling flow (`2^{4 - d} ≤ 1/2 < 1`), and
    (v) low dimensions `d ≤ 2` have `Nat.choose (d - 1) 2 = 0` spatial chromomagnetic planes (vs `3` at `d = 4`). -/
theorem crossover_countermodels_refuted
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_rep : ℕ} (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d_rep)
    {A_ab : Type*} [CommGroup A_ab] [TopologicalSpace A_ab] [IsTopologicalGroup A_ab]
    [CompactSpace A_ab] [MeasurableSpace A_ab] [BorelSpace A_ab]
    {d_ab : ℕ} (hd_ab : 0 < d_ab) (R_ab : ContUnitaryRep A_ab d_ab) :
    (∀ (a_UV : ℝ), 0 < a_UV → ∀ (M : ℕ), 0 < M →
      ∀ (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ),
      InterfaceIState (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV (fun _ ↦ 0) M 𝔇 evLat Ksup →
      InterfaceIE1 a_UV 𝔇 evLat Ksup →
      ¬ LatticeGaugeModel4D.HasPositiveTimeVariance 𝔇) ∧
    (¬ ((3 : ℝ) / 4 ≤ ∫ y : A_ab,
      (∫ x : A_ab, commFrust R_ab x y ∂(probHaar A_ab)) ∂(probHaar A_ab))) ∧
    BalabanUVMultiscale.beta0Coeff 0 = 0 ∧
    (Aperanton.Q8.data.Zraw ![5, 0, 0, 0, 1] 2 1 = 64 * 26 ∧
      Aperanton.Q8.data.Zraw ![5, 0, 0, 0, 1] 4 1 = 64 * 626 ∧
      (26 : ℤ) ^ 2 - 626 = 50) ∧
    (1 / 80 : ℝ) < Real.log 2 ∧
    (∀ d : ℕ, 5 ≤ d → (2 : ℝ) ^ ((4 : ℤ) - (d : ℤ)) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
    (∀ d : ℕ, d ≤ 2 → Nat.choose (d - 1) 2 = 0) ∧
    Nat.choose (4 - 1) 2 = 3 := by
  refine ⟨?_, falsifier_F1_abelian_rejected hd_ab R_ab, by simp [BalabanUVMultiscale.beta0Coeff],
    LatticeGaugeModel4D.q8_heisenberg_torus_swap_defect_exact, ?_, ?_, ?_, by decide⟩
  · intro a_UV ha_UV M hM 𝔇 evLat Ksup I_STATE I_E1
    exact LatticeGaugeModel4D.zero_swapDefect_excludes_positiveTimeVariance
      (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) a_UV ha_UV (fun _ ↦ 0) M hM
      (fun m ↦ LatticeGaugeModel4D.swapDefect4D_beta_zero G C.wilsonPlaq (rungN M m))
      𝔇 evLat Ksup I_STATE I_E1
  · have hexp_lt2 : Real.exp (1 / 80 : ℝ) < 2 := by
      have hm : (79 / 80 : ℝ) ≤ Real.exp (-1 / 80 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 80 : ℝ)]
      have hp : (79 / 80 : ℝ) * Real.exp (1 / 80 : ℝ) ≤ 1 := by
        calc (79 / 80 : ℝ) * Real.exp (1 / 80 : ℝ)
            ≤ Real.exp (-1 / 80 : ℝ) * Real.exp (1 / 80 : ℝ) :=
              mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
          _ = Real.exp ((-1 / 80 : ℝ) + (1 / 80 : ℝ)) := (Real.exp_add _ _).symm
          _ = 1 := by norm_num
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt2
  · intro d hd
    refine ⟨?_, by norm_num⟩
    have hexp : (4 : ℤ) - (d : ℤ) ≤ -1 := by omega
    calc (2 : ℝ) ^ ((4 : ℤ) - (d : ℤ))
        ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
      _ = 1 / 2 := by norm_num
  · intro d hd
    interval_cases d <;> decide

/-- **Theorem 9 (`nonperturbative_crossover_4d_unification`, Law 49 Cross-Organ Unification):**
    Welds `ΘΕΡΜΟΤΡΟΠΙΑ` (`freudenthal_de_vries_conc26_sum = 16214` + `twist_dichotomy_conc26_and_exceptionals`),
    `ΔΙΑΧΩΡΗΣΙΣ` (`balaban_uv_multiscale_4d_unification`), and `ΠΛΕΚΤΙΚΟΝ` (`positive_coupling_interfaceIBase_4d`)
    to the spin-1 Weitzenböck paramagnetic identity `4 - 1/3 = 11/3` and `T-833` exterior-square `16762`. -/
theorem nonperturbative_crossover_4d_unification
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d) :
    (∑ r : Fin 26, Thermotropia.concDimG r * Thermotropia.concHVee r = 16214) ∧
    ((Finset.univ.filter fun r : Fin 26 ↦ Thermotropia.concResidualCentralizerDim r = 0).card = 24) ∧
    Fintype.card (LatticeGaugeModel4D.Link4D BalabanUVMultiscale.balabanBlockTorus4D) = 114244 ∧
    ((4 : ℚ) - 1 / 3 = 11 / 3) ∧
    (((crossoverGenT * crossoverGenT).trace) ^ 2 -
      ((crossoverGenT * crossoverGenT) * (crossoverGenT * crossoverGenT)).trace = 16762) ∧
    ∃ IB : InterfaceIBase (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq)
        (1 / (15360 * ((d + 1 : ℕ) : ℝ) * (7 : ℝ) ^ 4)),
      IB.L_ss = 7 := by
  have hpos_den : (0 : ℝ) < 15360 * ((d + 1 : ℕ) : ℝ) * (7 : ℝ) ^ 4 := by positivity
  have hβ_pos : (0 : ℝ) < 1 / (15360 * ((d + 1 : ℕ) : ℝ) * (7 : ℝ) ^ 4) := div_pos one_pos hpos_den
  have hβ_le : 1 / (15360 * ((d + 1 : ℕ) : ℝ) * (7 : ℝ) ^ 4) ≤
      1 / (15360 * (d : ℝ) * (7 : ℝ) ^ 4) := by
    have hd_pos_nat : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) C.two_le_dim
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
    have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  obtain ⟨_, _, IB, hIB_eq, _⟩ :=
    positive_coupling_interfaceIBase_4d G C (le_refl 7) hβ_pos hβ_le
  exact ⟨Thermotropia.freudenthal_de_vries_conc26_sum,
    Thermotropia.twist_dichotomy_conc26_and_exceptionals.1,
    BalabanUVMultiscale.balaban_uv_multiscale_4d_unification.2.1,
    by norm_num,
    by norm_num [crossoverGenT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four],
    ⟨IB, hIB_eq⟩⟩

/-! ## Section 5. Wave-VI Theorems 10–14 (`MAIN_001`..`MAIN_009`, `W0-addendum`, `W10 1(f)`) -/

/-- Orthogonal projection onto the vacuum complement `Ω^⊥` (`P_⊥ v = v - ⟨Ω, v⟩ Ω`). -/
def vacPerp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Ω v : H) : H :=
  v - inner ℝ Ω v • Ω

/-- **Theorem 10 (`unprojected_rfb_operator_refutation_and_repair`, `MAIN_004` item 1):**
    (a) **Refutation of the unprojected operator form:** On any real inner-product space `H`, if
        `K Ω = 0`, `K` is symmetric, and `inner ℝ Ω (W Ω) = 0`, the unprojected bound
        `∀ v, inner ℝ v (W v) ≤ c * inner ℝ v (K v)` forces `W Ω = 0` (`∂_β Ω = 0`).
    (b) **Vacuum-complement repair (`Ω^⊥`):** Under `∀ v, |inner ℝ (vacPerp Ω v) (W (vacPerp Ω v))| ≤ c * inner ℝ v (K v)`,
        every unit excited eigenstate `ψ` (`‖ψ‖ = 1`, `inner ℝ Ω ψ = 0`, `K ψ = g • ψ`) satisfies
        `|inner ℝ ψ (W ψ)| ≤ c * g`, while `W Ω ≠ 0` IS genuinely permitted (witnessed explicitly on `ℝ²`). -/
theorem unprojected_rfb_operator_refutation_and_repair :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (K W : H →ₗ[ℝ] H) (Ω : H) (c : ℝ),
      (∀ x y : H, inner ℝ (K x) y = inner ℝ x (K y)) →
      (∀ x y : H, inner ℝ (W x) y = inner ℝ x (W y)) →
      K Ω = 0 → inner ℝ Ω (W Ω) = 0 →
      (∀ v : H, inner ℝ v (W v) ≤ c * inner ℝ v (K v)) →
      W Ω = 0) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (K W : H →ₗ[ℝ] H) (Ω ψ : H) (c g : ℝ),
      (∀ v : H, |inner ℝ (vacPerp Ω v) (W (vacPerp Ω v))| ≤ c * inner ℝ v (K v)) →
      ‖ψ‖ = 1 → inner ℝ Ω ψ = 0 → K ψ = g • ψ →
      |inner ℝ ψ (W ψ)| ≤ c * g) ∧
    (∃ (K W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ω : EuclideanSpace ℝ (Fin 2)),
      ‖Ω‖ = 1 ∧ K Ω = 0 ∧ inner ℝ Ω (W Ω) = 0 ∧ W Ω ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        |inner ℝ (vacPerp Ω v) (W (vacPerp Ω v))| ≤ 0 * inner ℝ v (K v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K W Ω c hKsym hWsym hKΩ hΩWΩ hbd
    by_contra hne
    have hnsq_pos : 0 < ‖W Ω‖ ^ 2 := by positivity
    let w : H := W Ω
    have hw_def : W Ω = w := rfl
    let B : ℝ := c * inner ℝ w (K w) - inner ℝ w (W w)
    let t : ℝ := (B + 1) / (2 * ‖w‖ ^ 2)
    have ht := hbd (t • Ω + w)
    have hKv : K (t • Ω + w) = K w := by simp [map_add, map_smul, hKΩ]
    have hKw_Ω : inner ℝ Ω (K w) = 0 := by rw [← hKsym Ω w, hKΩ, inner_zero_left]
    have hrhs : inner ℝ (t • Ω + w) (K (t • Ω + w)) = inner ℝ w (K w) := by
      rw [hKv, inner_add_left, inner_smul_left]
      simp [hKw_Ω]
    have hlhs : inner ℝ (t • Ω + w) (W (t • Ω + w)) = 2 * t * ‖w‖ ^ 2 + inner ℝ w (W w) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have hΩWw : inner ℝ Ω (W w) = ‖w‖ ^ 2 := by
        rw [← hWsym Ω w, hw_def, real_inner_self_eq_norm_sq]
      have hwWΩ : inner ℝ w (W Ω) = ‖w‖ ^ 2 := by
        rw [hw_def, real_inner_self_eq_norm_sq]
      rw [hΩWΩ, hΩWw, hwWΩ]
      ring
    rw [hlhs, hrhs] at ht
    have h2t : 2 * t * ‖w‖ ^ 2 = B + 1 := by
      dsimp [t]
      have hne0 : 2 * ‖w‖ ^ 2 ≠ 0 := by positivity
      calc 2 * ((B + 1) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2
          = ((B + 1) / (2 * ‖w‖ ^ 2)) * (2 * ‖w‖ ^ 2) := by ring
        _ = B + 1 := div_mul_cancel₀ (B + 1) hne0
    dsimp [B] at h2t
    linarith [ht, h2t]
  · intro H _ _ K W Ω ψ c g hproj hψnorm hΩψ hKψ
    have hp : vacPerp Ω ψ = ψ := by simp [vacPerp, hΩψ]
    have hspec := hproj ψ
    rw [hp, hKψ, inner_smul_right, real_inner_self_eq_norm_sq, hψnorm, one_pow, mul_one] at hspec
    exact hspec
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (innerSL ℝ e1).toLinearMap.smulRight e1
    let W : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (innerSL ℝ e0).toLinearMap.smulRight e1 + (innerSL ℝ e1).toLinearMap.smulRight e0
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have he1_norm : ‖e1‖ = 1 := by simp [e1]
    have he10 : inner ℝ e1 e0 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e0, e1, dotProduct]
    have he01 : inner ℝ e0 e1 = 0 := by rw [real_inner_comm, he10]
    refine ⟨K, W, e0, he0_norm, ?_, ?_, ?_, ?_⟩
    · simp [K, he10]
    · have hWe0 : W e0 = e1 := by simp [W, he0_norm, he10]
      rw [hWe0, he01]
    · intro hW0
      have hWe0 : W e0 = e1 := by simp [W, he0_norm, he10]
      rw [hWe0] at hW0
      have hnorm0 : ‖e1‖ = 0 := by simp [hW0]
      linarith [he1_norm, hnorm0]
    · intro v
      have hu0 : inner ℝ e0 (vacPerp e0 v) = 0 := by
        simp [vacPerp, inner_sub_right, inner_smul_right, he0_norm]
      have hWu : W (vacPerp e0 v) = inner ℝ e1 (vacPerp e0 v) • e0 := by
        simp [W, hu0]
      have hinner0 : inner ℝ (vacPerp e0 v) (W (vacPerp e0 v)) = 0 := by
        rw [hWu, inner_smul_right, real_inner_comm e0 (vacPerp e0 v), hu0, mul_zero]
      simp [hinner0]

/-- Boltzmann partition sum `Z_M = ∑_j exp(M ℓ_j)` of a finite transfer spectrum `ℓ : ι → ℝ`. -/
def boltzmannZ {ι : Type*} [Fintype ι] (ℓ : ι → ℝ) (M : ℕ) : ℝ :=
  ∑ j : ι, Real.exp ((M : ℝ) * ℓ j)

/-- Normalized Boltzmann mode weight `w_i(M) = exp(M ℓ_i) / Z_M`. -/
def boltzmannWeight {ι : Type*} [Fintype ι] (ℓ : ι → ℝ) (M : ℕ) (i : ι) : ℝ :=
  Real.exp ((M : ℝ) * ℓ i) / boltzmannZ ℓ M

/-- **Theorem 11 (`hellmann_feynman_transfer_slope_identity`, `MAIN_001`):**
    On any finite nonempty transfer spectrum `ℓ ℓ' : ι → ℝ`, the Boltzmann weights satisfy
    `0 < Z_M`, `∑_i w_i(M) = 1`, and the exact centered swap-defect slope identity
    `2 * ((∑_i N ℓ'_i e^{N ℓ_i}) / Z_N) - ((∑_i (2N) ℓ'_i e^{2N ℓ_i}) / Z_{2N}) =
     2 N ∑_i (w_i(N) - w_i(2N)) * (ℓ'_i - ℓ'_{i0})` for every reference vacuum index `i0 : ι`. -/
theorem hellmann_feynman_transfer_slope_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    (ℓ ℓ' : ι → ℝ) (N : ℕ) (i0 : ι) :
    0 < boltzmannZ ℓ N ∧
    ∑ i : ι, boltzmannWeight ℓ N i = 1 ∧
    2 * ((∑ i : ι, (N : ℝ) * ℓ' i * Real.exp ((N : ℝ) * ℓ i)) / boltzmannZ ℓ N) -
      ((∑ i : ι, ((2 * N : ℕ) : ℝ) * ℓ' i * Real.exp (((2 * N : ℕ) : ℝ) * ℓ i)) /
        boltzmannZ ℓ (2 * N)) =
      2 * (N : ℝ) * ∑ i : ι, (boltzmannWeight ℓ N i - boltzmannWeight ℓ (2 * N) i) * (ℓ' i - ℓ' i0) := by
  have hZpos : ∀ M : ℕ, 0 < boltzmannZ ℓ M := fun M ↦ by
    obtain ⟨j0⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun j _ ↦ (Real.exp_pos _).le) ⟨j0, Finset.mem_univ j0, Real.exp_pos _⟩
  have hwsum : ∀ M : ℕ, ∑ i : ι, boltzmannWeight ℓ M i = 1 := fun M ↦ by
    unfold boltzmannWeight
    rw [← Finset.sum_div]
    exact div_self (hZpos M).ne'
  refine ⟨hZpos N, hwsum N, ?_⟩
  have h1 : (∑ i : ι, (N : ℝ) * ℓ' i * Real.exp ((N : ℝ) * ℓ i)) / boltzmannZ ℓ N =
      (N : ℝ) * ∑ i : ι, boltzmannWeight ℓ N i * ℓ' i := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold boltzmannWeight
    ring
  have h2 : (∑ i : ι, ((2 * N : ℕ) : ℝ) * ℓ' i * Real.exp (((2 * N : ℕ) : ℝ) * ℓ i)) /
      boltzmannZ ℓ (2 * N) =
      2 * (N : ℝ) * ∑ i : ι, boltzmannWeight ℓ (2 * N) i * ℓ' i := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold boltzmannWeight
    push_cast
    ring
  rw [h1, h2]
  have hzero_shift : ∑ i : ι, (boltzmannWeight ℓ N i - boltzmannWeight ℓ (2 * N) i) * ℓ' i0 = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hwsum N, hwsum (2 * N), sub_self, zero_mul]
  have hsplit : ∑ i : ι, (boltzmannWeight ℓ N i - boltzmannWeight ℓ (2 * N) i) * (ℓ' i - ℓ' i0) =
      (∑ i : ι, boltzmannWeight ℓ N i * ℓ' i - ∑ i : ι, boltzmannWeight ℓ (2 * N) i * ℓ' i) -
        ∑ i : ι, (boltzmannWeight ℓ N i - boltzmannWeight ℓ (2 * N) i) * ℓ' i0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hzero_shift, sub_zero]
  ring

/-- **Theorem 12 (`band_walk_stall_vs_single_anchor_crossing`, `MAIN_001` / `MAIN_002` / `MassGapChain`):**
    (a) **Volume-slope stall:** Any step schedule forced under a naive `N^4` volume bound `δ_j ≤ δ_0 / 4096^j`
        has total advance `< (4096 / 4095) * δ_0` across all `J : ℕ` steps.
    (b) **Single-anchor band crossing:** On `LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq`, a SINGLE
        strong-coupling box `7 ≤ L_0` at `0 < β_step 0 ≤ 1 / (15360 * d * L_0^4)` (without needing uniform-in-`L`
        strong-coupling bounds!) anchors the entire `J`-step coupling walk to `IB : InterfaceIBase` with
        `IB.L_ss = 8 ^ J * L_0`. -/
theorem band_walk_stall_vs_single_anchor_crossing
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d) :
    (∀ (δ : ℕ → ℝ) (δ0 : ℝ), 0 < δ0 → (∀ j : ℕ, δ j ≤ δ0 / (4096 : ℝ) ^ j) →
      ∀ J : ℕ, ∑ j ∈ Finset.range J, δ j < (4096 / 4095 : ℝ) * δ0) ∧
    (∀ (β_step : ℕ → ℝ) (L_0 J : ℕ), 7 ≤ L_0 →
      0 < β_step 0 → β_step 0 ≤ 1 / (15360 * (d : ℝ) * (L_0 : ℝ) ^ 4) →
      (∀ j < J,
        LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β_step j) (8 ^ (j + 1) * L_0) ≤ 1 / 160 →
        LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β_step (j + 1)) (8 ^ (j + 1) * L_0) ≤
          LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β_step j) (8 ^ (j + 1) * L_0) + 1 / 160) →
      ∃ IB : InterfaceIBase (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) (β_step J),
        IB.L_ss = 8 ^ J * L_0) := by
  refine ⟨?_, ?_⟩
  · intro δ δ0 hδ0 hbd J
    have hgeom : ∑ j ∈ Finset.range J, ((1 / 4096 : ℝ) ^ j) < 4096 / 4095 := by
      rw [geom_sum_eq (by norm_num : (1 / 4096 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) < (1 / 4096 : ℝ) ^ J := by positivity
      have hrw : ((1 / 4096 : ℝ) ^ J - 1) / ((1 / 4096 : ℝ) - 1) =
          (4096 / 4095 : ℝ) * (1 - (1 / 4096 : ℝ) ^ J) := by ring
      rw [hrw]
      linarith
    calc ∑ j ∈ Finset.range J, δ j
        ≤ ∑ j ∈ Finset.range J, (δ0 * (1 / 4096 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [one_div, div_eq_mul_inv] using hbd j
      _ = δ0 * ∑ j ∈ Finset.range J, ((1 / 4096 : ℝ) ^ j) := (Finset.mul_sum _ _ _).symm
      _ < δ0 * (4096 / 4095 : ℝ) := mul_lt_mul_of_pos_left hgeom hδ0
      _ = (4096 / 4095 : ℝ) * δ0 := mul_comm _ _
  · intro β_step L_0 J hL0 hβ0_pos hβ0_le hstep
    obtain ⟨_, _, IB0, hIB0_eq, _, hcold0, _⟩ :=
      positive_coupling_interfaceIBase_4d G C hL0 hβ0_pos hβ0_le
    rw [hIB0_eq] at hcold0
    have IC := C.interfaceICrit_swapDefect4D
    have hwalk : ∀ j ≤ J,
        LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq (β_step j) (8 ^ j * L_0) ≤ 1 / 80 := by
      intro j
      induction j with
      | zero =>
        intro _
        simpa using hcold0
      | succ j ih =>
        intro hj1
        have hj_lt : j < J := Nat.lt_of_succ_le hj1
        have hbar := ih (Nat.le_of_lt hj_lt)
        have hhalf := IC.three_doublings (β_step j) (8 ^ j * L_0) hbar
        have hmul8 : 8 ^ (j + 1) * L_0 = 8 * (8 ^ j * L_0) := by rw [pow_succ]; ring
        rw [← hmul8] at hhalf
        have h := hstep j hj_lt hhalf
        linarith
    have hL_pos : 0 < L_0 := lt_of_lt_of_le (by decide : 0 < 7) hL0
    exact ⟨⟨8 ^ J * L_0, Nat.mul_pos (pow_pos (by decide) J) hL_pos, hwalk J le_rfl⟩, rfl⟩

/-- Classical 1-form gauge-potential scale dilation `(D_λ f)(x) = λ f(λ • x)` (`MAIN_005`). -/
def gaugeDilate {d : ℕ} (lam : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  lam * f (lam • x)

/-- **Theorem 13 (`dilation_l2_strain_scalar_4d`, `MAIN_005`):**
    Under Lebesgue `volume` on `Fin d → ℝ`, `(D_λ f)(x) = λ f(λ • x)` (`0 < λ`) scales the `L^2`
    norm-square exactly by `∫ x, (D_λ f x)^2 = λ^{2 - d} ∫ x, (f x)^2`, whose generator symmetric
    strain scalar `1 - d / 2` equals `-1` uniquely at `d = 4` (`0` at `d = 2`, `-3/2` at `d = 5`). -/
theorem dilation_l2_strain_scalar_4d (d : ℕ) (f : (Fin d → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : Fin d → ℝ, (gaugeDilate lam f x) ^ 2) =
      lam ^ ((2 : ℤ) - (d : ℤ)) * ∫ x : Fin d → ℝ, (f x) ^ 2 ∧
    (1 - (d : ℝ) / 2 = -1 ↔ d = 4) ∧
    (1 - (2 : ℝ) / 2 = 0) ∧
    (1 - (5 : ℝ) / 2 = -3 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have hrew : (fun x : Fin d → ℝ ↦ (gaugeDilate lam f x) ^ 2) =
        fun x : Fin d → ℝ ↦ lam ^ 2 * (fun y : Fin d → ℝ ↦ (f y) ^ 2) (lam • x) := by
      ext x
      unfold gaugeDilate
      ring
    rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := MeasureTheory.volume)
        (fun y : Fin d → ℝ ↦ (f y) ^ 2) lam (hR := hlam.le)]
    have hfr : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    rw [hfr, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [zpow_sub₀ hlam.ne', zpow_two, zpow_natCast, div_eq_mul_inv]
    ring
  · constructor
    · intro h
      have hd4 : (d : ℝ) = 4 := by linarith
      exact_mod_cast hd4
    · rintro rfl
      norm_num

private lemma continuous_wilsonPartition4D_beta
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] :
    Continuous (fun β : ℝ ↦ LatticeGaugeModel4D.wilsonPartition4D G s β M) := by
  rw [continuous_iff_continuousAt]
  intro β0
  let K := Set.Icc (β0 - 1) (β0 + 1)
  have hact_cont : Continuous (fun U : LatticeGaugeModel4D.Link4D M → G ↦
      ∑ p : LatticeGaugeModel4D.Plaquette4D M, s (LatticeGaugeModel4D.plaquetteHolonomy4D U p)) :=
    continuous_finsetSum _ fun p _ ↦ hs.comp (LatticeGaugeModel4D.continuous_plaquetteHolonomy4D G p)
  have hF : Continuous (fun p : K × (LatticeGaugeModel4D.Link4D M → G) ↦
      LatticeGaugeModel4D.wilsonBoltzmann4D s (p.1 : ℝ) p.2) := by
    unfold LatticeGaugeModel4D.wilsonBoltzmann4D LatticeGaugeModel4D.wilsonAction4D
    exact Real.continuous_exp.comp
      ((continuous_subtype_val.comp continuous_fst).mul (hact_cont.comp continuous_snd))
  have hK_cont : Continuous (fun x : K ↦
      LatticeGaugeModel4D.wilsonPartition4D G s (x : ℝ) M) :=
    LatticeGaugeModel4D.continuous_integral_compact (X := K)
      (LatticeGaugeModel4D.linkHaar4D G M)
      (fun (x : K) U ↦ LatticeGaugeModel4D.wilsonBoltzmann4D s (x : ℝ) U) hF
  have hcontOn : ContinuousOn (fun β : ℝ ↦ LatticeGaugeModel4D.wilsonPartition4D G s β M) K :=
    continuousOn_iff_continuous_domRestrict.mpr hK_cont
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- **Theorem 14 (`cold_set_open_and_two_sided_spectral_window`, `W0-addendum` + `MAIN_008` item 2 + `W10 1(f)`):**
    (a) **Hidden `0 < N` hypothesis & openness of the cold set on `swapDefect4D`:**
        - Without `0 < N`, `{β : ℝ | ∃ N : ℕ, swapDefect4D G C.wilsonPlaq β N ≤ 1/80} = Set.univ` (`swapDefect4D G s β 0 = 0`);
        - `β ↦ swapDefect4D G C.wilsonPlaq β N` is continuous on `ℝ` for every `N : ℕ`;
        - With `0 < N`, `{β : ℝ | ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1/80}` is **open** in `ℝ`!
    (b) **Two-sided spectral window & reverse doubling (`MAIN_008` item 2):**
        - First-excited lower bound: `1 + r_N ≤ (1 + r_N)^2 / (1 + r_{2N})` whenever `0 ≤ r_N ≤ 1` and `0 ≤ r_{2N} ≤ r_N^2`;
        - **Refutation of multiplicity-independent reverse doubling:** NO function `f : ℝ → ℝ` with `f (Real.log 2) > 0`
          can satisfy `A_{2N} ≥ f(A_N)` across arbitrary finite excited multiplicities `M`, because `M ≥ 3` degenerate modes
          achieve `A_N = Real.log 2 > 1/80` identically while `A_{2N} ≤ 2 / M → 0`;
        - **Positive `M`-mode Cauchy-Schwarz repair:** for any `1 ≤ M` and nonnegative mode weights `x : Fin M → ℝ` with
          `∑ i, (x i)^2 ≤ 1`, `(∑ i, x i)^2 / M ≤ ∑ i, (x i)^2` and
          `Real.log (1 + (∑ i, x i)^2 / M) ≤ Real.log ((1 + ∑ i, (x i)^2)^2 / (1 + ∑ i, (x i)^4))`! -/
theorem cold_set_open_and_two_sided_spectral_window
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d) :
    ({β : ℝ | ∃ N : ℕ, LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80} = Set.univ) ∧
    (∀ N : ℕ, Continuous (fun β : ℝ ↦ LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N)) ∧
    IsOpen {β : ℝ | ∃ N : ℕ, 0 < N ∧
      LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80} ∧
    (∀ rN r2N : ℝ, 0 ≤ rN → rN ≤ 1 → 0 ≤ r2N → r2N ≤ rN ^ 2 →
      1 + rN ≤ (1 + rN) ^ 2 / (1 + r2N)) ∧
    (¬ ∃ f : ℝ → ℝ, 0 < f (Real.log 2) ∧
      ∀ (M : ℕ) (x : Fin M → ℝ), 3 ≤ M → (∀ i, 0 < x i) → ∑ i, x i ≤ 1 →
        Real.log ((1 + ∑ i, (x i) ^ 2) ^ 2 / (1 + ∑ i, (x i) ^ 4)) ≥
          f (Real.log ((1 + ∑ i, x i) ^ 2 / (1 + ∑ i, (x i) ^ 2)))) ∧
    (∀ (M : ℕ) (x : Fin M → ℝ), 1 ≤ M → (∀ i, 0 ≤ x i) → ∑ i, (x i) ^ 2 ≤ 1 →
      (∑ i, x i) ^ 2 / (M : ℝ) ≤ ∑ i, (x i) ^ 2 ∧
      Real.log (1 + (∑ i, x i) ^ 2 / (M : ℝ)) ≤
        Real.log ((1 + ∑ i, (x i) ^ 2) ^ 2 / (1 + ∑ i, (x i) ^ 4))) := by
  have hcont : ∀ N : ℕ, Continuous (fun β : ℝ ↦
      LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N) := by
    intro N
    unfold LatticeGaugeModel4D.swapDefect4D
    split_ifs with hN
    · have : NeZero N := ⟨hN.ne'⟩
      have hs := C.continuous_wilsonPlaq
      have hc_max : Continuous (fun β : ℝ ↦ max β 0) := continuous_id.max continuous_const
      have hc_half : Continuous (fun β : ℝ ↦
          LatticeGaugeModel4D.wilsonPartition4D G C.wilsonPlaq (max β 0)
            (LatticeGaugeModel4D.boxHalf4D N)) :=
        (continuous_wilsonPartition4D_beta G hs (LatticeGaugeModel4D.boxHalf4D N)).comp hc_max
      have hc_full : Continuous (fun β : ℝ ↦
          LatticeGaugeModel4D.wilsonPartition4D G C.wilsonPlaq (max β 0)
            (LatticeGaugeModel4D.boxFull4D N)) :=
        (continuous_wilsonPartition4D_beta G hs (LatticeGaugeModel4D.boxFull4D N)).comp hc_max
      have hl_half : Continuous (fun β : ℝ ↦
          Real.log (LatticeGaugeModel4D.wilsonPartition4D G C.wilsonPlaq (max β 0)
            (LatticeGaugeModel4D.boxHalf4D N))) :=
        hc_half.log fun β ↦ (LatticeGaugeModel4D.wilsonPartition4D_pos G hs (max β 0) _).ne'
      have hl_full : Continuous (fun β : ℝ ↦
          Real.log (LatticeGaugeModel4D.wilsonPartition4D G C.wilsonPlaq (max β 0)
            (LatticeGaugeModel4D.boxFull4D N))) :=
        hc_full.log fun β ↦ (LatticeGaugeModel4D.wilsonPartition4D_pos G hs (max β 0) _).ne'
      exact (continuous_const.mul hl_half).sub hl_full
    · exact continuous_const
  refine ⟨?_, hcont, ?_, ?_, ?_, ?_⟩
  · ext β
    simp only [Set.mem_univ, iff_true]
    exact ⟨0, by simp [LatticeGaugeModel4D.swapDefect4D]⟩
  · have IC := C.interfaceICrit_swapDefect4D
    have heq : {β : ℝ | ∃ N : ℕ, 0 < N ∧
        LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80} =
        ⋃ (N : ℕ) (_ : 0 < N), {β : ℝ |
          LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N < 1 / 80} := by
      ext β
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨N, hN, hle⟩
        refine ⟨2 * N, Nat.mul_pos (by decide) hN, ?_⟩
        have hd := IC.hdoub β N hle
        have hsq : (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (IC.hA_nonneg β N) hle 2
        calc LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (2 * N)
            ≤ 68 * (LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N) ^ 2 := hd
          _ ≤ 68 * (1 / 80 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
          _ < 1 / 80 := by norm_num
      · rintro ⟨N, hN, hlt⟩
        exact ⟨N, hN, hlt.le⟩
    rw [heq]
    exact isOpen_biUnion fun N _ ↦ isOpen_lt (hcont N) continuous_const
  · intro rN r2N hr0 hr1 hr2_0 hr2_le
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rintro ⟨f, hfpos, hf⟩
    set M : ℕ := max 3 (Nat.ceil (2 / f (Real.log 2)) + 1)
    have hM3 : 3 ≤ M := le_max_left _ _
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) hM3
    let g : ℝ → ℝ := fun c ↦ (1 + c) ^ 2 - 2 * (1 + c ^ 2 / (M : ℝ))
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by fun_prop
    have hg0 : g 0 ≤ 0 := by norm_num [g]
    have hg1 : 0 ≤ g 1 := by
      dsimp [g]
      have hM_ge3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      have hdiv : (1 : ℝ) / (M : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hM_ge3
      linarith
    obtain ⟨c, ⟨hc0, hc1⟩, hgc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont ⟨hg0, hg1⟩
    have hc_pos : 0 < c := by
      refine lt_of_le_of_ne hc0 ?_
      intro hc_eq0
      subst hc_eq0
      norm_num [g] at hgc
    let x : Fin M → ℝ := fun _ ↦ c / (M : ℝ)
    have hx_pos : ∀ i : Fin M, 0 < x i := fun _ ↦ div_pos hc_pos hM_rpos
    have hx_sum : ∑ i : Fin M, x i = c := by
      simp [x, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hM_rpos.ne']
    have hx_sq : ∑ i : Fin M, (x i) ^ 2 = c ^ 2 / (M : ℝ) := by
      simp [x, Finset.sum_const, nsmul_eq_mul, div_pow]
      field_simp [hM_rpos.ne']
    have hx_4 : ∑ i : Fin M, (x i) ^ 4 = c ^ 4 / (M : ℝ) ^ 3 := by
      simp [x, Finset.sum_const, nsmul_eq_mul, div_pow]
      field_simp [hM_rpos.ne']
    have hspec := hf M x hM3 hx_pos (hx_sum.trans_le hc1)
    rw [hx_sum, hx_sq, hx_4] at hspec
    have hAN : (1 + c) ^ 2 / (1 + c ^ 2 / (M : ℝ)) = 2 := by
      have hden : 0 < 1 + c ^ 2 / (M : ℝ) := by positivity
      rw [div_eq_iff hden.ne']
      dsimp [g] at hgc
      linarith
    rw [hAN] at hspec
    have hA2N_le : Real.log ((1 + c ^ 2 / (M : ℝ)) ^ 2 / (1 + c ^ 4 / (M : ℝ) ^ 3)) ≤
        2 / (M : ℝ) := by
      have hnum_pos : 0 < (1 + c ^ 2 / (M : ℝ)) ^ 2 := by positivity
      have hden_ge1 : 1 ≤ 1 + c ^ 4 / (M : ℝ) ^ 3 := by
        have : 0 ≤ c ^ 4 / (M : ℝ) ^ 3 := by positivity
        linarith
      have hq_le : (1 + c ^ 2 / (M : ℝ)) ^ 2 / (1 + c ^ 4 / (M : ℝ) ^ 3) ≤
          (1 + 1 / (M : ℝ)) ^ 2 := by
        have h1 : (1 + c ^ 2 / (M : ℝ)) ^ 2 / (1 + c ^ 4 / (M : ℝ) ^ 3) ≤
            (1 + c ^ 2 / (M : ℝ)) ^ 2 := div_le_self hnum_pos.le hden_ge1
        have hc2_le : c ^ 2 ≤ 1 := by nlinarith
        have h2 : 1 + c ^ 2 / (M : ℝ) ≤ 1 + 1 / (M : ℝ) := by
          have := div_le_div_of_nonneg_right hc2_le hM_rpos.le
          linarith
        exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
      have hexp_bd : (1 + 1 / (M : ℝ)) ^ 2 ≤ Real.exp (2 / (M : ℝ)) := by
        have h1 := Real.add_one_le_exp (1 / (M : ℝ))
        have hsq : (1 / (M : ℝ) + 1) ^ 2 ≤ (Real.exp (1 / (M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have hexp2 : (Real.exp (1 / (M : ℝ))) ^ 2 = Real.exp (2 / (M : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        linarith [show (1 + 1 / (M : ℝ)) ^ 2 = (1 / (M : ℝ) + 1) ^ 2 by ring]
      have hquot_pos : 0 < (1 + c ^ 2 / (M : ℝ)) ^ 2 / (1 + c ^ 4 / (M : ℝ) ^ 3) := by positivity
      have hlog := Real.log_le_log hquot_pos (hq_le.trans hexp_bd)
      rwa [Real.log_exp] at hlog
    have hM_gt : 2 / f (Real.log 2) < (M : ℝ) := by
      have hgt_nat : Nat.ceil (2 / f (Real.log 2)) + 1 ≤ M := le_max_right _ _
      have hceil := Nat.le_ceil (2 / f (Real.log 2))
      have hgt_r : (Nat.ceil (2 / f (Real.log 2)) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hgt_nat
      linarith
    have h2M_lt : 2 / (M : ℝ) < f (Real.log 2) := (div_lt_iff₀ hM_rpos).mpr (by
      have := (div_lt_iff₀ hfpos).mp hM_gt
      linarith)
    linarith
  · intro M x hM1 hx_nn hr2_le1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hcs : (∑ i : Fin M, x i) ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, (x i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M ↦ (1 : ℝ)) x
      simpa using h
    have hdiv_le : (∑ i : Fin M, x i) ^ 2 / (M : ℝ) ≤ ∑ i : Fin M, (x i) ^ 2 :=
      (div_le_iff₀ hM_pos).mpr (by linarith)
    refine ⟨hdiv_le, ?_⟩
    set r2 := ∑ i : Fin M, (x i) ^ 2
    set r4 := ∑ i : Fin M, (x i) ^ 4
    have hr4_nn : 0 ≤ r4 := Finset.sum_nonneg fun i _ ↦ by positivity
    have hr4_le : r4 ≤ r2 ^ 2 := by
      have hdiag := LatticeGaugeModel4D.fintype_sq_sum_sub_sum_sq (fun i : Fin M ↦ (x i) ^ 2)
      have hnonneg : 0 ≤ ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (x i) ^ 2 * (x j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
      have h4eq : ∑ i : Fin M, ((x i) ^ 2) ^ 2 = r4 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h4eq] at hdiag
      linarith
    have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    have h1_plus_r2 : 1 + r2 ≤ (1 + r2) ^ 2 / (1 + r4) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h1_plus_cs : 1 + (∑ i : Fin M, x i) ^ 2 / (M : ℝ) ≤ (1 + r2) ^ 2 / (1 + r4) :=
      le_trans (by linarith) h1_plus_r2
    exact Real.log_le_log (by positivity) h1_plus_cs

#print axioms charPlaq_abs_le_dim
#print axioms swapDefect4D_strong_upper_bound
#print axioms positive_coupling_interfaceIBase_4d
#print axioms above_bar_entry_basin_cascade
#print axioms heat_kernel_complex_halfplane_contraction
#print axioms exterior_square_symmetric_minor_identity
#print axioms spatial_twist_seam_vanishing_density
#print axioms crossover_countermodels_refuted
#print axioms nonperturbative_crossover_4d_unification
#print axioms unprojected_rfb_operator_refutation_and_repair
#print axioms hellmann_feynman_transfer_slope_identity
#print axioms band_walk_stall_vs_single_anchor_crossing
#print axioms dilation_l2_strain_scalar_4d
#print axioms cold_set_open_and_two_sided_spectral_window

end

end Aperanton.NonPerturbativeCrossoverBase
