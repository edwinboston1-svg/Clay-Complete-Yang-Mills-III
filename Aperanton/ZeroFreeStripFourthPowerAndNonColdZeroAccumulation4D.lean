/-
  Aperanton/ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D.lean -- A ZERO-FREE BALL AT
  EVERY REAL CENTRE WITH THE RADIUS OF THE FOURTH POWER OF THE SIDE; THE CONSUMER OF ROOT 691 IN
  ITS LOCAL FORM, AND ITS CONTRAPOSITIVE AT A COUPLING THAT IS NOT COLD (ZS1 TO ZS6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md, candidate
  C4, "STAKE OF ACT b" (staked before this module, commit 15d7b41eb8).  2026-12-06.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  On file: `ComplexCouplingStripTwoConstants4D` (root 691) takes holomorphic logarithms of the
  two partition functions on a ball (`ZeroFreeLogPairOnBall`) as a hypothesis at every use, and
  no such pair is constructed anywhere in the library.  Here:

    ZS1 `re_wilsonPartition4DComplex_pos`.
    ZS2 `re_wilsonPartition4DComplex_pos_of_mem_ball`, `trivialZeroFreeLogPair`.
    ZS3 `swapDefect4D_twoConstants_fourthPower_radius`.
    ZS4 `exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs`.
    ZS5 `finite_zeroFree_sides_of_noncold`.
    ZS6 `finite_zeroFree_sides_at_first_noncold`.

  ZS2 is a zero-free ball at EVERY real centre, cold or not: it uses nothing but the bound of
  the total action, and its radius is under `π / (192 B L⁴)`, the fourth power of the side.
  ZS4 is the consumer's proof read at one ball and one target.  ZS5 and ZS6 are its
  contrapositive: at a coupling that is not cold, a ball that reaches it from a cold anchor
  carries holomorphic logarithms of the pair at finitely many dyadic sides only.

  WHAT THIS IS NOT.  No zero-free ball of a radius free of the side is proved, at any coupling.
  ZS6 does not say where the zeros are, only that the pair of logarithms fails on the ball at
  all but finitely many dyadic sides.  Every row holds for every carrier, so the rows separate
  no foil.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ComplexCouplingStripTwoConstants4D
import Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys Aperanton.Psychrotes Aperanton.SwapDefectEnlargement
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.ComplexCouplingStripTwoConstants4D

noncomputable section

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

/-- A complex number with a positive real part is not zero. -/
theorem ne_zero_of_re_pos {w : ℂ} (h : 0 < w.re) : w ≠ 0 := by
  intro h0
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl _ h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. ZS1, ZS2: the zero-free strip of the fourth power of the side -/

/-- **ZS1 (`re_wilsonPartition4DComplex_pos`).** Where `|Im z|` times the bound of the total
    action of the box is under `π / 2`, the complex partition function of the box has a
    positive real part: every configuration contributes `exp (Re z · S) cos (Im z · S)`, and
    the cosine is positive. -/
theorem re_wilsonPartition4DComplex_pos {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ g : G, |s g| ≤ B) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {z : ℂ}
    (hz : |z.im| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) < Real.pi / 2) :
    0 < (wilsonPartition4DComplex G s z N).re := by
  have hre : ∀ U : Link4D N → G, (Complex.exp (z * (plaqSum s U : ℂ))).re =
      Real.exp (z.re * plaqSum s U) * Real.cos (z.im * plaqSum s U) := by
    intro U
    rw [Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  have hcos : ∀ U : Link4D N → G, 0 < Real.cos (z.im * plaqSum s U) := by
    intro U
    have h1 : |z.im * plaqSum s U| < Real.pi / 2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (abs_plaqSum_le hB U) (abs_nonneg _)) hz
    exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp h1).1, (abs_lt.mp h1).2⟩
  have hcexp : Continuous fun U : Link4D N → G ↦ Complex.exp (z * (plaqSum s U : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_plaqSum hs)))
  have hint : Integrable (fun U : Link4D N → G ↦ Complex.exp (z * (plaqSum s U : ℂ)))
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G hcexp
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  have h0 : wilsonPartition4DComplex G s z N =
      ∫ U : Link4D N → G, Complex.exp (z * (plaqSum s U : ℂ)) ∂(linkHaar4D G N) := rfl
  have h1 : (wilsonPartition4DComplex G s z N).re =
      ∫ U : Link4D N → G,
        Real.exp (z.re * plaqSum s U) * Real.cos (z.im * plaqSum s U) ∂(linkHaar4D G N) := by
    rw [h0, ← hcomm]
    exact integral_congr_ae (Eventually.of_forall hre)
  rw [h1]
  exact Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.integral_pos_linkHaar G
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_plaqSum hs))).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_plaqSum hs))))
    fun U ↦ mul_pos (Real.exp_pos _) (hcos U)

/-- **ZS2 (`re_wilsonPartition4DComplex_pos_of_mem_ball`).** On the ball of the radius `R`
    about ANY real centre, with `R · 96 B L⁴ < π / 2`, the partition functions of the half box
    and of the full box of the side `L` have positive real parts. -/
theorem re_wilsonPartition4DComplex_pos_of_mem_ball {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ g : G, |s g| ≤ B) (β₀ : ℝ) {R : ℝ} (L : ℕ) [NeZero L]
    (hR : R * (96 * B * (L : ℝ) ^ 4) < Real.pi / 2) {z : ℂ}
    (hz : z ∈ Metric.ball (β₀ : ℂ) R) :
    0 < (wilsonPartition4DComplex G s z (boxHalf4D L)).re ∧
      0 < (wilsonPartition4DComplex G s z (boxFull4D L)).re := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have hL4 : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
  have hK : 0 ≤ 96 * B * (L : ℝ) ^ 4 := by positivity
  have him : |z.im| ≤ R := by
    have h1 : |(z - (β₀ : ℂ)).im| ≤ ‖z - (β₀ : ℂ)‖ := Complex.abs_im_le_norm _
    have h2 : (z - (β₀ : ℂ)).im = z.im := by simp
    rw [h2] at h1
    have h3 : ‖z - (β₀ : ℂ)‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hfull : |z.im| * (96 * B * (L : ℝ) ^ 4) < Real.pi / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right him hK) hR
  have hprod_h : (6 * ∏ μ : Fin 4, (boxHalf4D L μ : ℝ)) = 48 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  have hprod_f : (6 * ∏ μ : Fin 4, (boxFull4D L μ : ℝ)) = 96 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  refine ⟨re_wilsonPartition4DComplex_pos hs hB (boxHalf4D L) ?_,
    re_wilsonPartition4DComplex_pos hs hB (boxFull4D L) ?_⟩
  · rw [hprod_h]
    have h4 : |z.im| * (48 * (L : ℝ) ^ 4 * B) ≤ |z.im| * (96 * B * (L : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hB0 hL4]) (abs_nonneg _)
    linarith
  · rw [hprod_f]
    have h5 : |z.im| * (96 * (L : ℝ) ^ 4 * B) = |z.im| * (96 * B * (L : ℝ) ^ 4) := by ring
    linarith

/-- **ZS2 (`trivialZeroFreeLogPair`). A ZERO-FREE BALL AT EVERY REAL CENTRE, WITH THE RADIUS OF
    THE FOURTH POWER OF THE SIDE.** For a continuous plaquette function bounded by `B`, a real
    centre `β₀` (cold or not), a side `L` and a radius `R` with `R · 96 B L⁴ < π / 2`: the
    principal logarithms of the partition functions of the half box and of the full box are a
    `ZeroFreeLogPairOnBall` on the ball of the radius `R` about `β₀`. -/
def trivialZeroFreeLogPair {s : G → ℝ} (hs : Continuous s) {B : ℝ} (hB : ∀ g : G, |s g| ≤ B)
    (β₀ : ℝ) {R : ℝ} (L : ℕ) [NeZero L] (hR : R * (96 * B * (L : ℝ) ^ 4) < Real.pi / 2) :
    ZeroFreeLogPairOnBall G s β₀ R L where
  Lh := fun z ↦ Complex.log (wilsonPartition4DComplex G s z (boxHalf4D L))
  Lf := fun z ↦ Complex.log (wilsonPartition4DComplex G s z (boxFull4D L))
  diff_Lh := fun z hz ↦
    ((differentiable_wilsonPartition4DComplex hs hB (boxHalf4D L) z).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl
        (re_wilsonPartition4DComplex_pos_of_mem_ball hs hB β₀ L hR hz).1))).differentiableWithinAt
  diff_Lf := fun z hz ↦
    ((differentiable_wilsonPartition4DComplex hs hB (boxFull4D L) z).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl
        (re_wilsonPartition4DComplex_pos_of_mem_ball hs hB β₀ L hR hz).2))).differentiableWithinAt
  exp_Lh := fun _ hz ↦ Complex.exp_log
    (ne_zero_of_re_pos (re_wilsonPartition4DComplex_pos_of_mem_ball hs hB β₀ L hR hz).1)
  exp_Lf := fun _ hz ↦ Complex.exp_log
    (ne_zero_of_re_pos (re_wilsonPartition4DComplex_pos_of_mem_ball hs hB β₀ L hR hz).2)
  real_Lh := fun b _ _ ↦
    (congrArg Complex.log (wilsonPartition4DComplex_ofReal G s b (boxHalf4D L))).trans
      (Complex.ofReal_log (wilsonPartition4D_pos G hs b (boxHalf4D L)).le).symm
  real_Lf := fun b _ _ ↦
    (congrArg Complex.log (wilsonPartition4DComplex_ofReal G s b (boxFull4D L))).trans
      (Complex.ofReal_log (wilsonPartition4D_pos G hs b (boxFull4D L)).le).symm

/-! ## Part 2. ZS3: the two-constants bound with no hypothesis on zeros -/

/-- **ZS3 (`swapDefect4D_twoConstants_fourthPower_radius`).** For a carrier, at radii under
    `π / (192 d L⁴)`, the two-constants bound of root 691 holds with NO hypothesis on zeros: a
    bound `ε` of the defect on the anchor `[β₀ - r, β₀]` gives the bound `ε ^ (1 - θ) M ^ θ` at
    every `β₁` of `(β₀, β₀ + r)`. -/
theorem swapDefect4D_twoConstants_fourthPower_radius {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β₀ R r β₁ ε : ℝ} (hβ₀r : 0 ≤ β₀ - r)
    (hr : 0 < r) (hrR : r < R) (L : ℕ) [NeZero L]
    (hR : R * (96 * (d : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2)
    (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r))
    (hanchor : ∀ b ∈ Icc (β₀ - r) β₀, swapDefect4D G C.wilsonPlaq b L ≤ ε) :
    let θ := (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))
    let M_BC := swapDefect4D G C.wilsonPlaq β₀ L +
      384 * (d : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r)
    θ ∈ Ioo 0 1 ∧ swapDefect4D G C.wilsonPlaq β₁ L ≤ ε ^ (1 - θ) * M_BC ^ θ := by
  have hs : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hB : ∀ g : G, |C.wilsonPlaq g| ≤ (d : ℝ) := abs_charPlaq_le_dim G C.rep
  exact complexDefect_slitDisc_twoConstants C hβ₀r hr hrR hβ₁ L
    (trivialZeroFreeLogPair hs hB β₀ L hR) hanchor

/-! ## Part 3. ZS4: the consumer of root 691 at one ball and one target -/

/-- **ZS4 (`exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs`). THE CONSUMER IN ITS
    LOCAL FORM.** For a carrier: an anchor `[β₀ - r, β₀]` on which the box of ONE side
    `2 ^ k₀ * M` is cold, and holomorphic logarithms of the pair on ONE ball of the radius
    `R > r` about `β₀` at the sides `2 ^ k * M` for infinitely many `k`. Then every coupling
    `β₁` of `(β₀, β₀ + r)` is cold at one of those sides. The proof is the consumer's
    (`ComplexCouplingStripTwoConstants4D.unboundedCold_of_frequent_zeroFree_discs`), read at
    one target. -/
theorem exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β₀ R r β₁ : ℝ}
    (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R) (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r))
    (M : ℕ) [NeZero M] (k₀ : ℕ)
    (hbase : ∀ b ∈ Icc (β₀ - r) β₀, swapDefect4D G C.wilsonPlaq b (2 ^ k₀ * M) ≤ 1 / 80)
    {J : Set ℕ} (hJ : J.Infinite)
    (hlog : ∀ k ∈ J, Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))) :
    ∃ k ∈ J, swapDefect4D G C.wilsonPlaq β₁ (2 ^ k * M) ≤ 1 / 80 := by
  have hM : 0 < M := NeZero.pos M
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  set M_base : ℕ := 2 ^ k₀ * M
  have hM_base_pos : 0 < M_base := Nat.mul_pos (pow_pos two_pos k₀) hM
  set θ : ℝ := (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))
  have hθ_in : θ ∈ Ioo 0 1 := (slitDiscMap_real_hit β₀ hr hβ₁).1
  have hα_pos : 0 < 1 - θ := sub_pos.mpr hθ_in.2
  have hRr_pos : 0 < R - r := sub_pos.mpr hrR
  have hβ₀_nn : 0 ≤ β₀ := by linarith
  have hR_pos : 0 < R := lt_trans hr hrR
  set C₁ : ℝ := 80 * (384 * (d : ℝ) * (M_base : ℝ) ^ 4 * (β₀ + R) * r / (R - r))
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (by positivity) hRr_pos.le |> mul_nonneg (by norm_num)
  have hlim := tendsto_doublyExp_mul_exp_zero (q := 17 / 20) (α := 1 - θ) (θ := θ)
    (C₀ := 1 / 68) (C₁ := C₁) (by norm_num) (by norm_num) hα_pos hθ_in.1 (by norm_num) hC₁_nn
  have h80_pos : (0 : ℝ) < (1 / 80 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
  have hsmall_target : (0 : ℝ) < (1 / 80 : ℝ) / ((1 / 80 : ℝ) ^ θ) :=
    div_pos (by norm_num) h80_pos
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hsmall_target))
  obtain ⟨k, hkJ, hkn⟩ : ∃ k ∈ J, k₀ + n₁ ≤ k := by
    by_contra hall_lt
    push Not at hall_lt
    refine hJ (Set.Finite.subset (Finset.finite_toSet (Finset.range (k₀ + n₁))) ?_)
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hall_lt k hk))
  refine ⟨k, hkJ, ?_⟩
  set n : ℕ := k - k₀
  have hnk : k = n + k₀ := by omega
  have hn_ge : n₁ ≤ n := by omega
  obtain ⟨P⟩ := hlog k hkJ
  have hNk_eq : 2 ^ k * M = 2 ^ n * M_base := by
    dsimp [M_base]
    rw [hnk, pow_add]
    ring
  have hanchor_n : ∀ b ∈ Icc (β₀ - r) β₀,
      swapDefect4D G C.wilsonPlaq b (2 ^ k * M) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ n) := by
    intro b hb
    rw [hNk_eq]
    have hdec := dyadic_decay C.interfaceICrit_swapDefect4D (hbase b hb) n
    linarith
  have htwo := (complexDefect_slitDisc_twoConstants C hβ₀r hr hrR hβ₁ (2 ^ k * M) P
    hanchor_n).2
  have hA0_le : swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) ≤ 1 / 80 := by
    have h0 := hanchor_n β₀ ⟨by linarith, le_rfl⟩
    have hp1 : (17 / 20 : ℝ) ^ (2 ^ n) ≤ 17 / 20 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero n two_ne_zero)
    linarith
  have hterm_nn :
      0 ≤ 384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r) :=
    div_nonneg (by positivity) hRr_pos.le
  have hMBC_le :
      swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) +
          384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r) ≤
        (1 / 80 : ℝ) * (1 + C₁ * (16 : ℝ) ^ n) := by
    have hcast : ((2 ^ k * M : ℕ) : ℝ) ^ 4 = (16 : ℝ) ^ n * (M_base : ℝ) ^ 4 := by
      rw [hNk_eq]
      push_cast
      have h24 : ((2 : ℝ) ^ n) ^ 4 = (16 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc ((2 : ℝ) ^ n * (M_base : ℝ)) ^ 4 = ((2 : ℝ) ^ n) ^ 4 * (M_base : ℝ) ^ 4 := by ring
        _ = (16 : ℝ) ^ n * (M_base : ℝ) ^ 4 := by rw [h24]
    have hmul_eq :
        384 * (d : ℝ) * ((16 : ℝ) ^ n * (M_base : ℝ) ^ 4) * (β₀ + R) * r / (R - r) =
          (1 / 80 : ℝ) * (C₁ * (16 : ℝ) ^ n) := by
      dsimp [C₁]
      ring
    rw [hcast, hmul_eq]
    linarith
  have hMBC_nn : 0 ≤ swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) +
      384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r) := by
    have h0 := C.interfaceICrit_swapDefect4D.hA_nonneg β₀ (2 ^ k * M)
    linarith
  have hpow_MBC :
      (swapDefect4D G C.wilsonPlaq β₀ (2 ^ k * M) +
          384 * (d : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * (β₀ + R) * r / (R - r)) ^ θ ≤
        (1 / 80 : ℝ) ^ θ * (1 + C₁ * (16 : ℝ) ^ n) ^ θ := by
    calc _ ≤ ((1 / 80 : ℝ) * (1 + C₁ * (16 : ℝ) ^ n)) ^ θ :=
          Real.rpow_le_rpow hMBC_nn hMBC_le hθ_in.1.le
      _ = (1 / 80 : ℝ) ^ θ * (1 + C₁ * (16 : ℝ) ^ n) ^ θ :=
          Real.mul_rpow (by norm_num) (by positivity)
  have hn_lt := hn₁ n hn_ge
  have hprod_lt :
      ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ n)) ^ (1 - θ) *
          ((1 / 80 : ℝ) ^ θ * (1 + C₁ * (16 : ℝ) ^ n) ^ θ) < 1 / 80 := by
    have hm := (lt_div_iff₀ h80_pos).mp hn_lt
    linarith
  have h1 := mul_le_mul_of_nonneg_left hpow_MBC (by positivity :
    0 ≤ ((1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ n)) ^ (1 - θ))
  linarith [htwo]

/-! ## Part 4. ZS5, ZS6: at a coupling that is not cold -/

/-- **ZS5 (`finite_zeroFree_sides_of_noncold`). THE CONTRAPOSITIVE.** With the anchor of ZS4:
    if a coupling `β₁` of `(β₀, β₀ + r)` is NOT cold at any side, then the ball of the radius
    `R > r` about `β₀` carries holomorphic logarithms of the pair at finitely many dyadic sides
    `2 ^ k * M` only. -/
theorem finite_zeroFree_sides_of_noncold {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β₀ R r β₁ : ℝ} (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R)
    (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r)) (M : ℕ) [NeZero M] (k₀ : ℕ)
    (hbase : ∀ b ∈ Icc (β₀ - r) β₀, swapDefect4D G C.wilsonPlaq b (2 ^ k₀ * M) ≤ 1 / 80)
    (hhot : ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq β₁ N) :
    {k : ℕ | Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))}.Finite := by
  by_contra hinf
  obtain ⟨k, _, hk⟩ := exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs C hβ₀r hr
    hrR hβ₁ M k₀ hbase
    (J := {k : ℕ | Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))}) hinf
    (fun _ hk ↦ hk)
  exact not_lt_of_ge hk
    (hhot (2 ^ k * M) (Nat.mul_pos (pow_pos two_pos k) (NeZero.pos M)))

/-- **ZS6 (`finite_zeroFree_sides_at_first_noncold`). THE RADIUS ABOUT A CENTRE BELOW A FIRST
    NON-COLD COUPLING.** For a carrier and a coupling `βc` that is not cold at any side while
    every smaller coupling is cold: about a centre `β₀ < βc`, a ball of the radius `R` that
    reaches `βc` from the anchor (`0 ≤ β₀ - r`, `r < R`, `βc ∈ (β₀, β₀ + r)`) carries
    holomorphic logarithms of the pair at finitely many dyadic sides only. So a radius that
    survives infinitely many dyadic sides is at most the distance to `βc`, when
    `βc - β₀ < β₀`. -/
theorem finite_zeroFree_sides_at_first_noncold {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {βc β₀ R r : ℝ} (hbelow : ∀ b : ℝ, b < βc → b ∈ coldSet C)
    (hhot : ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq βc N)
    (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R) (hβc : βc ∈ Ioo β₀ (β₀ + r))
    (M : ℕ) [NeZero M] :
    {k : ℕ | Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))}.Finite := by
  have hM : 0 < M := NeZero.pos M
  have hall_below : ∀ b : ℝ, b ≤ β₀ → b ∈ coldSet C :=
    fun b hb ↦ hbelow b (lt_of_le_of_lt hb hβc.1)
  obtain ⟨Nmax, hNmax⟩ := (carrier_cold_on_Iic_iff_bounded_side C β₀).mp hall_below
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 32 * Nmax ≤ 2 ^ k₀ * M := by
    obtain ⟨k₀, hk⟩ := exists_nat_gt (32 * Nmax : ℝ)
    refine ⟨k₀, ?_⟩
    have h1 : 32 * Nmax ≤ k₀ := by exact_mod_cast hk.le
    have h2 : k₀ ≤ 2 ^ k₀ := (Nat.lt_two_pow_self (n := k₀)).le
    have h3 : 2 ^ k₀ ≤ 2 ^ k₀ * M := Nat.le_mul_of_pos_right (2 ^ k₀) hM
    omega
  have hbase : ∀ b ∈ Icc (β₀ - r) β₀,
      swapDefect4D G C.wilsonPlaq b (2 ^ k₀ * M) ≤ 1 / 80 := by
    intro b hb
    obtain ⟨Nb, hNb_pos, hNb_le, hNb_cold⟩ := hNmax b hb.2
    have hfar : 32 * Nb ≤ 2 ^ k₀ * M := by omega
    exact (carrier_far C b hNb_pos hNb_cold hfar).2.trans (by norm_num)
  exact finite_zeroFree_sides_of_noncold C hβ₀r hr hrR hβc M k₀ hbase hhot

end

end Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D
