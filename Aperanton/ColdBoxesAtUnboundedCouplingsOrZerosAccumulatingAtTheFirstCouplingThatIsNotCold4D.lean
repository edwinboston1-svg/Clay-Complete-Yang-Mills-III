/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AbsenceOfZerosOfThePartitionFunctionsAloneGivesColdBoxesAtUnboundedCouplings4D
import Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

/-!
# Cold boxes at unbounded couplings, or zeros accumulating at the first coupling that is not cold

Root 691 (`ComplexCouplingStripTwoConstants4D`) proves cold boxes at unbounded couplings from a
pair of holomorphic logarithms of the two partition functions on a ball
(`ZeroFreeLogPairOnBall`) at infinitely many dyadic sides about every positive coupling, and
root 818 (`ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D`) proves that at the first
coupling that is not cold such a pair exists at finitely many dyadic sides only. Both take the
pair as given. Root 1330 constructs the logarithm of an entire function on a ball where it has
no zero. This module joins them: the pair of logarithms exists exactly when neither partition
function has a zero in the ball, and so the statements of roots 691 and 818 become statements
on the zeros of the partition functions.

* `complexPartition_eq_wilsonPartition4DComplex`: the partition function at a complex coupling
  of root 1329 is the one of root 691 (the two definitions unfold to the same integral).
* `exists_log_wilsonPartition4DComplex`: a partition function with no zero in the open ball of
  radius `R` about a real `β₀` has a holomorphic logarithm there that is the real logarithm on
  the real diameter.
* `nonempty_zeroFreeLogPairOnBall_iff`: the pair of logarithms of root 691 exists on the ball
  if and only if neither the partition function of the half box nor that of the full box has
  a zero in the ball.
* `unboundedCold_of_zeros_away_from_every_coupling`: if every positive coupling lies in
  `(β₀, β₀ + r)` for a ball of radius `R > r` about `β₀`, `0 ≤ β₀ - r`, in which neither
  partition function of the side `2 ^ k * M` has a zero for infinitely many `k`, there are
  cold boxes at unbounded couplings.
* `finite_sides_free_of_zeros_at_first_noncold`,
  `exists_zero_at_all_large_sides_at_first_noncold`: at the first coupling `βc` that is not
  cold, in every ball of radius `R > r` about `β₀` with `βc` in `(β₀, β₀ + r)` and
  `0 ≤ β₀ - r`, a partition function of the side `2 ^ k * M` has a zero for every `k` from
  some `k₀` on.
* `unboundedCold_or_zeros_accumulate`: for every compact non-abelian carrier, either there are
  cold boxes at unbounded couplings, or there is a coupling `βc > 0`, cold at every coupling
  below it and at no side at `βc`, onto which the zeros of the partition functions of the
  dyadic boxes accumulate in that sense.
-/

set_option autoImplicit false

namespace Aperanton.ZerosAccumulate

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Psychrotes Aperanton.UnboundedCold
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

/-! ## ZA1. The two definitions of the partition function at a complex coupling are one -/

/-- **ZA1.** The action at the coupling `1` of root 1329 is the one of the library. -/
theorem plaqSum_eq_klitys_plaqSum {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (U : Link4D N → G) :
    Aperanton.ZeroFreePartition.plaqSum s U = Aperanton.Klitys.plaqSum s U := rfl

/-- **ZA1.** The partition function at a complex coupling of root 1329 is the one of
    root 691. -/
theorem complexPartition_eq_wilsonPartition4DComplex (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : ℂ) :
    Aperanton.ZeroFreePartition.complexPartition G s N z = wilsonPartition4DComplex G s z N :=
  rfl

/-! ## ZA2. The pair of logarithms exists exactly where there is no zero -/

/-- **ZA2.** THE LOGARITHM OF A PARTITION FUNCTION WITH NO ZERO IN A BALL. If the partition
    function of a box has no zero in the open ball of radius `R` about a real `β₀`, there is
    `Lg`, analytic in the ball, with `exp (Lg z)` the partition function at every `z` of the
    ball and `Lg b = log Z (b)` at every real `b` of the ball. -/
theorem exists_log_wilsonPartition4DComplex (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {β₀ R : ℝ}
    (hne : ∀ z ∈ Metric.ball (β₀ : ℂ) R, wilsonPartition4DComplex G s z N ≠ 0) :
    ∃ Lg : ℂ → ℂ, DifferentiableOn ℂ Lg (Metric.ball (β₀ : ℂ) R) ∧
      (∀ z ∈ Metric.ball (β₀ : ℂ) R,
        Complex.exp (Lg z) = wilsonPartition4DComplex G s z N) ∧
      ∀ b ∈ Set.Ioo (β₀ - R) (β₀ + R),
        Lg (b : ℂ) = ((Real.log (wilsonPartition4D G s b N) : ℝ) : ℂ) := by
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, ∀ u : G, |s u| ≤ Bs := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
    exact ⟨C, fun u ↦ by simpa [Real.norm_eq_abs] using hC u (Set.mem_univ u)⟩
  have hZd : Differentiable ℂ (fun z : ℂ ↦ wilsonPartition4DComplex G s z N) :=
    differentiable_wilsonPartition4DComplex hs hBs N
  have hZ0 := wilsonPartition4D_pos G hs β₀ N
  obtain ⟨g, hg0, hgd, hgexp⟩ := Aperanton.ZeroFreeAlone.exists_log_on_ball hZd hne
  have hreal : ∀ y : ℝ, (fun z : ℂ ↦ wilsonPartition4DComplex G s z N) (y : ℂ) =
      ((wilsonPartition4D G s y N : ℝ) : ℂ) := fun y ↦ wilsonPartition4DComplex_ofReal G s y N
  refine ⟨fun z ↦ ((Real.log (wilsonPartition4D G s β₀ N) : ℝ) : ℂ) + g z, ?_, ?_, ?_⟩
  · exact (differentiableOn_const _).add fun z hz ↦
      (hgd z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    have h1 : wilsonPartition4DComplex G s z N =
        wilsonPartition4DComplex G s (β₀ : ℂ) N * Complex.exp (g z) := hgexp z hz
    have h2 : Complex.exp (((Real.log (wilsonPartition4D G s β₀ N) : ℝ) : ℂ)) =
        ((wilsonPartition4D G s β₀ N : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hZ0]
    change Complex.exp (((Real.log (wilsonPartition4D G s β₀ N) : ℝ) : ℂ) + g z) =
      wilsonPartition4DComplex G s z N
    rw [Complex.exp_add, h2, ← wilsonPartition4DComplex_ofReal G s β₀ N]
    exact h1.symm
  · intro b hb
    have hb' : |b - β₀| < R := by
      rw [abs_lt]
      constructor <;> linarith [hb.1, hb.2]
    have h3 := Aperanton.ZeroFreeAlone.log_on_ball_real
      (fr := fun y ↦ wilsonPartition4D G s y N) hZd hreal
      (fun y ↦ wilsonPartition4D_pos G hs y N) hg0 hgd hgexp hb'
    change ((Real.log (wilsonPartition4D G s β₀ N) : ℝ) : ℂ) + g (b : ℂ) =
      ((Real.log (wilsonPartition4D G s b N) : ℝ) : ℂ)
    rw [h3]
    push_cast
    ring

/-- **ZA2.** THE PAIR OF LOGARITHMS FROM THE ABSENCE OF ZEROS. If neither the partition function
    of the half box nor that of the full box of the side `L` has a zero in the open ball of
    radius `R` about a real `β₀`, the pair of logarithms of root 691 exists on that ball. -/
theorem nonempty_zeroFreeLogPairOnBall_of_ne_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β₀ R : ℝ} (L : ℕ)
    [NeZero L]
    (hh : ∀ z ∈ Metric.ball (β₀ : ℂ) R, wilsonPartition4DComplex G s z (boxHalf4D L) ≠ 0)
    (hf : ∀ z ∈ Metric.ball (β₀ : ℂ) R, wilsonPartition4DComplex G s z (boxFull4D L) ≠ 0) :
    Nonempty (ZeroFreeLogPairOnBall G s β₀ R L) := by
  obtain ⟨Lh, hLhd, hLhe, hLhr⟩ := exists_log_wilsonPartition4DComplex G hs (boxHalf4D L) hh
  obtain ⟨Lf, hLfd, hLfe, hLfr⟩ := exists_log_wilsonPartition4DComplex G hs (boxFull4D L) hf
  exact ⟨⟨Lh, Lf, hLhd, hLfd, hLhe, hLfe, fun b hb _ ↦ hLhr b hb, fun b hb _ ↦ hLfr b hb⟩⟩

/-- **ZA2.** THE PAIR OF LOGARITHMS EXISTS EXACTLY WHERE THERE IS NO ZERO. On the open ball of
    radius `R` about a real `β₀`, the pair of logarithms of root 691 exists if and only if
    neither partition function of the side `L` has a zero in the ball. -/
theorem nonempty_zeroFreeLogPairOnBall_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β₀ R : ℝ} (L : ℕ)
    [NeZero L] :
    Nonempty (ZeroFreeLogPairOnBall G s β₀ R L) ↔
      ∀ z ∈ Metric.ball (β₀ : ℂ) R,
        wilsonPartition4DComplex G s z (boxHalf4D L) ≠ 0 ∧
          wilsonPartition4DComplex G s z (boxFull4D L) ≠ 0 := by
  constructor
  · rintro ⟨P⟩ z hz
    constructor
    · rw [← P.exp_Lh z hz]
      exact Complex.exp_ne_zero _
    · rw [← P.exp_Lf z hz]
      exact Complex.exp_ne_zero _
  · intro h
    exact nonempty_zeroFreeLogPairOnBall_of_ne_zero G hs L (fun z hz ↦ (h z hz).1)
      fun z hz ↦ (h z hz).2

/-! ## ZA3. Cold boxes at unbounded couplings from zeros away from every coupling -/

/-- **ZA3.** COLD BOXES AT UNBOUNDED COUPLINGS FROM ZEROS AWAY FROM EVERY COUPLING. For every
    compact non-abelian carrier: if every positive coupling `β_star` lies in `(β₀, β₀ + r)`
    for a ball of radius `R > r` about a real `β₀` with `0 ≤ β₀ - r`, in which neither
    partition function of the side `2 ^ k * M` has a zero for the `k` of an infinite set, then
    there are cold boxes at unbounded couplings. No radius is asked to be the same at two
    couplings, and no bound of a modulus is asked. -/
theorem unboundedCold_of_zeros_away_from_every_coupling {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (hM : 0 < M) (J : Set ℕ),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Set.Ioo β₀ (β₀ + r) ∧ J.Infinite ∧
        ∀ k ∈ J, letI : NeZero (2 ^ k * M) :=
          ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
          ∀ z ∈ Metric.ball (β₀ : ℂ) R,
            wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
              wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) ≠ 0) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  refine unboundedCold_of_frequent_zeroFree_discs C fun β_star hβ ↦ ?_
  obtain ⟨β₀, R, r, M, hM, J, h1, h2, h3, h4, h5, h6⟩ := hdisc β_star hβ
  refine ⟨β₀, R, r, M, hM, J, h1, h2, h3, h4, h5, fun k hk ↦ ?_⟩
  have h7 := h6 k hk
  have : NeZero (2 ^ k * M) := ⟨(Nat.mul_pos (pow_pos two_pos k) hM).ne'⟩
  exact nonempty_zeroFreeLogPairOnBall_of_ne_zero G C.continuous_wilsonPlaq (2 ^ k * M)
    (fun z hz ↦ (h7 z hz).1) fun z hz ↦ (h7 z hz).2

/-! ## ZA4. The zeros at the first coupling that is not cold -/

/-- **ZA4.** AT THE FIRST COUPLING THAT IS NOT COLD, FINITELY MANY DYADIC SIDES ARE FREE OF
    ZEROS. Let every coupling below `βc` be cold at some side and `βc` cold at no side. In a
    ball of radius `R > r` about a real `β₀` with `0 ≤ β₀ - r` and `βc` in `(β₀, β₀ + r)`,
    the set of `k` for which neither partition function of the side `2 ^ k * M` has a zero is
    finite. -/
theorem finite_sides_free_of_zeros_at_first_noncold {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {βc β₀ R r : ℝ} (hbelow : ∀ b : ℝ, b < βc → b ∈ coldSet C)
    (hhot : ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq βc N)
    (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R) (hβc : βc ∈ Set.Ioo β₀ (β₀ + r))
    (M : ℕ) [NeZero M] :
    {k : ℕ | ∀ z ∈ Metric.ball (β₀ : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
        wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) ≠ 0}.Finite :=
  (finite_zeroFree_sides_at_first_noncold C hbelow hhot hβ₀r hr hrR hβc M).subset fun k hk ↦
    nonempty_zeroFreeLogPairOnBall_of_ne_zero G C.continuous_wilsonPlaq (2 ^ k * M)
      (fun z hz ↦ (hk z hz).1) fun z hz ↦ (hk z hz).2

/-- **ZA4.** AT THE FIRST COUPLING THAT IS NOT COLD, EVERY LARGE DYADIC SIDE HAS A ZERO IN THE
    BALL. Under the hypotheses of `finite_sides_free_of_zeros_at_first_noncold` there is `k₀`
    such that for every `k ≥ k₀` the partition function of the half box or that of the full
    box of the side `2 ^ k * M` has a zero in the ball. -/
theorem exists_zero_at_all_large_sides_at_first_noncold {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {βc β₀ R r : ℝ} (hbelow : ∀ b : ℝ, b < βc → b ∈ coldSet C)
    (hhot : ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq βc N)
    (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R) (hβc : βc ∈ Set.Ioo β₀ (β₀ + r))
    (M : ℕ) [NeZero M] :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ z ∈ Metric.ball (β₀ : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) = 0 ∨
        wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) = 0 := by
  obtain ⟨K, hK⟩ :=
    (finite_sides_free_of_zeros_at_first_noncold C hbelow hhot hβ₀r hr hrR hβc M).bddAbove
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  by_contra hcon
  have hmem : k ∈ {k : ℕ | ∀ z ∈ Metric.ball (β₀ : ℂ) R,
      wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) ≠ 0 ∧
        wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) ≠ 0} := by
    intro z hz
    exact ⟨fun h0 ↦ hcon ⟨z, hz, Or.inl h0⟩, fun h0 ↦ hcon ⟨z, hz, Or.inr h0⟩⟩
  have hle : k ≤ K := hK hmem
  omega

/-- **ZA4.** COLD BOXES AT UNBOUNDED COUPLINGS, OR ZEROS ACCUMULATING AT ONE COUPLING. For every
    compact non-abelian carrier, either there are cold boxes at unbounded couplings, or there
    is a coupling `βc > 0` such that every coupling below it is cold at some side, `βc` is
    cold at no side, and in every ball of radius `R > r` about a real `β₀` with `0 ≤ β₀ - r`
    and `βc` in `(β₀, β₀ + r)`, for every base side `M`, a partition function of the side
    `2 ^ k * M` has a zero for every `k` from some `k₀` on. -/
theorem unboundedCold_or_zeros_accumulate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ∨
      ∃ βc : ℝ, 0 < βc ∧ (∀ b : ℝ, b < βc → b ∈ coldSet C) ∧
        (∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq βc N) ∧
        ∀ (β₀ R r : ℝ) (M : ℕ) [NeZero M], 0 ≤ β₀ - r → 0 < r → r < R →
          βc ∈ Set.Ioo β₀ (β₀ + r) →
          ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ z ∈ Metric.ball (β₀ : ℂ) R,
            wilsonPartition4DComplex G C.wilsonPlaq z (boxHalf4D (2 ^ k * M)) = 0 ∨
              wilsonPartition4DComplex G C.wilsonPlaq z (boxFull4D (2 ^ k * M)) = 0 := by
  by_cases h : UnboundedCold (swapDefect4D G C.wilsonPlaq)
  · exact Or.inl h
  · right
    unfold UnboundedCold at h
    push Not at h
    obtain ⟨B, hB⟩ := h
    have hnot_cold : B + 1 ∉ coldSet C := by
      rintro ⟨N, hN, hcold⟩
      exact not_le.mpr (hB (B + 1) (by linarith) N hN) hcold
    obtain ⟨βc, _, hβc_lo, _, hbelow, hhot_all, _⟩ := carrier_first_noncold C hnot_cold
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := C.two_le_dim
      exact_mod_cast (by omega : 0 < d)
    have hβc_pos : 0 < βc := lt_trans (by positivity) hβc_lo
    exact ⟨βc, hβc_pos, hbelow, hhot_all, fun β₀ R r M _ h1 h2 h3 h4 ↦
      exists_zero_at_all_large_sides_at_first_noncold C hbelow hhot_all h1 h2 h3 h4 M⟩

end Aperanton.ZerosAccumulate
