import Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

/-! Known answers of `ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D` (the plan of record,
candidate C4, "STAKE OF ACT b"): ZS2 at the bound zero on a ball of the radius one; ZS3 on SU(2);
ZS4 at a target gives a cold coupling; ZS5 is void at a cold target; the consumer of root 691 is
read again from ZS6. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys Aperanton.Psychrotes Aperanton.SwapDefectEnlargement
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.ComplexCouplingStripTwoConstants4D
open Aperanton.ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D

noncomputable section

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance probeNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer: with the bound zero the partition function is one, and ZS2 gives the pair of
    logarithms on the ball of the radius one about every centre, at every side. -/
example {s : G → ℝ} (hs : Continuous s) (hB : ∀ g : G, |s g| ≤ 0) (β₀ : ℝ) (L : ℕ)
    [NeZero L] : Nonempty (ZeroFreeLogPairOnBall G s β₀ 1 L) :=
  ⟨trivialZeroFreeLogPair hs hB β₀ L (by
    rw [mul_zero, zero_mul, mul_zero]
    positivity)⟩

/-- ZS3 on SU(2): the two-constants bound at a radius under `π / (384 L⁴)`, with no hypothesis
    on zeros. -/
example {β₀ R r β₁ ε : ℝ} (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R) (L : ℕ) [NeZero L]
    (hR : R * (96 * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 4) < Real.pi / 2)
    (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r))
    (hanchor : ∀ b ∈ Icc (β₀ - r) β₀,
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq b L ≤ ε) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β₁ L ≤
      ε ^ (1 - (4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))) *
        (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β₀ L +
          384 * ((2 : ℕ) : ℝ) * (L : ℝ) ^ 4 * (β₀ + R) * r / (R - r)) ^
          ((4 / Real.pi) * Real.arctan (Real.sqrt ((β₁ - β₀) / r))) :=
  (swapDefect4D_twoConstants_fourthPower_radius su2GaugeCarrier hβ₀r hr hrR L hR hβ₁
    hanchor).2

/-- Known answer: the target of ZS4 is a cold coupling. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₀ R r β₁ : ℝ}
    (hβ₀r : 0 ≤ β₀ - r) (hr : 0 < r) (hrR : r < R) (hβ₁ : β₁ ∈ Ioo β₀ (β₀ + r))
    (M : ℕ) [NeZero M] (k₀ : ℕ)
    (hbase : ∀ b ∈ Icc (β₀ - r) β₀, swapDefect4D G C.wilsonPlaq b (2 ^ k₀ * M) ≤ 1 / 80)
    {J : Set ℕ} (hJ : J.Infinite)
    (hlog : ∀ k ∈ J, Nonempty (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))) :
    β₁ ∈ coldSet C := by
  obtain ⟨k, _, hk⟩ := exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs C hβ₀r hr
    hrR hβ₁ M k₀ hbase hJ hlog
  exact ⟨2 ^ k * M, Nat.mul_pos (pow_pos two_pos k) (NeZero.pos M), hk⟩

/-- Known answer: the hypothesis of ZS5 on its target is false at a cold target, so ZS5 says
    nothing there. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ} {N : ℕ} (hN : 0 < N)
    (hcold : swapDefect4D G C.wilsonPlaq β₁ N ≤ 1 / 80) :
    ¬ ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq β₁ N :=
  fun h ↦ not_lt_of_ge hcold (h N hN)

/-- Known answer: the consumer of root 691 is read again from ZS6. If every positive coupling
    lies in `(β₀, β₀ + r)` for a ball that carries the pair of logarithms at infinitely many
    dyadic sides, then (UNB) holds. -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hdisc : ∀ β_star : ℝ, 0 < β_star →
      ∃ (β₀ R r : ℝ) (M : ℕ) (_ : NeZero M),
        0 ≤ β₀ - r ∧ 0 < r ∧ r < R ∧ β_star ∈ Ioo β₀ (β₀ + r) ∧
        {k : ℕ | Nonempty
          (ZeroFreeLogPairOnBall G C.wilsonPlaq β₀ R (2 ^ k * M))}.Infinite) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  by_contra hnot
  unfold UnboundedCold at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hnot_cold : B + 1 ∉ coldSet C := by
    rintro ⟨N, hN, hcold⟩
    exact not_le.mpr (hB (B + 1) (by linarith) N hN) hcold
  obtain ⟨βc, _, hβc_lo, _, hbelow, hhot_all, _⟩ := carrier_first_noncold C hnot_cold
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  have hβc_pos : 0 < βc := lt_trans (by positivity) hβc_lo
  obtain ⟨β₀, R, r, M, hM, hβ₀r, hr, hrR, hβc_in, hinf⟩ := hdisc βc hβc_pos
  exact hinf (finite_zeroFree_sides_at_first_noncold C hbelow hhot_all hβ₀r hr hrR hβc_in M)

end
