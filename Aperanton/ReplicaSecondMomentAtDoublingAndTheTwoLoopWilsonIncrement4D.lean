import Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
import Aperanton.SecondStatementInTheTheoryOwnMean4D
import Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D

/-!
# The second moment on the doubled Wilson box and the change in coupling

The four-dimensional transfer bound is evaluated at the cold threshold using
rational upper bounds on all three intermediate spatial enlargements. This
gives a quadratic coefficient of 37.295 and a second moment below 1/172 at
twice the side and the same coupling.

The comparison with a different coupling uses the exact difference of the
two log moment generating functions of the Wilson action. A gain of at most
1/150 per step preserves coldness. The gain is measured on the doubled box
before and after the change in coupling.
-/

noncomputable section

open MeasureTheory Filter
open Aperanton.LatticeGaugeModel4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open SwapDefectSpine SwapDefectChain

namespace Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D

section Numerical

private lemma upperB {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 2 / 5) :
    B_sharp x ≤ B_rat_ub y :=
  (B_sharp_mono hx h (hy.trans two_fifths_lt_log_two.le)).trans
    (B_sharp_le_B_rat_ub (hx.trans h) hy)

private lemma envelope_step {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 2 / 5)
    (hz : 2 * y + B_rat_ub y ≤ z) : 2 * x + B_sharp x ≤ z :=
  (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) (upperB hx h hy)).trans hz

/-- Rational evaluation of the sharper four-dimensional map at the cold threshold. -/
theorem envelope_at_cold :
    optQ0_4d (1 / 80) < Real.log 2 ∧
    F_4d_opt (1 / 80) ≤ 7459 / 200 * (1 / 80) ^ 2 := by
  obtain ⟨hx, hy, hz, -⟩ := optQ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 80)
  have h2 : optQ2_4d (1 / 80) ≤ 25079114 / 1000000000 :=
    envelope_step (by norm_num : (0 : ℝ) ≤ 1 / 80) le_rfl (by norm_num)
      (by norm_num [B_rat_ub])
  have h1 : optQ1_4d (1 / 80) ≤ 50480792 / 1000000000 :=
    envelope_step hx h2 (by norm_num) (by norm_num [B_rat_ub])
  have h0 : optQ0_4d (1 / 80) ≤ 102303350 / 1000000000 :=
    envelope_step hy h1 (by norm_num) (by norm_num [B_rat_ub])
  refine ⟨lt_of_le_of_lt (h0.trans (by norm_num : (102303350 : ℝ) / 1000000000 ≤ 2 / 5))
    two_fifths_lt_log_two, (upperB hz h0 (by norm_num)).trans ?_⟩
  norm_num [B_rat_ub]

theorem envelope_on_cold {x : ℝ} (h0 : 0 ≤ x) (hc : x ≤ 1 / 80) :
    F_4d_opt x ≤ 7459 / 200 * x ^ 2 := by
  rcases h0.eq_or_lt with rfl | hx
  · simpa using F_4d_opt_le_sq_of_le_one_sixtieth (le_refl (0 : ℝ)) (by norm_num)
  obtain ⟨hlog, hbar⟩ := envelope_at_cold
  have hsec := (starShaped_optQ0_4d_and_secondOrder_F_4d_opt (by norm_num) hlog).2
  have hu := hsec.2 x (1 / 80) hx hc le_rfl
  exact (div_le_iff₀ (pow_pos hx 2)).mp (hu.trans
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 80 : ℝ) ^ 2)).mpr hbar))

private lemma below_replica_threshold {x : ℝ} (hx : x ≤ 7459 / 200 * (1 / 80) ^ 2) :
    1 - Real.exp (-x) < 1 / 172 := by
  let a : ℝ := 7459 / 200 * (1 / 80) ^ 2
  have h : (1 - a / 8) ^ 8 ≤ Real.exp (-x) := by
    have hbase : 1 - a / 8 ≤ Real.exp (-(a / 8)) := by
      linarith [Real.add_one_le_exp (-(a / 8))]
    refine (pow_le_pow_left₀ (by norm_num [a]) hbase 8).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    rw [show (8 : ℝ) * -(a / 8) = -a by ring]
    exact neg_le_neg hx
  have hrat : (1 : ℝ) - 1 / 172 < (1 - a / 8) ^ 8 := by norm_num [a]
  linarith only [hrat, h]

end Numerical

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)

/-- `m` counts interior slices. The temporal length of the half-box is `2*(m+1)`. -/
def replicaSecondMoment (β : ℝ) (m : ℕ) : ℝ :=
  ∫ p, wilsonEta C β m p ^ 2 ∂wilsonReplicaLaw C β m

private lemma mean_sq_le_normalized {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ν : Measure (Cuts X))
    [IsProbabilityMeasure ν] {f : Cuts X → ℝ} (hc : Continuous f) (hb : ∀ p, |f p| < 1) :
    (∫ p, f p ^ 2 ∂ν) ≤ ∫ p, 2 * f p ^ 2 / (1 + f p ^ 2) ∂ν := by
  have h2 : Continuous (fun p ↦ f p ^ 2) := hc.pow 2
  have hq : Continuous (fun p ↦ 2 * f p ^ 2 / (1 + f p ^ 2)) :=
    (continuous_const.mul h2).div (continuous_const.add h2) fun p ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  refine integral_mono (BondMoveDecimation4D.integrable_of_continuous_compact _ h2)
    (BondMoveDecimation4D.integrable_of_continuous_compact _ hq) fun p ↦ ?_
  have h : f p ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg (f p)) (hb p).le 2
  change f p ^ 2 ≤ 2 * f p ^ 2 / (1 + f p ^ 2)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (f p))]

/-- Reverse use of the normalized identity on the actual two-copy endpoint law. -/
theorem replicaSecondMoment_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    replicaSecondMoment C β m ≤
      1 - Real.exp (-swapDefect4D G C.wilsonPlaq β (2 * (m + 1))) := by
  let _ := wilsonReplicaLaw_probability C β m
  have hc := wilsonLayer_continuous C β (spatial m)
  have hw := continuous_slab (sliceHaar3D G (spatial m)) hc m
  have hp := slab_pos (sliceHaar3D G (spatial m)) hc (wilsonLayer_pos C β (spatial m)) m
  rw [normalized_replica_identity C β m hβ]
  exact mean_sq_le_normalized _ (eta_continuous hw hp) (eta_abs_lt_one hp)

/-- The sharpened doubling bound for the interacting Wilson partition functions. -/
theorem wilson_double_sq {β : ℝ} {N : ℕ}
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D G C.wilsonPlaq β (2 * N) ≤
      7459 / 200 * swapDefect4D G C.wilsonPlaq β N ^ 2 := by
  have hn := C.interfaceICrit_swapDefect4D.hA_nonneg β N
  have hq := (F_4d_opt_le_sq_of_le_one_fortyfifth hn (h.trans (by norm_num))).1
  exact (swapDefect4D_double_le_F_4d_opt G C.rep β N
    (hq.trans two_fifths_lt_log_two.le)).trans (envelope_on_cold hn h)

theorem wilson_double_cap {β : ℝ} {N : ℕ}
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D G C.wilsonPlaq β (2 * N) ≤ 7459 / 200 * (1 / 80) ^ 2 :=
  (wilson_double_sq C h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (C.interfaceICrit_swapDefect4D.hA_nonneg β N) h 2) (by norm_num))

/-- A single doubling at fixed coupling places the normalized second moment
strictly below 1/172, including at a starting box exactly at the cold threshold. -/
theorem replicaSecondMoment_double {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) :
    replicaSecondMoment C β (N - 1) < 1 / 172 := by
  refine lt_of_le_of_lt (replicaSecondMoment_le C hβ (N - 1)) ?_
  rw [Nat.sub_add_cancel hN]
  exact below_replica_threshold (wilson_double_cap C h)

/-- At the doubled volume measure the change using the two original Wilson expectations. -/
theorem cold_next_of_cgf {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) {N : ℕ} [NeZero N]
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (hg : cgfMismatch C.wilsonPlaq β t (2 * N) ≤ 1 / 150) :
    swapDefect4D G C.wilsonPlaq (β + t) (2 * N) < 1 / 80 := by
  have hc : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  rw [← swapDefect4D_add_sub_eq_cgfMismatch hc hβ ht] at hg
  linarith only [hg, wilson_double_cap C h]

end Wilson

/-! ## One schedule of couplings and one base side -/

open Aperanton.ClayYangMillsDefs
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D

section Schedule

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

private lemma scale_step (M k : ℕ) :
    dyadicConfBase M (k + 1) = 2 * dyadicConfBase M k := by
  unfold dyadicConfBase
  ring

private lemma scale_base (M k : ℕ) :
    dyadicConfBase (2 * M) k = 2 * dyadicConfBase M k := by
  unfold dyadicConfBase
  ring

/-- At step `k` use the two laws at `y k` on the doubled box, both tilted by
the actual difference of the consecutive couplings. -/
def rungGain (C : CompactNonAbelianGaugeCarrier G d) {M : ℕ} (hM : 0 < M)
    (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  let _ : NeZero (dyadicConfBase M k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
  cgfMismatch C.wilsonPlaq (y k) (y (k + 1) - y k) (2 * dyadicConfBase M k)

theorem rungGain_eq (C : CompactNonAbelianGaugeCarrier G d) {M : ℕ} (hM : 0 < M)
    {y : ℕ → ℝ} (k : ℕ) (hy : 0 ≤ y k) (ht : y k ≤ y (k + 1)) :
    rungGain C hM y k =
      swapDefect4D G C.wilsonPlaq (y (k + 1)) (dyadicConfBase M (k + 1)) -
      swapDefect4D G C.wilsonPlaq (y k) (2 * dyadicConfBase M k) := by
  let _ : NeZero (dyadicConfBase M k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
  have hc : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  rw [rungGain, ← swapDefect4D_add_sub_eq_cgfMismatch hc hy (sub_nonneg.mpr ht),
    add_sub_cancel, scale_step]

theorem cold_next_of_rungGain (C : CompactNonAbelianGaugeCarrier G d) {M : ℕ} (hM : 0 < M)
    {y : ℕ → ℝ} (k : ℕ) (hy : 0 ≤ y k) (ht : y k ≤ y (k + 1))
    (ha : swapDefect4D G C.wilsonPlaq (y k) (dyadicConfBase M k) ≤ 1 / 80)
    (hg : rungGain C hM y k ≤ 1 / 150) :
    swapDefect4D G C.wilsonPlaq (y (k + 1)) (dyadicConfBase M (k + 1)) < 1 / 80 := by
  rw [rungGain_eq C hM k hy ht] at hg
  linarith only [hg, wilson_double_cap C ha]

/-- A constant allowance suffices at each step. There is no sum of the gains. -/
theorem replica_all_of_rungGain (C : CompactNonAbelianGaugeCarrier G d) {M : ℕ} (hM : 0 < M)
    {y : ℕ → ℝ} (h0 : 0 ≤ y 0) (hmono : ∀ k, y k ≤ y (k + 1))
    (ha : swapDefect4D G C.wilsonPlaq (y 0) M ≤ 1 / 80)
    (hg : ∀ k, rungGain C hM y k ≤ 1 / 150) :
    ∀ k, replicaSecondMoment C (y k) (dyadicConfBase M k - 1) < 1 / 172 := by
  have hy : ∀ k, 0 ≤ y k := fun k ↦
    h0.trans (monotone_nat_of_le_succ hmono (Nat.zero_le k))
  have hc (k : ℕ) : swapDefect4D G C.wilsonPlaq (y k) (dyadicConfBase M k) ≤ 1 / 80 := by
    induction k with
    | zero => simpa [dyadicConfBase] using ha
    | succ k ih => exact (cold_next_of_rungGain C hM k (hy k) (hmono k) ih (hg k)).le
  exact fun k ↦ replicaSecondMoment_double C (hy k) (dyadicConfBase_pos hM k) (hc k)

/-- Conversely the same bound on the gains is automatic one base doubling
farther out along any cold tail, with the identical coupling sequence. -/
theorem rungGain_double_of_cold_next (C : CompactNonAbelianGaugeCarrier G d)
    {M : ℕ} (hM : 0 < M) {y : ℕ → ℝ} (k : ℕ) (hy : 0 ≤ y k) (ht : y k ≤ y (k + 1))
    (ha : swapDefect4D G C.wilsonPlaq (y (k + 1)) (dyadicConfBase M (k + 1)) ≤ 1 / 80) :
    rungGain C (Nat.mul_pos two_pos hM) y k < 1 / 150 := by
  rw [rungGain_eq _ _ k hy ht, scale_base M (k + 1)]
  have hn := C.interfaceICrit_swapDefect4D.hA_nonneg (y k) (2 * dyadicConfBase (2 * M) k)
  linarith only [hn, wilson_double_cap C ha]

/-- The requested tail bound is equivalent to Wall 1 with the original two-loop
coefficients and summable errors. The base can change by a factor two. -/
theorem wall1_iff_replica_second_moment (L : IsCompactConnectedSimpleLieGroup G)
    (hf : Function.Injective L.carrier.rep.ρ) :
    let F := FaithfulGaugeCarrier.ofSimpleLieGroup L hf
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) ↔
    ∃ M : ℕ, 0 < M ∧ ∃ y err : ℕ → ℝ, Summable err ∧
      (∀ᶠ k in atTop, faithfulOneLoopSlope F ≤ y k) ∧
      (∀ᶠ k in atTop,
        |y (k + 1) - y k - faithfulOneLoopSlope F * Real.log 2 -
          ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ 2 * Real.log 2) / y k| ≤ err k) ∧
      (∀ᶠ k in atTop, replicaSecondMoment L.carrier (y k) (dyadicConfBase M k - 1) ≤
        1 / 162) := by
  intro F
  rw [wall1_iff_exists_coldSequence F]
  have hp := faithfulOneLoopSlope_pos F
  constructor
  · rintro ⟨M, hM, y, err, hsum, hfloor, hstep, hcold⟩
    refine ⟨M, hM, y, err, hsum, hfloor, hstep, ?_⟩
    filter_upwards [hfloor, hcold] with k hfk hck
    exact (replicaSecondMoment_double L.carrier (hp.le.trans hfk)
      (dyadicConfBase_pos hM k) hck).le.trans (by norm_num)
  · rintro ⟨M, hM, y, err, hsum, hfloor, hstep, hr⟩
    refine ⟨2 * M, Nat.mul_pos two_pos hM, y, err, hsum, hfloor, hstep, ?_⟩
    filter_upwards [hfloor, hr] with k hfk hrk
    have h := cold_of_replica_second_moment L.carrier (y k) (dyadicConfBase M k - 1)
      (hp.le.trans hfk) hrk
    rw [Nat.sub_add_cancel (dyadicConfBase_pos hM k)] at h
    rw [scale_base]
    exact h.le

end Schedule

/-! ## The SU(2) window and the first possible loss along the exact orbit -/

section SU2

abbrev su2F := FaithfulGaugeCarrier.ofSimpleLieGroup
  su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-- Simultaneous in the coupling and in all sufficiently large integer sides. -/
theorem su2_replica_window :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ x : ℝ, 0 ≤ x → x ≤ 187 / 1000 →
      replicaSecondMoment su2GaugeCarrier x (M - 1) < 1 / 172 := by
  obtain ⟨m, hm⟩ := su2ColdWindowUpTo_187_thousandths
  refine ⟨m + 1, Nat.succ_pos _, fun M hM x hx hxe ↦ ?_⟩
  exact replicaSecondMoment_double su2GaugeCarrier hx (by omega : 0 < M)
    (hm M (by omega) x hx hxe)

/-- Every first exit from coldness on the exact two-loop orbit requires a
strict violation of the gain estimate. Every second moment through the
preceding rung then satisfies the stronger estimate. -/
theorem su2_exact_first_exit :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ hM : 0 < M, ∀ x : ℝ, 0 < x → x ≤ 187 / 1000 →
      let y := twoLoopOrbit (faithfulOneLoopSlope su2F) x
      let R := fun k ↦ replicaSecondMoment su2GaugeCarrier (y k) (dyadicConfBase M k - 1)
      let A := fun k ↦ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (y k) (dyadicConfBase M k)
      (∀ k, R k < 1 / 172) ∨
      ∃ k, (∀ i ≤ k, R i < 1 / 172) ∧ A k ≤ 1 / 80 ∧ 1 / 80 < A (k + 1) ∧
        1 / 150 < rungGain su2GaugeCarrier hM y k := by
  classical
  obtain ⟨m, hm⟩ := su2ColdWindowUpTo_187_thousandths
  refine ⟨m + 1, fun M hM' ↦ ?_⟩
  have hM : 0 < M := by omega
  refine ⟨hM, fun x hx hxe ↦ ?_⟩
  intro y R A
  have h0 : A 0 ≤ 1 / 80 := by
    dsimp only [A, y, twoLoopOrbit_zero]
    rw [show dyadicConfBase M 0 = M by simp [dyadicConfBase]]
    exact hm M (by omega) x hx.le hxe
  have hc := faithfulOneLoopSlope_pos su2F
  have hy (k : ℕ) : 0 ≤ y k := (twoLoopOrbit_pos hc hx k).le
  have hr (k : ℕ) (hk : A k ≤ 1 / 80) : R k < 1 / 172 :=
    replicaSecondMoment_double su2GaugeCarrier (hy k) (dyadicConfBase_pos hM k) hk
  by_cases h : ∃ k, 1 / 80 < A k
  · right
    have hot := Nat.find_spec h
    cases he : Nat.find h with
    | zero => rw [he] at hot; exact (not_lt_of_ge h0 hot).elim
    | succ k =>
      rw [he] at hot
      have hp (i : ℕ) (hi : i ≤ k) : A i ≤ 1 / 80 :=
        le_of_not_gt (Nat.find_min h (by omega : i < Nat.find h))
      refine ⟨k, fun i hi ↦ hr i (hp i hi), hp k le_rfl, hot, ?_⟩
      exact lt_of_not_ge fun hg ↦ not_le_of_gt hot
        (cold_next_of_rungGain su2GaugeCarrier hM k (hy k)
          (twoLoopOrbit_strictMono_step hc hx k).le (hp k le_rfl) hg).le
  · exact Or.inl fun k ↦ hr k (le_of_not_gt fun h' ↦ h ⟨k, h'⟩)

end SU2

/-! ## Finite sequences at a common base

The bound B is for the sum of absolute deviations from the two-loop step.
The Wilson gain is signed and bounded separately at each scale. Only the
couplings through index n enter a test at depth n.
-/

open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open scoped Topology

/-- Absolute deviation from the SU(2) step in the original normalization. -/
def su2StepError (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  |y (k + 1) - y k - faithfulOneLoopSlope su2F * Real.log 2 -
    ((51 / 121 : ℝ) * faithfulOneLoopSlope su2F ^ 2 * Real.log 2) / y k|

def finiteWilsonPath {M : ℕ} (hM : 0 < M) (B : ℝ) (n : ℕ) : Prop :=
  ∃ y : ℕ → ℝ, y 0 = 187 / 1000 ∧
    (∀ k < n, y k ≤ y (k + 1) ∧ rungGain su2GaugeCarrier hM y k ≤ 1 / 150) ∧
    ∑ k ∈ Finset.range n, su2StepError y k ≤ B

/-- Necessity of the finite tests. Shift to a cold tail and insert the
known seed. The extra doubling at the next rung bounds every signed gain,
including the jump from the seed. That jump costs just one finite error. -/
theorem finiteWilsonPath_of_wall1
    (h : TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F))
    (L : ℕ) :
    ∃ M : ℕ, L ≤ M ∧ ∃ hM : 0 < M, ∃ B : ℝ, ∀ n, finiteWilsonPath hM B n := by
  obtain ⟨N, hN, y, err, hs, hf, ht, hc⟩ := (wall1_iff_exists_coldSequence su2F).mp h
  have hlim := (exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps su2F
    (ℓ_conf := 1) one_pos hN y err hf ht hs).2.1
  have hp := faithfulOneLoopSlope_pos su2F
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : ∀ᶠ k in atTop, y k ≤ y (k + 1) := by
    filter_upwards [hf, ht, hs.tendsto_atTop_zero.eventually
      (gt_mem_nhds (mul_pos hp hl))] with k hfk htk hek
    change err k < faithfulOneLoopSlope su2F * Real.log 2 at hek
    have hy := hp.trans_le hfk
    have hq : 0 ≤ ((51 / 121 : ℝ) * faithfulOneLoopSlope su2F ^ 2 * Real.log 2) / y k :=
      by positivity
    linarith only [(abs_le.mp htk).1, hek, hq]
  obtain ⟨j, hj⟩ := eventually_atTop.1 ((eventually_ge_atTop L).and
    ((hlim.eventually (eventually_ge_atTop (187 / 1000))).and (hm.and (ht.and hc))))
  let M := dyadicConfBase N j
  have hM := dyadicConfBase_pos hN j
  have hL : L ≤ M := (hj j le_rfl).1.trans
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hN))
  let z : ℕ → ℝ := fun k ↦ Nat.casesOn k (187 / 1000) (fun i ↦ y (i + j))
  have hz (k : ℕ) : z k ≤ z (k + 1) := by
    cases k with
    | zero => simpa [z] using (hj j le_rfl).2.1
    | succ k =>
      change y (k + j) ≤ y (k + 1 + j)
      rw [Nat.add_right_comm k 1 j]
      exact (hj (k + j) (by omega)).2.2.1
  have hz0 (k : ℕ) : 0 ≤ z k :=
    le_trans (by norm_num : (0 : ℝ) ≤ 187 / 1000)
      (show z 0 ≤ z k from monotone_nat_of_le_succ hz (Nat.zero_le k))
  have hg (k : ℕ) : rungGain su2GaugeCarrier hM z k ≤ 1 / 150 := by
    rw [rungGain_eq _ _ k (hz0 k) (hz k)]
    have he : dyadicConfBase M (k + 1) = 2 * dyadicConfBase N (k + j) := by
      simp only [M, dyadicConfBase, pow_add]
      ring
    rw [he]
    have ha : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (z (k + 1)) (dyadicConfBase N (k + j)) ≤ 1 / 80 := (hj (k + j) (by omega)).2.2.2.2
    have hn := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg
      (z k) (2 * dyadicConfBase M k)
    linarith only [hn, wilson_double_cap su2GaugeCarrier ha]
  have hsum : Summable (su2StepError z) := by
    rw [← summable_nat_add_iff 1]
    have htail : Summable (fun k ↦ err (k + j)) := (summable_nat_add_iff j).mpr hs
    refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ ?_) htail
    change |y (k + 1 + j) - y (k + j) - _ - _| ≤ err (k + j)
    rw [Nat.add_right_comm k 1 j]
    exact (hj (k + j) (by omega)).2.2.2.1
  exact ⟨M, hL, hM, ∑' k, su2StepError z k, fun n ↦
    ⟨z, rfl, fun k _ ↦ ⟨hz k, hg k⟩, hsum.sum_le_tsum _ fun k _ ↦ abs_nonneg _⟩⟩

private lemma path_box {M : ℕ} {hM : 0 < M} {B : ℝ} {n : ℕ} {y : ℕ → ℝ}
    (h0 : y 0 = 187 / 1000)
    (hg : ∀ k < n, y k ≤ y (k + 1) ∧ rungGain su2GaugeCarrier hM y k ≤ 1 / 150)
    (hb : ∑ k ∈ Finset.range n, su2StepError y k ≤ B)
    (k : ℕ) (hk : k ≤ n) :
    y k ∈ Set.Icc (187 / 1000)
      (187 / 1000 + k * (carrierTwoLoopStep su2F (187 / 1000) - 187 / 1000 + B)) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    refine ⟨hlo.trans (hg k hk).1, ?_⟩
    have he : su2StepError y k ≤ B :=
      (Finset.single_le_sum (f := su2StepError y) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hk)).trans hb
    have he' := (abs_le.mp he).2
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv := div_le_div_of_nonneg_left
      (show 0 ≤ (51 / 121 : ℝ) * faithfulOneLoopSlope su2F ^ 2 * Real.log 2 by positivity)
      (by norm_num : (0 : ℝ) < 187 / 1000) hlo
    unfold carrierTwoLoopStep at hhi ⊢
    push_cast
    linarith only [hhi, hdiv, he']

/-- Compactness of variable coupling paths. The finite choices need not
agree at any index after the seed. No regularity of the replica law as a
function of the box size enters the extraction. -/
theorem replica_path_of_finiteWilsonPath {M : ℕ} (hM : 0 < M) {B : ℝ}
    (ha : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (187 / 1000) M ≤ 1 / 80)
    (hp : ∀ n, finiteWilsonPath hM B n) :
    ∃ z : ℕ → ℝ, z 0 = 187 / 1000 ∧ Monotone z ∧ Summable (su2StepError z) ∧
      ∀ k, replicaSecondMoment su2GaugeCarrier (z k) (dyadicConfBase M k - 1) < 1 / 172 := by
  unfold finiteWilsonPath at hp
  choose y h0 hg hb using hp
  let cap (k : ℕ) : ℝ :=
    187 / 1000 + k * (carrierTwoLoopStep su2F (187 / 1000) - 187 / 1000 + B)
  let K := Set.pi Set.univ fun k ↦ Set.Icc (187 / 1000) (cap k)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let u (n k : ℕ) := if k ≤ n then y n k else y k k
  have hu (n : ℕ) : u n ∈ K := by
    intro k _
    unfold u
    split
    · exact path_box (h0 n) (hg n) (hb n) k (by assumption)
    · exact path_box (h0 k) (hg k) (hb k) k le_rfl
  obtain ⟨z, hz, φ, hφ, ht⟩ := hK.tendsto_subseq hu
  have ht' (k : ℕ) : Tendsto (fun i ↦ y (φ i) k) atTop (𝓝 (z k)) := by
    refine (tendsto_pi_nhds.mp ht k).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
    exact ite_eq_left hi
  have hlo (k : ℕ) : 187 / 1000 ≤ z k := (hz k (Set.mem_univ _)).1
  have hz0 : z 0 = 187 / 1000 :=
    tendsto_nhds_unique (ht' 0) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun i ↦ (h0 (φ i)).symm))
  have hm : Monotone z := by
    apply monotone_nat_of_le_succ
    intro k
    refine le_of_tendsto_of_tendsto (ht' k) (ht' (k + 1)) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop k)] with i hi
    exact (hg (φ i) k hi).1
  have hs : Summable (su2StepError z) := by
    refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := B) fun n ↦ ?_
    have herr (k : ℕ) :
        Tendsto (fun i ↦ su2StepError (y (φ i)) k) atTop (𝓝 (su2StepError z k)) := by
      have hne : z k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hlo k))
      exact ((((ht' (k + 1)).sub (ht' k)).sub tendsto_const_nhds).sub
        (tendsto_const_nhds.div (ht' k) hne)).abs
    refine le_of_tendsto (tendsto_finsetSum _ fun k _ ↦ herr k) ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      fun k _ _ ↦ abs_nonneg _) (hb (φ i))
  refine ⟨z, hz0, hm, hs, fun k ↦ ?_⟩
  have hc (n j : ℕ) (hj : j ≤ n) : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
      (y n j) (dyadicConfBase M j) ≤ 1 / 80 := by
    induction j with
    | zero => simpa [h0 n, dyadicConfBase] using ha
    | succ j ih =>
      have hy := (path_box (h0 n) (hg n) (hb n) j (by omega)).1
      exact (cold_next_of_rungGain su2GaugeCarrier hM j
        (le_trans (by norm_num) hy) (hg n j hj).1 (ih (by omega)) (hg n j hj).2).le
  refine replicaSecondMoment_double su2GaugeCarrier (le_trans (by norm_num) (hlo k))
    (dyadicConfBase_pos hM k) ?_
  have hcont : Continuous (fun x ↦ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
      x (dyadicConfBase M k)) :=
    Psychrotes.continuous_swapDefect4D_charPlaq su2FundRep _
  refine le_of_tendsto ((hcont.tendsto _).comp (ht' k)) ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
  exact hc (φ i) k hi

/-- At all sufficiently large common bases, a uniform total error bound on
finite paths gives one infinite schedule satisfying the moment bound at
every index. Conversely Wall 1 supplies such bases arbitrarily far out. -/
theorem su2_wall1_iff_finiteWilsonPaths :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F) ↔
    ∀ L : ℕ, ∃ M : ℕ, L ≤ M ∧ ∃ hM : 0 < M, ∃ B : ℝ, ∀ n, finiteWilsonPath hM B n := by
  refine ⟨finiteWilsonPath_of_wall1, fun hp ↦ ?_⟩
  obtain ⟨L, hL⟩ := su2ColdWindowUpTo_187_thousandths
  obtain ⟨M, hLM, hM, B, hB⟩ := hp L
  obtain ⟨z, hz, hm, hs, hr⟩ := replica_path_of_finiteWilsonPath hM
    (hL M hLM _ (by norm_num) le_rfl) hB
  apply (wall1_iff_replica_second_moment su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful).mpr
  refine ⟨M, hM, z, su2StepError z, hs, Eventually.of_forall fun k ↦ ?_,
    Eventually.of_forall fun _ ↦ le_rfl, Eventually.of_forall fun k ↦ ?_⟩
  · exact (faithfulOneLoopSlope_le_window su2F rfl).trans (hz.ge.trans (hm (Nat.zero_le k)))
  · exact (hr k).le.trans (by norm_num)

end Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
