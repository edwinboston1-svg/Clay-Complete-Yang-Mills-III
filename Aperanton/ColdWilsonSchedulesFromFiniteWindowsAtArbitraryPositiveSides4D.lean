/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
import Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D
import Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D
import Aperanton.SignedWilsonIntervals4D
import Aperanton.SwapDefectEnlargement

/-!
# The Wilson pressure at arbitrary sides and finite tests for the first premise

A witness of side N with defect strictly below 31/200 gives an exponential estimate on
every side L at least 4 k N, with k at least 512. No divisibility of L is required.
The witnesses at different couplings need not use related sides.
-/

set_option autoImplicit false

namespace Aperanton.ColdWilsonWindows4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.EachZoom4D
open Aperanton.BarThirtyOneTwoHundredths4D Aperanton.SwapDefectEnlargement
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.SignedWilsonIntervals4D
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

theorem decay_factor {k : ℕ} (hk : 512 ≤ k) :
    (124 / 125 : ℝ) ^ k ≤ 1 / 50 := by
  have h0 : (124 / 125 : ℝ) ^ 64 ≤ 3 / 5 := by norm_num
  apply (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 124 / 125)
    (by norm_num) hk).trans
  rw [show 512 = 64 * 8 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h0 8).trans (by norm_num)

/-- The small bar on every selected side. -/
theorem power_budget {k : ℕ} (hk : 512 ≤ k) :
    (5 / 32 : ℝ) * (124 / 125) ^ k ≤ 1 / 80 := by
  linarith only [decay_factor hk]

/-- **Every side** above the threshold, in the original Wilson law. The exponent k is
linear in L/N. There is no change of coupling between the two boxes. -/
theorem all_larger (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N L k : ℕ}
    (hN : 0 < N) (hA : swapDefect4D G (charPlaq G R) β N < 31 / 200)
    (hk : 512 ≤ k) (hL : 4 * (k * N) ≤ L) :
    swapDefect4D G (charPlaq G R) β L ≤ 5 / 32 * (124 / 125) ^ k ∧
    swapDefect4D G (charPlaq G R) β L ≤ 1 / 700 := by
  have hkN : N ≤ k * N := by simpa using Nat.mul_le_mul_right N (show 1 ≤ k by omega)
  obtain ⟨j, hj, hj'⟩ := exists_dyadic N L hN (by omega)
  rw [show 2 ^ (j + 1) * N = 2 * (2 ^ j * N) by ring] at hj'
  have hkj : k + 512 ≤ 2 ^ j := by
    by_contra! hc
    have hh := Nat.mul_le_mul_right N (show 2 ^ j ≤ 2 * k by omega)
    rw [mul_assoc] at hh
    omega
  have h0 := (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  have ha := (kept_squares_mirrors (s := fun u ↦ β * charPlaq G R u)
    (reached_wilson R hβ) (N := N)
    (by rw [defect_setting _ hβ]; exact hA) j).2
  rw [defect_setting _ hβ, defect_setting _ hβ] at ha
  have h1 : (32 / 5 * swapDefect4D G (charPlaq G R) β N) ^ 2 ^ j ≤
      (124 / 125 : ℝ) ^ 2 ^ j :=
    pow_le_pow_left₀ (by exact mul_nonneg (by norm_num) h0) (by linarith) _
  have h2 : (124 / 125 : ℝ) ^ 2 ^ j ≤ (124 / 125 : ℝ) ^ (k + 512) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj
  rw [pow_add] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (decay_factor (k := 512) le_rfl)
    (by positivity : (0 : ℝ) ≤ (124 / 125 : ℝ) ^ k))
  have h4 : swapDefect4D G (charPlaq G R) β (2 ^ j * N) ≤
      5 / 32 * (124 / 125) ^ k / 50 := by
    linarith only [ha, h1, h3]
  have hf := (enlargementLaws_swapDefect4D_char R).crude β _ _ (by positivity :
    0 < 2 ^ j * N) hj hj'.le (by linarith only [h4, decay_factor hk])
  constructor
  · linarith only [hf, h4, pow_nonneg (by norm_num : (0 : ℝ) ≤ 124/125) k]
  · linarith only [hf, h4, decay_factor hk]

variable (F : FaithfulGaugeCarrier G d)

/-- A window centred on the unperturbed two-loop schedule. -/
def hit (C m : ℕ) (b ε : ℝ) : Prop :=
  ∃ (N : ℕ) (t : ℝ), 0 < N ∧ N ≤ dyadicConfBase C m ∧ 0 ≤ t ∧
    |t - center F b m| ≤ ε ∧ swapDefect4D G F.wilsonPlaq t N < 31 / 200

/-- The intercept may be selected again at each deadline and accuracy. Only the
size constant and the compact interval have to work at all accuracies. -/
def windows (C : ℕ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ∀ H : ℕ,
    ∃ b ∈ Set.Icc (2 * faithfulOneLoopSlope F) B, ∀ m : ℕ, j ≤ m → m ≤ H → hit F C m b ε

/-- Uniform in the index, including zero. -/
theorem center_lipschitz {b u : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hu : 2 * faithfulOneLoopSlope F ≤ u) (m : ℕ) :
    |center F b m - center F u m| ≤ 2 * |b - u| := by
  let c := faithfulOneLoopSlope F
  have hc : 0 < c := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  have hl : 0 ≤ (m : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le
  have main (x y : ℝ) (hx : 2 * c ≤ x) (hy : 2 * c ≤ y) :
      center F x m - center F y m ≤ 2 * |x - y| := by
    let X := x / c + (m : ℝ) * Real.log 2
    let Y := y / c + (m : ℝ) * Real.log 2
    have hX : 2 ≤ X := (le_div_iff₀ hc).mpr hx |>.trans (le_add_of_nonneg_right hl)
    have hY : 2 ≤ Y := (le_div_iff₀ hc).mpr hy |>.trans (le_add_of_nonneg_right hl)
    have hX' : 0 < X := by linarith
    have hY' : 0 < Y := by linarith
    have hlog : Real.log X - Real.log Y ≤ |x - y| / c := by
      rw [← Real.log_div hX'.ne' hY'.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos hX' hY')).trans
      rw [sub_le_iff_le_add, div_le_iff₀ hY', add_mul, one_mul]
      have hd : X - Y = (x - y) / c := by unfold X Y; ring
      have he : |x - y| / c ≤ |x - y| / c * Y :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith only [hd, he, div_le_div_of_nonneg_right (le_abs_self (x - y)) hc.le]
    have hmul := mul_le_mul_of_nonneg_left hlog hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at hmul
    change (x + (m : ℝ) * (c * Real.log 2) + c * (51 / 121) * Real.log X + 0) -
      (y + (m : ℝ) * (c * Real.log 2) + c * (51 / 121) * Real.log Y + 0) ≤ _
    linarith only [hmul, le_abs_self (x - y), abs_nonneg (x - y)]
  have h := main u b hu hb
  rw [abs_sub_comm u b] at h
  exact abs_le.mpr ⟨by linarith only [h], main b u hb hu⟩

theorem move_hit {C m : ℕ} {b u ε δ : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    (hu : 2 * faithfulOneLoopSlope F ≤ u) (hr : ε + 2 * |b - u| ≤ δ)
    (h : hit F C m b ε) : hit F C m u δ := by
  obtain ⟨N, t, hN, hM, ht, hd, hA⟩ := h
  refine ⟨N, t, hN, hM, ht, ?_, hA⟩
  exact (abs_sub_le t (center F b m) (center F u m)).trans
    ((add_le_add hd (center_lipschitz F hb hu m)).trans hr)

/-- First take the limit of deadlines at a fixed accuracy. Then take the limit of
accuracies. Neither the onset nor a finite box is passed through a limit. -/
theorem phase_of_windows {C : ℕ} {B : ℝ} (hw : windows F C B) :
    ∃ b ∈ Set.Icc (2 * faithfulOneLoopSlope F) B, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, hit F C m b ε := by
  let I := Set.Icc (2 * faithfulOneLoopSlope F) B
  have hI : IsCompact I := isCompact_Icc
  have single (ε : ℝ) (hε : 0 < ε) :
      ∃ b ∈ I, ∀ᶠ m : ℕ in atTop, hit F C m b ε := by
    obtain ⟨j, hj⟩ := hw (ε / 2) (by positivity)
    choose b hb hh using hj
    obtain ⟨u, hu, φ, hφ, hlim⟩ := hI.tendsto_subseq (x := b) hb
    refine ⟨u, hu, eventually_atTop.mpr ⟨j, fun m hm ↦ ?_⟩⟩
    obtain ⟨i, hi, hi'⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop m).and
      (Metric.tendsto_nhds.mp hlim (ε / 4) (by positivity))).exists
    rw [Real.dist_eq] at hi'
    exact move_hit F (hb (φ i)).1 hu.1 (by dsimp [Function.comp] at hi'; linarith)
      (hh (φ i) m hm hi)
  choose b hb hh using fun k : ℕ ↦ single (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨u, hu, φ, hφ, hlim⟩ := hI.tendsto_subseq (x := b) hb
  refine ⟨u, hu, fun ε hε ↦ ?_⟩
  have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨i, hi, hi'⟩ := ((hz.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))).and
    (Metric.tendsto_nhds.mp hlim (ε / 4) (by positivity))).exists
  rw [Real.dist_eq] at hi'
  dsimp [Function.comp] at hi hi'
  exact (hh (φ i)).mono fun m hm ↦ move_hit F (hb (φ i)).1 hu.1 (by linarith) hm

omit [T2Space G] [SecondCountableTopology G] in
/-- Select the widths from the actual Wilson tests. The infimum need not be attained. -/
theorem select_widths {C : ℕ} {b : ℝ} (hh : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, hit F C m b ε) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop, hit F C m b (ρ m) := by
  let S (m : ℕ) := {ε | hit F C m b ε}
  have hlo (m : ℕ) : (0 : ℝ) ∈ lowerBounds (S m) := by
    intro ε h
    obtain ⟨_, _, -, -, -, hd, -⟩ := h
    exact (abs_nonneg _).trans hd
  have hs : Tendsto (fun m ↦ sInf (S m)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hh (ε / 2) (by positivity)] with m hm
    have h0 : 0 ≤ sInf (S m) := le_csInf ⟨_, hm⟩ (hlo m)
    have h1 : sInf (S m) ≤ ε / 2 := csInf_le ⟨0, hlo m⟩ hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  refine ⟨fun m ↦ sInf (S m) + 1 / ((m : ℝ) + 1), ?_, ?_⟩
  · simpa using hs.add tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hh 1 one_pos] with m hm
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (show (S m).Nonempty from ⟨1, hm⟩)
    (lt_add_of_pos_right _ (by positivity : 0 < 1 / ((m : ℝ) + 1)))
  obtain ⟨N, t, hN, hM, ht, hd, hA⟩ := hr
  exact ⟨N, t, hN, hM, ht, hd.trans hlt.le, hA⟩

open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-- An exact schedule with a uniform exponential bound at all sufficiently large sides.
The original witness side need not be a divisor of any side in the conclusion. -/
theorem schedule_of_windows {C : ℕ} (hC : 0 < C) {B : ℝ} (hw : windows F C B) :
    ∃ (M : ℕ) (b : ℝ) (e : ℕ → ℝ), 0 < M ∧ ColdSchedule F M b e ∧
      ∀ m L q : ℕ, 1 ≤ q → q * dyadicConfBase M m ≤ L →
        swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m) L ≤
          5 / 32 * (124 / 125) ^ (512 * q) := by
  obtain ⟨b, hb, hh⟩ := phase_of_windows F hw
  obtain ⟨ρ, hρ, hr⟩ := select_widths F hh
  have hc := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hr.and (hρ.eventually (gt_mem_nhds hc)))
  have hp (m : ℕ) := hj (m + j) (Nat.le_add_left j m)
  choose N y hN hM hy hd hA using fun m ↦ (hp m).1
  let M := dyadicConfBase (2048 * C) j
  let u := b + (j : ℝ) * (faithfulOneLoopSlope F * Real.log 2)
  let e : ℕ → ℝ := fun m ↦ y m - center F b (m + j)
  have hu : 2 * faithfulOneLoopSlope F ≤ u :=
    hb.1.trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (mul_pos hc (Real.log_pos one_lt_two)).le))
  have hei (m : ℕ) : -faithfulOneLoopSlope F ≤ e m :=
    (neg_le_neg (hp m).2.le).trans (abs_le.mp (hd m)).1
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (hρ.comp (tendsto_add_atTop_nat j))
    exact fun m ↦ (Real.norm_eq_abs _).le.trans (hd m)
  have hs (m : ℕ) : faithfulTwoLoopBetaSchedule F u e m = y m := by
    have h0 := faithfulTwoLoopBetaSchedule_shift F b (fun _ ↦ 0) j m
    change faithfulTwoLoopBetaSchedule F u (fun _ ↦ 0) m = center F b (m + j) at h0
    unfold faithfulTwoLoopBetaSchedule at h0 ⊢
    dsimp only [e] at h0 ⊢
    linarith only [h0]
  have big (m L q : ℕ) (hq : 1 ≤ q) (hL : q * dyadicConfBase M m ≤ L) :
      swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F u e m) L ≤
        5 / 32 * (124 / 125) ^ (512 * q) := by
    rw [hs]
    have hside : 4 * (512 * q * N m) ≤ L := by
      apply le_trans _ hL
      calc
        _ ≤ 4 * (512 * q * dyadicConfBase C (m + j)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hM m))
        _ = q * dyadicConfBase M m := by unfold M dyadicConfBase; rw [pow_add]; ring
    exact (all_larger F.rep (hy m) (hN m) (hA m) (by omega : 512 ≤ 512 * q) hside).1
  refine ⟨M, u, e, dyadicConfBase_pos (by positivity) _, ⟨hu, hei, he, ?_⟩, big⟩
  intro m
  exact (big m (dyadicConfBase M m) 1 le_rfl (by rw [one_mul])).trans (power_budget (by decide))

/-- Every schedule passes the tests, even with its own intercept at every deadline. -/
theorem windows_of_cold {M : ℕ} (hM : 0 < M) {b : ℝ} {e : ℕ → ℝ}
    (hs : ColdSchedule F M b e) : windows F M b := by
  obtain ⟨hb, hlo, hlim, hc⟩ := hs
  intro ε hε
  obtain ⟨j, hj⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
  refine ⟨j, fun _ ↦ ⟨b, ⟨hb, le_rfl⟩, fun m hm _ ↦ ?_⟩⟩
  refine ⟨dyadicConfBase M m, faithfulTwoLoopBetaSchedule F b e m, dyadicConfBase_pos hM m,
    le_rfl, ?_, ?_, (hc m).trans_lt (by norm_num)⟩
  · have hs := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos F
    have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    exact le_trans (by positivity) (faithfulTwoLoopBetaSchedule_linear_lower_bound F hb hlo m)
  · have he := hj m hm
    rw [Real.dist_eq, sub_zero] at he
    simpa [center, faithfulTwoLoopBetaSchedule] using he.le

/-- **The first premise**, for every faithful carrier. The constant on the sides
cannot depend on the accuracy, onset or deadline. -/
theorem cold_iff_windows :
    (∃ (M : ℕ) (b : ℝ) (e : ℕ → ℝ), 0 < M ∧ ColdSchedule F M b e) ↔
    ∃ (C : ℕ) (B : ℝ), 0 < C ∧ windows F C B := by
  constructor
  · rintro ⟨M, b, e, hM, hs⟩
    exact ⟨M, b, hM, windows_of_cold F hM hs⟩
  · rintro ⟨C, B, hC, hw⟩
    obtain ⟨M, b, e, hM, hs, -⟩ := schedule_of_windows F hC hw
    exact ⟨M, b, e, hM, hs⟩

/-- **Failure forces hot intervals of fixed positive width**. In every tail a finite
range of rungs blocks every intercept in the compact interval. At the obstructing rung
even allowing every positive side up to C times the dyadic scale does not help. -/
theorem obstruction (h : ¬ ∃ (M : ℕ) (b : ℝ) (e : ℕ → ℝ), 0 < M ∧ ColdSchedule F M b e)
    {C : ℕ} (hC : 0 < C) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, ∃ H : ℕ, ∀ b ∈ Set.Icc (2 * faithfulOneLoopSlope F) B,
      ∃ m : ℕ, j ≤ m ∧ m ≤ H ∧ ∀ (N : ℕ) (t : ℝ), 0 < N → N ≤ dyadicConfBase C m →
        0 ≤ t → |t - center F b m| ≤ ε → 31 / 200 ≤ swapDefect4D G F.wilsonPlaq t N := by
  have hn : ¬ windows F C B := fun hw ↦ h ((cold_iff_windows F).mpr ⟨C, B, hC, hw⟩)
  unfold windows hit at hn
  push Not at hn
  exact hn

end

end Aperanton.ColdWilsonWindows4D

/-!
# Finite Wilson windows and one signed surface in the SU(2) end theorem

A single schedule is obtained before the row choices. The same raw
fields, counterterms and global centres enter the one-radius test and
the selected tower. In particular, the hypothesis here is on the
ordinary truncated integral. There is no joint excess variance envelope
at all radii. The other lattice and continuum tests remain hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.WindowAndSurface4D

noncomputable section
open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (riemSymCurvZ riemSymCurvMix)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.MultiChannelLatticeUVAndCover4D (cellRefl0SymPartner)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.SubExpMGFFourLayerMasterWeld4D (mcJointWeibull_shell_and_e0prime_of_annulus_mgf)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.OffDiagOSDatum (ballN)
open Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D
  (hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

open Aperanton.TunedTowerWithLoopSubtractions4D (su2LoopSubTower su2LoopSubTower_classLaws)

open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.FamiliesOfRows4D
open Aperanton.QuotientCoverAndUVEquiv4D
  (continuous_displacedPlaqCombo continuous_closedLoopPolyCombo)
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)
open Aperanton.CurvatureRowsWithFurtherMixing4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (complete_with_rows_of_cold_schedule)
open Aperanton.RowsTiedToTheirOwnTerms4D
  (RowsTied FaithfulRowsTied ClayYangMillsForGroupWithTiedRows4D faithfulRowsTied_of_rowsTied)
open Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D
  (KeepsOwnTerms tower_words_kept tower_loops_kept centredRows centredRows_polyBounded
    keepsOwnTerms_centredRows)
open Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
  (rowsTied_of_rowsOfTheTower reducedTowerBoundsOfTower_of_furtherMixing)
open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D
  (InnerRayHyp idc_jointMomentClause_of_inner)
open Aperanton.ColdWilsonWindows4D (windows schedule_of_windows)
open Aperanton.SwapDefectEnlargement
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D

theorem annulus_of_inner
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    {r_UV γ_lf D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hD : 1 ≤ D)
    (hjoint : InnerRayHyp F_sc.wilsonPlaq ℓ_conf M₁ K
      (twoLoopBetaSchedule G L β_cross δβ) p_uv c_weib
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv) r_UV γ_lf D) :
    AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv :=
  ⟨γ_lf, 2 * D, r_UV, fun _ ↦ 1, c_weib, hγ, by linarith, hr, fun α ↦ (hc α).le,
    idc_jointMomentClause_of_inner F_sc L F_faith hℓ hD β_cross δβ
      (twoLoopBetaSchedule G L β_cross δβ) hK
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv hc hjoint⟩

/-- This version uses the centred rows with their own terms. Compare
root 2935. The one surface is taken on the very tower selected by the
two-valued coefficients and not on a separately chosen sequence. -/
theorem su2_from_windows_and_inner
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    {C : ℕ} {B₀ : ℝ} (hC : 0 < C) (hw : windows F₂ C B₀) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ) (hcs : ColdSchedule F₂ M b e),
      (∀ m L q : ℕ, 1 ≤ q → q * dyadicConfBase M m ≤ L →
        swapDefect4D SU2Group (FaithfulGaugeCarrier.wilsonPlaq F₂)
          (faithfulTwoLoopBetaSchedule F₂ b e m) L ≤
            5 / 32 * (124 / 125) ^ (512 * q)) ∧
      ∀ (K : ℕ → ℕ) (_hK : ∀ m : ℕ, m ≤ K m)
        (_h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
          (faithfulTwoLoopBetaSchedule F₂ b e))
        (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
        (hzo_pos : ∀ m : ℕ, 0 < z_off m)
        {z_lo : ℝ} (_hz_lo : 0 < z_lo) (_hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
        (_hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
        (_hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (_hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (R : RowData)
        (_hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
          su2IsCompactConnectedSimpleLieGroup.repDim)
        (_hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ} (_hB : 1 ≤ B)
        (_hmu : ∀ m it, |mu m it| ≤ B)
        (_hf : ∀ p : ClosedLoopPoly4D, ∃ C : ℝ, ∀ m : ℕ, twoLoopSpacing ℓ_conf M m ^
          (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤
            C * R.loopFactor p m)
        {Higher : Type} (higherRank : Higher → ℕ)
        (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
        (_hsw : ∀ w : DisplacedPlaqMonomial4D,
          kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
        (_hsl : ∀ p : ClosedLoopPoly4D,
          kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
        (_haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
          (kroneckerThetaSign higherEquiv.toEmbedding) R)
        (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
        (_hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
        (_hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
          X i j k l m a b c d' = 0)
        (_hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
            C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (p_uv : FullChannelIdx4D → ℕ) (_hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
        (_hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
        (_hpl : ∀ p : ClosedLoopPoly4D,
          p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
        (_h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
          (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
        (_h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
          (twoLoopBetaSchedule SU2Group L₂ b e)
          (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
        (_h2 : PairRungStepsFrequently
          (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
          (twoLoopBetaSchedule SU2Group L₂ b e)
          (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)),
        ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
          (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
          ∀ T : CurvatureRenormTower4D,
            T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
              ((centredRows R mu).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
            ∀ {c_weib : FullChannelIdx4D → ℝ}, (∀ α, 0 < c_weib α) →
            ∀ {r_UV γ_lf D : ℝ}, 0 < r_UV → 0 < γ_lf → 1 ≤ D →
            InnerRayHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
              (twoLoopBetaSchedule SU2Group L₂ b e) p_uv c_weib
              (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv)
              r_UV γ_lf D →
            ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
              (kroneckerThetaSign higherEquiv.toEmbedding) →
            RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
            WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
            ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
              (kroneckerThetaSign (higherEquiv).toEmbedding) →
            ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
            Nonempty (GroundedYangMills4D SU2Group L₂) ∧
            ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
            ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF := by
  obtain ⟨M,b,e,hM,hcs,hfast⟩ := schedule_of_windows F₂ hC hw
  let _ : NeZero M := ⟨hM.ne'⟩
  refine ⟨M, inferInstance, b, e, hcs, hfast, ?_⟩
  intro K hK h2A z_diag z_off z_tr hzd_pos hzo_pos z_lo hz_lo hzo_lo hZ_tr hzd_poly hzo_poly
    R₀ hR₀ hlow mu B hB hmu hf Higher higherRank higherEquiv hsw hsl haux
    ζs ζp ζT ζW hW hgrow X hX0 hX p_uv hp0 hp1 c_p_uv hpl h0 h1 h2
  let R := centredRows R₀ mu
  have hR := centredRows_polyBounded hR₀ hB hmu
  have hRk := keepsOwnTerms_centredRows hB hmu K hf
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_furtherMixing hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T hT c_weib hcweib r_UV γ_lf D hr hγ hD hjoint hcurv hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst T ζs ζp ζT ζW hW X hT p_uv
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  obtain ⟨B0, B1, k0, k1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base_offDiag L₂ F₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M b e ζs ζp ζT ζW z_off K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hz_lo hzo_lo (fun _ ↦ rfl) (fun _ ↦ rfl)
    p_uv hp0 hp1 (by norm_num) (by norm_num) c0 c1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, kw, hkw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e)
    ζW hW (by norm_num) c2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F₂ L₂ F₂ rfl hℓ hkw M b e
    (twoLoopBetaSchedule SU2Group L₂ b e) K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    ζs ζp ζT ζW hW (kroneckerThetaSign nonTagBijectiveEmbed)
    kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      not_isCurvatureChannel_pseudoscalar m
    rw [hT, h3]
    exact ⟨B0.R, B0.t₀, _, B0.f, B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      (not_isCurvatureChannel_stress 0 1) m
    rw [hT, h3]
    exact ⟨B1.R, B1.t₀, _, B1.f, B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    have h3 := funext fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 1) (k := 2) (l := 3) (by unfold FourDifferent; decide) m
    have h4 := funext fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 2) (k := 3) (l := 1) (by unfold FourDifferent; decide) m
    rw [hT, h3, h4]
    exact ⟨Bw.R, Bw.t₀, _, Bw.f, Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  obtain ⟨hG, Q, ν, -, hrows, -⟩ := complete_with_rows_of_cold_schedule L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBoundsOfTower_of_furtherMixing L₂ F₂ hℓ M b e K F₂ rfl rfl hz_ne _ hKtop
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      (polyBounded_withLap hℓ M hR hlow hcw hcl) ζs ζp ζT ζW hW hgrow X hX higherRank higherEquiv
      hsw hsl haux p_uv hpl T hT
      (annulus_of_inner L₂ F₂ F₂ hℓ M b e hKtop T p_uv
        hcweib hr hγ hD hjoint)
      hcurv hrot hward hg0 hg1 hg2 hlim hexp)
  have hQ : RowsTied Q.jw1_local_poly := by
    refine rowsTied_of_rowsOfTheTower hrows ?_ ?_
    · rw [hT]
      exact tower_words_kept hℓ hRk hcw
    · rw [hT]
      exact tower_loops_kept hℓ hRk hcl
  exact ⟨hG, ⟨Q, hQ⟩, clayComplete_to_faithful L₂ su2_carrier_faithful Q,
    faithfulRowsTied_of_rowsTied L₂ su2_carrier_faithful Q hQ⟩


end

end Aperanton.WindowAndSurface4D
