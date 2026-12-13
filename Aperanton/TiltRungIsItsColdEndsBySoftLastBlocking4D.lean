/-
  Aperanton/TiltRungIsItsColdEndsBySoftLastBlocking4D.lean -- THE RUNG AT A SOFT LAST BLOCKING:
  A RUNG FROM `b` TO `b'` EXISTS IF AND ONLY IF BOTH ENDS ARE COLD (RS1 TO RS6).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md, candidate
  C3, "STAKE OF ACT d" (staked before this module, commit 0cdc2ca2a3).  2026-12-06.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  `TiltRungLadderCrossoverAndWeakStep4D.TiltRung C b b'` (root 805) lets its two lists of
  sharpnesses be anything.  At the sharpness zero the stapled kernel is the constant one, the
  blocked weights are constants, and the tilt between two pairs of constant weights has the
  same slope at every tilt: the difference of the two defects.  So the bound at the cold tilts
  is no condition of its own:

    RS1 `stapledBlockKer_zero`.
    RS2 `blockAlong_zero_wilson_half`, `blockAlong_zero_wilson_full`.
    RS3 `pairTiltSlopeAt_of_const`.
    RS4 `tiltRung_of_strictly_cold_common_side`.
    RS5 `tiltRung_iff_cold_ends`.
    RS6 `tiltRungs_iff_cold_steps`.

  The same is on file for another kernel and another frame:
  `AxisSwapSymmetryGapAndKlineGradedKPDischarge4D.klineZeroWire_antiCheat_requires_fineCold_4D`.

  WHAT THIS IS NOT.  It proves no coupling cold, and no rung at a coupling that is not already
  known cold.  It says that the STATEMENT of a rung carries nothing beyond the coldness of its
  two ends.  A proof of a rung by block steps with sharp kernels is not touched by it.  Every
  row holds for every carrier.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
import Aperanton.SwapDefectEnlargement

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

noncomputable section

/-- `2 * L` is not zero when `L` is not. -/
local instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance instNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. RS1, RS2: the sharpness zero -/

/-- **RS1 (`stapledBlockKer_zero`).** At the sharpness zero the stapled block kernel is the
    constant one: each link factor is `exp 0` over its own Haar integral. -/
theorem stapledBlockKer_zero {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V = 1 := by
  unfold stapledBlockKer stapledLinkKer stapledLinkNorm stapledLinkAct
  simp only [zero_div, zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul,
    div_one, Finset.prod_const_one]

/-- **RS2 (`blockAlong_zero_wilson_half`).** Wilson's theory at `b`, blocked once at the
    sharpness zero: its half weight on the side `M` is the constant partition function of the
    half box of the side `2 M`. -/
theorem blockAlong_zero_wilson_half {s : G → ℝ} (hs : Continuous s) (b : ℝ) (M : ℕ)
    [NeZero M] (V : Link4D (boxHalf4D M) → G) :
    (blockAlong G hs [0] (wilsonTheory G hs b) M).half V =
      wilsonPartition4D G s b (boxHalf4D (2 * M)) := by
  have h0 : (blockAlong G hs [0] (wilsonTheory G hs b) M).half V =
      ∫ U : Link4D (boxHalf4D (2 * M)) → G,
        stapledBlockKer G (Nf := boxHalf4D (2 * M)) (Nc := boxHalf4D M) s 0 U V *
          wilsonBoltzmann4D s b U ∂(linkHaar4D G (boxHalf4D (2 * M))) := rfl
  have h1 : (fun U : Link4D (boxHalf4D (2 * M)) → G ↦
      stapledBlockKer G (Nf := boxHalf4D (2 * M)) (Nc := boxHalf4D M) s 0 U V *
        wilsonBoltzmann4D s b U) = fun U ↦ wilsonBoltzmann4D s b U :=
    funext fun U ↦ by rw [stapledBlockKer_zero, one_mul]
  have h2 : wilsonPartition4D G s b (boxHalf4D (2 * M)) =
      ∫ U : Link4D (boxHalf4D (2 * M)) → G, wilsonBoltzmann4D s b U
        ∂(linkHaar4D G (boxHalf4D (2 * M))) := rfl
  rw [h0, h1, h2]

/-- **RS2 (`blockAlong_zero_wilson_full`).** The same for the full weight: the constant
    partition function of the full box of the side `2 M`. -/
theorem blockAlong_zero_wilson_full {s : G → ℝ} (hs : Continuous s) (b : ℝ) (M : ℕ)
    [NeZero M] (V : Link4D (boxFull4D M) → G) :
    (blockAlong G hs [0] (wilsonTheory G hs b) M).full V =
      wilsonPartition4D G s b (boxFull4D (2 * M)) := by
  have h0 : (blockAlong G hs [0] (wilsonTheory G hs b) M).full V =
      ∫ U : Link4D (boxFull4D (2 * M)) → G,
        stapledBlockKer G (Nf := boxFull4D (2 * M)) (Nc := boxFull4D M) s 0 U V *
          wilsonBoltzmann4D s b U ∂(linkHaar4D G (boxFull4D (2 * M))) := rfl
  have h1 : (fun U : Link4D (boxFull4D (2 * M)) → G ↦
      stapledBlockKer G (Nf := boxFull4D (2 * M)) (Nc := boxFull4D M) s 0 U V *
        wilsonBoltzmann4D s b U) = fun U ↦ wilsonBoltzmann4D s b U :=
    funext fun U ↦ by rw [stapledBlockKer_zero, one_mul]
  have h2 : wilsonPartition4D G s b (boxFull4D (2 * M)) =
      ∫ U : Link4D (boxFull4D (2 * M)) → G, wilsonBoltzmann4D s b U
        ∂(linkHaar4D G (boxFull4D (2 * M))) := rfl
  rw [h0, h1, h2]

/-! ## Part 2. RS3: the tilt between two pairs of constant weights -/

/-- **RS3 (`pairTiltSlopeAt_of_const`).** Between two pairs of CONSTANT weights the slope of the
    tilt is the same number at every tilt: the directions are constants, and the mean of a
    constant under any weight is that constant. -/
theorem pairTiltSlopeAt_of_const {L : ℕ} [NeZero L] (P Q : BoxPair G L) {zh zf wh wf : ℝ}
    (hPh : ∀ U, P.half U = zh) (hPf : ∀ V, P.full V = zf)
    (hQh : ∀ U, Q.half U = wh) (hQf : ∀ V, Q.full V = wf) (t : ℝ) :
    pairTiltSlopeAt G P Q t =
      2 * (Real.log wh - Real.log zh) - (Real.log wf - Real.log zf) := by
  have eSh : (fun U : Link4D (boxHalf4D L) → G ↦ Real.log (P.half U) +
      t * (Real.log (Q.half U) - Real.log (P.half U))) =
      fun _ ↦ Real.log zh + t * (Real.log wh - Real.log zh) :=
    funext fun U ↦ by rw [hQh U, hPh U]
  have eRh : (fun U : Link4D (boxHalf4D L) → G ↦
      Real.log (Q.half U) - Real.log (P.half U)) = fun _ ↦ Real.log wh - Real.log zh :=
    funext fun U ↦ by rw [hQh U, hPh U]
  have eSf : (fun V : Link4D (boxFull4D L) → G ↦ Real.log (P.full V) +
      t * (Real.log (Q.full V) - Real.log (P.full V))) =
      fun _ ↦ Real.log zf + t * (Real.log wf - Real.log zf) :=
    funext fun V ↦ by rw [hQf V, hPf V]
  have eRf : (fun V : Link4D (boxFull4D L) → G ↦
      Real.log (Q.full V) - Real.log (P.full V)) = fun _ ↦ Real.log wf - Real.log zf :=
    funext fun V ↦ by rw [hQf V, hPf V]
  have h0 : pairTiltSlopeAt G P Q t =
      2 * expMean G
          (fun U : Link4D (boxHalf4D L) → G ↦ Real.log (P.half U) +
            t * (Real.log (Q.half U) - Real.log (P.half U)))
          (fun U ↦ Real.log (Q.half U) - Real.log (P.half U)) -
        expMean G
          (fun V : Link4D (boxFull4D L) → G ↦ Real.log (P.full V) +
            t * (Real.log (Q.full V) - Real.log (P.full V)))
          (fun V ↦ Real.log (Q.full V) - Real.log (P.full V)) := rfl
  have hh : expMean G
      (fun _ : Link4D (boxHalf4D L) → G ↦ Real.log zh + t * (Real.log wh - Real.log zh))
      (fun _ ↦ Real.log wh - Real.log zh) = Real.log wh - Real.log zh :=
    expMean_const G continuous_const _
  have hf : expMean G
      (fun _ : Link4D (boxFull4D L) → G ↦ Real.log zf + t * (Real.log wf - Real.log zf))
      (fun _ ↦ Real.log wf - Real.log zf) = Real.log wf - Real.log zf :=
    expMean_const G continuous_const _
  rw [h0, eSh, eRh, eSf, eRf, hh, hf]

/-! ## Part 3. RS4, RS5, RS6: the rung is its two cold ends -/

/-- **RS4 (`tiltRung_of_strictly_cold_common_side`).** If the boxes of ONE side `2 M` at the
    couplings `b` and `b'` are both strictly under `1 / 80`, there is a rung from `b` to `b'`:
    one blocking at the sharpness zero on each side, and the loss
    `max 0 (defect at b' - defect at b)`. -/
theorem tiltRung_of_strictly_cold_common_side {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (M : ℕ) [NeZero M]
    (hx : swapDefect4D G C.wilsonPlaq b (2 * M) < 1 / 80)
    (hy : swapDefect4D G C.wilsonPlaq b' (2 * M) < 1 / 80) :
    TiltRung G C b b' := by
  have hM2 : 0 < 2 * M := Nat.mul_pos two_pos (NeZero.pos M)
  have hlen : 2 ^ ([(0 : ℝ)]).length * M = 2 * M := by simp
  have hdx := swapDefect4D_of_nonneg G C.wilsonPlaq hb hM2
  have hdy := swapDefect4D_of_nonneg G C.wilsonPlaq hb' hM2
  have hslope : ∀ t : ℝ, pairTiltSlopeAt G
      (blockAlong G C.continuous_wilsonPlaq [0]
        (wilsonTheory G C.continuous_wilsonPlaq b) M)
      (blockAlong G C.continuous_wilsonPlaq [0]
        (wilsonTheory G C.continuous_wilsonPlaq b') M) t =
      swapDefect4D G C.wilsonPlaq b' (2 * M) - swapDefect4D G C.wilsonPlaq b (2 * M) := by
    intro t
    have h := pairTiltSlopeAt_of_const G
      (blockAlong G C.continuous_wilsonPlaq [0]
        (wilsonTheory G C.continuous_wilsonPlaq b) M)
      (blockAlong G C.continuous_wilsonPlaq [0]
        (wilsonTheory G C.continuous_wilsonPlaq b') M)
      (fun U ↦ blockAlong_zero_wilson_half G C.continuous_wilsonPlaq b M U)
      (fun V ↦ blockAlong_zero_wilson_full G C.continuous_wilsonPlaq b M V)
      (fun U ↦ blockAlong_zero_wilson_half G C.continuous_wilsonPlaq b' M U)
      (fun V ↦ blockAlong_zero_wilson_full G C.continuous_wilsonPlaq b' M V) t
    rw [h, hdx, hdy]
    ring
  refine ⟨M, inferInstance, [0], [0],
    max 0 (swapDefect4D G C.wilsonPlaq b' (2 * M) - swapDefect4D G C.wilsonPlaq b (2 * M)),
    le_max_left _ _, ?_, ?_⟩
  · rw [hlen]
    rcases le_total 0 (swapDefect4D G C.wilsonPlaq b' (2 * M) -
      swapDefect4D G C.wilsonPlaq b (2 * M)) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · intro t _ _
    exact (le_of_eq (hslope t)).trans (le_max_right _ _)

/-- **RS5 (`tiltRung_iff_cold_ends`). THE RUNG IS ITS TWO COLD ENDS.** For a carrier and
    couplings `b, b' ≥ 0`: there is a rung from `b` to `b'` if and only if `b` is cold and
    `b'` is cold. From left to right it is root 805's TR1 and the rung's own first clause;
    from right to left both couplings are under `1 / 700` at one common side
    (`SwapDefectEnlargement.carrier_far`), and RS4 applies. -/
theorem tiltRung_iff_cold_ends {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    TiltRung G C b b' ↔
      ColdCoupling (swapDefect4D G C.wilsonPlaq) b ∧
        ColdCoupling (swapDefect4D G C.wilsonPlaq) b' := by
  constructor
  · intro h
    refine ⟨?_, coldCoupling_of_tiltRung G C hb hb' h⟩
    obtain ⟨M, hM, as₀, _, ε, hε, hgap, _⟩ := h
    exact ⟨2 ^ as₀.length * M,
      Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero (NeZero.ne M)), by linarith⟩
  · rintro ⟨⟨N, hN, hNc⟩, ⟨N', hN', hN'c⟩⟩
    obtain ⟨K, hNK, hN'K⟩ : ∃ K : ℕ, N ≤ K ∧ N' ≤ K :=
      ⟨max N N', le_max_left _ _, le_max_right _ _⟩
    have hK : 0 < 16 * K := by omega
    have hKz : NeZero (16 * K) := ⟨hK.ne'⟩
    have hfar : 32 * N ≤ 2 * (16 * K) := by omega
    have hfar' : 32 * N' ≤ 2 * (16 * K) := by omega
    have h1 := (carrier_far C b hN hNc hfar).2
    have h2 := (carrier_far C b' hN' hN'c hfar').2
    exact tiltRung_of_strictly_cold_common_side G C hb hb' (16 * K)
      (lt_of_le_of_lt h1 (by norm_num)) (lt_of_le_of_lt h2 (by norm_num))

/-- **RS6 (`tiltRungs_iff_cold_steps`). THE STATEMENT OF THE RUNGS IS THE STEP ITSELF.** A rung
    from `b` to `b + δ` at every cold coupling `b ≥ β₁` is the same statement as: `b + δ` is
    cold whenever `b ≥ β₁` is cold. -/
theorem tiltRungs_iff_cold_steps {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₁ δ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hδ : 0 ≤ δ) :
    (∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
        TiltRung G C b (b + δ)) ↔
      ∀ b : ℝ, β₁ ≤ b → ColdCoupling (swapDefect4D G C.wilsonPlaq) b →
        ColdCoupling (swapDefect4D G C.wilsonPlaq) (b + δ) := by
  constructor
  · intro h b hb hc
    exact ((tiltRung_iff_cold_ends G C (le_trans hβ₁ hb) (by linarith)).mp (h b hb hc)).2
  · intro h b hb hc
    exact (tiltRung_iff_cold_ends G C (le_trans hβ₁ hb) (by linarith)).mpr ⟨hc, h b hb hc⟩

end

end Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
