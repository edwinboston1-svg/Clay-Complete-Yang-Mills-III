import Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

/-! Known answers of `TiltSlopeFromFirstWeightAndHalfVariance4D` (the plan of record, candidate
C3, "STAKE OF ACT c"): TV3 with constant directions is an equality, read as two inequalities;
TV4 at `Q = P` with `ε₀ = 0` and `v = 0`; the rung of TV4 gives a cold coupling; TV5 and TV6 on
SU(2); a constant observable has no step (TV6). -/

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

noncomputable section

/-- `2 ^ k * L` is not zero when `L` is not. -/
local instance probeNeZeroTwoPowMul (k L : ℕ) [NeZero L] : NeZero (2 ^ k * L) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L)⟩

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Known answer: with constant directions `ch` and `cf` the row TV3 is an equality: the defect
    moves by exactly `2 ch - cf`. Both inequalities are read off TV3, the second on the way
    back. -/
example {L : ℕ} [NeZero L] {Sh : (Link4D (boxHalf4D L) → G) → ℝ}
    {Sf : (Link4D (boxFull4D L) → G) → ℝ} (hSh : Continuous Sh) (hSf : Continuous Sf)
    (ch cf : ℝ) :
    logPairDefect G (fun V ↦ Sh V + ch) (fun V ↦ Sf V + cf) =
      logPairDefect G Sh Sf + (2 * ch - cf) := by
  have fwd : ∀ {Th : (Link4D (boxHalf4D L) → G) → ℝ} {Tf : (Link4D (boxFull4D L) → G) → ℝ},
      Continuous Th → Continuous Tf → ∀ c₁ c₂ : ℝ,
      logPairDefect G (fun V ↦ Th V + c₁) (fun V ↦ Tf V + c₂) ≤
        logPairDefect G Th Tf + (2 * c₁ - c₂) := by
    intro Th Tf hTh hTf c₁ c₂
    have hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        expVar G (fun V ↦ Th V + τ * c₁) (fun _ ↦ c₁) ≤ 0 :=
      fun τ _ ↦ le_of_eq (expVar_const G (hTh.add continuous_const) c₁)
    have h : logPairDefect G (fun V ↦ Th V + c₁) (fun V ↦ Tf V + c₂) ≤
        logPairDefect G Th Tf + tiltPairSlope G Th (fun _ ↦ c₁) Tf (fun _ ↦ c₂) 0 + 0 :=
      logPairDefect_tilt_le G hTh continuous_const hTf continuous_const hv
    rw [tiltPairSlope_zero, expMean_const G hTh c₁, expMean_const G hTf c₂] at h
    linarith
  refine le_antisymm (fwd hSh hSf ch cf) ?_
  have hb : logPairDefect G (fun V ↦ Sh V + ch + -ch) (fun V ↦ Sf V + cf + -cf) ≤
      logPairDefect G (fun V ↦ Sh V + ch) (fun V ↦ Sf V + cf) + (2 * -ch - -cf) :=
    fwd (hSh.add continuous_const) (hSf.add continuous_const) (-ch) (-cf)
  have eh : (fun V : Link4D (boxHalf4D L) → G ↦ Sh V + ch + -ch) = Sh :=
    funext fun V ↦ by ring
  have ef : (fun V : Link4D (boxFull4D L) → G ↦ Sf V + cf + -cf) = Sf :=
    funext fun V ↦ by ring
  rw [eh, ef] at hb
  linarith

/-- Known answer: from a pair to itself the first slope is zero and the variance of the half
    direction is zero, so TV4 gives the bound at the cold tilts with the loss `0 + 2 * 0`. -/
example {L : ℕ} [NeZero L] (P : BoxPair G L) (hPh : ∀ U, 0 < P.half U)
    (hPf : ∀ V, 0 < P.full V) (bar : ℝ) : PairTiltBoundAtCold G P P (0 + 2 * 0) bar := by
  have hcPh : Continuous fun U ↦ Real.log (P.half U) :=
    P.half_cont.log fun U ↦ (hPh U).ne'
  have hcPf : Continuous fun V ↦ Real.log (P.full V) :=
    P.full_cont.log fun V ↦ (hPf V).ne'
  have zh : (fun U : Link4D (boxHalf4D L) → G ↦ Real.log (P.half U) - Real.log (P.half U)) =
      fun _ ↦ (0 : ℝ) := funext fun U ↦ sub_self _
  have zf : (fun V : Link4D (boxFull4D L) → G ↦ Real.log (P.full V) - Real.log (P.full V)) =
      fun _ ↦ (0 : ℝ) := funext fun V ↦ sub_self _
  refine pairTiltBoundAtCold_of_firstWeight G P P hPh hPf hPh hPf bar ?_ ?_
  · have h0 : pairTiltSlopeAt G P P 0 =
        2 * expMean G (fun U : Link4D (boxHalf4D L) → G ↦ Real.log (P.half U))
            (fun U ↦ Real.log (P.half U) - Real.log (P.half U)) -
          expMean G (fun V : Link4D (boxFull4D L) → G ↦ Real.log (P.full V))
            (fun V ↦ Real.log (P.full V) - Real.log (P.full V)) :=
      tiltPairSlope_zero G _ _ _ _
    rw [h0, zh, zf, expMean_const G hcPh 0, expMean_const G hcPf 0]
    norm_num
  · intro τ _
    have h1 : pairHalfVarAt G P P τ =
        expVar G (fun U : Link4D (boxHalf4D L) → G ↦ Real.log (P.half U) +
            τ * (Real.log (P.half U) - Real.log (P.half U)))
          (fun U ↦ Real.log (P.half U) - Real.log (P.half U)) := rfl
    rw [h1, zh]
    exact le_of_eq (expVar_const G (hcPh.add (continuous_const.mul (hcPh.sub hcPh))) 0)

/-- Known answer: the rung of TV4 gives a cold coupling at its upper end, through the consumer
    on file (`TiltRungLadderCrossoverAndWeakStep4D.coldCoupling_of_tiltRung`). -/
example {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {b b' : ℝ} (hb : 0 ≤ b)
    (hb' : 0 ≤ b') (M : ℕ) [NeZero M] (as₀ as₁ : List ℝ) {ε₀ v : ℝ} (hε₀ : 0 ≤ ε₀)
    (hgap : swapDefect4D G C.wilsonPlaq b (2 ^ as₀.length * M) + (ε₀ + 2 * v) < 1 / 80)
    (hslope : pairTiltSlopeAt G
        (blockAlong G C.continuous_wilsonPlaq as₀
          (wilsonTheory G C.continuous_wilsonPlaq b) M)
        (blockAlong G C.continuous_wilsonPlaq as₁
          (wilsonTheory G C.continuous_wilsonPlaq b') M) 0 ≤ ε₀)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, pairHalfVarAt G
        (blockAlong G C.continuous_wilsonPlaq as₀
          (wilsonTheory G C.continuous_wilsonPlaq b) M)
        (blockAlong G C.continuous_wilsonPlaq as₁
          (wilsonTheory G C.continuous_wilsonPlaq b') M) τ ≤ v) :
    ColdCoupling (swapDefect4D G C.wilsonPlaq) b' :=
  coldCoupling_of_tiltRung G C hb hb'
    (tiltRung_of_firstWeight G C M as₀ as₁ hε₀ hgap hslope hv)

/-- Known answer: a constant observable has no step: by TV6 the integral over the tilt of its
    covariance with any direction is zero. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {S R : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hR : Continuous R) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, expCov G (fun V ↦ S V + t * R V) (fun _ ↦ c) R) = 0 := by
  have h := expMean_tilt_one_sub_zero G hS hR (continuous_const (y := c))
  have hSR : Continuous fun V : Link4D N → G ↦ S V + R V := hS.add hR
  rw [expMean_const G hSR c, expMean_const G hS c, sub_self] at h
  exact h.symm

/-- TV5 on SU(2): under the logarithm of Wilson's weight the mean is the kernel's. -/
example (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Link4D N → SU2Group) → ℝ) :
    expMean SU2Group (fun V ↦ Real.log (wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq β V)) F =
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β N F :=
  expMean_log_wilsonBoltzmann4D SU2Group _ β F

/-- TV6 on SU(2): the block step of a continuous observable, with its remainder. -/
example {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (a β b : ℝ)
    {F : (Link4D Nf → SU2Group) → ℝ} (hF : Continuous F) {ε : ℝ}
    (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |expCov SU2Group (fun V : Link4D Nc → SU2Group ↦
            wilsonAction4D su2GaugeCarrier.wilsonPlaq b V + t *
              polymerRem SU2Group
                (stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) su2GaugeCarrier.wilsonPlaq a)
                su2GaugeCarrier.wilsonPlaq β b V)
          (condFluctExpect SU2Group (Nf := Nf) (Nc := Nc) su2GaugeCarrier.wilsonPlaq a β F)
          (polymerRem SU2Group
            (stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) su2GaugeCarrier.wilsonPlaq a)
            su2GaugeCarrier.wilsonPlaq β b)| ≤ ε) :
    |ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β Nf F -
        ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq b Nc
          (condFluctExpect SU2Group (Nf := Nf) (Nc := Nc) su2GaugeCarrier.wilsonPlaq a β F)| ≤
      ε :=
  abs_ymExpect4D_stapled_sub_coarse_le SU2Group su2GaugeCarrier.continuous_wilsonPlaq a β b hF
    hcov

end
