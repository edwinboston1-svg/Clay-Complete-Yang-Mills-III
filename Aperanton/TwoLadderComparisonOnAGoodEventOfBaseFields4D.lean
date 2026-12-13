/-
  Aperanton.TwoLadderComparisonOnAGoodEventOfBaseFields4D
  The two-ladder comparison of swap defects (Theorem 8.15, root 1013) with the base log-ratio
  bounded only on a good event of base fields: the defects of the sides 2^(r+1) M0 and 2^r M0
  differ by at most 3 (delta - log (1 - eta)) when the bad event carries at most the share eta of
  each of the four base weights.
-/
import Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

set_option linter.style.header false

/-
  THE COMPARISON OF TWO WEIGHTS, OF TWO PAIRS OF WEIGHTS AND OF TWO LADDERS ON A GOOD EVENT OF
  BASE FIELDS, WITH THE MASSES OF THE BAD EVENT.

  WHAT IT PROVES.
  (1) abs_log_integral_sub_le_of_logRatio_on (A TOOL ON A GENERAL MEASURE SPACE).  For two
      positive integrable weights P, Q, a measurable set S on which log Q - log P is within
      delta of a constant c, and a number eta < 1 that bounds the share of the complement of S
      in the integral of P and in the integral of Q:
      |log (integral of Q) - log (integral of P) - c| <= delta - log (1 - eta).
  (2) abs_log_linkHaar_integral_sub_le_on.  The same on the configurations of a box of the
      lattice under linkHaar4D, for continuous positive weights.
  (3) abs_pairDefect_sub_le_on.  For two pairs of continuous positive weights on the half box and
      the full box of the side L whose logarithms differ, on a good set of each box, by the bulk
      constants 8 L^4 c0 and 16 L^4 c0 up to delta, the bad sets carrying at most the share eta
      of each of the four weights: |pairDefect Q - pairDefect P| <= 3 (delta - log (1 - eta)).
  (4) twoLadder_swapDefect4D_diff_le_on.  For two stapled ladders that end on the same base box
      M0 (r rungs from Wilson's weight at b on the side 2^r M0, r + 1 rungs from Wilson's weight
      at beta' on the side 2^(r+1) M0), under the same hypotheses on the two base pairs:
      |swapDefect4D beta' (2^(r+1) M0) - swapDefect4D b (2^r M0)| <= 3 (delta - log (1 - eta)).

  FROM WHICH HYPOTHESES.  None beyond the ones each statement names: the bound of the base
  log-ratio on the good sets and the four shares of the bad sets are hypotheses and are not
  derived here.  With S the whole space and eta = 0 statement (4) is root 1013's comparison
  (twoLadder_swapDefect4D_diff_le_of_baseLogRatio), which asks the bound at every base field.

  DOMAIN.  (1): every measure space.  (2) to (4): every compact second countable Hausdorff
  group, every continuous plaquette function, every box, every ladder length, couplings >= 0.

  WHAT IT IS FOR.  The matching clause of the entry form (the box tests of two consecutive
  sides differ by at most delta k) is concluded by (4) from base data that the rung statements
  deliver at base fields with small plaquette deficits only; the union bound over the cells of
  the base box (8 M0^4 on the half box, 16 M0^4 on the full box) is the user's.
-/

namespace Aperanton.TwoLadderComparisonOnAGoodEventOfBaseFields4D

/-- (1) A TOOL ON A GENERAL MEASURE SPACE: the logarithms of the integrals of two positive
    weights whose log-ratio is within `δ` of `c` on a set that carries all but the share `η` of
    each weight. -/
theorem abs_log_integral_sub_le_of_logRatio_on
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {P Q : α → ℝ} (hPint : MeasureTheory.Integrable P μ) (hQint : MeasureTheory.Integrable Q μ)
    (hPpos : ∀ V, 0 < P V) (hQpos : ∀ V, 0 < Q V)
    (hIP : 0 < ∫ V, P V ∂μ) (hIQ : 0 < ∫ V, Q V ∂μ)
    {S : Set α} (hS : MeasurableSet S) {c δ η : ℝ} (hη1 : η < 1)
    (hlog : ∀ V ∈ S, |Real.log (Q V) - Real.log (P V) - c| ≤ δ)
    (hPbad : (∫ V in Sᶜ, P V ∂μ) ≤ η * (∫ V, P V ∂μ))
    (hQbad : (∫ V in Sᶜ, Q V ∂μ) ≤ η * (∫ V, Q V ∂μ)) :
    |Real.log (∫ V, Q V ∂μ) - Real.log (∫ V, P V ∂μ) - c| ≤ δ - Real.log (1 - η) := by
  have h1η : 0 < 1 - η := by linarith
  have hsplitP : (∫ V in S, P V ∂μ) + (∫ V in Sᶜ, P V ∂μ) = ∫ V, P V ∂μ :=
    MeasureTheory.integral_add_compl hS hPint
  have hsplitQ : (∫ V in S, Q V ∂μ) + (∫ V in Sᶜ, Q V ∂μ) = ∫ V, Q V ∂μ :=
    MeasureTheory.integral_add_compl hS hQint
  have hPc0 : 0 ≤ ∫ V in Sᶜ, P V ∂μ :=
    MeasureTheory.setIntegral_nonneg hS.compl (fun V _ => (hPpos V).le)
  have hQc0 : 0 ≤ ∫ V in Sᶜ, Q V ∂μ :=
    MeasureTheory.setIntegral_nonneg hS.compl (fun V _ => (hQpos V).le)
  have hup : ∀ V ∈ S, Q V ≤ Real.exp (c + δ) * P V := by
    intro V hV
    have h := (abs_le.mp (hlog V hV)).2
    have h1 : Real.log (Q V) ≤ Real.log (Real.exp (c + δ) * P V) := by
      rw [Real.log_mul (Real.exp_pos (c + δ)).ne' (hPpos V).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (hQpos V) (mul_pos (Real.exp_pos (c + δ)) (hPpos V))).mp h1
  have hdown : ∀ V ∈ S, Real.exp (c - δ) * P V ≤ Q V := by
    intro V hV
    have h := (abs_le.mp (hlog V hV)).1
    have h1 : Real.log (Real.exp (c - δ) * P V) ≤ Real.log (Q V) := by
      rw [Real.log_mul (Real.exp_pos (c - δ)).ne' (hPpos V).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (mul_pos (Real.exp_pos (c - δ)) (hPpos V)) (hQpos V)).mp h1
  have hSup : (∫ V in S, Q V ∂μ) ≤ Real.exp (c + δ) * (∫ V in S, P V ∂μ) := by
    have h := MeasureTheory.setIntegral_mono_on hQint.integrableOn
      (hPint.const_mul (Real.exp (c + δ))).integrableOn hS hup
    rwa [MeasureTheory.integral_const_mul] at h
  have hSdown : Real.exp (c - δ) * (∫ V in S, P V ∂μ) ≤ ∫ V in S, Q V ∂μ := by
    have h := MeasureTheory.setIntegral_mono_on
      (hPint.const_mul (Real.exp (c - δ))).integrableOn hQint.integrableOn hS hdown
    rwa [MeasureTheory.integral_const_mul] at h
  have hSP_lo : (1 - η) * (∫ V, P V ∂μ) ≤ ∫ V in S, P V ∂μ := by linarith
  have hSP_hi : (∫ V in S, P V ∂μ) ≤ ∫ V, P V ∂μ := by linarith
  have hSQ_lo : (1 - η) * (∫ V, Q V ∂μ) ≤ ∫ V in S, Q V ∂μ := by linarith
  have hSQ_hi : (∫ V in S, Q V ∂μ) ≤ ∫ V, Q V ∂μ := by linarith
  have hA : Real.exp (c - δ) * ((1 - η) * (∫ V, P V ∂μ)) ≤ ∫ V, Q V ∂μ :=
    le_trans (le_trans (mul_le_mul_of_nonneg_left hSP_lo (Real.exp_pos (c - δ)).le) hSdown)
      hSQ_hi
  have hB : (1 - η) * (∫ V, Q V ∂μ) ≤ Real.exp (c + δ) * (∫ V, P V ∂μ) :=
    le_trans (le_trans hSQ_lo hSup)
      (mul_le_mul_of_nonneg_left hSP_hi (Real.exp_pos (c + δ)).le)
  have hlogA : (c - δ) + (Real.log (1 - η) + Real.log (∫ V, P V ∂μ)) ≤
      Real.log (∫ V, Q V ∂μ) := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos (c - δ)) (mul_pos h1η hIP)) hA
    rwa [Real.log_mul (Real.exp_pos (c - δ)).ne' (mul_pos h1η hIP).ne', Real.log_exp,
      Real.log_mul h1η.ne' hIP.ne'] at h
  have hlogB : Real.log (1 - η) + Real.log (∫ V, Q V ∂μ) ≤
      (c + δ) + Real.log (∫ V, P V ∂μ) := by
    have h := Real.log_le_log (mul_pos h1η hIQ) hB
    rwa [Real.log_mul h1η.ne' hIQ.ne',
      Real.log_mul (Real.exp_pos (c + δ)).ne' hIP.ne', Real.log_exp] at h
  rw [abs_le]
  constructor <;> linarith

/-- (2) The same on the configurations of a box of the lattice, for continuous positive
    weights. -/
theorem abs_log_linkHaar_integral_sub_le_on
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {P Q : (Aperanton.LatticeGaugeModel4D.Link4D N → G) → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (hPpos : ∀ V, 0 < P V) (hQpos : ∀ V, 0 < Q V)
    {S : Set (Aperanton.LatticeGaugeModel4D.Link4D N → G)} (hS : MeasurableSet S)
    {c δ η : ℝ} (hη1 : η < 1)
    (hlog : ∀ V ∈ S, |Real.log (Q V) - Real.log (P V) - c| ≤ δ)
    (hPbad : (∫ V in Sᶜ, P V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N)) ≤
      η * (∫ V, P V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N)))
    (hQbad : (∫ V in Sᶜ, Q V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N)) ≤
      η * (∫ V, Q V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N))) :
    |Real.log (∫ V, Q V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N)) -
        Real.log (∫ V, P V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N)) - c| ≤
      δ - Real.log (1 - η) :=
  abs_log_integral_sub_le_of_logRatio_on (Aperanton.LatticeGaugeModel4D.linkHaar4D G N)
    (Aperanton.LatticeGaugeModel4D.integrable_continuous_linkHaar4D G hP)
    (Aperanton.LatticeGaugeModel4D.integrable_continuous_linkHaar4D G hQ) hPpos hQpos
    (Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.integral_pos_linkHaar G hP hPpos)
    (Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.integral_pos_linkHaar G hQ hQpos)
    hS hη1 hlog hPbad hQbad

/-- (3) The defects of two pairs of weights compared on good sets of the half box and of the
    full box. -/
theorem abs_pairDefect_sub_le_on
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] (P Q : Aperanton.GradedBridgeReduction4D.BoxPair G L)
    (hPh : ∀ U, 0 < P.half U) (hPf : ∀ V, 0 < P.full V)
    (hQh : ∀ U, 0 < Q.half U) (hQf : ∀ V, 0 < Q.full V)
    {Sh : Set (Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.LatticeGaugeModel4D.boxHalf4D L) →
        G)}
    {Sf : Set (Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.LatticeGaugeModel4D.boxFull4D L) →
        G)}
    (hSh : MeasurableSet Sh) (hSf : MeasurableSet Sf)
    {c₀ δ η : ℝ} (hη1 : η < 1)
    (hlog_h : ∀ U ∈ Sh,
      |Real.log (Q.half U) - Real.log (P.half U) - 8 * (L : ℝ) ^ 4 * c₀| ≤ δ)
    (hlog_f : ∀ V ∈ Sf,
      |Real.log (Q.full V) - Real.log (P.full V) - 16 * (L : ℝ) ^ 4 * c₀| ≤ δ)
    (hPh_bad : (∫ U in Shᶜ, P.half U ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxHalf4D L))) ≤
      η * (∫ U, P.half U ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxHalf4D L))))
    (hQh_bad : (∫ U in Shᶜ, Q.half U ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxHalf4D L))) ≤
      η * (∫ U, Q.half U ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxHalf4D L))))
    (hPf_bad : (∫ V in Sfᶜ, P.full V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxFull4D L))) ≤
      η * (∫ V, P.full V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxFull4D L))))
    (hQf_bad : (∫ V in Sfᶜ, Q.full V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxFull4D L))) ≤
      η * (∫ V, Q.full V ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
        (Aperanton.LatticeGaugeModel4D.boxFull4D L)))) :
    |Aperanton.GradedBridgeReduction4D.pairDefect G Q -
        Aperanton.GradedBridgeReduction4D.pairDefect G P| ≤ 3 * (δ - Real.log (1 - η)) := by
  have hh := abs_log_linkHaar_integral_sub_le_on P.half_cont Q.half_cont hPh hQh hSh hη1
    hlog_h hPh_bad hQh_bad
  have hf := abs_log_linkHaar_integral_sub_le_on P.full_cont Q.full_cont hPf hQf hSf hη1
    hlog_f hPf_bad hQf_bad
  have h1 := abs_le.mp hh
  have h2 := abs_le.mp hf
  unfold Aperanton.GradedBridgeReduction4D.pairDefect
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- (4) THE COMPARISON OF TWO LADDERS ON A GOOD EVENT OF BASE FIELDS. -/
theorem twoLadder_swapDefect4D_diff_le_on
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {M₀ : ℕ} [NeZero M₀] (r : ℕ)
    (as₀ as₁ : List ℝ) (hlen₀ : as₀.length = r) (hlen₁ : as₁.length = r + 1)
    {b β' : ℝ} (hb : 0 ≤ b) (hβ' : 0 ≤ β')
    {Sh : Set (Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.LatticeGaugeModel4D.boxHalf4D M₀) →
        G)}
    {Sf : Set (Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.LatticeGaugeModel4D.boxFull4D M₀) →
        G)}
    (hSh : MeasurableSet Sh) (hSf : MeasurableSet Sf)
    {c₀ δ η : ℝ} (hη1 : η < 1)
    (hlog_h : ∀ U ∈ Sh,
      |Real.log ((Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
            (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).half U) -
          Real.log ((Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
            (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).half U) -
          8 * (M₀ : ℝ) ^ 4 * c₀| ≤ δ)
    (hlog_f : ∀ V ∈ Sf,
      |Real.log ((Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
            (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).full V) -
          Real.log ((Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
            (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).full V) -
          16 * (M₀ : ℝ) ^ 4 * c₀| ≤ δ)
    (hPh_bad : (∫ U in Shᶜ, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).half U
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxHalf4D M₀))) ≤
      η * (∫ U, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).half U
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxHalf4D M₀))))
    (hQh_bad : (∫ U in Shᶜ, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).half U
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxHalf4D M₀))) ≤
      η * (∫ U, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).half U
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxHalf4D M₀))))
    (hPf_bad : (∫ V in Sfᶜ, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).full V
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxFull4D M₀))) ≤
      η * (∫ V, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).full V
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxFull4D M₀))))
    (hQf_bad : (∫ V in Sfᶜ, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).full V
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxFull4D M₀))) ≤
      η * (∫ V, (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).full V
        ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G
          (Aperanton.LatticeGaugeModel4D.boxFull4D M₀)))) :
    |Aperanton.LatticeGaugeModel4D.swapDefect4D G s β' (2 ^ (r + 1) * M₀) -
        Aperanton.LatticeGaugeModel4D.swapDefect4D G s b (2 ^ r * M₀)| ≤
      3 * (δ - Real.log (1 - η)) := by
  have hne0 : NeZero (2 ^ as₀.length * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne M₀)⟩
  have hne1 : NeZero (2 ^ as₁.length * M₀) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne M₀)⟩
  have hP_pos := Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.posTheory_blockAlong G hs as₀
    (Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.posTheory_wilsonTheory G hs b) M₀
  have hQ_pos := Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.posTheory_blockAlong G hs as₁
    (Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D.posTheory_wilsonTheory G hs β') M₀
  have he0 : Aperanton.GradedBridgeReduction4D.pairDefect G
      (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
        (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀) =
      Aperanton.LatticeGaugeModel4D.swapDefect4D G s b (2 ^ r * M₀) := by
    have h1 := (Aperanton.GradedBridgeReduction4D.theoryDefect_blockAlong G hs as₀
      (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀).trans
      (Aperanton.GradedBridgeReduction4D.theoryDefect_wilsonTheory G hs hb
        (2 ^ as₀.length * M₀))
    change Aperanton.GradedBridgeReduction4D.pairDefect G
        (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀) =
      Aperanton.LatticeGaugeModel4D.swapDefect4D G s b (2 ^ as₀.length * M₀) at h1
    simpa only [hlen₀] using h1
  have he1 : Aperanton.GradedBridgeReduction4D.pairDefect G
      (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
        (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀) =
      Aperanton.LatticeGaugeModel4D.swapDefect4D G s β' (2 ^ (r + 1) * M₀) := by
    have h1 := (Aperanton.GradedBridgeReduction4D.theoryDefect_blockAlong G hs as₁
      (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀).trans
      (Aperanton.GradedBridgeReduction4D.theoryDefect_wilsonTheory G hs hβ'
        (2 ^ as₁.length * M₀))
    change Aperanton.GradedBridgeReduction4D.pairDefect G
        (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀) =
      Aperanton.LatticeGaugeModel4D.swapDefect4D G s β' (2 ^ as₁.length * M₀) at h1
    simpa only [hlen₁] using h1
  have hmain := abs_pairDefect_sub_le_on
    (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₀
      (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs b) M₀)
    (Aperanton.GradedBridgeReduction4D.blockAlong G hs as₁
      (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β') M₀)
    hP_pos.1 hP_pos.2 hQ_pos.1 hQ_pos.2 hSh hSf hη1 hlog_h hlog_f
    hPh_bad hQh_bad hPf_bad hQf_bad
  rw [he0, he1] at hmain
  exact hmain

end Aperanton.TwoLadderComparisonOnAGoodEventOfBaseFields4D
