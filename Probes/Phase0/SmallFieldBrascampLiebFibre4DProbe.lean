import Aperanton.SmallFieldBrascampLiebFibre4D

set_option autoImplicit false

namespace SmallFieldBrascampLiebFibre4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.ClayYangMillsDefs
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SmallFieldBrascampLiebFibre4D

theorem p1_pullback_su2 {L_c : ℕ} [NeZero L_c] (β : ℝ)
    (V : Link4D (boxHalf4D L_c) → SU2Group) :
    wilsonAction4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (pullbackConfig4D V) =
      2 * wilsonAction4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β V ∧
    wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β
        (pullbackConfig4D V) =
      (wilsonBoltzmann4D su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β V) ^ 2 := by
  have h := coverSite4D_wilsonAction4D_eq_two_mul
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β V
  exact ⟨h.2.1, h.2.2⟩

theorem p2_walk_and_sharp_wrap (L_c : ℕ) [NeZero L_c] :
    haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    (∀ k < L_c,
      ((cyclicLocalMat (2 * L_c) (fwdStepBlock Unit)) ^ k).trace =
        2 * ((cyclicLocalMat L_c (fwdStepBlock Unit)) ^ k).trace) ∧
    ((cyclicLocalMat L_c (fwdStepBlock Unit)) ^ L_c).trace = (L_c : ℝ) ∧
    ((cyclicLocalMat (2 * L_c) (fwdStepBlock Unit)) ^ L_c).trace = 0 :=
  k2_cyclic_wrap_at_length_ne L_c

theorem p3_log_det_decay {L_c : ℕ} [NeZero L_c]
    (K : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (hTh : (cyclicLocalMat L_c K).IsHermitian)
    (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (heig_h : ∀ i, |hTh.eigenvalues i| ≤ q)
    (heig_f : ∀ j, |hTf.eigenvalues j| ≤ q)
    {c : ℝ} (hc : 0 < c) :
    |2 * (-(1 / 2 : ℝ) * Real.log
        (c • ((1 : Matrix (ZMod L_c × Fin 2) (ZMod L_c × Fin 2) ℝ) - cyclicLocalMat L_c K)).det) -
      (-(1 / 2 : ℝ) * Real.log
        (c • ((1 : Matrix (ZMod (2 * L_c) × Fin 2) (ZMod (2 * L_c) × Fin 2) ℝ) -
          cyclicLocalMat (2 * L_c) K)).det)| ≤
      2 * (Fintype.card (Fin 2) : ℝ) * q ^ L_c / (1 - q) :=
  (doubled_cover_log_det_diff_le K hTh hTf hq0 hq1 heig_h heig_f hc).2.2

theorem p4_su2_haar_and_coercive :
    ∃ r : ℝ, 0 < r ∧
      r ≤ haarChartRadius (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup) ∧
      ∀ X : lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup),
        frobNorm X.1 ≤ r →
        (1 / 12 : ℝ) * frobNorm X.1 ^ 2 ≤ -Real.log (haarExpJacobian X) ∧
        haarExpJacobian X ≤ Real.exp (-(1 / 12 : ℝ) * frobNorm X.1 ^ 2) :=
  k1_su2_curved_haar_well

theorem p5_combined_defect :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      ∀ (L_c : ℕ) [NeZero L_c]
        (K : ℤ → Matrix Unit Unit ℝ)
        (hTh : (cyclicLocalMat L_c K).IsHermitian)
        (hTf : (cyclicLocalMat (2 * L_c) K).IsHermitian)
        {q : ℝ}, 0 ≤ q → q < 1 →
        (∀ i, |hTh.eigenvalues i| ≤ q) →
        (∀ j, |hTf.eigenvalues j| ≤ q) →
        ∀ {c : ℝ}, 0 < c →
        ∀ (a : ℝ) {β : ℝ}, 1 ≤ β →
        8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-((1 / 2 : ℝ) / 2) * β) ≤ 1 / 2 →
        ∀ {short_h short_f long_h long_f C_rem κ : ℝ},
        2 * short_h = short_f →
        |long_h| ≤ 8 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        |long_f| ≤ 16 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) →
        Real.log (∫ V : Link4D (boxHalf4D L_c) → SU2Group,
          coarseBoltzmannSmallField SU2Group
            (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            su2IsCompactConnectedSimpleLieGroup.repDim (1 / 2) a β V
            ∂(linkHaar4D SU2Group (boxHalf4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod L_c × Unit) (ZMod L_c × Unit) ℝ) - cyclicLocalMat L_c K)).det +
            short_h + long_h →
        Real.log (∫ V : Link4D (boxFull4D L_c) → SU2Group,
          coarseBoltzmannSmallField SU2Group
            (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            su2IsCompactConnectedSimpleLieGroup.repDim (1 / 2) a β V
            ∂(linkHaar4D SU2Group (boxFull4D L_c))) =
          -(1 / 2 : ℝ) * Real.log
            (c • ((1 : Matrix (ZMod (2 * L_c) × Unit) (ZMod (2 * L_c) × Unit) ℝ) -
              cyclicLocalMat (2 * L_c) K)).det +
            short_f + long_f →
        haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
        swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 * L_c) ≤
          2 * (Fintype.card Unit : ℝ) * q ^ L_c / (1 - q) +
            32 * (L_c : ℝ) ^ 4 * C_rem * Real.exp (-κ * (L_c : ℝ)) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-((1 / 2 : ℝ) / 2) * β) := by
  obtain ⟨C_p, hCp, hthm⟩ := smallField_fibre_and_peierls_swapDefect_le
    SU2Group su2IsCompactConnectedSimpleLieGroup (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C_p, hCp, ?_⟩
  intro L_c _ K hTh hTf q hq0 hq1 heig_h heig_f c hc a β hβ hhalf
    short_h short_f long_h long_f C_rem κ hlift hlong_h hlong_f h1 h2
  exact hthm L_c K hTh hTf hq0 hq1 heig_h heig_f hc a hβ hhalf hlift hlong_h hlong_f h1 h2

#print axioms coverSite4D_wilsonAction4D_eq_two_mul
#print axioms symm_log_det_neumann_approx
#print axioms cyclic_doubled_trace_pow_eq
#print axioms doubled_cover_log_det_diff_le
#print axioms k2_cyclic_wrap_at_length_ne
#print axioms curved_haar_smallBall_quadratic_well
#print axioms nonTree_curved_haar_enhanced_coercive
#print axioms smallField_fibre_and_peierls_swapDefect_le
#print axioms k1_su2_curved_haar_well

end SmallFieldBrascampLiebFibre4DProbe
