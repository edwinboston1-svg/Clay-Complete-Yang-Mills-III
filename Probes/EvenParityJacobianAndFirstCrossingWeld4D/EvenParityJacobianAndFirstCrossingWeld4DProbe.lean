/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Positive Probe (`K1`–`K4`) for `Aperanton.EvenParityJacobianAndFirstCrossingWeld4D`

Exercises staked rows `EPFC1`–`EPFC4` of Section 42:
* `K1`: `faithful_haarExpJacobian_eq_and_log_expansion` on `SUNGroup 3`, `SU(2) → SO(3)`
  (`sun2ToSO3Carrier`), and `Spin4kGroup 2` (`spin4kDiracFaithfulCarrier`) +
  `nonTreeEuclBall_jacobian_integral_eq_evenSymm`;
* `K2`: `boltzmann_evenOdd_cosh_decomp_and_sq_bounds` +
  `faithful_evenParity_quartic_saddle_integral_sandwich` on `SUNGroup 3`;
* `K3`: `first_crossing_from_top_into_window` (crossing + overshoot foil),
  `bareWilson_mem_generalRangeCoupledExitTube`, and
  `generalRangeExit_first_crossing_from_bareWilson`;
* `K4`: `exists_exitSide_for_generalRange_heatBath_gap`,
  `generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap`, and
  `faithful_unboundedCold_of_firstCrossing_and_window_gap` at `r₀ = sharpReblockPatchRadius = 417`.
-/

set_option autoImplicit false

namespace Aperanton.EvenParityJacobianAndFirstCrossingWeld4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.UnboundedCold (UnboundedCold)

private lemma sun3_onto_ker_finite :
    ((carrierOnto (sunIsCompactConnectedSimpleLieGroup 3 (by norm_num))).ker :
      Set (SUNGroup 3)).Finite :=
  (Set.finite_singleton (1 : SUNGroup 3)).subset fun _u hu ↦
    Set.mem_singleton_iff.mpr (Subtype.ext (Subtype.ext
      (congrArg (fun x : carrierRange (sunIsCompactConnectedSimpleLieGroup 3 (by norm_num)) ↦
        (x.1.1 : Matrix (Fin 3) (Fin 3) ℂ))
        (MonoidHom.mem_ker.mp hu))))

/-- **`K1`:** Representation-invariant `haarExpJacobian` curvature expansion on `SUNGroup 3`,
    `SU(2) → SO(3)`, and `Spin4kGroup 2` (`spin4kDiracFaithfulCarrier`) + exact `ξ ↦ -ξ`
    symmetrization `nonTreeEuclBall_jacobian_integral_eq_evenSymm`. -/
theorem k1_haarExpJacobian_transfer_and_evenSymm
    (hker_spin :
      ((carrierOnto (spin4kIsCompactConnectedSimpleLieGroup 2 (by norm_num))).ker :
        Set (Spin4kGroup 2)).Finite)
    {I : Type} [Fintype I] (r : ℝ)
    (Ψ : (I → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (faithfulRange (sunFaithfulGaugeCarrier 3 (by norm_num)))
        (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 (by norm_num)))))) → ℝ)
    (hΨ : Continuous Ψ) :
    let F₃ := sunFaithfulGaugeCarrier 3 (by norm_num)
    let H₃ := faithfulRange F₃
    let hCl₃ := isClosed_faithfulRange F₃
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let F_sp := spin4kDiracFaithfulCarrier 2 (by norm_num)
    (∃ (r₃ C₃ : ℝ), 0 < r₃ ∧ r₃ ≤ 1 / 10 ∧ 0 < C₃ ∧
      ∀ X : lieTangent H₃ hCl₃, frobNorm X.1 ≤ r₃ →
        |Real.log (haarExpJacobian X) + (F₃.c_R / 24) * frobNorm X.1 ^ 2| ≤
          C₃ * frobNorm X.1 ^ 4) ∧
    (∃ (r₂ C₂ : ℝ), 0 < r₂ ∧ r₂ ≤ 1 / 10 ∧ 0 < C₂ ∧
      ∀ X : lieTangent (faithfulRange F₂) (isClosed_faithfulRange F₂), frobNorm X.1 ≤ r₂ →
        |Real.log (haarExpJacobian X) + (F₂.c_R / 24) * frobNorm X.1 ^ 2| ≤
          C₂ * frobNorm X.1 ^ 4) ∧
    (∃ (r_sp C_sp : ℝ), 0 < r_sp ∧ r_sp ≤ 1 / 10 ∧ 0 < C_sp ∧
      ∀ X : lieTangent (faithfulRange F_sp) (isClosed_faithfulRange F_sp), frobNorm X.1 ≤ r_sp →
        |Real.log (haarExpJacobian X) + (F_sp.c_R / 24) * frobNorm X.1 ^ 2| ≤
          C_sp * frobNorm X.1 ^ 4) ∧
    ((∫ ξ in { ξ | ∀ i : I, ‖ξ i‖ < r },
        Ψ ξ * (∏ i : I, jacEucl H₃ hCl₃ (ξ i)) ∂volume) =
      ∫ ξ in { ξ | ∀ i : I, ‖ξ i‖ < r },
        (1 / 2 : ℝ) * (Ψ ξ + Ψ (-ξ)) * (∏ i : I, jacEucl H₃ hCl₃ (ξ i)) ∂volume) := by
  intro F₃ H₃ hCl₃ F₂ F_sp
  let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by norm_num)
  let L_so3 := so3IsCompactConnectedSimpleLieGroup
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup 2 (by norm_num)
  have h1 := (faithful_haarExpJacobian_eq_and_log_expansion F₃ L₃
    (carrierOnto L₃) (continuous_carrierOnto L₃) (surjective_carrierOnto L₃)
    sun3_onto_ker_finite).2.2
  have h2 := (faithful_haarExpJacobian_eq_and_log_expansion F₂ L_so3
    sun2ToSO3Carrier sun2ToSO3Carrier_continuous_surjective_finiteKer.1
    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
    sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2).2.2
  have h3 := (faithful_haarExpJacobian_eq_and_log_expansion F_sp L_sp
    (carrierOnto L_sp) (continuous_carrierOnto L_sp) (surjective_carrierOnto L_sp)
    hker_spin).2.2
  have h4 := nonTreeEuclBall_jacobian_integral_eq_evenSymm H₃ hCl₃ (I := I) r hΨ
  exact ⟨h1, h2, h3, h4⟩

local instance instNeZeroBoxFull_probe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroBoxFullDouble_probe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D (2 * L_c) μ) := fun μ ↦ by
  fin_cases μ <;>
    exact ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c))⟩

private lemma boxFull4D_double_eq_probe (L_c : ℕ) :
    ∀ μ : Fin 4, boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ := fun μ ↦ by
  fin_cases μ <;> simp [boxFull4D]

/-- **`K2`:** `boltzmann_evenOdd_cosh_decomp_and_sq_bounds` and
    `faithful_evenParity_quartic_saddle_integral_sandwich` on `SUNGroup 3` around `W_bg = 1`. -/
theorem k2_cosh_bounds_and_evenParity_quartic_sandwich
    (L_c : ℕ) [NeZero L_c]
    {β r_fluct : ℝ} (hβ : 0 < β) (hrf_pos : 0 < r_fluct) (hrf_20 : r_fluct ≤ 1 / 20)
    (hrf_chart : r_fluct ≤
      haarChartRadius (faithfulRange (sunFaithfulGaugeCarrier 3 (by norm_num)))
        (isClosed_faithfulRange (sunFaithfulGaugeCarrier 3 (by norm_num)))) :
    let F₃ := sunFaithfulGaugeCarrier 3 (by norm_num)
    let Nc := boxFull4D L_c
    let Nf := boxFull4D (2 * L_c)
    let H := faithfulRange F₃
    let hCl := isClosed_faithfulRange F₃
    let W_one : NonTreeLink4D Nc Nf → SUNGroup 3 := fun _ ↦ 1
    (∀ u : ℝ, 1 ≤ Real.cosh u ∧ Real.cosh u ≤ Real.exp (u ^ 2 / 2)) ∧
    (0 ≤ ∫ W in { W | ∀ w : NonTreeLink4D Nc Nf,
          faithfulOnto F₃ ((W_one w)⁻¹ * W w) ∈ expBall H hCl r_fluct },
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D (SUNGroup 3) Nc Nf)) := by
  intro F₃ Nc Nf H hCl W_one
  have hext1 : extendTreeOne W_one = (fun _ : Link4D Nf ↦ (1 : SUNGroup 3)) := by
    funext e; unfold extendTreeOne; split_ifs <;> rfl
  have hbg : ∀ e : Link4D Nf, frobNorm (F₃.rep.ρ (extendTreeOne W_one e) - 1) ≤ 0 := fun e ↦ by
    rw [hext1, F₃.rep.ρ_one, sub_self, frobNorm_zero]
  let B_odd : ℝ := (Fintype.card (Plaquette4D Nf) : ℝ) * 6
  have hodd_bd : ∀ ξ : (Site4D Nc × CellNonTreeIdx) →
        EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
      (∀ i, ‖ξ i‖ < r_fluct) →
      let Y := treeZeroLieEmbed F₃ (boxFull4D_double_eq_probe L_c)
        (fun i ↦ chartToFaithfulLie F₃ (ξ i))
      let U_bg := extendTreeOne W_one
      let U_pos : Link4D Nf → SUNGroup 3 := fun e ↦ U_bg e * expElemFaithful F₃ (Y e).1 (Y e).2
      let U_neg : Link4D Nf → SUNGroup 3 :=
        fun e ↦ U_bg e * expElemFaithful F₃ (-(Y e)).1 (-(Y e)).2
      |(1 / 2 : ℝ) *
        ((∑ p : Plaquette4D Nf, ((3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D U_pos p))) -
          (∑ p : Plaquette4D Nf, ((3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D U_neg p))))| ≤
        B_odd := by
    intro ξ _ Y U_bg U_pos U_neg
    have hterm_bd : ∀ (U : Link4D Nf → SUNGroup 3) (p : Plaquette4D Nf),
        |(3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D U p)| ≤ 6 := fun U p ↦ by
      have hw := abs_charPlaq_le_dim (SUNGroup 3) F₃.rep (plaquetteHolonomy4D U p)
      norm_num at hw
      have htri := abs_sub (3 : ℝ) (F₃.wilsonPlaq (plaquetteHolonomy4D U p))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
      exact htri.trans (by change 3 + |charPlaq _ _ _| ≤ 6; linarith)
    rw [← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |∑ p : Plaquette4D Nf,
          (((3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D U_pos p)) -
            ((3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D U_neg p)))| ≤
        ∑ _p : Plaquette4D Nf, (12 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      exact (abs_sub _ _).trans (by linarith [hterm_bd U_pos p, hterm_bd U_neg p])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    dsimp [B_odd]
    linarith
  have hsand := faithful_evenParity_quartic_saddle_integral_sandwich F₃
    (boxFull4D_double_eq_probe L_c) W_one hβ le_rfl (by norm_num) hrf_pos hrf_20 hrf_chart
    hbg (by dsimp [B_odd]; positivity) hodd_bd
  have hlo_nn : 0 ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
      Real.exp (-β * (∑ p : Plaquette4D Nf,
        ((3 : ℝ) - F₃.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W_one) p))) -
        β * 640 * (Fintype.card (Plaquette4D Nf) : ℝ) * (0 * r_fluct ^ 3 + r_fluct ^ 4)) *
      ∫ ξ in { ξ : (Site4D Nc × CellNonTreeIdx) →
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) | ∀ i, ‖ξ i‖ < r_fluct },
        Real.exp (-β *
          ∑ p : Plaquette4D Nf,
            (plaqQuarticOrbitalQuad (F₃.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_one) p))
                (fun k ↦ (plaqParallelTransportFluct F₃ (extendTreeOne W_one)
                  (treeZeroLieEmbed F₃ (boxFull4D_double_eq_probe L_c)
                    (fun i ↦ chartToFaithfulLie F₃ (ξ i))) p k).1) +
              plaqParamagneticSpinQuad (F₃.rep.ρ (plaquetteHolonomy4D (extendTreeOne W_one) p))
                (fun k ↦ (plaqParallelTransportFluct F₃ (extendTreeOne W_one)
                  (treeZeroLieEmbed F₃ (boxFull4D_double_eq_probe L_c)
                    (fun i ↦ chartToFaithfulLie F₃ (ξ i))) p k).1))) *
          (∏ i : Site4D Nc × CellNonTreeIdx, jacEucl H hCl (ξ i)) ∂volume := by
    refine mul_nonneg (mul_nonneg (pow_nonneg (haarChartConst_pos H hCl).le _)
      (Real.exp_pos _).le) ?_
    refine setIntegral_nonneg
      (by
        have heq : { ξ : (Site4D Nc × CellNonTreeIdx) →
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) | ∀ i, ‖ξ i‖ < r_fluct } =
            Set.univ.pi (fun _ ↦ Metric.ball 0 r_fluct) := by
          ext ξ; simp [Metric.mem_ball, dist_zero_right]
        rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet)
      fun ξ hξ ↦ mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun i _ ↦ (haarExpJacobian_pos (by
          rw [frobNorm_chartToLie]
          exact (hξ i).le.trans (hrf_20.trans (by norm_num)))).le)
  exact ⟨boltzmann_evenOdd_cosh_decomp_and_sq_bounds.2, hlo_nn.trans hsand.1⟩

/-- **`K3`:** `first_crossing_from_top_into_window` (both crossing and overshoot foil),
    `bareWilson_mem_generalRangeCoupledExitTube`, and
    `generalRangeExit_first_crossing_from_bareWilson`. -/
theorem k3_first_crossing_and_bareWilson_base
    (M₀ : ℕ) [NeZero M₀]
    (hstep_tube : ∀ (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
        (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius 10 M₀),
      T.β_bare = 25 →
      InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by norm_num))
        sharpReblockPatchRadius 10 4 25 1 T →
      10 < T.β_eff →
      ∃ T' : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius 10 M₀,
        T'.β_bare = 25 ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by norm_num))
          sharpReblockPatchRadius 10 4 25 1 T' ∧
        1 ≤ T.β_eff - T'.β_eff ∧
        T.β_eff - T'.β_eff ≤ 2) :
    (∃ m : ℕ, m ≤ Nat.floor (((25 : ℝ) - 10) / 1) + 1 ∧
      ∃ β_m : ℝ, (β_m = 25 - (m : ℝ) * 2) ∧ 4 ≤ β_m ∧ β_m ≤ 10) ∧
    (∃ (Q : ℕ → ℝ → Prop) (β₀ : ℝ),
      (10 : ℝ) < β₀ ∧ Q 0 β₀ ∧
      (∀ k β, Q k β → (10 : ℝ) < β → ∃ β', Q (k + 1) β' ∧ (7 : ℝ) ≤ β - β' ∧ β - β' ≤ 7) ∧
      ¬ ∃ m β_m, Q m β_m ∧ (4 : ℝ) ≤ β_m ∧ β_m ≤ 10) ∧
    (∃ (m : ℕ) (T_m : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
        (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius 10 M₀),
      m ≤ Nat.floor (((25 : ℝ) - 10) / 1) + 1 ∧
      T_m.β_bare = 25 ∧
      T_m.sharpnesses.length = m ∧
      InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by norm_num))
        sharpReblockPatchRadius 10 4 10 1 T_m) := by
  let P_lin : ℕ → ℝ → Prop := fun k β ↦ β = 25 - (k : ℝ) * 2
  have hfc := first_crossing_from_top_into_window P_lin
    (β_floor := 4) (β_target := 10) (β_bare := 25) (c_lo := 1) (c_hi := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [P_lin])
    (fun k β hP _ ↦ ⟨25 - ((k + 1 : ℕ) : ℝ) * 2, rfl,
      by rw [hP]; push_cast; linarith,
      by rw [hP]; push_cast; linarith⟩)
  have hover := hfc.2 (β_f := 4) (β_t := 10) (c_h := 7) (by norm_num) (by norm_num)
  have hr₀ : 2 ≤ sharpReblockPatchRadius := by unfold sharpReblockPatchRadius; norm_num
  have htube := generalRangeExit_first_crossing_from_bareWilson (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius M₀ hr₀
    (B_Φ := 10) (C_rect := 1) (β_floor := 4) (β_target := 10) (β_bare := 25)
    (c_lo := 1) (c_hi := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstep_tube
  exact ⟨hfc.1, hover, htube⟩

/-- **`K4`:** `exists_exitSide_for_generalRange_heatBath_gap`,
    `generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap`, and
    `faithful_unboundedCold_of_firstCrossing_and_window_gap` at
    `r₀ = sharpReblockPatchRadius = 417`. -/
theorem k4_generalRange_heatBath_and_unboundedCold_weld
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], 3 * sharpReblockPatchRadius + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
          (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by norm_num))
          sharpReblockPatchRadius B_Φ β_floor β_bare C_rect T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory (SUNGroup 3) 3
            (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by norm_num))
            sharpReblockPatchRadius B_Φ β_floor β_bare C_rect T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * sharpReblockPatchRadius ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx sharpReblockPatchRadius → SUNGroup 3) → ℝ},
        Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar (SUNGroup 3))
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                  (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by norm_num)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by norm_num)).rep) := by
  have hr₀ : 2 ≤ sharpReblockPatchRadius := by unfold sharpReblockPatchRadius; norm_num
  have hw := faithful_unboundedCold_of_firstCrossing_and_window_gap (SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 (by norm_num)) sharpReblockPatchRadius hr₀
    hBΦ hC_rect hfloor_nn hc_lo hcle hwin hγ₀ hstep_tube hwin_poinc
  exact ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

end Aperanton.EvenParityJacobianAndFirstCrossingWeld4DProbe
