/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DiffusionOfTheWilsonShellsAndThePhysicalJointCap4D
import Aperanton.AllFixedAnnulusOrdersFromLogarithmicTestsOnDyadicWilsonBalls4D

/-!
# Resampling error at the full physical normalization

The joint cap of the difference between a raw tower and its shell heat
evolution tends to one for all times up to a fixed multiple of R. The
bound is uniform over the entire torus. The initial and evolved capped
integrals differ by a term that tends to zero exponentially in R.
Neither estimate controls the size of the evolved integral itself.
-/

namespace Aperanton.WilsonShellHeat
noncomputable section
open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonLastCrossing
open Aperanton.Peristrophe (shiftConfig ymExpect4D_shiftConfig)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.PairOfARawChannelOfATower4D (tendsto_level_mul_twoLoopSpacing)
open Aperanton.SubExpMGFFourLayerMasterWeld4D
  (const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually)


open Real (exp exp_pos exp_le_exp)
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
open Aperanton.NestedBallConditionalTowerLaw4D

theorem scaled_value {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hf : ∀ z, Continuous (ψ z))
    (hshift : ∀ x v U, ψ (x + v) (shiftConfig v U) = ψ x U)
    (z : Site4D (cube4 M)) {l A : ℝ} (hl : 0 ≤ l)
    (hu : l ≤ A) (hv : siteZeroSupNorm ψ ≤ A) (W : Link4D (cube4 M) → G) :
    |l * (ψ z W - fieldMean s β (cube4 M) ψ)| ≤ A * (2 * A) := by
  have hsup := siteZeroSupNorm_laws ψ (hf 0)
  have hm := Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β (cube4 M) (hf 0) hsup.2.1
  have h0 := hshift z (-z) W
  rw [add_neg_cancel] at h0
  have hz : |ψ z W| ≤ A := (congrArg (fun x : ℝ ↦ |x|) h0.symm).trans_le
    ((hsup.2.1 _).trans hv)
  rw [abs_mul, abs_of_nonneg hl]
  exact mul_le_mul hu ((abs_sub _ _).trans ((add_le_add hz (hm.trans hv)).trans_eq
    (two_mul _).symm)) (abs_nonneg _) (hl.trans hu)

/-- The schedule, centering, channel multipliers, radius and joint cap
are exactly those of root 3083. No separation is needed for this error. -/
theorem tower_drift [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F : FaithfulGaugeCarrier G L.repDim)
    {d : ℕ} (F' : FaithfulGaugeCarrier G d) {ℓ z₀ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (b : ℝ) (e : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p : FullChannelIdx4D → ℕ)
    (hZ : Tendsto T.Z_trace_mix atTop (𝓝 z₀))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d
      (twoLoopSpacing ℓ M₁) T)
    {γ : ℝ} (hγ : 0 < γ) (c : FullChannelIdx4D → ℝ) (hc : ∀ α, 0 < c α)
    {n : ℕ} (α : Fin n → FullChannelIdx4D) {δ : ℝ} (hδ : 0 < δ) :
    let β := twoLoopBetaSchedule G L b e
    let ψ := idcRawField L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let f := fun i U ↦ (c (α i))⁻¹ * (R : ℝ) ^ p (α i) *
        (ψ (α i) m (z i) U - fieldMean F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
          (ψ (α i) m))
      ∀ t : Fin n → ℕ, (∀ i, 2000 * γ * t i ≤ (R : ℝ)) →
        let g := fun i ↦ heat F.wilsonPlaq (β m) (z i) (t i) (f i)
        |capped F.wilsonPlaq (β m) z R f (γ * R) - capped F.wilsonPlaq (β m) z R g (γ * R)| ≤
          exp (-(γ * R)) ∧
        capped F.wilsonPlaq (β m) z R (fun i U ↦ g i U - f i U) (γ * R) ≤ 1 + exp (-(γ * R)) := by
  intro β ψ
  let laws := idcRawField_laws L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hp : 0 < γ * δ / 144 := by positivity
  have hlim : ∀ᶠ m : ℕ in atTop,
      16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ M₁ m ≤ δ / 5 :=
    (tendsto_level_mul_twoLoopSpacing hℓ M₁).eventually (Iic_mem_nhds (by positivity : 0 < δ / 5))
  have hsup := Filter.eventually_all.mpr fun i : Fin n ↦
    idcRawField_subExp_of_polyBoundedMultipliers L F' hℓ M₁ b e K T hZ hpoly p (α i) hp
  have hscale := Filter.eventually_all.mpr fun i : Fin n ↦
    const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      ((c (α i))⁻¹ * (δ / 16) ^ p (α i)) (p (α i)) hp
  filter_upwards [hlim, hsup, hscale,
    const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      (n * 41) 0 hp] with m hsm hfm hlm hnm z
  let a := twoLoopSpacing ℓ M₁ m
  let R := uvAnnulusRadius δ a
  have ha : 0 < a := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m
  have hv : 16 * (((2 * m + 10 : ℕ) : ℝ) + 3) * a ≤ δ := by
    push_cast
    change 16 * ((m : ℝ) + 3) * a ≤ δ / 5 at hsm
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha.le]
  obtain ⟨hr, hmr, hhi, hlo, _, _⟩ := uvAnnulusRadius_bounds ha hδ hv
  have hr0 : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hru : (R : ℝ) ≤ δ / 16 * a⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha]
    exact hhi
  let l := fun i ↦ (c (α i))⁻¹ * (R : ℝ) ^ p (α i)
  have hl : ∀ i, 0 ≤ l i := fun i ↦
    mul_nonneg (inv_pos.mpr (hc _)).le (pow_nonneg hr0.le _)
  let f := fun i U ↦ l i * (ψ (α i) m (z i) U -
    fieldMean F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ (α i) m))
  intro _ _ t ht
  have hv' : 2 * (γ * δ / 144 / a) ≤ γ * R := by
    have hh := mul_le_mul_of_nonneg_left hlo hγ.le
    change γ * (δ / (24 * a)) ≤ γ * R at hh
    rw [show 2 * (γ * δ / 144 / a) = γ * (δ / (24 * a)) / 3 by ring]
    linarith [mul_nonneg hγ.le hr0.le]
  have hB (i : Fin n) (U) : |f i U| ≤ 2 * exp (γ * R) := by
    refine le_trans (scaled_value hs (β m) (laws (α i) m).1 (laws (α i) m).2.1 (z i)
      (hl i) ?_ (hfm i) U) ?_
    · unfold l
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hru _)
        (inv_pos.mpr (hc _)).le).trans ?_
      rw [mul_pow, ← mul_assoc]
      exact hlm i
    · change exp (γ * δ / 144 / a) * (2 * exp (γ * δ / 144 / a)) ≤ _
      rw [mul_left_comm, ← Real.exp_add, ← two_mul]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv') (by norm_num)
  have hloc (i : Fin n) : inside (z i) m (f i) := by
    intro U V he
    unfold f ψ
    rw [(laws (α i) m).2.2 (z i) U V fun e' hh ↦ he e' (siteNear4D_imp_torusInfDist_le hh)]
  have hq : (Fintype.card (Fin n) : ℝ) * (41 * exp (-2 * (γ * R))) ≤ exp (-(γ * R)) := by
    rw [pow_zero, mul_one] at hnm
    rw [Fintype.card_fin, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hnm (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply exp_le_exp.mpr
    change γ * δ / 144 / a + -2 * (γ * R) ≤ _
    linarith [mul_nonneg hγ.le hr0.le]
  have hh := physical_change hs (β m) z (f := f)
    (fun i ↦ continuous_const.mul (((laws (α i) m).1 (z i)).sub continuous_const)) hloc
    hγ hB hmr ht
  exact ⟨hh.1.trans hq, hh.2.trans (add_le_add le_rfl hq)⟩

open Aperanton.WilsonLogarithmicTests (logTest)
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D
open Aperanton.WilsonOneJointCap (total)

variable {M : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → G)

omit [T2Space G] [SecondCountableTopology G] in
theorem singleton (s : G → ℝ) (β : ℝ) (R : ℕ) (f : Ω → ℝ) (u : ℝ) :
    capped s β (fun _ : Fin 1 ↦ (0 : Site4D (cube4 M))) R (fun _ ↦ f) u =
      ymExpect4D G s β (cube4 M) (fun U ↦
        min (exp |ballCondExpect G s β M R 0 f U|) (exp (2 * u))) := by
  unfold capped total
  congr 1
  funext U
  rw [Fin.sum_univ_one, (Real.exp_monotone.map_min)]

/-- At all radii at least twelve, the test on the 24 faces is unchanged
to inverse power accuracy for time of order R² divided by k log R.
No assumption on the scale of the original prediction is used. -/
theorem cell_drift {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ)
    {R k t : ℕ} (hr : 12 ≤ R) (hk : 2 ≤ k) {A : ℝ} (ha : 2 ≤ A)
    (ht : 4000 * k * Real.log R * t ≤ (R : ℝ) ^ 2) :
    let ψ := plaqCubeCellField F.wilsonPlaq (N := cube4 M)
    let c := fieldMean F.wilsonPlaq β (cube4 M) ψ
    let f := fun U ↦ ((R : ℝ) ^ 4 / A) * (ψ 0 U - c)
    let g := heat F.wilsonPlaq β 0 t f
    let test := fun h : Ω → ℝ ↦ ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦
      min (exp |ballCondExpect G F.wilsonPlaq β M R 0 h U|) ((R : ℝ) ^ (4 * k)))
    |ymExpect4D G F.wilsonPlaq β (cube4 M) (logTest F.wilsonPlaq β R k A) - test g| ≤
      41 * ((R : ℝ) ^ (4 * k))⁻¹ ∧
    test (fun U ↦ g U - f U) ≤ 1 + 41 * ((R : ℝ) ^ (4 * k))⁻¹ := by
  intro ψ c f g test
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hc : Continuous (ψ 0) := continuous_plaqCubeCellField hs 0
  have hraw := abs_wilsonPlaq_le_and_one_pos F
  have hψ : ∀ U, |ψ 0 U| ≤ 1 := abs_plaqCubeCellField_le _ hraw.1 hraw.2 0
  have hc1 : |c| ≤ 1 := abs_ymExpect4D_le G hs β (cube4 M) hc hψ
  have hr1 : 1 < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hr0 : 0 < (R : ℝ) := by linarith
  have hA : 0 < A := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let γ := 2 * k * Real.log R / R
  have hg : 0 < γ := div_pos (mul_pos (by positivity) (Real.log_pos hr1)) hr0
  have eq : γ * R = 2 * k * Real.log R := div_mul_cancel₀ _ hr0.ne'
  have ht' : 2000 * γ * t ≤ (R : ℝ) := by
    apply (mul_le_mul_iff_left₀ hr0).mp
    linarith only [ht, congrArg (fun a : ℝ ↦ 2000 * a * t) eq]
  have e1 : exp (γ * R) = (R : ℝ) ^ (2 * k) := by
    rw [eq, show 2 * k * Real.log R = ((2 * k : ℕ) : ℝ) * Real.log R by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hr0]
  have e2 : exp (2 * (γ * R)) = (R : ℝ) ^ (4 * k) := by
    rw [eq, show 2 * (2 * k * Real.log R) = ((4 * k : ℕ) : ℝ) * Real.log R by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hr0]
  have hc' : Continuous f := continuous_const.mul (hc.sub continuous_const)
  have hl : inside 0 1 f := by
    intro U V h
    unfold f ψ
    rw [plaqCubeCellField_congr_ballLinkPred F.wilsonPlaq le_rfl 0 h]
  have hB (U) : |f U| ≤ 2 * exp (γ * R) := by
    unfold f
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R : ℝ) ^ 4 / A), e1, mul_comm (2 : ℝ)]
    refine mul_le_mul ((div_le_self (by positivity) (show 1 ≤ A by linarith)).trans
      (pow_le_pow_right₀ hr1.le (by omega : 4 ≤ 2 * k))) ?_ (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans ((add_le_add (hψ U) hc1).trans_eq (by norm_num))
  have hw := physical_change hs β (fun _ : Fin 1 ↦ (0 : Site4D (cube4 M)))
    (f := fun _ ↦ f) (fun _ ↦ hc') (fun _ ↦ hl) hg (fun _ ↦ hB) hr
    (t := fun _ ↦ t) (fun _ ↦ ht')
  have htest : test f = ymExpect4D G F.wilsonPlaq β (cube4 M)
      (logTest F.wilsonPlaq β R k A) := by
    let l := (R : ℝ) ^ 4 / A
    have hq (U : Ω) : ballCondExpect G F.wilsonPlaq β M R 0 f U =
        l * (ballCondExpect G F.wilsonPlaq β M R 0 (ψ 0) U - c) := by
      have he : f = fun W ↦ -(l * c) + l * ψ 0 W := by
        funext W
        change l * _ = _
        ring
      rw [he, ballCondExpect_affine G hs β 0 hc]
      ring
    unfold test
    congr 1
    funext U
    rw [hq, abs_mul, abs_of_nonneg (show 0 ≤ l by unfold l; positivity)]
    rfl
  rw [← htest]
  have hh : exp (-2 * (γ * R)) = ((R : ℝ) ^ (4 * k))⁻¹ := by
    rw [neg_mul, Real.exp_neg, e2]
  simp only [Fintype.card_fin, Nat.cast_one, one_mul, hh, singleton, e2] at hw
  exact hw

end
end Aperanton.WilsonShellHeat
