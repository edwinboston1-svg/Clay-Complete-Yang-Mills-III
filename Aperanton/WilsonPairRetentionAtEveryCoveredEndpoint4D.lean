/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D

/-!
# Retention at arbitrary covered endpoints of a physical Wilson pair

Use only the two Wilson laws at the endpoints. Accumulate angular changes
of the cells, without charging the Wilson error on intervening tori.
The reduced value includes the full inverse coupling drift. The exact
factor multiplying it in reduced_eq is one, beta squared, or the actual
fourth-kind multiplier squared.
-/

namespace Aperanton.WilsonPairRetentionAtEveryCoveredEndpoint4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open scoped Real
open Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (pseudoPair stressPair PairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D (schedule_step)
open Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (su2_curvDiff_mean_zero diffPair DiffPairCarry)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq)
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D

open Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D
open Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
  (cellGap_half_bounds)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

def extent (w i : ℕ) := 2^i * (128*w+1)

theorem extent_step (w i : ℕ) : extent w (i+1) = 2*extent w i := by
  unfold extent
  ring

theorem radius_le (w i : ℕ) : radius w i ≤ extent w i := by
  unfold radius extent
  rw [mul_add, mul_one]
  linarith only [Nat.zero_le (2^i)]

theorem extent_bounds {w : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, a (j + 1) = a j / 2) {x : SpacetimeN 2} {j : ℕ}
    (hx : shell w (cellGap (a j) x)) (i : ℕ) :
    infNormZ4 (cellGap (a (j+i)) x) + 1 ≤ 8 * extent w i := by
  induction i with
  | zero =>
    unfold shell at hx
    simp only [Nat.add_zero, extent, pow_zero, one_mul]
    omega
  | succ i ih =>
    rw [← Nat.add_assoc, ha, extent_step]
    have hh : infNormZ4 (cellGap (a (j+i)/2) x) ≤
        2 * infNormZ4 (cellGap (a (j+i)) x) + 1 := by
      apply Finset.sup_le
      intro μ _
      have h₁ := cellGap_half_bounds (a (j+i)) x μ
      have h₂ := natAbs_le_infNorm (cellGap (a (j+i)) x) μ
      change (cellGap (a (j+i)/2) x μ).natAbs ≤ _
      omega
    omega

def inside (N : ℕ) (β : ℝ) (w i : ℕ) : Prop :=
  16*(extent w i)^18 ≤ N ∧ (extent w i:ℝ)^126 ≤ β

theorem span_price {β : ℕ → ℝ} {C : ℝ} {J : ℕ}
    (hp : ∀ k, 0 < β k) (hc : 0 ≤ C)
    (h : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    {m n t : ℕ} (hn : J ≤ n) (hm : n ≤ m) (hd : m - n ≤ t)
    (ht : 1 ≤ t) (hC : 2 * C ≤ t) (hb : (t : ℝ) ^ 126 ≤ β m) :
    1 - decay t ≤ (β n / β m)^2 ∧ (β n / β m)^2 ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := schedule_span h hn hm
  have h₃ := mul_le_mul_of_nonneg_right
    (show ((m-n:ℕ):ℝ) ≤ t by exact_mod_cast hd) hc
  have h₄ : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [ht']⟩
  have h₅ : 2*(t:ℝ)*C * Real.sqrt t ≤ β m := by
    calc
      _ ≤ 2*(t:ℝ)*C * t := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ ≤ (t:ℝ)^3 := by linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg (t:ℝ))]
      _ ≤ _ := (pow_le_pow_right₀ ht' (by norm_num : 3 ≤ 126)).trans hb
  have ht₀ : (0:ℝ) < t := by linarith only [ht']
  have h₆ : 2*(t:ℝ)*C ≤ decay t * β m := by
    rw [decay, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h₅
  have h₇ : 1-decay t/2 ≤ β n / β m := by
    rw [le_div_iff₀ (hp m)]
    linarith only [h₁.2,h₃,h₆]
  exact ⟨by linarith only [h₇, sq_nonneg (β n / β m - 1)],
    pow_le_one₀ (div_nonneg (hp _).le (hp _).le) ((div_le_one (hp _)).mpr h₁.1)⟩

def pair (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) :=
  match o with
  | some c => physical c ℓ M K β
  | none => diffPair ζ ℓ M K β

def factor (o : Option Channel) (ζ β : ℕ → ℝ) (m : ℕ) : ℝ :=
  match o with
  | some .pseudo => 1
  | some .stress => β m
  | none => ζ m

theorem factor_pos (o : Option Channel) {ζ β : ℕ → ℝ}
    (hz : ∀ k, 0 < ζ k) (hb : ∀ k, 0 < β k) (m : ℕ) : 0 < factor o ζ β m := by
  rcases o with _|(_|_)
  · exact hz m
  · exact one_pos
  · exact hb m

def level (o : Option Channel) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ)
    (j w i : ℕ) (x : SpacetimeN 2) : ℝ :=
  let a := twoLoopSpacing ℓ M (j+i)
  (radius w i:ℝ)^8 * signedPair o (β (j+i))
    (idxSite (cube4 (twoLoopTorusSide M K (j+i))) (cellIdx a 2 x 0)) (cellGap a x)

variable {M : ℕ} [NeZero M] {ℓ : ℝ}

theorem fixed_length (hℓ : 0 < ℓ) (M : ℕ) [NeZero M] (j w i : ℕ) :
    (radius w i:ℝ)*twoLoopSpacing ℓ M (j+i) = (radius w 0:ℝ)*twoLoopSpacing ℓ M j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,(twoLoopSpacing_properties hℓ (NeZero.pos M)).2.2.1,radius_step,
      Nat.cast_mul,Nat.cast_ofNat,← ih]
    ring

def reduced (o : Option Channel) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ)
    (j w i : ℕ) (x : SpacetimeN 2) :=
  (β j/β (j+i))^2 * level o ℓ M K β j w i x

theorem reduced_eq (o : Option Channel) (hℓ : 0 < ℓ) (K : ℕ → ℕ) (ζ : ℕ → ℝ)
    {β : ℕ → ℝ} (hb : ∀ m, 0 < β m) (j w i : ℕ) (x : SpacetimeN 2) :
    factor o ζ β (j+i)^2 * reduced o ℓ M K β j w i x =
      -(((radius w 0:ℝ)*twoLoopSpacing ℓ M j)^8 * β j^2 * pair o ζ ℓ M K β (j+i) x) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 (j+i)
  have hc : ((radius w 0:ℝ)*twoLoopSpacing ℓ M j)^8 * (twoLoopSpacing ℓ M (j+i))⁻¹^8 =
      (radius w i:ℝ)^8 := by
    rw [← fixed_length hℓ M j w i, ← mul_pow, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  have he : (β j/β (j+i))^2 * β (j+i)^2 = β j^2 := by
    rw [← mul_pow, div_mul_cancel₀ _ (hb _).ne']
  rcases o with _|(_|_) <;>
    simp only [reduced,level,signedPair,field,mark,pair,factor,physical,pseudoPair,stressPair,
      diffPair,idxSite_one_eq] <;>
    rw [← hc] <;>
    conv_rhs => rw [← he]
  all_goals ring

theorem endpoint_error {w : ℕ} (hw : 0 < w) {v p : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (i : ℕ) (h₀ : |v 0 - p 0| ≤ decay (radius w 0))
    (hi : |v i - p i| ≤ decay (radius w i))
    (hs : ∀ k, |p (k + 1) - p k| ≤ L * decay (radius w k)) :
    |v i - v 0| ≤ (2 + 4*L) * decay (128*w) := by
  have h₁ : |p i - p 0| ≤ L*(4 * decay (128*w)) := by
    rw [← Finset.sum_range_sub p i]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hs k).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (radii_sum hw i) hL
  have hr : 128*w ≤ radius w i :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i))
  rw [show radius w 0 = 128*w by simp [radius]] at h₀
  have h₂ := abs_le.mp (hi.trans (decay_anti (by positivity) hr))
  have h₃ := abs_le.mp h₀
  have h₄ := abs_le.mp h₁
  rw [abs_le]
  constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

theorem inside_price (o : Option Channel) :
    ∃ T : ℕ, ∀ {w : ℕ}, 0 < w → T ≤ 128*w → ∀ {ℓ : ℝ}, 0 < ℓ →
      ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ) (j i : ℕ),
      inside (twoLoopTorusSide M K (j+i)) (β (j+i)) w i →
      ∀ x : SpacetimeN 2, shell w (cellGap (twoLoopSpacing ℓ M j) x) →
        |level o ℓ M K β j w i x -
          shape o (unitGap (radius w i) (cellGap (twoLoopSpacing ℓ M (j+i)) x))| ≤
            decay (radius w i) := by
  obtain ⟨T,hT⟩ := shape_price o
  refine ⟨T,?_⟩
  intro w hw ht ℓ hℓ M _ K β j i hf x h₀
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).2.2.1
  let y := cellGap (twoLoopSpacing ℓ M (j+i)) x
  let t := min (extent w i) (infNormZ4 y)
  have h₁ : radius w i + 1 ≤ infNormZ4 y := (gaps hw ha h₀ i).1
  have h₂ : infNormZ4 y + 1 ≤ 8 * extent w i := extent_bounds ha h₀ i
  have ht' : t ≤ extent w i := min_le_left _ _
  have hr : 128*w ≤ radius w i :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i))
  have hrt : radius w i ≤ t := le_min (radius_le _ _) (by omega)
  exact hT (twoLoopTorusSide_even M K (j+i)) (radius_pos hw i) (ht.trans hr) hrt
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht' _)).trans hf.1)
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht') _).trans hf.2)
    (idxSite _ (cellIdx (twoLoopSpacing ℓ M (j+i)) 2 x 0)) y (min_le_right _ _)
    (by unfold t; omega)

theorem retain_algebra {v u r δ : ℝ} (hv : 0 < v) (h : |u - v| ≤ δ * v)
    (hl : 1 - δ ≤ r) (hu : r ≤ 1) (hp : 0 ≤ r) (hd : 0 ≤ δ) :
    |r*u-v| ≤ 2*δ*v := by
  have h₀ := mul_nonneg hd hv.le
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hp
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hp
  have h₃ := mul_le_mul_of_nonneg_right hu h₀
  have h₄ := mul_le_mul_of_nonneg_right hl hv.le
  have h₅ := mul_le_mul_of_nonneg_right hu hv.le
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅]

set_option maxHeartbeats 1300000 in
-- Both endpoint tori are arbitrary. There is no chart assumption at any intervening level.
theorem two_endpoints (o : Option Channel) {β : ℕ → ℝ} (hβ : ∀ m, 0 < β m)
    {C : ℝ} (hc : 0 ≤ C) {J : ℕ} (hs : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ)
      (j w i : ℕ), J ≤ j → 0 < w → T ≤ 128*w →
      inside (twoLoopTorusSide M K j) (β j) w 0 →
      inside (twoLoopTorusSide M K (j+i)) (β (j+i)) w i →
      ∀ x : SpacetimeN 2, shell w (cellGap (twoLoopSpacing ℓ M j) x) →
        sector o (cellGap (twoLoopSpacing ℓ M j) x) →
        let V := reduced o ℓ M K β j w
        floorSize o ≤ V 0 x ∧ |V i x - V 0 x| ≤ 2*δ*V 0 x := by
  obtain ⟨T,hT⟩ := inside_price o
  obtain ⟨L,hL,hlip⟩ := shape_lip o
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C)
  have hp := floorSize_pos o
  have hh := decay_limit.const_mul (2+4*L)
  rw [mul_zero] at hh
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds (mul_pos hδ hp)))
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (decay_limit.eventually (gt_mem_nhds (lt_min hp hδ)))
  refine ⟨max (max T B) (max P R),?_⟩
  intro ℓ hℓ M _ K j w i hj hw ht hstart hend x h₀ hcone V
  let a := twoLoopSpacing ℓ M
  let y (k : ℕ) := cellGap (a (j+k)) x
  let u (k : ℕ) := unitGap (radius w k) (y k)
  let v (k : ℕ) := level o ℓ M K β j w k x
  let p (k : ℕ) := shape o (u k)
  have ha : ∀ k, a (k+1) = a k / 2 := (twoLoopSpacing_properties hℓ (NeZero.pos M)).2.2.1
  have hr (k : ℕ) : 128*w ≤ radius w k :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^k))
  have hy (k : ℕ) : radius w k + 1 ≤ infNormZ4 (y k) ∧ infNormZ4 (y k) + 1 ≤ 16*radius w k :=
    gaps hw ha h₀ k
  have hu (k : ℕ) : u k ∈ region :=
    unit_mem (radius_pos hw k) (by have := hy k; omega) (by have := hy k; omega)
  have hl : 2*floorSize o ≤ p 0 := shape_lower o (radius_pos hw 0)
    (Nat.le_of_succ_le (hy 0).1) (Nat.le_of_succ_le (hy 0).2) hcone
  have hv₀ : |v 0 - p 0| ≤ decay (radius w 0) :=
    hT hw (by omega) hℓ K β j 0 hstart x h₀
  have hvi : |v i - p i| ≤ decay (radius w i) :=
    hT hw (by omega) hℓ K β j i hend x h₀
  have hq (k : ℕ) : |p (k+1)-p k| ≤ L*decay (radius w k) := by
    refine (hlip _ (hu (k+1)) _ (hu k)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    unfold u y
    rw [← Nat.add_assoc, ha, radius_step]
    exact unit_step (radius_pos hw k) _ _
  have hd := lt_min_iff.mp (hR (128*w) (by omega))
  have hf : floorSize o ≤ v 0 := by
    have h := (abs_le.mp hv₀).1
    rw [show radius w 0 = 128*w by simp [radius]] at h
    linarith only [hd.1,h,hl]
  have he : |v i-v 0| ≤ δ*v 0 :=
    (endpoint_error (v := v) hw hL i hv₀ hvi hq).trans
      ((hP (128*w) (by omega)).le.trans (mul_le_mul_of_nonneg_left hf hδ.le))
  have hr' := (hr i).trans (radius_le w i)
  have hd' : j+i-j ≤ extent w i := by
    have h : i < 2^i := Nat.lt_two_pow_self
    unfold extent
    rw [mul_add,mul_one]
    omega
  have hm := (span_price hβ hc hs hj (by omega : j ≤ j+i) hd' (by omega)
    (hB.le.trans (by exact_mod_cast (by omega : B ≤ extent w i))) hend.2)
  have hg : 1-δ ≤ (β j / β (j+i))^2 :=
    (sub_le_sub_left ((decay_anti (by positivity) hr').trans hd.2.le) _).trans hm.1
  have hzero : V 0 x = v 0 := by
    change (β j / β j)^2 * v 0 = _
    rw [div_self (hβ j).ne',one_pow,one_mul]
  rw [hzero]
  exact ⟨hf,retain_algebra (hp.trans_le hf) he hg hm.2 (sq_nonneg _) hδ.le⟩

end
end Aperanton.WilsonPairRetentionAtEveryCoveredEndpoint4D
