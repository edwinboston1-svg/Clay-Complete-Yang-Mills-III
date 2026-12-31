import Aperanton.TheSlowReturnsAndTheExactNullSpaceOfBothWilsonWallClocks4D
import Aperanton.SchurOneLinkRow4D

/-!
# The part of the positive spectrum excluded by a single wall comparison

Use the very same paired records and finite depths. An upper bound for
their returns can stay large even when the returns themselves are small.
-/

namespace Aperanton.WilsonWallCutoff4D
open Aperanton.WilsonReturnBand4D
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_add_right)
open Aperanton.WilsonWallNeighborhood4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary su2_abs_charPlaq_le_two)
open Aperanton.WilsonPinnedFlux4D
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonTiltOriginCheck4D
open Aperanton.WilsonFifthLength4D
open Aperanton.WilsonLateTilt4D
open Aperanton.WilsonRingLoss4D
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1



/-- No mass in this interval, for every positive measure representing
the exact even returns of the centered predictor. -/
theorem excluded (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ) :
    μ.real {x | (x:ℝ) ≤ gap β T / 2} = 0 := by
  let A := {x : I₁ | (x:ℝ) ≤ gap β T / 2}
  have ha : MeasurableSet A :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  obtain ⟨h₁,h₂⟩ := gap_bounds β T
  let r := 1 - gap β T / 2
  have hr : 0 < r := by unfold r; linarith only [h₂]
  let p := (1 - gap β T) / r^2
  have hp : 0 ≤ p := div_nonneg (by linarith only [h₂]) (sq_nonneg _)
  have hp' : p < 1 := by
    unfold p
    rw [div_lt_iff₀ (by positivity)]
    unfold r
    linarith only [sq_pos_of_pos h₁]
  have hl (j : ℕ) : μ.real A ≤ p^j * amount β Y u T := by
    have hm₁ : μ.real A * (r^2)^j ≤ returns β Y u T B j := by
      rw [hm,← integral_indicator_one ha,← integral_mul_const]
      have c : Continuous (fun x : I₁ ↦ WilsonReturnBand4D.moment x j) :=
        (continuous_const.sub continuous_subtype_val).pow _
      refine integral_mono (((integrable_const _).indicator ha).mul_const _)
        (integrable_cont c) fun x ↦ ?_
      by_cases h : x ∈ A
      · rw [Set.indicator_of_mem h,Pi.one_apply,one_mul,← pow_mul]
        exact pow_le_pow_left₀ hr.le (sub_le_sub_left (show (x:ℝ) ≤ gap β T / 2 from h) 1) _
      rw [Set.indicator_of_notMem h,zero_mul]
      exact pow_nonneg (sub_nonneg.mpr x.property.2) _
    unfold p
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hm₁.trans (ceiling β hc hs hv j)
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hp').mul_const (amount β Y u T)
  rw [zero_mul] at hd
  exact le_antisymm (ge_of_tendsto hd (Filter.Eventually.of_forall hl)) measureReal_nonneg

theorem middle (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    (j : ℕ) :
    slow (returns β Y u T B) j ≤
      μ.real {x | gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ 6 / (j + 7:ℝ)} := by
  let a := 6 / (j + 7:ℝ)
  have he : {x : I₁ | (x:ℝ) ≤ a} ⊆
      {x : I₁ | (x:ℝ) ≤ gap β T / 2} ∪ {x : I₁ | gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ a} := by
    intro x hx
    exact (le_or_gt (x:ℝ) (gap β T / 2)).imp id (fun h ↦ ⟨h,hx⟩)
  have h := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [excluded β hc hs hv μ hm,zero_add] at h
  exact (band_moment _ μ hm j).trans h


theorem six_faces (hM : 2 ≤ M) {T : Finset L} (ht : T.Nonempty) :
    6 ≤ (touches T).card := by
  obtain ⟨e,he⟩ := ht
  rw [← SchurOneLinkRow4D.card_filter_plaqBoundary (N := cube4 M) (fun _ ↦ hM) e]
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,(Finset.mem_filter.mp hp).2,he⟩

theorem occupied (x : Λ) {R i : ℕ} (hr : 128 ≤ R) (hM : 2 * R ≤ M)
    (hi : i ≤ R / 32) : (rim x R i).Nonempty := by
  let a := 3 * R / 5 + i
  have ha : 0 < a := by unfold a; omega
  have h₁ : a < M := by unfold a; omega
  have h₂ : 2 * a ≤ M := by unfold a; omega
  let y : Λ := fun _ ↦ (a : ZMod M)
  have he : torusInfDist M 0 y = a := by
    have h (d : Fin 4) : RescaledOffDiagShellBound4D.torusCoordDist M ((0 : Λ) d) (y d) = a := by
      change RescaledOffDiagShellBound4D.torusCoordDist M 0 (a : ZMod M) = a
      have hn : (a:ZMod M) ≠ 0 := ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt h₁];omega)
      unfold RescaledOffDiagShellBound4D.torusCoordDist
      rw [zero_sub,sub_zero,ZMod.neg_val,ite_eq_right hn,ZMod.val_natCast_of_lt h₁]
      omega
    unfold torusInfDist
    refine le_antisymm (Finset.sup_le fun d _ ↦ (h d).le) ?_
    exact (h 0).ge.trans (Finset.le_sup (f := fun d ↦
      RescaledOffDiagShellBound4D.torusCoordDist M ((0:Λ) d) (y d)) (Finset.mem_univ 0))
  have hd : torusInfDist M x (y + x) = a := by
    simpa only [zero_add] using (torusInfDist_add_right M 0 y x).trans he
  refine ⟨(y + x,0),(rim_mem _ _ _ _).mpr ?_⟩
  change Nat.dist (torusInfDist M x (y + x)) (3 * R / 5) = i
  rw [hd]
  unfold Nat.dist a
  omega

theorem small_floor {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) {T : Finset L} (ht : T.Nonempty) :
    gap β T ≤ 1 / (19 * P * (R:ℝ)^4) := by
  have he : β * (53899 / 2500) ≤ 4 * |β| * (touches T).card := by
    have h : (6:ℝ) ≤ (touches T).card := by exact_mod_cast six_faces hM ht
    linarith only [le_abs_self β,mul_le_mul_of_nonneg_left h (abs_nonneg β),abs_nonneg β]
  have hu : P * (R:ℝ)^4 ≤ ratio β T := by
    rw [Real.exp_neg] at hq
    refine le_trans ?_ (Real.exp_le_exp.mpr he)
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv]
    linarith only [hq]
  rw [WilsonReturnBand4D.gap,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hu])

theorem little_gain {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) {T : Finset L} (ht : T.Nonempty)
    {b : ℕ} (hb : b ≤ R) :
    1 - 1 / (19 * P * (R : ℝ) ^ 3) ≤ (1 - gap β T)^b := by
  have hl := small_floor hp hr hq hM ht
  have hu : (b:ℝ) * gap β T ≤ 1 / (19 * P * (R : ℝ) ^ 3) := by
    refine (mul_le_mul (by exact_mod_cast hb : (b:ℝ) ≤ R) hl
      (gap_bounds _ _).1.le (by positivity)).trans_eq ?_
    field_simp
  have hx := one_add_mul_le_pow (show -2 ≤ -gap β T by linarith only [(gap_bounds β T).2]) b
  rw [← sub_eq_add_neg] at hx
  linarith only [hu,hx]


/-- Apply the fixed-cutoff comparison to the true zeroth moments. -/
def paid (β : ℝ) (T : ℕ → Finset L) (J : ℕ) (H : ℕ → ℝ) :=
  ∑ i ∈ Finset.range J,
    slice5 (J - (i + 1)) * ((1 - gap β (T i))^(horizon (J - (i + 1))) * H i)

def raw (J : ℕ) (H : ℕ → ℝ) :=
  ∑ i ∈ Finset.range J, slice5 (J - (i + 1)) * H i

theorem upper (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ)
    (hs : ∀ i < J, FreeShell Y u (T i)) (hv : ∀ i < J, Covers (T i) (B i)) :
    delayed β Y u T B J ≤ paid β T J (fun i ↦ amount β Y u (T i)) := by
  unfold delayed paid
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (ceiling β hc (hs i (Finset.mem_range.mp hi)) (hv i (Finset.mem_range.mp hi)) _)
    (by unfold slice5; positivity)

theorem same_scale {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 128 ≤ R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) (T : ℕ → Finset L) (J : ℕ) (hj : J ≤ R / 32)
    (ht : ∀ i < J, (T i).Nonempty) (H : ℕ → ℝ) (hn : ∀ i < J, 0 ≤ H i) :
    (1 - 1 / (19 * P * (R : ℝ) ^ 3)) * raw J H ≤ paid β T J H ∧ paid β T J H ≤ raw J H := by
  unfold raw paid
  rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have h := Finset.mem_range.mp hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (little_gain hp (by omega) hq hM (ht i h) (by unfold horizon; omega)) (hn i h))
      (by unfold slice5; positivity)
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h := gap_bounds β (T i)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hn i (Finset.mem_range.mp hi))
    (pow_le_one₀ (by linarith only [h.2]) (sub_le_self _ h.1.le))) (by unfold slice5; positivity)

theorem raw_const (J : ℕ) (C : ℝ) :
    raw J (fun _ ↦ C) = (weight6 J - weight6 0) * C := by
  let F := fun i : ℕ ↦ -weight6 (J - i)
  have h : ∑ i ∈ Finset.range J, slice5 (J - (i + 1)) =
      ∑ i ∈ Finset.range J, (F (i + 1) - F i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he := (weight_step (J - (i + 1))).1
    rw [show J - (i + 1) + 1 = J - i by omega] at he
    unfold F
    linarith only [he]
  unfold raw
  rw [← Finset.sum_mul,h,Finset.sum_range_sub]
  unfold F
  rw [Nat.sub_self,Nat.sub_zero]
  ring

theorem comparison_failure {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 128 ≤ R)
    (hR : 1 ≤ P * (R : ℝ) ^ 3)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) (T : ℕ → Finset L) (J : ℕ) (hj : J ≤ R / 32)
    (hi : 32 ≤ J) (ht : ∀ i < J, (T i).Nonempty)
    (hb : 1 ≤ β) (c : Bool → ℝ) :
    (R : ℝ) ^ 3 * weight6 J ≤ paid β T J (fun _ ↦ scalePrice β R c) := by
  have h := (same_scale hp hr hq hM T J hj ht (fun _ ↦ scalePrice β R c)
    (fun _ _ ↦ by unfold scalePrice; positivity)).1
  rw [raw_const] at h
  refine le_trans ?_ h
  have ha : (1:ℝ) / 2 ≤ 1 - 1 / (19 * P * (R : ℝ) ^ 3) := by
    have h₁ : 2 ≤ 19 * P * (R : ℝ) ^ 3 := by linarith only [hR]
    have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h₁
    linarith only [h₂]
  have hw : 2 * weight6 0 ≤ weight6 J := by
    have h₁ : (32:ℝ)^6 ≤ (J:ℝ)^6 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hi) _
    have h₂ : (J:ℝ)^6 ≤ weight6 J := by
      unfold weight6
      apply sub_nonneg.mp
      ring_nf
      positivity
    exact le_trans (by norm_num [weight6] : (2:ℝ) * weight6 0 ≤ 32^6) (h₁.trans h₂)
  have h₀ : 0 ≤ weight6 0 := by unfold weight6; positivity
  have hprice : 4 * (R : ℝ) ^ 3 ≤ scalePrice β R c := by
    have hs : 4 ≤ 20736 * |β| := by linarith only [hb,le_abs_self β]
    exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (R : ℝ) ^ 3)).trans
      (le_add_of_nonneg_left (by positivity))
  have h₁ : weight6 J / 2 ≤ weight6 J - weight6 0 := by linarith only [hw]
  have h₂ := mul_le_mul h₁ hprice (by positivity) (by linarith only [h₀,hw])
  refine le_trans (le_of_eq ?_) (mul_le_mul ha h₂ (by unfold weight6; positivity)
    (by linarith only [ha]))
  ring


/-- Apply the finite-time test to the exact normalized time integrals.
The last line tests the further substitution of the scale bound. -/
def Verdict (β : ℝ) (R J : ℕ) (P : ℝ) (c : Bool → ℝ) (Y : Ω → ℝ)
    (u : L → Option G) (T : ℕ → Finset L) :=
  let H := fun i ↦ amount β Y u (T i)
  (∀ B : ℕ → Fin 19 → Finset L, (∀ i < J, Covers (T i) (B i)) →
    delayed β Y u T B J ≤ paid β T J H) ∧
  (1 - 1 / (19 * P * (R : ℝ) ^ 3)) * raw J H ≤ paid β T J H ∧
  paid β T J H ≤ raw J H ∧
  (R : ℝ) ^ 3 * weight6 J ≤ paid β T J (fun _ ↦ scalePrice β R c)

theorem check_clock {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 128 ≤ R)
    (hR : 1 ≤ P * (R : ℝ) ^ 3)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) (T : ℕ → Finset L) (J : ℕ) (hj : J ≤ R / 32)
    (hi : 32 ≤ J) (ht : ∀ i < J, (T i).Nonempty)
    (hb : 1 ≤ β) (c : Bool → ℝ)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (hs : ∀ i < J, FreeShell Y u (T i)) :
    Verdict β R J P c Y u T := by
  have hh := same_scale hp hr hq hM T J hj ht (fun i ↦ amount β Y u (T i))
    fun i _ ↦ intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hc u _)
  exact ⟨fun B hv ↦ upper β hc u T B J hs hv, hh.1,hh.2,
    comparison_failure hp hr hR hq hM T J hj hi ht hb c⟩

theorem late_geometry {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (D : ℕ) {P : ℝ} (hp : 0 < P) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    128 ≤ R ∧ 32 ≤ R / 32 - 4 * D ∧ 2 * R ≤ twoLoopTorusSide M₁ K m ∧ 1 ≤ P * (R : ℝ) ^ 3 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / P)
  have ha := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have ht := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK).2
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    ht.eventually (eventually_ge_atTop δ),eventually_ge_atTop (2048 + 128 * D + r)]
    with m hm ht₁ h₁
  intro R
  have h₂ : m + R / 2 ≤ R + 2 := hm.2.1
  have hr' : 128 ≤ R := by omega
  refine ⟨hr',by omega,?_,?_⟩
  · let a := twoLoopSpacing ℓ M₁ m
    have hpos : 0 < a := ha.1 m
    have h₃ : (R:ℝ) ≤ δ / (16 * a) := Nat.floor_le (by positivity)
    have h₄ : δ ≤ (twoLoopTorusSide M₁ K m:ℝ) * a := ht₁
    have h₅ := (le_div_iff₀ (by positivity : 0 < 16 * a)).mp h₃
    have h₆ : 2 * (R:ℝ) ≤ twoLoopTorusSide M₁ K m := by
      apply le_of_mul_le_mul_right _ hpos
      linarith only [h₄,h₅,hδ]
    exact_mod_cast h₆
  have h₃ : 1 / P ≤ (R : ℝ) ^ 3 := by
    refine hr.le.trans ((show (r:ℝ) ≤ R by exact_mod_cast (show r ≤ R by omega)).trans ?_)
    simpa using (pow_le_pow_right₀ (show 1 ≤ (R:ℝ) by exact_mod_cast (show 1 ≤ R by omega))
      (by decide : 1 ≤ 3))
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp h₃


theorem both_clocks {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    (ht : Tendsto db atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ c : Bool → ℝ, ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 32 ≤ J ∧
    (∀ (b σ : Bool) (x : Site4D (cube4 M₂)) (u v : Link4D (cube4 M₂) → Option G),
      throughRadius x (4 * R / 5) u → throughRadius x (4 * R / 5) v →
      Verdict β R J P c (origin β R c b σ x u v) u (fun i ↦ rim x R (4 * D + i))) ∧
    ∀ (n : ℕ), 0 < n → ∀ (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
      Verdict β R J P c (source β R c b σ x) blank (fun i ↦ joined x R (4 * D + i)) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_delayed (M₁ := M₁) hℓ hδ hb hd ht hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c
  have ht₁ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c 1 zero_lt_one, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    late_geometry (M₁ := M₁) hℓ hδ hK D hP, ht₁.eventually (eventually_ge_atTop 1)]
    with m hm h₁ h₂ h₃
  intro R β M₂ q J
  have hr : 128 ≤ R := h₂.1
  have hj : 32 ≤ J := h₂.2.1
  have hM : 2 * R ≤ M₂ := h₂.2.2.1
  have hR : 1 ≤ P * (R : ℝ) ^ 3 := h₂.2.2.2
  have hh : ∀ i < J, 4 * D + i < R / 32 := by unfold J; omega
  have hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1 := hm.1
  have hβ : 1 ≤ β := h₃
  have hj' : J ≤ R / 32 := by unfold J; omega
  refine ⟨hq,hj,?_,?_⟩
  · intro b σ x u v hu hv
    exact check_clock hP hr hR hq (by omega : 2 ≤ M₂) (fun i ↦ rim x R (4 * D + i))
      J hj' hj (fun i hi ↦ occupied x hr hM (hh i hi).le) hβ c
      (mixed_cont β (source_cont _ _ _ _ _ _) u v) u
      (fun i hi ↦ held_free β hr c b σ x hu hv (hh i hi))
  intro n hn b σ x sep
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j he ↦ h₁.2.2.2 _ _ (sep i j he)
  refine check_clock hP hr hR hq (by omega : 2 ≤ M₂) (fun i ↦ joined x R (4 * D + i))
    J hj' hj ?_ hβ c (source_cont _ _ _ _ _ _) blank
    (fun i hi ↦ joined_free β hr c b σ x hs (hh i hi))
  intro i hi
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨e,he⟩ := occupied (x j) hr hM (hh i hi).le
  exact ⟨e,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,he⟩⟩


/-- A necessary test on the actual signed correlations, also when the
color refresh is not a product of its individual links. -/
theorem must_carry (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hs : FreeShell Y u T)
    (hz : Bridges β Y u T Z) {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let I := amount β Y u
    (2 * r - r^2) * I T - 2 * (I Z - I T) ≤
      (2 * r - r^2) * μ.real {x | gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ r} := by
  intro I
  let A := {x : I₁ | (x:ℝ) ≤ r}
  let a := 2 * r - r^2
  have ha : MeasurableSet A := (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hp : 0 ≤ a := by unfold a; nlinarith only [hr,hr']
  have h (x : I₁) :
      WilsonReturnBand4D.moment x 1 ≤
        (1 - a) * WilsonReturnBand4D.moment x 0 + a * A.indicator (1 : I₁ → ℝ) x := by
    simp only [WilsonReturnBand4D.moment,mul_zero,mul_one,pow_zero]
    by_cases e : x ∈ A
    · rw [Set.indicator_of_mem e,Pi.one_apply]
      nlinarith only [x.property.1,x.property.2]
    rw [Set.indicator_of_notMem e]
    have h₁ : r < (x:ℝ) := lt_of_not_ge e
    unfold a
    nlinarith only [h₁,x.property.2,hr']
  have hu : returns β Y u T B 1 ≤ (1 - a) * returns β Y u T B 0 + a * μ.real A := by
    have hi (k : ℕ) : Integrable (fun x : I₁ ↦ WilsonReturnBand4D.moment x k) μ :=
      integrable_cont (show Continuous (fun x : I₁ ↦ WilsonReturnBand4D.moment x k) from
        (continuous_const.sub continuous_subtype_val).pow _)
    have he : Integrable (A.indicator (1 : I₁ → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator ha
    rw [hm,hm,← integral_indicator_one ha,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hi 0).const_mul (1 - a)) (he.const_mul a)]
    exact integral_mono (hi 1)
      (((hi 0).const_mul (1 - a)).add (he.const_mul a)) h
  have he : A ⊆
      {x : I₁ | (x:ℝ) ≤ gap β T / 2} ∪ {x : I₁ | gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ r} := by
    intro x hx
    exact (le_or_gt (x:ℝ) (gap β T / 2)).imp id (fun h ↦ ⟨h,hx⟩)
  have h₁ := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [excluded β hc hs hv μ hm,zero_add] at h₁
  obtain ⟨h₀,hl⟩ := first_step β hc hz hv.1 1 zero_le_one
  rw [h₀] at hu
  change a * amount β Y u T - 2 * (amount β Y u Z - amount β Y u T) ≤ a * _
  linarith only [hu,hl,mul_le_mul_of_nonneg_left h₁ hp]

end
end Aperanton.WilsonWallCutoff4D
