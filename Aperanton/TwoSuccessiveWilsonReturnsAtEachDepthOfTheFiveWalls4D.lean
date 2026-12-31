import Aperanton.TheSignedCostOfConditioningOneWilsonWallOnTheNext4D

/-!
# Two consecutive posterior returns at each paired Wilson wall

Project to the same pair after each redraw. Keep the contribution near
unit return as a signed difference. The other contribution can be paid
with a vanishing error per origin along each convergent clock.
-/

namespace Aperanton.WilsonReturnTest4D
open Aperanton.WilsonWallCutoff4D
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

local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

/-- Two consecutive returns isolate a slowly decreasing contribution.
When b is zero the definition below is not used to infer any saving. -/
def edge (b : ℕ) : ℝ := Real.exp (-(7 * Real.log ((b : ℝ) + 1)) / b)

def retained (H : ℕ → ℝ) (b : ℕ) : ℝ :=
  max 0 ((H (b + 1) - (2 * edge b - 1) * H b) / (2 * (1 - edge b)))

theorem edge_depth {b : ℕ} (hb : 0 < b) :
    0 < edge b ∧ edge b < 1 ∧ edge b ^ b = 1 / ((b : ℝ) + 1)^7 := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have h := Real.log_pos (show (1:ℝ) < b + 1 by linarith)
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hp),?_⟩
  unfold edge
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne',Real.exp_neg,one_div]
  congr 1
  rw [show (7:ℝ) = (↑(7:ℕ):ℝ) by norm_num, Real.exp_nat_mul,Real.exp_log (by positivity)]

theorem last_ratio (H : ℕ → ℝ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ j, r * H (j + 1) - r * (r * H j) ≤ H (j + 2) - r * H (j + 1))
    (b : ℕ) (hb : H (b + 1) ≤ r * H b) : H b ≤ r^b * H 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : H (b + 1) ≤ r * H b := by
      apply le_of_mul_le_mul_left _ hr
      linarith only [hb,hs b]
    rw [pow_succ',mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (ih h) hr.le)

theorem split_return (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (B : Fin 19 → Finset L) {b : ℕ} (hb : 0 < b) :
    let H := returns β Y u T B
    H b ≤ 2 * retained H b + (1 / ((b:ℝ) + 1)^7) * H 0 := by
  intro H
  obtain ⟨hr,hu,he⟩ := edge_depth hb
  by_cases h : H (b + 1) ≤ edge b * H b
  · have ht := last_ratio H hr (fun j ↦ trace_step β hc u T B j (edge b)) b h
    rw [he] at ht
    exact ht.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (le_max_left _ _)))
  have ht : H b / 2 ≤ retained H b := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (by linarith only [hu])]
    linarith only [not_le.mp h]
  have hn : 0 ≤ H 0 := return_pos β hc u T B _
  exact le_add_of_le_of_nonneg (by linarith only [ht]) (by positivity)

def bill (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (B : ℕ → Fin 19 → Finset L) (J : ℕ) :=
  ∑ i ∈ Finset.range J, slice5 (J - (i + 1)) *
    retained (returns β Y u (T i) (B i)) (horizon (J - (i + 1)))

theorem exact_charge (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ) :
    0 ≤ bill β Y u T B J ∧ bill β Y u T B J ≤ delayed β Y u T B J := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by unfold slice5; positivity)
    (le_max_left _ _),Finset.sum_le_sum ?_⟩
  intro i _
  let b := horizon (J - (i + 1))
  let H := returns β Y u (T i) (B i)
  have hu : edge b < 1 := (edge_depth (show 0 < b by unfold b horizon; omega)).2.1
  have hd : H (b + 1) ≤ H b := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (trace_time β hc u (T i) (B i) _) (trace_time β hc u (T i) (B i) _)
    intro t _
    have h := chain_ct β t hc u (T i) (B i) b
    have h₁ := op_square β t hc u (T i) (B i) h (chain_reads β t Y u (T i) (B i) b)
    have h₂ := square_minorant β t hc u h (op_ct β t hc u (T i) (B i) h) 1
    unfold traceAt
    rw [WilsonWallNeighborhood4D.chain]
    unfold cost2 at h₁
    linarith only [h₁,h₂]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold slice5; positivity)
  change retained H b ≤ H b
  refine max_le (return_pos β hc u _ _ _) ?_
  rw [div_le_iff₀ (by linarith only [hu])]
  linarith only [hd]

def fee : ℝ := 144 * factor

theorem one_price (k : ℕ) :
    slice5 k * (1 / ((horizon k:ℝ) + 1)^7) ≤
      fee * (1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 2)) := by
  let b := horizon k
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by unfold b horizon; omega)
  have hk : (k:ℝ) + 17 ≤ 28 * b := by
    exact_mod_cast (show k + 17 ≤ 28 * b by unfold b horizon; omega)
  have he : (k:ℝ) + 2 ≤ 12 * ((b:ℝ) + 1) := by
    exact_mod_cast (show k + 2 ≤ 12 * (b + 1) by unfold b horizon; omega)
  have hs : slice5 k ≤ factor * ((b:ℝ)+1)^5 := by
    have h : slice5 k ≤ 6 * ((k:ℝ) + 17)^5 := by
      apply sub_nonneg.mp
      unfold slice5
      ring_nf
      positivity
    refine h.trans ?_
    unfold factor
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 5)
      (by norm_num)
  have h₁ : ((k:ℝ)+1) * ((k:ℝ)+2) ≤ (12 * ((b:ℝ)+1))^2 := by
    rw [sq]
    exact mul_le_mul (by linarith only [he]) he (by positivity) (by positivity)
  have h₂ := mul_le_mul hs h₁ (by positivity) (by unfold factor; positivity)
  rw [show 1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+2) = 1 / (((k:ℝ)+1) * ((k:ℝ)+2)) by
    field_simp; ring,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold fee
  change slice5 k * _ ≤ 144 * factor * ((b:ℝ)+1)^7
  exact h₂.trans (le_of_eq (by ring))

theorem weighted_pair (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ)
    {A : ℝ} (ha : 0 ≤ A) (ht : ∀ i < J, amount β Y u (T i) ≤ A) :
    delayed β Y u T B J ≤ 2 * bill β Y u T B J + fee * A := by
  let F := fun i : ℕ ↦ 1 / ((↑(J - i):ℝ) + 1)
  have h (i : ℕ) (hi : i ∈ Finset.range J) :
      let H := returns β Y u (T i) (B i)
      let k := J - (i + 1)
      slice5 k * H (horizon k) ≤ 2 * (slice5 k * retained H (horizon k)) +
        fee * A * (F (i+1) - F i) := by
    intro H k
    have he : H 0 = amount β Y u (T i) := by
      simp only [H,returns,amount,traceAt,WilsonWallNeighborhood4D.chain,pairing,wallEnergy,sq]
    have hh := Finset.mem_range.mp hi
    have h₁ := split_return β hc u (T i) (B i) (show 0 < horizon k by unfold horizon; omega)
    have h₂ := mul_le_mul (one_price k) (he.le.trans (ht i hh)) (return_pos β hc u _ _ _)
      ((show 0 ≤ slice5 k * (1 / ((horizon k:ℝ) + 1)^7) by unfold slice5; positivity).trans
        (one_price k))
    have h₃ : F i = 1 / ((k:ℝ) + 2) := by
      unfold F
      rw [show J - i = k + 1 by unfold k; omega]
      push_cast
      ring
    rw [h₃,show F (i+1) = 1 / ((k:ℝ)+1) from rfl]
    change H (horizon k) ≤ 2 * retained H (horizon k) + _ * H 0 at h₁
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁
      (by unfold slice5; positivity : 0 ≤ slice5 k)]
  unfold delayed bill
  refine (Finset.sum_le_sum (s := Finset.range J) h).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub]
  have hf : F J - F 0 ≤ 1 := sub_le_self _ (by unfold F; positivity) |>.trans
    (by simp [F])
  exact add_le_add le_rfl (mul_le_of_le_one_right (by unfold fee factor; positivity) hf)

/-- Only the slow positive interval can pay this signed difference.
This assertion uses a representing measure. The price comparison does not. -/
theorem read_band (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    {b : ℕ} (hb : 0 < b) :
    retained (returns β Y u T B) b ≤
      μ.real {x | WilsonReturnBand4D.gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ 2 * (1 - edge b)} := by
  let a := 2 * (1 - edge b)
  have hp : 0 < a := by unfold a; linarith only [(edge_depth hb).2.1]
  let A := {x : I₁ | (x:ℝ) ≤ a}
  have he : A ⊆ {x : I₁ | (x:ℝ) ≤ WilsonReturnBand4D.gap β T / 2} ∪
      {x : I₁ | WilsonReturnBand4D.gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ a} := by
    intro x hx
    exact (le_or_gt (x:ℝ) (WilsonReturnBand4D.gap β T / 2)).imp id (fun h ↦ ⟨h,hx⟩)
  have h := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [excluded β hc hs hv μ hm,zero_add] at h
  refine le_trans (max_le measureReal_nonneg ?_) h
  have ha : MeasurableSet A := (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hi (j : ℕ) : Integrable (fun x : I₁ ↦ WilsonReturnBand4D.moment x j) μ :=
    integrable_cont (show Continuous (fun x : I₁ ↦ WilsonReturnBand4D.moment x j) from
      (continuous_const.sub continuous_subtype_val).pow _)
  rw [div_le_iff₀ hp,hm,hm,← integral_indicator_one ha,← integral_const_mul,
    ← integral_sub (hi _) ((hi _).const_mul _),← integral_mul_const]
  refine integral_mono ((hi _).sub ((hi _).const_mul _))
    (((integrable_const _).indicator ha).mul_const _) fun x ↦ ?_
  let y := WilsonReturnBand4D.moment x b
  have hx : 0 ≤ 1 - (x:ℝ) := sub_nonneg.mpr x.property.2
  have h₀ : 0 ≤ y := pow_nonneg hx _
  have h₁ : y ≤ 1 := pow_le_one₀ hx (sub_le_self _ x.property.1)
  have heq : WilsonReturnBand4D.moment x (b + 1) -
      (2 * edge b - 1) * y = (a - (x:ℝ) * (2 - (x:ℝ))) * y := by
    unfold y WilsonReturnBand4D.moment a
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    ring
  rw [heq]
  by_cases e : x ∈ A
  · rw [Set.indicator_of_mem e,Pi.one_apply,one_mul]
    have h₂ : 0 ≤ (x:ℝ) * (2 - (x:ℝ)) := mul_nonneg x.property.1 (by linarith only [hx])
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ h₂) h₀).trans
      (mul_le_of_le_one_right hp.le h₁)
  rw [Set.indicator_of_notMem e,zero_mul]
  have h₂ : a < (x:ℝ) := lt_of_not_ge e
  exact mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [h₂,mul_nonneg x.property.1 hx]) h₀

/-- A plateau is allowed at zero. The finite test only samples widths
large enough to absorb it in a multiple of the fifth power. -/
def Plateau (H : ℕ → ℝ) (C : ℝ) (R b : ℕ) :=
  ∀ j < b, slow H j ≤ C * (1 + ((R:ℝ) * (6 / (j + 7:ℝ)))^5)

theorem from_tail (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    (C : ℝ) (R b : ℕ)
    (hl : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ.real {x | WilsonReturnBand4D.gap β T / 2 < (x:ℝ) ∧ (x:ℝ) ≤ r} ≤
        C * (1 + ((R:ℝ) * r)^5)) :
    Plateau (returns β Y u T B) C R b := by
  intro j _
  exact (middle β hc hs hv μ hm j).trans
    (hl _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith))

theorem above_plateau {H : ℕ → ℝ} {C A : ℝ} {R b : ℕ}
    (hc : 0 ≤ C) (hr : 128 ≤ R) (hb : b ≤ R) (ht : Plateau H C R b)
    (ha : 2 * C * (R : ℝ) ^ 5 ≤ A) :
    WilsonReturnBand4D.excess H A b = 0 := by
  unfold WilsonReturnBand4D.excess
  refine (congrArg (· / (b:ℝ)) (Finset.sum_eq_zero ?_)).trans (zero_div _)
  intro j hj
  have h := Finset.mem_range.mp hj
  let x := 6 / (j + 7:ℝ)
  have hx : 1 ≤ (R:ℝ) * x := by
    unfold x
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hn : (j:ℝ) + 7 ≤ R * (6:ℝ) := by exact_mod_cast (show j + 7 ≤ R * 6 by omega)
    simpa using hn
  have h₁ : 1 ≤ ((R:ℝ) * x)^5 := one_le_pow₀ hx
  have h₂ : slow H j ≤ A * x^5 := by
    have hh := ht j h
    change slow H j ≤ C * (1 + ((R:ℝ) * x)^5) at hh
    have hg := mul_le_mul_of_nonneg_left h₁ hc
    rw [mul_pow] at hh hg
    linarith only [hh,hg,mul_le_mul_of_nonneg_right ha
      (show 0 ≤ x^5 by unfold x; positivity)]
  rw [max_eq_left (sub_nonpos.mpr h₂),mul_zero]

def Checks (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (B : ℕ → Fin 19 → Finset L) (C : ℝ) (R J : ℕ) :=
  ∀ i < J, Plateau (returns β Y u (T i) (B i)) C R (horizon (J - (i + 1)))

def cap (c : Bool → ℝ) (b₀ C : ℝ) : ℝ :=
  factor * (720 + 6^6) * (budget c b₀ + 2 * C * 64^5)

theorem bound_checks (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L)
    {R J : ℕ} (hr : 128 ≤ R) (hj : J ≤ R / 32) (hrj : R ≤ 64 * J)
    {c : Bool → ℝ} {b₀ C z : ℝ} (hp : 0 ≤ C) (hz : 0 ≤ z)
    (hs : scalePrice β R c * J ≤ budget c b₀ * weight6 J)
    (ht : ∀ i < J, amount β Y u (T i) ≤ scalePrice β R c * z)
    (ha : Checks β Y u T B (C * z) R J) :
    delayed β Y u T B J ≤ cap c b₀ C * z * weight6 J := by
  let A := scalePrice β R c * z + 2 * (C * z) * (R:ℝ)^5
  have hn : 0 ≤ scalePrice β R c := by unfold scalePrice; positivity
  have h₀ : unpaid β Y u T B J A = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact above_plateau (mul_nonneg hp hz) hr (by unfold horizon; omega)
      (ha i (Finset.mem_range.mp hi)) (le_add_of_nonneg_left (by positivity))
  have hw : (J:ℝ)^6 ≤ weight6 J := by
    unfold weight6
    apply sub_nonneg.mp
    ring_nf
    positivity
  have h₁ : (R:ℝ)^5 * J ≤ 64^5 * weight6 J := by
    have he : (R:ℝ) ≤ 64 * J := by exact_mod_cast hrj
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 5)
      (Nat.cast_nonneg J)).trans ?_
    rw [mul_pow,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have h₂ : A * J ≤ (budget c b₀ + 2 * C * 64^5) * z * weight6 J := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hs hz,mul_le_mul_of_nonneg_left h₁
      (mul_nonneg hp hz)]
  have h := delay_upper β hc u T B J (A := A) (by unfold A; positivity)
    (fun i hi ↦ (ht i hi).trans (le_add_of_nonneg_right (by positivity)))
  rw [h₀] at h
  unfold cap
  linarith only [h,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ factor * (720 + 6^6) by unfold factor; positivity)]

theorem small_fee {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ} (hb : 2 * slopeC ≤ b₀)
    (hd : ∀ m, -slopeC ≤ db m) (ht : Tendsto db atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (D : ℕ) (c : Bool → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let J := R / 32 - 4 * D
      fee * scalePrice (sched b₀ db m) R c ≤ ε * weight6 J := by
  have hw : 0 < weight6 0 := by norm_num [weight6]
  have hf : 0 < fee := by norm_num [fee,factor]
  filter_upwards [terminal_share (M₁ := M₁) hℓ hδ hb hd ht hK D c
    (show 0 < ε * weight6 0 / fee by positivity)] with m h
  intro R J
  change weight6 0 * scalePrice (sched b₀ db m) R c ≤ ε * weight6 0 / fee * weight6 J at h
  apply le_of_mul_le_mul_left _ hw
  rw [div_mul_eq_mul_div,le_div_iff₀ hf] at h
  linarith only [h]

/- The first bounds are unconditional in the signed returns. The
additional bounds consume a finite test which remains to be proved. -/
set_option maxHeartbeats 1800000 in
-- Keep both tuple binders and the two normalizations in the same proof.
theorem physical_pair {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    (ht : Tendsto db atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    (∀ B : ℕ → Fin 19 → Finset (Link4D (cube4 M₂)),
      (∀ i < J, ∀ d, B i d ⊆ joined x R (4 * D + i)) →
      let Z := source β R c b σ x
      let T := joined x R
      let A := allEnds β q Z blank (fun i ↦ T (i * D))
      let W := fun i ↦ T (4 * D + i)
      weight6 J * A ≤ ε * n * weight6 J + 4 * bill β Z blank W B J ∧
      ∀ L₀ : ℝ, 0 ≤ L₀ → Checks β Z blank W B (L₀ * n) R J →
        A ≤ (ε + 2 * cap c b₀ L₀) * n) ∧
    (∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    ∀ (B : Fin n → ℕ → Fin 19 → Finset (Link4D (cube4 M₂))),
      (∀ j i, i < J → ∀ d, B j i d ⊆ rim (x j) R (4 * D + i)) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let W := fun j i ↦ rim (x j) R (4 * D + i)
    let U := ∑ j, bill β (Z j) (u j) (W j) (B j) J
    weight6 J * A ≤ ε * n * weight6 J + 4 * U ∧
    weight6 J * C ≤ ε * n * weight6 J + 12 * U ∧
    ∀ L₀ : ℝ, 0 ≤ L₀ → (∀ j, Checks β (Z j) (u j) (W j) (B j) L₀ R J) →
      A ≤ (ε + 2 * cap c b₀ L₀) * n ∧ C ≤ (ε + 6 * cap c b₀ L₀) * n) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_delayed (M₁ := M₁) hℓ hδ hb hd ht hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c (ε/2) (by positivity), eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    total_scale (M₁ := M₁) hℓ hδ hb hd ht hK D c,
    small_fee (M₁ := M₁) hℓ hδ hb hd ht hK D c (show 0 < ε / 12 by positivity),
    eventually_ge_atTop (256 * D + 256)] with m hm hx hscale hfee hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hM : R / 2 < M₂ := hx.2.2.1
  have he : scalePrice β R c * J ≤ budget c b₀ * weight6 J := hscale
  have hp : 0 ≤ scalePrice β R c := by unfold scalePrice; positivity
  have hf : fee * scalePrice β R c ≤ ε / 12 * weight6 J := hfee
  have hw : 0 < weight6 J := by unfold weight6; positivity
  have hj : J ≤ R / 32 := by unfold J; omega
  have hrj : R ≤ 64 * J := by unfold J; omega
  refine ⟨hm.1,hm.2.1,?_⟩
  intro n b σ x sep
  have hn : 0 ≤ ε * n * weight6 J := by positivity
  obtain ⟨h₁,h₂⟩ := hm.2.2 n b σ x sep
  constructor
  · intro B hB Z T A W
    have htop : ∀ i < J, amount β Z blank (W i) ≤ scalePrice β R c * n :=
      fun _ _ ↦ torus_top β hr hM c b σ x _
    have hc : Continuous Z := source_cont β R c b σ x
    have ha := h₁ B hB
    change weight6 J * A ≤ ε / 2 / 4 * n * weight6 J + 2 * delayed β Z blank W B J at ha
    constructor
    · have hd := weighted_pair β hc blank W B J (mul_nonneg hp (Nat.cast_nonneg n)) htop
      linarith only [hd,ha,hn,mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg n)]
    intro L₀ hl htest
    have hd := bound_checks β hc blank W B hr hj hrj hl (Nat.cast_nonneg n) he htop htest
    apply le_of_mul_le_mul_left _ hw
    linarith only [hd,ha,hn]
  intro u v hu hv E hE B hB Y Z A C W U
  let F := fun j ↦ delayed β (Z j) (u j) (W j) (B j) J
  let H := fun j ↦ bill β (Z j) (u j) (W j) (B j) J
  have hc (j) : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have htop (j) : ∀ i < J, amount β (Z j) (u j) (W j i) ≤ scalePrice β R c :=
    fun i hi ↦ held_top β hr hM c (b j) (σ j) (x j) (hu j) (hv j)
      (k := 4 * D + i) (by unfold J at hi; omega)
  have ha : weight6 J * A ≤ ε / 2 / 4 * n * weight6 J + 2 * ∑ j, F j ∧
      weight6 J * C ≤ ε / 2 * n * weight6 J + 6 * ∑ j, F j := h₂ u v hu hv E hE B hB
  have h₃ (j) : F j ≤ 2 * H j + ε / 12 * weight6 J :=
    (weighted_pair β (hc j) (u j) (W j) (B j) J hp (htop j)).trans
      (add_le_add le_rfl hf)
  have h₄ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h₃ j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h₄
  change ∑ j, F j ≤ 2 * U + n * (ε / 12 * weight6 J) at h₄
  refine ⟨by linarith only [ha.1,h₄,hn],by linarith only [ha.2,h₄],?_⟩
  intro L₀ hl htest
  have h₅ (j) : F j ≤ cap c b₀ L₀ * weight6 J := by
    have h₆ : ∀ i < J, amount β (Z j) (u j) (W j i) ≤ scalePrice β R c * 1 := by
      simpa using htop j
    have h₇ : Checks β (Z j) (u j) (W j) (B j) (L₀ * 1) R J := by simpa using htest j
    simpa only [mul_one] using
      bound_checks β (hc j) (u j) (W j) (B j) hr hj hrj hl zero_le_one he h₆ h₇
  have h₈ := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h₅ j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₈
  constructor
  · apply le_of_mul_le_mul_left _ hw
    linarith only [ha.1,h₈,hn]
  apply le_of_mul_le_mul_left _ hw
  linarith only [ha.2,h₈,hn]

/-- At a fixed cutoff this implication only uses the scalar spectral
measures. It does not assert that the required vectors have been made. -/
theorem split_measure (μ ρ ν : Measure I₁)
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (split : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ.real {x | (x:ℝ) ≤ r} ≤ 2 * ρ.real {x | (x:ℝ) ≤ r} +
        2 * ∫ x in {x : I₁ | (x:ℝ) ≤ r}, (x:ℝ)^5 ∂ν)
    {C : ℝ} {R : ℕ} (h₀ : ρ.real Set.univ ≤ C)
    (h₁ : ν.real Set.univ ≤ C * (R:ℝ)^5) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    μ.real {x | (x:ℝ) ≤ r} ≤ 2 * C * (1 + ((R:ℝ) * r)^5) := by
  let A := {x : I₁ | (x:ℝ) ≤ r}
  have hm : MeasurableSet A := (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have ha := (measureReal_mono (μ := ρ) (Set.subset_univ A)).trans h₀
  have hb := (measureReal_mono (μ := ν) (Set.subset_univ A)).trans h₁
  have hf : Continuous (fun x : I₁ ↦ (x:ℝ)^5) := continuous_subtype_val.pow _
  have h : (∫ x in A, (x:ℝ)^5 ∂ν) ≤ ν.real A * r^5 := by
    rw [← integral_indicator_one hm,← integral_mul_const,← integral_indicator hm]
    refine integral_mono ((integrable_cont hf).indicator hm)
      (((integrable_const _).indicator hm).mul_const _) fun x ↦ ?_
    by_cases e : x ∈ A
    · rw [Set.indicator_of_mem e,Set.indicator_of_mem e,Pi.one_apply,one_mul]
      exact pow_le_pow_left₀ x.property.1 e _
    rw [Set.indicator_of_notMem e,Set.indicator_of_notMem e,zero_mul]
  rw [mul_pow]
  have hd := split r hr hu
  change μ.real A ≤ 2 * ρ.real A + 2 * ∫ x in A, (x:ℝ)^5 ∂ν at hd
  change μ.real A ≤ _
  linarith only [hd,ha,h,mul_le_mul_of_nonneg_right hb (show 0 ≤ r^5 by positivity)]

/-- Endpoint contributions remain in the original experiment. -/
theorem between (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ)
    (hh : ∀ i < J, Bridges β Y u (T i) (T (i + 1)))
    (hs : ∀ i < J, ∀ d, B i d ⊆ T i)
    {A : ℝ} (ha : 0 ≤ A) (ht : ∀ i < J, amount β Y u (T i) ≤ A) :
    max (WilsonNextWall4D.signed β Y u T J) (bill β Y u T B J) ≤ delayed β Y u T B J ∧
      delayed β Y u T B J ≤ 2 * bill β Y u T B J + fee * A :=
  ⟨max_le (WilsonNextWall4D.beats_returns β hc u T B J hh hs)
    (exact_charge β hc u T B J).2,weighted_pair β hc u T B J ha ht⟩

/-- Given the two quadratic norm budgets, only the projected inequalities
on initial intervals of the spectrum are used. -/
theorem split_checks (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ ρ ν : Measure I₁) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (hm : Represents (returns β Y u T B) μ)
    (split : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ.real {x | (x:ℝ) ≤ r} ≤ 2 * ρ.real {x | (x:ℝ) ≤ r} +
        2 * ∫ x in {x : I₁ | (x:ℝ) ≤ r}, (x:ℝ)^5 ∂ν)
    {C : ℝ} {R : ℕ} (h₀ : ρ.real Set.univ ≤ C)
    (h₁ : ν.real Set.univ ≤ C * (R:ℝ)^5) (b : ℕ) :
    Plateau (returns β Y u T B) (2 * C) R b := by
  apply from_tail β hc hs hv μ hm
  intro r hr hu
  refine le_trans ?_ (split_measure μ ρ ν split h₀ h₁ hr hu)
  exact measureReal_mono (fun _ h ↦ h.2)

end
end Aperanton.WilsonReturnTest4D
