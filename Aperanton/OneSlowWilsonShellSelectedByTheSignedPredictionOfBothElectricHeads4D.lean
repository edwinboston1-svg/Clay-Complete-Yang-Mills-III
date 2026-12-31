import Aperanton.TheSignedCostOfConditioningOneWilsonWallOnTheNext4D

/-!
# Select a shell from the original signed predictions

Maximize a sixth-degree weight times the full integrated prediction.
The maximizer is chosen before the redraw cover, without inspecting
a configuration or changing the tilted probability measure.
-/

namespace Aperanton.WilsonPeak4D
open Aperanton.WilsonNextWall4D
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

def height (l : ℕ) := weight6 (l + 12)

def testIndex (l : ℕ) := (l - 1) / 2

def Peak (I : ℕ → ℝ) (J i : ℕ) : Prop :=
  i ≤ J ∧ ∀ j ≤ J, height (J - j) * I j ≤ height (J - i) * I i

theorem choose_depth (I : ℕ → ℝ) (J : ℕ) : ∃ i, Peak I J i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (J+1))
    (fun j ↦ height (J - j) * I j) (Finset.nonempty_range_iff.mpr (by omega))
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj ↦ hm j (Finset.mem_range.mpr (by omega))⟩

theorem step {I : ℕ → ℝ} {J i : ℕ} (hm : Peak I J i) (hi : i < J) :
    let l := J - i
    ((l:ℝ) + 23) * (I (i + 1) - I i) ≤ 6 * I i := by
  intro l
  let k := J - (i + 1) + 12
  have eq : J - i + 12 = k + 1 := by unfold k; omega
  have he : (l:ℝ) + 23 = k + (12:ℝ) := by
    exact_mod_cast (show l + 23 = k + 12 by unfold l k; omega)
  have h := hm.2 (i + 1) hi
  unfold height at h
  rw [eq,(weight_step k).1] at h
  rw [he]
  apply le_of_mul_le_mul_left _ (show 0 < slice5 k by unfold slice5; positivity)
  change weight6 k * I (i + 1) ≤ _ at h
  have e : slice5 k * ((k:ℝ) + 12) = 6 * weight6 k := by
    unfold slice5 weight6
    ring
  rw [← mul_assoc,e]
  linarith only [h]

theorem depth_scale (l : ℕ) :
    height l ≤ ((l:ℝ)+29) ^ 6 ∧
    height l * width (testIndex l)^6 ≤ 36^6 ∧
    l ≤ 24 * horizon (testIndex l) := by
  have ht : height l ≤ ((l:ℝ)+29) ^ 6 := by
    apply sub_nonneg.mp
    unfold height weight6
    push_cast
    ring_nf
    positivity
  refine ⟨ht,?_,by unfold testIndex horizon; omega⟩
  have hw : ((l:ℝ)+29) * width (testIndex l) ≤ 36 := by
    have h : (l:ℝ)+29 ≤ 3 * ((testIndex l:ℝ) + 12) := by
      exact_mod_cast (show l+29 ≤ 3 * (testIndex l + 12) by unfold testIndex; omega)
    unfold width
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right ht (by unfold width; positivity :
    0 ≤ width (testIndex l)^6)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by unfold width; positivity) hw _

/-- A large prediction at the selected offset forces both the return
and the mass at one width to be large for every allowed cover. -/
theorem selection (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {J i : ℕ}
    (hm : Peak (fun j ↦ amount β Y u (T j)) J i) (hi : i < J)
    (hz : Bridges β Y u (T i) (T (i + 1))) :
    let k := testIndex (J - i)
    let I := amount β Y u (T i)
    slice5 k * I ≤ 2 * net β Y u (T i) (T (i + 1)) k ∧
    (∀ B : Fin 19 → Finset L, (∀ d, B d ⊆ T i) →
      I ≤ 2 * returns β Y u (T i) B (horizon k)) ∧
    (FreeShell Y u (T i) → ∀ B : Fin 19 → Finset L, Covers (T i) B →
      ∀ μ : Measure I₁, IsFiniteMeasure μ → Represents (returns β Y u (T i) B) μ →
      I ≤ 2 * μ.real {x | WilsonReturnBand4D.gap β (T i) / 2 < (x:ℝ) ∧
        (x:ℝ) ≤ width k}) := by
  intro k I
  let loss := I - nextAmount β Y u (T i) (T (i + 1))
  have h₀ := loss_sandwich β hc hz
  have he : 2 * ((k:ℝ)+12) ≤ (↑(J - i) : ℝ) + 23 := by
    exact_mod_cast (show 2 * (k+12) ≤ J - i + 23 by unfold k testIndex; omega)
  have h : 2 * ((k:ℝ)+12) * loss ≤ 6 * I :=
    (mul_le_mul he h₀.2 h₀.1 (by positivity)).trans (step hm hi)
  have e : slice5 k * ((k:ℝ)+12) = 6 * weight6 k := by
    unfold slice5 weight6
    ring
  have hp : 0 < slice5 k := by unfold slice5; positivity
  have h₁ : slice5 k * I ≤ 2 * net β Y u (T i) (T (i + 1)) k := by
    change _ ≤ 2 * (slice5 k * I - weight6 k * loss)
    have h₂ := mul_le_mul_of_nonneg_left h hp.le
    rw [← mul_assoc,← mul_assoc,mul_comm (slice5 k) 2,mul_assoc 2 (slice5 k),e] at h₂
    linarith only [h₂]
  refine ⟨h₁,?_,?_⟩
  · intro B hs
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,before_late β hc hz hs k]
  intro hs B hv μ hμ hr
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,one_width β hc hs hz hv μ hr k]

/-- The sixth power is sufficient at this one width. -/
def Quote (I : ℕ → ℝ) (R J : ℕ) (C : ℝ) :=
  ∃ i, Peak I J i ∧ (i < J → I i ≤ C * (1 + ((R:ℝ) * width (testIndex (J - i)))^6))

def ceiling6 : ℝ := 1 + 36^6 * 64^6

theorem sixth {I : ℕ → ℝ} {R J : ℕ} {C δ : ℝ}
    (hr : R ≤ 64 * J) (hp : 0 ≤ C) (hd : 0 ≤ δ)
    (he : height 0 * I J ≤ δ * height J) (ht : Quote I R J C) :
    I 0 ≤ δ + ceiling6 * C := by
  obtain ⟨i,hm,ht₀⟩ := ht
  have h₀ := hm.2 0 (Nat.zero_le J)
  rw [Nat.sub_zero] at h₀
  apply le_of_mul_le_mul_left _ (show 0 < height J by unfold height weight6; positivity)
  rcases hm.1.eq_or_lt with hi|hi
  · rw [hi,Nat.sub_self] at h₀
    linarith only [h₀,he,show 0 ≤ height J * (ceiling6 * C) by
      unfold height weight6 ceiling6; positivity]
  let l := J - i
  let r := width (testIndex l)
  have h₁ : height l ≤ height J := by
    have h : (l:ℝ) ≤ J := by exact_mod_cast (show l ≤ J by unfold l; omega)
    unfold height weight6
    push_cast
    gcongr
  have h₂ : (J:ℝ)^6 ≤ height J := by
    apply sub_nonneg.mp
    unfold height weight6
    push_cast
    ring_nf
    positivity
  have h₃ : (R:ℝ)^6 ≤ 64^6 * height J := by
    have e : (R:ℝ) ≤ 64 * J := by exact_mod_cast hr
    refine (pow_le_pow_left₀ (by positivity) e 6).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  have h₄ : height l * (1 + ((R:ℝ) * r)^6) ≤ height J * ceiling6 := by
    have h := mul_le_mul (depth_scale l).2.1 h₃ (by positivity) (by norm_num)
    rw [mul_pow]
    unfold ceiling6 r
    linarith only [h,h₁]
  have h₅ := mul_le_mul_of_nonneg_left (ht₀ hi)
    (show 0 ≤ height l by unfold height weight6; positivity)
  change height l * I i ≤ height l * (C * (1 + ((R:ℝ) * r)^6)) at h₅
  linarith only [h₀,h₅,mul_le_mul_of_nonneg_right h₄ hp,
    show 0 ≤ height J * δ by unfold height weight6; positivity]

theorem across {I : ℕ → ℝ} {J i s : ℕ} (hm : Peak I J i)
    (hi : i < J) (hs : 24 * s ≤ J - i + 23) (hp : 0 ≤ I i) :
    3 * I (i + s) ≤ 4 * I i := by
  have he : i + s ≤ J := by omega
  let l := J - i
  let m := J - (i + s)
  have hd : 23 * (l:ℝ) ≤ 24 * (m:ℝ) + 23 := by
    exact_mod_cast (show 23 * l ≤ 24 * m + 23 by unfold l m; omega)
  have hr : (23:ℝ)^6 * height l ≤ 24^6 * height m := by
    have scale (a b c d e f x : ℝ) :
        x^6 * (a * b * c * d * e * f) =
        x*a * (x*b) * (x*c) * (x*d) * (x*e) * (x*f) := by ring
    unfold height weight6
    push_cast
    rw [scale,scale]
    gcongr ?_ * ?_ * ?_ * ?_ * ?_ * ?_ <;> linarith only [hd]
  have h : 3 * height l ≤ 4 * height m := by
    linarith only [hr,show 0 ≤ height m by unfold height weight6; positivity]
  apply le_of_mul_le_mul_left _ (show 0 < height m by unfold height weight6; positivity)
  have h₁ : height m * I (i + s) ≤ height l * I i := hm.2 _ he
  linarith only [h₁,mul_le_mul_of_nonneg_right h hp]

/-- Conditioning the chosen prediction across the collar preserves at
least two thirds of its energy. Both predictors use the same clock. -/
theorem across_wall (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {J i s : ℕ}
    (hm : Peak (fun j ↦ amount β Y u (T j)) J i)
    (hi : i < J) (hs : 24 * s ≤ J - i + 23)
    (hz : Bridges β Y u (T i) (T (i + s))) :
    2 * amount β Y u (T i) ≤ 3 * nextAmount β Y u (T i) (T (i + s)) := by
  have hp : 0 ≤ amount β Y u (T i) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hc u _)
  have h := across hm hi hs hp
  linarith only [h,(loss_sandwich β hc hz).2]

theorem reach {l : ℕ} (h : 0 < l) : 24 * horizon (testIndex l) ≤ l + 23 := by
  unfold testIndex horizon
  omega

def OneCollar (β : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (R J : ℕ) (C : ℝ) :=
  ∃ i, Peak (fun j ↦ amount β Y u (T j)) J i ∧ (i < J →
    let k := testIndex (J - i)
    nextAmount β Y u (T i) (T (i + horizon k)) - amount β Y u (T i) / 6 ≤
      C * (1 + ((R:ℝ) * width k)^6))

def OneReturn (β : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (R J : ℕ) (C : ℝ) :=
  ∃ i, Peak (fun j ↦ amount β Y u (T j)) J i ∧ (i < J →
    let k := testIndex (J - i)
    ∃ B : Fin 19 → Finset L, (∀ d, B d ⊆ T i) ∧
      returns β Y u (T i) B (horizon k) ≤ C * (1 + ((R:ℝ) * width k)^6))

def OneMass (β : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (R J : ℕ) (C : ℝ) :=
  ∃ i, Peak (fun j ↦ amount β Y u (T j)) J i ∧ (i < J →
    let k := testIndex (J - i)
    ∃ B : Fin 19 → Finset L, Covers (T i) B ∧
    ∃ μ : Measure I₁, IsFiniteMeasure μ ∧ Represents (returns β Y u (T i) B) μ ∧
      μ.real {x | WilsonReturnBand4D.gap β (T i) / 2 < (x:ℝ) ∧ (x:ℝ) ≤ width k} ≤
        C * (1 + ((R:ℝ) * width k)^6))

theorem single_test (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {R J : ℕ} {C : ℝ}
    (hz : ∀ i j, i < j → j ≤ J → Bridges β Y u (T i) (T j))
    (hf : ∀ i < J, FreeShell Y u (T i))
    (h : OneReturn β Y u T R J C ∨ OneMass β Y u T R J C ∨ OneCollar β Y u T R J C) :
    Quote (fun j ↦ amount β Y u (T j)) R J (2 * C) := by
  rcases h with ⟨i,hm,h⟩|⟨i,hm,h⟩|⟨i,hm,h⟩
  · refine ⟨i,hm,fun hi ↦ ?_⟩
    have hp := selection β hc hm hi (hz i (i + 1) (by omega) hi)
    rw [mul_assoc]
    obtain ⟨B,hs,he⟩ := h hi
    exact (hp.2.1 B hs).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  · refine ⟨i,hm,fun hi ↦ ?_⟩
    have hp := selection β hc hm hi (hz i (i + 1) (by omega) hi)
    rw [mul_assoc]
    obtain ⟨B,hs,μ,hμ,hr,he⟩ := h hi
    exact (hp.2.2 (hf i hi) B hs μ hμ hr).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  refine ⟨i,hm,fun hi ↦ ?_⟩
  let s := horizon (testIndex (J - i))
  have h₁ : 24 * s ≤ J - i + 23 := reach (by omega)
  have h₂ : 0 < s := by unfold s horizon; omega
  have h₃ := across_wall β hc hm hi h₁ (hz i (i + s) (by omega) (by omega))
  linarith only [h₃,h hi]

theorem height_ge (J : ℕ) : weight6 J ≤ height J := by
  unfold height weight6
  push_cast
  gcongr <;> linarith

/-- Large initial cost forces the maximizing shell away from the
terminal end even if no test has been supplied. -/
theorem position {I : ℕ → ℝ} {J i : ℕ} {B : ℝ}
    (hm : Peak I J i) (hp : 0 ≤ B) (hi : I i * J ≤ B * weight6 J) :
    I 0 * J ≤ ((↑(J - i) : ℝ) + 29) ^ 6 * B := by
  have h := hm.2 0 (Nat.zero_le J)
  rw [Nat.sub_zero] at h
  have hh := hi.trans (mul_le_mul_of_nonneg_left (height_ge _) hp)
  apply le_of_mul_le_mul_left _ (show 0 < height J by unfold height weight6; positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ height (J - i) by unfold height weight6; positivity)
  have h₂ := mul_le_mul_of_nonneg_right (depth_scale (J - i)).1
    (show 0 ≤ B * height J by unfold height weight6; positivity)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg J)]

/-- The fifth power test is needed only at one width of one maximizer.
The additive term is kept, even when the representing measure is zero. -/
theorem from_fifth (β : ℝ) {Y : Ω → ℝ} {u : L → Option G}
    {T : ℕ → Finset L} {J i R : ℕ} {C : ℝ}
    (hj : J ≤ R / 32) (hp : 0 ≤ C)
    (hm : Peak (fun j ↦ amount β Y u (T j)) J i)
    (hs : i < J →
      ∃ B : Fin 19 → Finset L, Covers (T i) B ∧
      ∃ μ : Measure I₁, IsFiniteMeasure μ ∧ Represents (returns β Y u (T i) B) μ ∧
        μ.real {x | (x:ℝ) ≤ width (testIndex (J - i))} ≤
          C * (1 + ((R : ℝ) * width (testIndex (J - i))) ^ 5)) :
    OneMass β Y u T R J C := by
  refine ⟨i,hm,fun hi ↦ ?_⟩
  obtain ⟨B,hb,μ,hμ,he,h⟩ := hs hi
  refine ⟨B,hb,μ,hμ,he,?_⟩
  have ht : 1 ≤ (R : ℝ) * width (testIndex (J - i)) := by
    unfold width
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show testIndex (J - i) + 12 ≤ R * 12 by unfold testIndex; omega)
  refine le_trans (measureReal_mono ?_) (le_trans h ?_)
  · exact fun _ e ↦ e.2
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_right₀ ht (by decide))) hp

theorem five_peak (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    {R D : ℕ} (hd : 4 * D ≤ R / 32)
    (hh : ∀ i j, i < j → j ≤ R / 32 → Bridges β Y u (T i) (T j)) :
    allEnds β q Y u (fun i ↦ T (i * D)) ≤ 2 * amount β Y u (T (4 * D)) := by
  have hz : 0 ≤ amount β Y u (T (4 * D)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hc u _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (five_weights hq hq') hz)
  rw [Finset.sum_mul]
  unfold allEnds SignedOrderWilson4D.total
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)
  have h := (two_sides β hc u (T (i * D))).1
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (T (i * D))),
    sub_self,sub_zero] at h
  have hle : i * D ≤ 4 * D := Nat.mul_le_mul_right D (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  refine h.trans ?_
  change amount β Y u (T (i * D)) ≤ amount β Y u (T (4 * D))
  rcases hle.eq_or_lt with e|e
  · rw [e]
  exact amount_order β hc (hh _ _ e (by omega))

/-- Keep the outcome at the maximizing depth. This uses no upper
estimate on a spectral tail. -/
def Selected (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (J : ℕ) (A z b : ℝ) :=
  let I := fun j ↦ amount β Y u (T j)
  A ≤ 2 * I 0 ∧
  ∀ i, Peak I J i →
    I 0 * J ≤ ((↑(J - i) : ℝ) + 29) ^ 6 * (b * z) ∧
    (i < J →
      let k := testIndex (J - i)
      FreeShell Y u (T i) ∧
      ((↑(J - i) : ℝ) + 23) * (I (i + 1) - I i) ≤ 6 * I i ∧
      (∀ s : ℕ, 0 < s → 24 * s ≤ J - i + 23 →
        2 * I i ≤ 3 * nextAmount β Y u (T i) (T (i + s))) ∧
      (∀ B : Fin 19 → Finset L, (∀ d, B d ⊆ T i) →
        I i ≤ 2 * returns β Y u (T i) B (horizon k)) ∧
      (∀ B : Fin 19 → Finset L, Covers (T i) B →
        ∀ μ : Measure I₁, IsFiniteMeasure μ → Represents (returns β Y u (T i) B) μ →
        I i ≤ 2 * μ.real {x | WilsonReturnBand4D.gap β (T i) / 2 < (x:ℝ) ∧
          (x:ℝ) ≤ width k}))

theorem pick (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : ℕ → Finset L} {R J : ℕ} {A z b δ : ℝ}
    (hr : R ≤ 64 * J) (hp : 0 ≤ b * z) (hd : 0 ≤ δ)
    (ha : A ≤ 2 * amount β Y u (T 0))
    (hz : ∀ i j, i < j → j ≤ J → Bridges β Y u (T i) (T j))
    (hf : ∀ i < J, FreeShell Y u (T i))
    (hi : ∀ i ≤ J, amount β Y u (T i) * J ≤ b * z * weight6 J)
    (he : height 0 * amount β Y u (T J) ≤ δ * height J) :
    Selected β Y u T J A z b ∧
    ∀ C : ℝ, 0 ≤ C → (OneReturn β Y u T R J C ∨ OneMass β Y u T R J C ∨ OneCollar β Y u T R J C) →
      A ≤ 2 * δ + 4 * ceiling6 * C := by
  constructor
  · refine ⟨ha,fun i hm ↦ ⟨position hm hp (hi i hm.1),?_⟩⟩
    intro hl
    have h := (selection β hc hm hl (hz i (i + 1) (by omega) hl)).2
    exact ⟨hf i hl,step hm hl,
      fun s hs he ↦ across_wall β hc hm hl he (hz i (i + s) (by omega) (by omega)),
      h.1,h.2 (hf i hl)⟩
  intro C hC h
  have hs := sixth hr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) hd he
    (single_test β hc hz hf h)
  linarith only [ha,hs]

set_option maxHeartbeats 2200000 in
-- Check both physical clocks and the separated tuple in one statement.
theorem physical_peak {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    (
      let Z := source β R c b σ x
      let T := joined x R
      let W := fun i ↦ T (4 * D + i)
      let A := allEnds β q Z blank (fun i ↦ T (i * D))
      Selected β Z blank W J A n (WilsonReturnBand4D.budget c b₀) ∧
      ∀ L₀ : ℝ, 0 ≤ L₀ →
        (OneReturn β Z blank W R J (L₀ * n) ∨ OneMass β Z blank W R J (L₀ * n) ∨
          OneCollar β Z blank W R J (L₀ * n)) →
        A ≤ (ε / 4 + 4 * ceiling6 * L₀) * n) ∧
    (∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let W := fun j i ↦ rim (x j) R (4 * D + i)
    (∀ j, Selected β (Z j) (u j) (W j) J
      (allEnds β q (Z j) (u j) (nearPair (x j) R D)) 1 (WilsonReturnBand4D.budget c b₀)) ∧
    ∀ L₀ : ℝ, 0 ≤ L₀ →
      (∀ j, OneReturn β (Z j) (u j) (W j) R J L₀ ∨ OneMass β (Z j) (u j) (W j) R J L₀ ∨
        OneCollar β (Z j) (u j) (W j) R J L₀) →
      A ≤ (ε / 4 + 4 * ceiling6 * L₀) * n ∧
      C ≤ (ε + 12 * ceiling6 * L₀) * n) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hw : 0 < weight6 0 := by norm_num [weight6]
  have h₁ : 0 < height 0 := by norm_num [height,weight6]
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    terminal_share (M₁ := M₁) hℓ hδ hb hd ht hK D c
      (show 0 < ε / 8 * weight6 0 / height 0 by positivity),
    total_scale (M₁ := M₁) hℓ hδ hb hd ht hK D c,
    eventually_ge_atTop (256 * D + 256)] with m hm hx he hs hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  have he' : height 0 * scalePrice β R c ≤ ε / 8 * height J := by
    change weight6 0 * scalePrice β R c ≤ ε / 8 * weight6 0 / height 0 * weight6 J at he
    rw [div_mul_eq_mul_div,le_div_iff₀ h₁] at he
    apply le_of_mul_le_mul_left _ hw
    linarith only [he,mul_le_mul_of_nonneg_left (height_ge J)
      (show 0 ≤ ε / 8 * weight6 0 by positivity)]
  have ht' : scalePrice β R c * J ≤ WilsonReturnBand4D.budget c b₀ * weight6 J := hs
  have hj : 4 * D + J ≤ R / 32 := by unfold J; omega
  have hJ : R ≤ 64 * J := by unfold J; omega
  have hM : R / 2 < M₂ := hx.2.2.1
  have hb' : 0 ≤ WilsonReturnBand4D.budget c b₀ := by unfold WilsonReturnBand4D.budget; positivity
  refine ⟨hqR,by unfold J; omega,?_⟩
  intro n b σ x sep
  constructor
  · intro Z T W A
    have hp : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
      fun i j e ↦ hx.2.2.2 _ _ (sep i j e)
    have hc : Continuous Z := source_cont _ _ _ _ _ _
    have ha : A ≤ 2 * amount β Z blank (W 0) :=
      five_peak β hq hq' hc blank T (R := R) (by omega)
        (fun _ _ hl hu ↦ joint_bridge β hr c b σ x hp hl hu)
    have hi (i) : amount β Z blank (W i) ≤ scalePrice β R c * n :=
      torus_top β hr hM c b σ x _
    have hh := pick β hc (T := W) hJ (mul_nonneg hb' (Nat.cast_nonneg n))
      (show 0 ≤ ε / 8 * n by positivity) ha
      (fun i j ih he₀ ↦ joint_bridge β hr c b σ x hp
        (show 4 * D + i < 4 * D + j by omega) (by omega))
      (fun i ih ↦ joined_free β hr c b σ x hp (show 4 * D + i < R / 32 by omega))
      (fun i _ ↦ by linarith only [mul_le_mul_of_nonneg_right (hi i) (Nat.cast_nonneg J),
        mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg n)])
      (by linarith only [mul_le_mul_of_nonneg_left (hi J) h₁.le,
        mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg n)])
    refine ⟨hh.1,?_⟩
    intro L₀ hL hT
    linarith only [hh.2 _ (mul_nonneg hL (Nat.cast_nonneg n)) hT]
  intro u v hu hv E hE Y Z A C W
  have hh (j) :
      Selected β (Z j) (u j) (W j) J (allEnds β q (Z j) (u j) (nearPair (x j) R D))
        1 (WilsonReturnBand4D.budget c b₀) ∧
      ∀ L₀ : ℝ, 0 ≤ L₀ →
        (OneReturn β (Z j) (u j) (W j) R J L₀ ∨ OneMass β (Z j) (u j) (W j) R J L₀ ∨
          OneCollar β (Z j) (u j) (W j) R J L₀) →
        allEnds β q (Z j) (u j) (nearPair (x j) R D) ≤
          2 * (ε / 8) + 4 * ceiling6 * L₀ := by
    have hc : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    have ha : allEnds β q (Z j) (u j) (nearPair (x j) R D) ≤
        2 * amount β (Z j) (u j) (W j 0) := by
      have h₂ : nearPair (x j) R D = fun i ↦ rim (x j) R (i * D) := by
        funext i
        ext l
        simp [nearPair,rim]
      rw [h₂]
      exact five_peak β hq hq' hc (u j) (rim (x j) R) (R := R) (by omega)
        (fun _ _ hl h ↦ held_bridge β hr c (b j) (σ j) (x j) (hu j) (hv j) hl h)
    have hi (i) (ih : i ≤ J) : amount β (Z j) (u j) (W j i) ≤ scalePrice β R c :=
      held_top β hr hM c (b j) (σ j) (x j) (hu j) (hv j)
        (show 4 * D + i ≤ R / 32 by omega)
    exact pick β hc (T := W j) hJ (mul_nonneg hb' zero_le_one)
      (show 0 ≤ ε / 8 by positivity) ha
      (fun i k ih hk ↦ held_bridge β hr c (b j) (σ j) (x j) (hu j) (hv j)
        (show 4 * D + i < 4 * D + k by omega) (by omega))
      (fun i ih ↦ held_free β hr c (b j) (σ j) (x j) (hu j) (hv j)
        (show 4 * D + i < R / 32 by omega))
      (fun i ih ↦ by rw [mul_one]; exact
        (mul_le_mul_of_nonneg_right (hi i ih) (Nat.cast_nonneg J)).trans ht')
      ((mul_le_mul_of_nonneg_left (hi J le_rfl) h₁.le).trans he')
  refine ⟨fun j ↦ (hh j).1,?_⟩
  intro L₀ hl hT
  have ha := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hh j).2 _ hl (hT j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  have hc : C ≤ 3 * A + ε * n / 4 := (hm.2 n b σ x sep u v hu hv E hE).1
  exact ⟨by linarith only [ha],by linarith only [ha,hc]⟩

end
end Aperanton.WilsonPeak4D
