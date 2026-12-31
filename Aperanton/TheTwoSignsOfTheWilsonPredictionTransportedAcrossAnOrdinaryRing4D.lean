import Aperanton.TheSignedWallEnergyLostAcrossAnOrdinaryWilsonRing4D

/-!
# The two signs of the Wilson prediction across an ordinary ring

Transport uses two independent draws from the same pinned exponential tilt,
reweighted by opposite parts of the globally centered outer prediction.
A positive common padding keeps the transport defined even at zero signal.
The normalized row comparison charges only the excess above an absolute
budget per origin, with the unmatched parts of both rows retained.
-/

namespace Aperanton.WilsonOppositeFlow4D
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

def discrepancy (β : ℝ) (J T : Finset L) (U V : Ω) (a b : ℝ) :=
  (a+b) * (1 - binaryMass β J T U V a b)

set_option maxHeartbeats 800000 in
-- Both integrals must be matched against the two normalized Haar rows.
/-- Both unmatched pieces are present. The common part cancels only
in the difference, and each row still contributes its own denominator. -/
theorem exact_discrepancy (β : ℝ) {J T : Finset L} (ht : T ⊆ J) (U V : Ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    discrepancy β J T U V a b =
    ∫ W, (row β J T U W - row β J T V W)^2 /
      (row β J T U W / a + row β J T V W / b) ∂π₀ := by
  let k := row β J T U
  let l := row β J T V
  let f := fun W ↦ (a+b)*k W*l W / (b*k W+a*l W)
  have hk := (integrable_cont (ν := π₀) (row_cont β J T U)).const_mul a
  have hl := (integrable_cont (ν := π₀) (row_cont β J T V)).const_mul b
  have hf := (integrable_cont (ν := π₀) (binary_cont β J T U V ha hb)).const_mul (a+b)
  calc
    _ = ∫ W, (a*k W + b*l W) - (a+b)*f W ∂π₀ := by
      unfold f k l
      erw [integral_sub (hk.add hl) hf, integral_add hk hl, integral_const_mul,
        integral_const_mul, integral_const_mul]
      rw [row_one β ht U, row_one β ht V]
      unfold discrepancy binaryMass
      ring
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
      have hk₀ := row_pos β J T U W
      have hl₀ := row_pos β J T V W
      have h : 0 < b*k W+a*l W := add_pos (mul_pos hb hk₀) (mul_pos ha hl₀)
      change a*k W + b*l W - (a+b)*((a+b)*k W*l W / (b*k W+a*l W)) =
        (k W - l W)^2 / (k W/a + l W/b)
      rw [show k W/a + l W/b = (b*k W+a*l W)/(a*b) by field_simp,
        div_div_eq_mul_div,eq_div_iff h.ne',sub_mul,mul_assoc (a+b) (_ / _),
        div_mul_cancel₀ _ h.ne']
      ring

def size (x : ℝ) := 1 + |x|
def plus (x : ℝ) := (size x + x) / 2
def minus (x : ℝ) := (size x - x) / 2

theorem size_pos (x : ℝ) : 0 < size x := by unfold size; positivity

theorem plus_floor (x : ℝ) : 1/2 ≤ plus x := by
  unfold plus size
  linarith only [neg_le_abs x]

theorem minus_floor (x : ℝ) : 1/2 ≤ minus x := by
  unfold minus size
  linarith only [le_abs_self x]

theorem size_cont : Continuous size := continuous_const.add continuous_id.abs
theorem plus_cont : Continuous plus := (size_cont.add continuous_id).div_const _
theorem minus_cont : Continuous minus := (size_cont.sub continuous_id).div_const _

def leftGain (d x z g : ℝ) := 2*z - (g-x^2+2*x*z+d)/size x
def rightGain (d x z g : ℝ) := -2*z - (g-x^2+2*x*z+d)/size x

theorem signed_sum (d x z g : ℝ) :
    plus x * leftGain d x z g + minus x * rightGain d x z g = x^2 - g - d := by
  have h := size_pos x
  unfold plus minus leftGain rightGain
  field_simp
  ring

def unpaid (β : ℝ) (J T : Finset L) (U V : Ω) (d x y : ℝ) :=
  max 0 (discrepancy β J T U V (size x) (size y) - d/size x - d/size y)

theorem within_budget (β : ℝ) (J T : Finset L) (U V : Ω) (d x y : ℝ) :
    unpaid β J T U V d x y = 0 ↔
    size x * size y * (1 - binaryMass β J T U V (size x) (size y)) ≤ d := by
  have hx := size_pos x
  have hy := size_pos y
  unfold unpaid discrepancy
  rw [max_eq_left_iff]
  field_simp
  conv_rhs => rw [← mul_le_mul_iff_right₀ (add_pos hx hy)]
  constructor <;> intro h <;> linarith only [h]

theorem discrepancy_cont {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) (J T : Finset L) {U V : P → Ω}
    {x y : P → ℝ} (hu : Continuous U) (hv : Continuous V)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z ↦ discrepancy β J T (U z) (V z) (size (x z)) (size (y z))) := by
  have h (W : P → Ω) (hw : Continuous W) :
      Continuous (fun z : P × Ω ↦ row β J T (W z.1) z.2) :=
    (row_joint β J T).comp (f := fun z : P × Ω ↦ (W z.1,z.2))
      ((hw.comp continuous_fst).prodMk continuous_snd)
  have ha := (size_cont.comp hx).comp (continuous_fst : Continuous (Prod.fst : P × Ω → P))
  have hb := (size_cont.comp hy).comp (continuous_fst : Continuous (Prod.fst : P × Ω → P))
  refine ((size_cont.comp hx).add (size_cont.comp hy)).mul (continuous_const.sub ?_)
  refine continuous_integral_compact π₀ _ ?_
  exact (((ha.add hb).mul (h U hu)).mul (h V hv)).div
    ((hb.mul (h U hu)).add (ha.mul (h V hv))) (fun z ↦
      (add_pos (mul_pos (size_pos _) (row_pos _ _ _ _ _))
        (mul_pos (size_pos _) (row_pos _ _ _ _ _))).ne')

theorem unpaid_cont {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) (J T : Finset L) (d : ℝ) {U V : P → Ω}
    {x y : P → ℝ} (hu : Continuous U) (hv : Continuous V)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z ↦ unpaid β J T (U z) (V z) d (x z) (y z)) :=
  continuous_const.max (((discrepancy_cont β J T hu hv hx hy).sub
    (continuous_const.div (size_cont.comp hx) (fun _ ↦ (size_pos _).ne'))).sub
    (continuous_const.div (size_cont.comp hy) (fun _ ↦ (size_pos _).ne')))

theorem two_gains (β : ℝ) {J T : Finset L} (ht : T ⊆ J) (U V : Ω)
    {f : Ω → ℝ} (hf : Continuous f) (d x y : ℝ) :
    leftGain d x (∫ W, row β J T U W * f W ∂π₀)
      (∫ W, row β J T U W * (x - f W)^2 ∂π₀) +
    rightGain d y (∫ W, row β J T V W * f W ∂π₀)
      (∫ W, row β J T V W * (y - f W)^2 ∂π₀) ≤
    unpaid β J T U V d x y := by
  have hx := size_pos x
  have hy := size_pos y
  have h := binary_loss β J T U V hf hx hy
  have h₁ := shift_square β ht U hf x (x-size x)
  have h₂ := shift_square β ht V hf y (y+size y)
  rw [sub_sub_cancel] at h₁
  rw [show y - (y + size y) = -size y by ring] at h₂
  rw [h₁,h₂] at h
  unfold unpaid
  refine le_trans ?_ (le_max_right _ _)
  unfold leftGain rightGain discrepancy
  field_simp
  linarith only [h]

def mass (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (X : Ω → ℝ) :=
  average β t Y u (fun U ↦ plus (X U))

theorem mass_pos (β t : ℝ) {Y X : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hx : Continuous X) : 0 < mass β t Y u X := by
  have h := ordered_mean β t hc u (continuous_const (y := (1/2:ℝ)))
    (plus_cont.comp hx) (fun U ↦ plus_floor (X U))
  rw [mean_on_fiber β t hc u (fun _ ↦ 1/2) (1/2) (fun _ ↦ rfl)] at h
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h

theorem balanced (β t : ℝ) {Y X : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hx : Continuous X) (hz : average β t Y u X = 0) :
    average β t Y u (fun U ↦ minus (X U)) = mass β t Y u X := by
  have h : (fun U ↦ plus (X U)) = fun U ↦ minus (X U) + X U := by
    funext U
    unfold plus minus
    ring
  unfold mass
  rw [h,expectation_add β t hc u (f := fun U ↦ minus (X U)) (minus_cont.comp hx) hx,
    hz,add_zero]

def net (x y : ℝ) := |plus x * minus y - minus x * plus y|

theorem net_same (x : ℝ) : net x x = 0 := by
  simp [net, mul_comm]

theorem net_formula (x y : ℝ) :
    net x y = |x-y|/2 + max 0 (-x*y) := by
  unfold net plus minus size
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hy)]
    rw [show (1+x+x)/2*((1+y-y)/2) - (1+x-x)/2*((1+y+y)/2) = (x-y)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),add_zero]
  · rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)),
      max_eq_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx) hy)]
    have h : 0 ≤ (x-y)/2 + -x*y :=
      add_nonneg (div_nonneg (sub_nonneg.mpr (hy.trans hx)) (by norm_num))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx) hy)
    conv_rhs => rw [← abs_of_nonneg h]
    congr 1
    ring
  · rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)),
      max_eq_right (mul_nonneg (neg_nonneg.mpr hx) hy)]
    have h : 0 ≤ -(x-y)/2 + -x*y :=
      add_nonneg (div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (hx.trans hy))) (by norm_num))
        (mul_nonneg (neg_nonneg.mpr hx) hy)
    conv_rhs => rw [← abs_of_nonneg h,← abs_neg (-(x-y)/2 + -x*y)]
    congr 1
    ring
  · rw [abs_of_nonpos hx,abs_of_nonpos hy,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hx) hy)]
    rw [show (1+ -x+x)/2*((1+ -y-y)/2) - (1+ -x-x)/2*((1+ -y+y)/2) = (x-y)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),add_zero]

theorem net_cont : Continuous (fun z : ℝ × ℝ ↦ net z.1 z.2) :=
  (((plus_cont.comp continuous_fst).mul (minus_cont.comp continuous_snd)).sub
    ((minus_cont.comp continuous_fst).mul (plus_cont.comp continuous_snd))).abs

theorem unpaid_swap (β : ℝ) (J T : Finset L) (U V : Ω) (d x y : ℝ) :
    unpaid β J T U V d x y = unpaid β J T V U d y x := by
  have he : binaryMass β J T U V (size x) (size y) =
      binaryMass β J T V U (size y) (size x) := by
    unfold binaryMass
    refine integral_congr_ae (.of_forall fun W ↦ ?_)
    dsimp only
    rw [add_comm (size x),mul_right_comm,add_comm (size y * _)]
  unfold unpaid discrepancy
  rw [he,add_comm (size x),sub_right_comm]

theorem unpaid_same (β : ℝ) {J T : Finset L} (ht : T ⊆ J)
    (U : Ω) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    unpaid β J T U U d x x = 0 := by
  rw [within_budget,same_row β ht rfl (size_pos x) (size_pos x),sub_self,mul_zero]
  exact hd

/-- Only the excess of one orientation over its reverse needs transport.
Its common part multiplies a sum of two same-exterior tests. -/
theorem cancel_reverse {a b L₁ L₂ R₁ R₂ C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : L₁ + R₁ ≤ 0) (h₂ : L₂ + R₂ ≤ 0)
    (h : L₁ + R₂ ≤ C) (k : L₂ + R₁ ≤ C) :
    a * (L₁ + R₂) + b * (L₂ + R₁) ≤ |a - b| * C := by
  rcases le_total b a with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb]
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  linarith only [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha]

def paired (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (P : Ω → Ω → ℝ) :=
  average β t Y u (fun U ↦ average β t Y u (P U))

theorem product_test (β t : ℝ) {Y p n l r : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (cp : Continuous p) (cn : Continuous n)
    (hl : Continuous l) (hr : Continuous r) {m : ℝ}
    (hp : average β t Y u p = m) (hn : average β t Y u n = m) :
    paired β t Y u (fun U V ↦ p U * n V * (l U + r V)) =
      m * average β t Y u (fun U ↦ p U*l U + n U*r U) := by
  let R := average β t Y u (fun V ↦ n V * r V)
  have hi (U : Ω) :
      average β t Y u (fun V ↦ p U * n V * (l U + r V)) =
      m * (p U * l U) + R * p U := by
    have eq : (fun V ↦ p U * n V * (l U + r V)) =
        fun V ↦ (p U*l U)*n V + p U * (n V*r V) := by funext V; ring
    rw [eq,mean_linear β t hc u (g := fun V ↦ n V*r V) cn (cn.mul hr),hn]
    unfold R
    ring
  unfold paired
  simp_rw [hi]
  rw [expectation_add β t hc u (f := fun U ↦ p U*l U) (g := fun U ↦ n U*r U)
    (cp.mul hl) (cn.mul hr),mean_linear β t hc u (f := fun U ↦ p U*l U) (cp.mul hl) cp,hp]
  unfold R
  ring

theorem paired_add (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) {f g : Ω → Ω → ℝ}
    (hf : Continuous (fun z : Ω × Ω ↦ f z.1 z.2))
    (hg : Continuous (fun z : Ω × Ω ↦ g z.1 z.2)) :
    paired β t Y u (fun U V ↦ f U V + g U V) =
      paired β t Y u f + paired β t Y u g := by
  have h (U : Ω) : average β t Y u (fun V ↦ f U V + g U V) =
      average β t Y u (f U) + average β t Y u (g U) :=
    expectation_add β t hc u (f := f U) (g := g U)
      (hf.comp (f := fun V ↦ (U,V)) (continuous_const.prodMk continuous_id))
      (hg.comp (f := fun V ↦ (U,V)) (continuous_const.prodMk continuous_id))
  unfold paired
  simp_rw [h]
  exact expectation_add β t hc u
    (fixed_parameter β hc continuous_const u (f := f) hf)
    (fixed_parameter β hc continuous_const u (f := g) hg)

theorem paired_mono (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) {f g : Ω → Ω → ℝ}
    (hf : Continuous (fun z : Ω × Ω ↦ f z.1 z.2))
    (hg : Continuous (fun z : Ω × Ω ↦ g z.1 z.2))
    (h : ∀ U V, f U V ≤ g U V) :
    paired β t Y u f ≤ paired β t Y u g :=
  ordered_mean β t hc u
    (fixed_parameter β hc continuous_const u (f := f) hf)
    (fixed_parameter β hc continuous_const u (f := g) hg) fun U ↦
      ordered_mean β t hc u (f := f U) (g := g U)
        (hf.comp (f := fun V ↦ (U,V)) (continuous_const.prodMk continuous_id))
        (hg.comp (f := fun V ↦ (U,V)) (continuous_const.prodMk continuous_id)) (h U)

def transport (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (X : Ω → ℝ) (P : Ω → Ω → ℝ) :=
  paired β t Y u (fun U V ↦ net (X U) (X V) * P U V) / (2*mass β t Y u X)

theorem zero_transport (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (P : Ω → Ω → ℝ) (c : ℝ) :
    transport β t Y u (fun _ ↦ c) P = 0 := by
  simp [transport,net_same,paired,average,meanAt,parent]

set_option maxHeartbeats 800000 in
-- This step expands two ordered draws with separate tilted normalizers.
theorem transport_le (β t : ℝ) {Y X l r : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hx : Continuous X) (hz : average β t Y u X = 0)
    (hl : Continuous l) (hr : Continuous r) {P : Ω → Ω → ℝ}
    (hp : Continuous (fun z : Ω × Ω ↦ P z.1 z.2))
    (hs : ∀ U V, P U V = P V U) (hd : ∀ U, P U U = 0)
    (h : ∀ U V, l U + r V ≤ P U V) :
    average β t Y u (fun U ↦ plus (X U)*l U + minus (X U)*r U) ≤
    transport β t Y u X P := by
  let p := fun U ↦ plus (X U)
  let n := fun U ↦ minus (X U)
  let f := fun U V ↦ p U * n V * (l U + r V)
  let g := fun U V ↦ n U * p V * (r U + l V)
  let Q := fun U V ↦ net (X U) (X V) * P U V
  have cp : Continuous p := plus_cont.comp hx
  have cn : Continuous n := minus_cont.comp hx
  have cf : Continuous (fun z : Ω × Ω ↦ f z.1 z.2) :=
    ((cp.comp continuous_fst).mul (cn.comp continuous_snd)).mul
      ((hl.comp continuous_fst).add (hr.comp continuous_snd))
  have cg : Continuous (fun z : Ω × Ω ↦ g z.1 z.2) :=
    ((cn.comp continuous_fst).mul (cp.comp continuous_snd)).mul
      ((hr.comp continuous_fst).add (hl.comp continuous_snd))
  have cq : Continuous (fun z : Ω × Ω ↦ Q z.1 z.2) :=
    (net_cont.comp ((hx.comp continuous_fst).prodMk (hx.comp continuous_snd))).mul hp
  have hj (U : Ω) : l U + r U ≤ 0 := (h U U).trans_eq (hd U)
  have hp₀ (U : Ω) : 0 ≤ p U := (by norm_num : (0:ℝ) ≤ 1/2).trans (plus_floor _)
  have hn₀ (U : Ω) : 0 ≤ n U := (by norm_num : (0:ℝ) ≤ 1/2).trans (minus_floor _)
  have hi (U V : Ω) : f U V + g U V ≤ Q U V := by
    unfold f g
    rw [add_comm (r U)]
    exact cancel_reverse (mul_nonneg (hp₀ U) (hn₀ V)) (mul_nonneg (hn₀ U) (hp₀ V))
      (hj U) (hj V) (h U V) ((h V U).trans_eq (hs V U))
  have hh := paired_mono β t hc u (f := fun U V ↦ f U V + g U V) (g := Q) (cf.add cg) cq hi
  rw [paired_add β t hc u (f := f) (g := g) cf cg] at hh
  have hm : average β t Y u p = mass β t Y u X := rfl
  have hn : average β t Y u n = mass β t Y u X := balanced β t hc u hx hz
  unfold f g at hh
  rw [product_test β t hc u cp cn hl hr hm hn,product_test β t hc u cn cp hr hl hn hm,
    show (fun U ↦ n U*r U + p U*l U) = fun U ↦ p U*l U + n U*r U from
      funext fun _ ↦ add_comm _ _] at hh
  unfold transport
  apply (le_div_iff₀ (mul_pos (by norm_num) (mass_pos β t hc u hx))).mpr
  refine le_trans (le_of_eq ?_) hh
  unfold p n
  ring

def excess (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (J T A : Finset L) (d : ℝ) :=
  let X := wallSignal β t Y u (A \ J)
  transport β t Y u X (fun U V ↦ unpaid β J T U V d (X U) (X V))

set_option maxHeartbeats 1000000 in
-- The double average also carries the mixed and outer conditional centers.
/-- The comparison charges a fixed d once per origin. The remaining
cost sees only the ordinary rows and outer predictions. -/
theorem across_tilt (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) {d : ℝ} (hd : 0 ≤ d) :
    wallEnergy β t Y u T ≤ d + excess β t Y u J T A d := by
  let X := wallSignal β t Y u (A \ J)
  let F := wallSignal β t Y u T
  let Z := redraw β t Y Jᶜ u F
  let g := missed β t Y u J T A
  let l := fun U ↦ leftGain d (X U) (Z U) (g U)
  let r := fun U ↦ rightGain d (X U) (Z U) (g U)
  let P := fun U V ↦ unpaid β J T U V d (X U) (X V)
  have hx : Continuous X := wallSignal_cont β t hc u _
  have hf : Continuous F := wallSignal_cont β t hc u _
  have hz : Continuous Z := redraw_cont β t hc hf _ _
  have hg : Continuous g := missed_cont β t hc u J T A
  have h₀ : Continuous (fun U ↦ (g U-(X U)^2+2*X U*Z U+d)/size (X U)) :=
    (((hg.sub (hx.pow 2)).add ((continuous_const.mul hx).mul hz)).add continuous_const).div
      (size_cont.comp hx) (fun _ ↦ (size_pos _).ne')
  have hl : Continuous l := (continuous_const.mul hz).sub h₀
  have hr : Continuous r := (continuous_const.mul hz).sub h₀
  have hp : Continuous (fun z : Ω × Ω ↦ P z.1 z.2) :=
    unpaid_cont β J T d continuous_fst continuous_snd
      (hx.comp continuous_fst) (hx.comp continuous_snd)
  have he : X = wallSignal β t Y u A :=
    wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y) (hc.sub continuous_const) hs u
      (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
  have hz₀ (U : Ω) : Z U = ∫ W, row β J T U W * F W ∂π₀ :=
    bare β t u hu ht hy hf (signal_fixed β t Y u (Finset.Subset.refl T)) U
  have hg₀ (U : Ω) : g U = ∫ W, row β J T U W * (X U - F W)^2 ∂π₀ := by
    rw [he]
    exact missed_formula β t hc u hs hu ht hy U
  have h (U V : Ω) : l U + r V ≤ P U V := by
    unfold l r
    rw [hz₀,hz₀,hg₀,hg₀]
    exact two_gains β ht U V hf d (X U) (X V)
  have hsum := transport_le β t hc u hx (signal_zero β t hc u _) hl hr (P := P) hp
    (fun U V ↦ unpaid_swap β J T U V d (X U) (X V))
    (fun U ↦ unpaid_same β ht U hd (X U)) h
  have hid : (fun U ↦ plus (X U)*l U + minus (X U)*r U) =
      fun U ↦ (1*(X U)^2 + (-1)*g U) + (-d) := by
    funext U
    unfold l r
    rw [signed_sum]
    ring
  rw [hid, expectation_add β t hc u (f := fun U ↦ 1*(X U)^2+(-1)*g U)
      (g := fun _ ↦ -d) ((continuous_const.mul (hx.pow 2)).add (continuous_const.mul hg))
      continuous_const,mean_linear β t hc u (f := fun U ↦ (X U)^2) (hx.pow 2) hg,
      mean_on_fiber β t hc u (fun _ ↦ -d) (-d) (fun _ ↦ rfl)] at hsum
  change 1 * wallEnergy β t Y u (A \ J) + (-1)*average β t Y u (missed β t Y u J T A)
    + (-d) ≤ excess β t Y u J T A d at hsum
  rw [missed_mean β t hc u hs ht hy] at hsum
  linarith only [hsum]

set_option maxHeartbeats 800000 in
-- Continuity passes through the tilted pair integral and the two ring rows.
theorem excess_integrable (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (J T A : Finset L) (d : ℝ) :
    IntervalIntegrable (fun t ↦ excess β t Y u J T A d) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  let I := Set.Icc (0:ℝ) 1
  let B := A \ J
  let X := fun t ↦ wallSignal β t Y u B
  let Q := fun t U V ↦ net (X t U) (X t V) * unpaid β J T U V d (X t U) (X t V)
  have htc : Continuous (fun z : I × Ω ↦ (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hpin : Continuous (fun z : (I × Ω) × Ω ↦ fill (fasten B u z.1.2) z.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ B
    · simp only [fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (continuous_snd.comp continuous_fst)
    simp only [fill,fasten,ite_eq_right hl]
    exact ((continuous_apply l).comp (pin_field u)).comp continuous_snd
  have hx : Continuous (fun z : I × Ω ↦ X z.1 z.2) := by
    let f := fun (p : I × Ω) V ↦ Y V - average β p.1 Y u Y
    have hm : Continuous (fun s : I × Ω ↦ average β s.1 Y u Y) :=
      fixed_parameter β hc htc u (f := fun _ ↦ Y) (hc.comp continuous_snd)
    have cf : Continuous (fun z : (I × Ω) × Ω ↦ f z.1 z.2) :=
      (hc.comp continuous_snd).sub (hm.comp continuous_fst)
    exact integrate_parameter β hc htc (h := fun p ↦ fasten B u p.2) hpin (f := f) cf
  have hq : Continuous (fun z : (I × Ω) × Ω ↦ Q z.1.1 z.1.2 z.2) := by
    have hv : Continuous (fun z : (I × Ω) × Ω ↦ X z.1.1 z.2) :=
      hx.comp (f := fun z : (I × Ω) × Ω ↦ (z.1.1,z.2))
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (net_cont.comp ((hx.comp continuous_fst).prodMk hv)).mul
      (unpaid_cont β J T d (continuous_snd.comp continuous_fst)
        continuous_snd (hx.comp continuous_fst) hv)
  have hi := fixed_parameter β hc htc u (f := fun z ↦ Q z.1 z.2) hq
  have hc₀ : Continuous (fun s : I ↦ mass β (s:ℝ) Y u (X s)) :=
    fixed_parameter β hc (t := fun s : I ↦ (s:ℝ)) continuous_subtype_val u
      (f := fun s V ↦ plus (X s V)) (plus_cont.comp hx)
  exact (fixed_parameter (P := I) β hc (t := fun r ↦ (r : ℝ)) continuous_subtype_val u
    (f := fun (t : I) U ↦ average β t Y u (Q t U))
    hi).div (continuous_const.mul hc₀)
      (fun s ↦ (mul_pos (by norm_num : (0:ℝ) < 2)
        (mass_pos β s hc u (wallSignal_cont β s hc u B))).ne')

def beyond (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (x : Λ) (R a b : ℕ) (d : ℝ) :=
  ∫ t in (0:ℝ)..1, excess β t Y u (belt x R b) (rim x R a) (throughPair x R b 0) d

theorem excess_pass (β w : ℝ) (hw₀ : 0 ≤ w) {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {d a r : ℕ} (hd : d ≤ a) (ha : a < r) (hr' : r ≤ R / 32) :
    let Y := origin β R c b σ x u v
    (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (rim x R d)) ≤ w + beyond β Y u x R a r w := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := one_range β hr hR c b σ x hu hv
  let F := fun t ↦ wallEnergy β t Y u (rim x R d)
  have hv₀ := rim_order hr x hu (hd.trans (ha.le.trans hr'))
  have hi : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    have h₁ : F = fun t ↦
        runCost β Y u (1/10) true (rim x R d).toList u t +
        runCost β Y u (1/10) false (rim x R d).toList u t :=
      funext fun t ↦ (pass_energy β t hc u (1/10) ho hv₀
        (fun _ h ↦ Finset.mem_toList.mpr h)).symm
    rw [h₁]
    exact (time_integrable β hc u _ ho hv₀ true).add (time_integrable β hc u _ ho hv₀ false)
  have h₀ : (0+1)*r ≤ R/32 := by simpa using hr'
  obtain ⟨h₁,h₂⟩ := pair_buffer hr h₀ hu hv
  have hy (U V : Ω) (h : ∀ l ∉ insidePair x R r 0, U l = V l) : Y U = Y V :=
    buffered_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) h₁
      (fun l hl _ ↦ (h₂ l hl).2 x (Or.inl rfl)) U V h
  change (∫ s in (0:ℝ)..1, F (1-s)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left (f := F),sub_self,sub_zero]
  have hE := excess_integrable β hc u (belt x R r) (rim x R a) (throughPair x R r 0) w
  have hw : IntervalIntegrable (fun _ ↦ w) MeasureTheory.volume (0:ℝ) 1 :=
    intervalIntegrable_const
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one hi (hw.add hE) ?_) ?_
  · intro t _
    have hs : F t ≤ wallEnergy β t Y u (rim x R a) := by
      rcases hd.eq_or_lt with he|hlt
      · rw [← he]
      exact (one_ring β t hr c b σ x hu hv hlt (ha.le.trans hr')).trans
        (mul_le_of_le_one_left (wall_nonneg β t hc u _)
          (sub_le_self _ (guaranteed_bounds β (inclusion x R hlt)).1.le))
    exact hs.trans (across_tilt β t hc u (pair_screen x R r 0).1
      (fun l hl ↦ (h₂ l hl).1) (inclusion x R ha) hy hw₀)
  rw [intervalIntegral.integral_add hw hE,intervalIntegral.integral_const]
  simp only [sub_zero,one_smul]
  exact le_rfl

theorem transport_passes (β w : ℝ) (hw₀ : 0 ≤ w) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {R D : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {r : ℕ} (ha : 4 * D < r) (he : r ≤ R / 32) :
    wallPrice β q (origin β R c b σ x u v) u 5 (nearPair x R D) ≤
      2 * (w + beyond β (origin β R c b σ x u v) u x R (4*D) r w) := by
  let H := w + beyond β (origin β R c b σ x u v) u x R (4*D) r w
  have both (d : ℕ) (hd : d ≤ 4 * D) :
      (∫ s in (0:ℝ)..1, wallEnergy β (1-s) (origin β R c b σ x u v) u (rim x R d)) ≤ H :=
    excess_pass β w hw₀ hr hR c b σ x hu hv hd ha he
  have hp : 0 ≤ H :=
    le_trans (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      wall_nonneg β (1-t) (mixed_cont β (source_cont _ _ _ _ _ _) u v) u (rim x R 0))
      (both 0 (Nat.zero_le _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (five_weights hq hq') hp)
  rw [Finset.sum_mul]
  unfold wallPrice SignedOrderWilson4D.total
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq i)
  have h₂ : nearPair x R D i = rim x R (i * D) := by
    ext l
    simp only [rim_mem,nearPair,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [h₂]
  exact both (i * D) (Nat.mul_le_mul_right D (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

set_option maxHeartbeats 800000 in
-- The schedule and the five finite passes are specialized in one statement.
/-- The absolute budget is charged once per origin. The remaining sum
is explicit and its uniform growth along the schedule is open. -/
theorem five_excess {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    q * R ≤ 1 ∧ 4 * D < R / 32 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let clean := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let wall := ∑ j, wallPrice β q (Z j) (u j) 5 (nearPair (x j) R D)
    ∀ (w : ℝ), 0 ≤ w → ∀ (r : Fin n → ℕ),
      (∀ j, 4 * D < r j) → (∀ j, r j ≤ R / 32) →
      let B := ∑ j, beyond β (Z j) (u j) (x j) R (4*D) (r j) w
      wall ≤ 2*(n*w+B) ∧ clean ≤ (3*w + ε/4)*n + 3*B := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (1/5) (by norm_num) (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hz hm'
  intro R β M₂ q
  have h₀ : m + R/2 ≤ R + 2 := hz.2.1
  refine ⟨hm.1,by omega,?_⟩
  intro n b σ x sep u v hu hv E he Y Z clean wall w hw₀ r ha hend B
  have h₁ : R/2 < M₂ := hz.2.2.1
  have h₂ : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : (2:ℝ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
  have hq' : q ≤ 1 / 2 := by
    have hl : q * R ≤ 1 := hm.1
    linarith only [hl,mul_le_mul_of_nonneg_left hr hq]
  have hw : wall ≤ 2*(n*w+B) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      transport_passes β w hw₀ hq hq' h₂ h₁ c (b j) (σ j) (x j) (hu j) (hv j) (ha j) (hend j)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    exact hsum
  refine ⟨hw,?_⟩
  obtain ⟨h₃,h₄⟩ := hm.2 n b σ x sep u v hu hv E he
  have hh : |wall - clean| ≤ 1/5 * (clean + wall + ε*n) := h₃.trans h₄
  linarith only [(abs_le.mp hh).1,hw]

end
end Aperanton.WilsonOppositeFlow4D
