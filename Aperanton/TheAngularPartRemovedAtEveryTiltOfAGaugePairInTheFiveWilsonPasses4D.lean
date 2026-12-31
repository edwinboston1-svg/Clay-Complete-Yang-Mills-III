import Aperanton.TheStartingVarianceOnAPairOfGaugeRelatedWilsonExteriors4D

/-!
# Boundary cancellation with both tilted partitions retained

A transformation exchanging two prescribed fields need not preserve
the interpolating law. Its likelihood ratio determines the part of
the mixed reading annihilated on every record. The resulting scalar
term is still present away from the middle of the interval.
-/

namespace Aperanton.WilsonPairedTurns4D

open MeasureTheory hiding average
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D Aperanton.WilsonStartingVariance4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.Peristrophe (cube4)
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_mul_self)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "π₀" => linkHaar4D G (cube4 M)
local notation "W" => wilsonBoltzmann4D χ

def endpointOdd (t d : ℝ) := 2 * d / (1 + Real.exp ((2*t-1)*d))

theorem balance (x y s t : ℝ) :
    Real.exp y * (Real.exp (t*(s+x-y)) * endpointOdd t (x-y)) =
      -(Real.exp x * (Real.exp (t*(s+y-x)) * endpointOdd t (y-x))) := by
  have he : Real.exp (y + t*(s+x-y)) =
      Real.exp (x + t*(s+y-x)) / Real.exp ((2*t-1)*(y-x)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [← mul_assoc,← mul_assoc (Real.exp x),← Real.exp_add,← Real.exp_add,he]
  unfold endpointOdd
  rw [show (2*t-1)*(x-y) = -((2*t-1)*(y-x)) by ring, Real.exp_neg]
  have hp := Real.exp_pos ((2*t-1)*(y-x))
  field_simp
  ring

theorem middle (d : ℝ) : endpointOdd (1/2) d = d := by
  norm_num [endpointOdd]

def agrees (u h : L → Option G) (g : Λ → G) : Prop :=
  (∀ l, u l ≠ none → h l = u l) ∧
    ∀ l, u l = none → h l ≠ none → ∀ q, acts g l q = q

variable {u v h : Link4D (cube4 M) → Option SU2Group} {g : Site4D (cube4 M) → SU2Group}

omit [NeZero M] in
theorem filling (hs : turnPins u g = v) (hr : turnPins v g = u)
    (ha : agrees u h g) (U : Ω) :
    let T := gaugeTransform4D g U
    fill u (fill h U) = fill h U ∧
    fill h T = gaugeTransform4D g (fill v (fill h U)) ∧
    fill v (fill h T) = gaugeTransform4D g (fill h U) := by
  intro T
  have step (l : L) :
      fill u (fill h U) l = fill h U l ∧
      fill h T l = acts g l (fill v (fill h U) l) ∧
      fill v (fill h T) l = acts g l (fill h U l) := by
    have hk := congrFun hs l
    have hk' := congrFun hr l
    by_cases hu : u l = none
    · have hv : v l = none := by rw [← hk]; simp [turnPins,hu]
      cases hh : h l with
      | none => simp [fill,hu,hv,hh,T,gaugeTransform4D,acts]
      | some a =>
        have he := ha.2 l hu (by simp [hh]) a
        simp [fill,hu,hv,hh,he]
    have ht := ha.1 l hu
    cases hh : u l with
    | none => contradiction
    | some a =>
      have hv : v l = some (acts g l a) := by rw [← hk]; simp [turnPins,hh]
      simp only [turnPins,hv,hh,Option.map_some,Option.some.injEq] at hk'
      simp [fill,ht,hh,hv,hk']
  exact ⟨funext fun l ↦ (step l).1,funext fun l ↦ (step l).2.1,funext fun l ↦ (step l).2.2⟩

def opposite (β t : ℝ) (u v : L → Option G) (U : Ω) :=
  endpointOdd t (boundaryLog β v U - boundaryLog β u U)

set_option maxHeartbeats 700000 in
-- Unfold both normalized exponents through the two fixed fillings.
theorem removed (β t : ℝ) (hs : turnPins u g = v) (hr : turnPins v g = u)
    (ha : agrees u h g) {S : Ω → ℝ} (hi : unchanged S)
    (hf : ∀ U, S (fill v (fill h U)) = S (fill h U))
    {B : Set Ω} (hm : ∀ U, gaugeTransform4D g (fill v (fill h U)) ∈ B ↔ fill h U ∈ B) :
    average β t (mixed β S u v) h (B.indicator (opposite β t u v)) = 0 := by
  let f := fun U ↦ W β (fill h U) *
    (Real.exp (t * mixed β S u v (fill h U)) * B.indicator (opposite β t u v) (fill h U))
  have flip (U : Ω) : f (gaugeTransform4D g U) = -f U := by
    let T := gaugeTransform4D g U
    obtain ⟨he₁,he₂,he₃⟩ := filling hs hr ha U
    change fill h T = _ at he₂
    change fill v (fill h T) = _ at he₃
    have hh := (filling hs hr ha T).1
    have hb : fill h T ∈ B ↔ fill h U ∈ B := by rw [he₂]; exact hm U
    have hide : S (fill h T) = S (fill h U) := by rw [he₂,hi,hf]
    have hw (V : Ω) : W β (gaugeTransform4D g V) = W β V :=
      wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj G su2FundRep) β g V
    change f T = _
    by_cases hu : fill h U ∈ B
    · dsimp only [f]
      rw [Set.indicator_of_mem (hb.mpr hu), Set.indicator_of_mem hu]
      simp only [opposite, mixed, boundaryLog,hh,he₁,hide,he₃]
      rw [he₂]
      simp only [hw]
      have hx := balance (Real.log (W β (fill h U))) (Real.log (W β (fill v (fill h U))))
        (S (fill h U)) t
      rw [Real.exp_log (wilsonBoltzmann4D_pos _ _ _),
        Real.exp_log (wilsonBoltzmann4D_pos _ _ _)] at hx
      exact hx
    dsimp only [f]
    rw [Set.indicator_of_notMem (mt hb.mp hu),Set.indicator_of_notMem hu]
    ring
  let me := (gaugeHomeomorph4D G g).toMeasurableEquiv
  have hmp : MeasurePreserving me π₀ π₀ := measurePreserving_gaugeTransform4D G g
  have hz : (∫ U, f U ∂π₀) = -(∫ U, f U ∂π₀) := by
    conv_lhs => rw [← hmp.map_eq,me.measurableEmbedding.integral_map]
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall flip)
  change (∫ U, f U ∂π₀) / parent β h (PinnedHeadTest4D.tilt (mixed β S u v) t) = 0
  rw [show (∫ U, f U ∂π₀) = 0 by linarith,zero_div]

theorem opposite_cont (β t : ℝ) (u v : L → Option G) :
    Continuous (opposite β t u v) := by
  have h (u : L → Option G) : Continuous (boundaryLog β u) :=
    ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp
      (pin_field u)).log fun _ ↦ (wilsonBoltzmann4D_pos _ _ _).ne'
  have hd := (h v).sub (h u)
  exact (continuous_const.mul hd).div (continuous_const.add
    (Real.continuous_exp.comp (continuous_const.mul hd)))
      fun U ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne'

theorem masked_diff (β t : ℝ) {Y F H : Ω → ℝ} (hc : Continuous Y) (h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) (hf : Continuous F) (hh : Continuous H) :
    average β t Y h (B.indicator (fun V ↦ F V - H V)) =
      average β t Y h (B.indicator F) - average β t Y h (B.indicator H) := by
  let w := fun U ↦ W β (fill h U) * PinnedHeadTest4D.tilt Y t (fill h U)
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field h)
  let C := fill h ⁻¹' B
  have he (f : Ω → ℝ) : average β t Y h (B.indicator f) =
      (∫ U, C.indicator (fun U ↦ w U * f (fill h U)) U ∂π₀) /
        parent β h (PinnedHeadTest4D.tilt Y t) := by
    unfold average meanAt
    rw [parent_form]
    refine congrArg (· / parent β h (PinnedHeadTest4D.tilt Y t))
      (integral_congr_ae (.of_forall fun U ↦ ?_))
    by_cases hu : fill h U ∈ B <;> simp [C,hu,w,mul_assoc]
  have hm : MeasurableSet C := hb.preimage (pin_field h).measurable
  have inter (f : Ω → ℝ) (h' : Continuous f) :
      Integrable (C.indicator (fun U ↦ w U * f (fill h U))) π₀ :=
    (integrable_cont (cw.mul (h'.comp (pin_field h)))).indicator hm
  rw [he,he,he,← sub_div,← integral_sub (inter F hf) (inter H hh)]
  refine congrArg (· / parent β h (PinnedHeadTest4D.tilt Y t))
    (integral_congr_ae (.of_forall fun U ↦ ?_))
  by_cases hu : U ∈ C <;> simp [hu,mul_sub]

open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_shiftSite4D_le_one
  torusInfDist_triangle torusInfDist_self torusInfDist_symm)

/-- The whole halo of undisclosed incident faces is in the free ball.
The indicator need not be measurable at the start of a trial. -/
theorem same_star {R D i : ℕ} {z : Λ} (hR : 128 ≤ R) (hi : i * D ≤ R / 32)
    (hv : throughRadius z (4 * R / 5) v) (g : Λ → G) (h : L → Option G)
    {e : L} (he : e ∈ nearPair z R D i) (δ : ℝ) (U : Ω) :
    gaugeTransform4D g (fill v (fill h U)) ∈ goodStar e δ ↔ fill h U ∈ goodStar e δ := by
  have hw := (Finset.mem_filter.mp he).2
  unfold radius Nat.dist at hw
  let C := Finset.univ.filter (fun l : L ↦ torusInfDist M e.1 l.1 ≤ 1)
  have sc : screened {e} C := by
    constructor
    · intro l hl
      rw [Finset.mem_singleton.mp hl]
      have := torusInfDist_self M e.1
      simp [C,this]
    rintro p ⟨l,hl,hl'⟩ k hk
    rw [Finset.mem_singleton.mp hl'] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,face_dist p hl hk⟩
  have hp := sc.flag (Finset.mem_singleton_self e) δ (fill v (fill h U)) (fill h U)
    (fun l hl ↦ by
      have hh := (Finset.mem_filter.mp hl).2
      have ht := torusInfDist_triangle z e.1 l.1
      simp [fill,(hv l).mpr (by omega)])
  have hh : fill v (fill h U) ∈ goodStar e δ ↔ fill h U ∈ goodStar e δ :=
    not_iff_not.mp hp
  unfold goodStar at hh ⊢
  simp only [Set.mem_ofPred_eq,flag_preserved]
  exact hh

theorem wall_order {R D i : ℕ} {z : Λ} (hR : 128 ≤ R) (hi : i * D ≤ R / 32)
    (hg : ∀ l : L, torusInfDist M z l.1 + 2 ≤ 4 * R / 5 → ∀ q, acts g l q = q)
    (hu : throughRadius z (4 * R / 5) u) (A : Finset L) (ha : A ⊆ nearPair z R D i) (V : Ω) :
    agrees u (fasten A u V) g := by
  have hd (l) (hl : l ∈ A) : torusInfDist M z l.1 + 2 ≤ 4 * R / 5 := by
    have := (Finset.mem_filter.mp (ha hl)).2
    unfold radius Nat.dist at this
    omega
  constructor
  · intro l hl
    have hn : l ∉ A := fun hh ↦ hl ((hu l).mpr (by have := hd l hh; omega))
    simp [fasten,hn]
  intro l hl hn
  by_cases hh : l ∈ A
  · exact hg l (hd l hh)
  simp [fasten,hh,hl] at hn

omit [NeZero M] in
theorem agrees.more (ha : agrees u h g) {e : L} (he : h e = none)
    (hg : ∀ q, acts g e q = q) (q : G) : agrees u (joinPin h e q) g := by
  constructor
  · intro l hl
    have hn : l ≠ e := fun eq ↦ hl ((ha.1 l hl).symm.trans (by rw [eq]; exact he))
    rw [joinPin,Function.update_of_ne hn,ha.1 l hl]
  intro l hl ht
  by_cases h' : l = e
  · subst l; exact hg
  rw [joinPin,Function.update_of_ne h'] at ht
  exact ha.2 l hl ht

omit [NeZero M] in
theorem phase_swap (u : L → Option G) (l : L) :
    turnPins (turnPins u (phase l)) (phase l) = u := by
  have he (x : Λ) : phase l x * phase l x = 1 := by
    unfold phase
    split
    · exact su2NegOne_mul_self
    exact one_mul _
  funext k
  cases hh : u k with
  | none => simp [turnPins,hh]
  | some a =>
    simp only [turnPins,hh,Option.map_some,Option.some.injEq,acts]
    rw [← mul_assoc,← mul_assoc,he,one_mul,mul_assoc,← mul_inv_rev,he,inv_one,mul_one]

theorem phase_deep (l : L) {r : ℕ} (hr : 1 ≤ r) (hm : 2 * (r + 1) < M)
    (e : L) (he : torusInfDist M (ahead r l) e.1 + 2 ≤ r) (q : G) :
    acts (phase l) e q = q := by
  let z := ahead r l
  have ha : r < torusInfDist M z l.1 := (cut_geometry l hr hm).1
  have ht := torusInfDist_triangle z (tip l) l.1
  have hk : torusInfDist M (tip l) l.1 ≤ 1 := by
    rw [torusInfDist_symm]
    exact torusInfDist_shiftSite4D_le_one _ _
  have hh := torusInfDist_triangle z e.1 (shiftSite4D e.1 e.2)
  have hd := torusInfDist_shiftSite4D_le_one e.1 e.2
  change torusInfDist M z e.1 + 2 ≤ r at he
  have hn : e.1 ≠ tip l := by intro h; rw [h] at he; omega
  have hn' : shiftSite4D e.1 e.2 ≠ tip l := by intro h; rw [h] at hh hd; omega
  simp [acts,phase,hn,hn']

theorem reduce_mask (β t : ℝ) (hs : turnPins u g = v) (hr : turnPins v g = u)
    (ha : agrees u h g) {S : Ω → ℝ} (hc : Continuous S) (hi : unchanged S)
    (hf : ∀ U, S (fill v (fill h U)) = S (fill h U)) (s : ℝ)
    {B : Set Ω} (hb : MeasurableSet B)
    (hm : ∀ U, gaugeTransform4D g (fill v (fill h U)) ∈ B ↔ fill h U ∈ B) :
    let Y := mixed β S u v
    average β t Y h (B.indicator fun V ↦ Y V - s) =
      average β t Y h (B.indicator fun V ↦ Y V - s - opposite β t u v V) := by
  intro Y
  have cy : Continuous Y := mixed_cont β hc u v
  rw [masked_diff β t cy h hb (show Continuous (fun V ↦ Y V - s) from cy.sub continuous_const)
      (opposite_cont β t u v),
    removed β t hs hr ha hi hf hm, sub_zero]

set_option maxHeartbeats 750000 in
-- The two parent and two child indicators use the same mixed exponent.
/-- At an actual fixed-prefix trial, the same part is killed on
the two branches. The global center and the original tilt remain. -/
theorem turn_readings (β t : ℝ) {R D i : ℕ} (hR : 128 ≤ R) (hi : i * D ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (l : L) (hm : 2 * (4 * R / 5 + 1) < M)
    (hu : throughRadius (ahead (4 * R / 5) l) (4 * R / 5) u)
    (A : Finset L) (ha : A ⊆ nearPair (ahead (4 * R / 5) l) R D i) (V : Ω)
    (e : L) (he : e ∈ nearPair (ahead (4 * R / 5) l) R D i) (hn : e ∉ A)
    (q : G) (δ : ℝ) :
    let z := ahead (4 * R / 5) l
    let v := turnPins u (phase l)
    let Y := HeldOriginWilson4D.origin β R c b σ z u v
    let k := fasten A u V
    let a := average β t Y u Y
    let F := fun U ↦ Y U - a - opposite β t u v U
    k e = none ∧
      retainedAt β t Y u k e q δ =
        average β t Y (joinPin k e q) ((goodStar e δ).indicator F) -
          average β t Y k ((goodStar e δ).indicator F) ∧
      omitted β t Y u k e q δ =
        average β t Y (joinPin k e q) ((goodStar e δ)ᶜ.indicator F) -
          average β t Y k ((goodStar e δ)ᶜ.indicator F) := by
  intro z v Y k a F
  let S := source β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ z)
  have h₀ : 1 ≤ 4 * R / 5 := by omega
  have hv : throughRadius z (4 * R / 5) v := (twist l h₀ hm u hu).1
  have hr : turnPins v (phase l) = u := phase_swap u l
  have hz : turnPins u (phase l) = v := rfl
  have hp : torusInfDist M z e.1 + 2 ≤ 4 * R / 5 := by
    have ht := (Finset.mem_filter.mp he).2
    unfold radius Nat.dist at ht
    unfold z
    omega
  have hk : k e = none := by
    unfold z at hp
    simp [k,fasten,hn,(hu e).mpr (by omega)]
  have h₁ : agrees u k (phase l) := wall_order hR hi (phase_deep l h₀ hm) hu A ha V
  have h₂ := h₁.more hk (phase_deep l h₀ hm e hp) q
  have cs : Continuous S := source_cont _ _ _ _ _ _
  have his : unchanged S := full_source_invariant _ _ _ _ _ _
  have hf (U) : S (fill v U) = S U := by
    apply filled_read
    intro e' h' _
    have := mt (hv e').mpr h'
    omega
  have hb : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  have both (p : L → Option G) (hc : agrees u p (phase l)) :
      average β t Y p ((goodStar e δ).indicator fun U ↦ Y U - a) =
        average β t Y p ((goodStar e δ).indicator F) ∧
      average β t Y p ((goodStar e δ)ᶜ.indicator fun U ↦ Y U - a) =
        average β t Y p ((goodStar e δ)ᶜ.indicator F) := by
    have hw := same_star hR hi hv (phase l) p he δ
    exact ⟨reduce_mask β t hz hr hc cs his (fun U ↦ hf (fill p U)) a hb hw,
      reduce_mask β t hz hr hc cs his (fun U ↦ hf (fill p U)) a hb.compl
        (fun U ↦ not_congr (hw U))⟩
  obtain ⟨h₃,h₄⟩ := both k h₁
  obtain ⟨h₅,h₆⟩ := both (joinPin k e q) h₂
  refine ⟨hk,?_,congrArg₂ (fun x y : ℝ ↦ x-y) h₆ h₄⟩
  rw [child_average] at h₅
  exact congrArg₂ (fun x y : ℝ ↦ x-y) h₅ h₃

end
end Aperanton.WilsonPairedTurns4D
