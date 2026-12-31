import Aperanton.TheSignedWilsonWallAtEachHeldOriginOfASeparatedTuple4D
import Aperanton.WeakCouplingFloor4D

/-!
# A starting variance cost on the true two-boundary Wilson interpolation

The two boundary assignments are gauge-related. The change affects
one incoming fixed link. The gauge phase at its endpoint is free on
the whole incident interior. Both kernels are normalized on the same
filling space. This checks a proposed uniform estimate on the initial
variance. It does not lower-bound either projected wall energy.
-/

namespace Aperanton.WilsonStartingVariance4D

open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.Peristrophe (cube4)
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary sum_plaqBoundary su2_abs_charPlaq_le_two)
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_one charPlaq_negOne_mul su2NegOne_mem_center
  su2NegOne_mul_self)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist torusCoordDist)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_symm)
open Aperanton.Su2OneLinkSharpRow4D (plaqSum_update_eq)
open Aperanton.WeakCouplingFloor4D (plaquette_floor_uniform)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G)
local notation "Λ" => Site4D N
local notation "π₀" => linkHaar4D G N
local notation "W" => wilsonBoltzmann4D χ

def held (β : ℝ) (u : L → Option G) (f : Ω → ℝ) :=
  average β 0 (fun _ ↦ 0) u f

theorem held_eq (β : ℝ) (u : L → Option G) (f : Ω → ℝ) :
    held β u f = parent β u f / parent β u (fun _ ↦ 1) := by
  have h : PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) 0 = fun _ ↦ 1 := by
    funext U; simp [PinnedHeadTest4D.tilt]
  simp only [held,average,meanAt,h,one_mul]

theorem held_empty (β : ℝ) (f : Ω → ℝ) :
    held β (fun _ ↦ none) f = ymExpect4D G χ β N f := by
  rw [held_eq]
  simp only [parent,Option.getD_none,mul_one,ymExpect4D,wilsonPartition4D]

theorem parent_form (β : ℝ) (u : L → Option G) (f : Ω → ℝ) :
    parent β u f = ∫ U, W β (fill u U) * f (fill u U) ∂π₀ := rfl

theorem parent_integrable (β : ℝ) (u : L → Option G) {f : Ω → ℝ} (hf : Continuous f) :
    Integrable (fun U ↦ W β (fill u U) * f (fill u U)) π₀ :=
  integrable_cont (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul
    hf).comp (pin_field u))

theorem parent_one (β : ℝ) (u : L → Option G) :
    0 < parent β u (fun _ ↦ 1) := by
  have h := denominator_pos β 0 (continuous_const (y := (0 : ℝ))) u
  convert h using 2
  funext U; simp [PinnedHeadTest4D.tilt]

theorem parent_mono (β : ℝ) (u : L → Option G) {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ U, f (fill u U) ≤ g (fill u U)) :
    parent β u f ≤ parent β u g := by
  refine integral_mono (parent_integrable β u hf) (parent_integrable β u hg) fun U ↦ ?_
  exact mul_le_mul_of_nonneg_left (h U) (wilsonBoltzmann4D_pos _ _ _).le

theorem parent_linear (β : ℝ) (u : L → Option G) {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) (a b : ℝ) :
    parent β u (fun V ↦ a * f V + b * g V) = a * parent β u f + b * parent β u g := by
  rw [parent_form,parent_form,parent_form,← integral_const_mul,← integral_const_mul,
    ← integral_add ((parent_integrable β u hf).const_mul a)
      ((parent_integrable β u hg).const_mul b)]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  dsimp only
  ring

/-- Endpoint comparison, including both normalizers. -/
theorem tilt_mean_ge (β : ℝ) (u : L → Option G) {Y S : Ω → ℝ}
    (hy : Continuous Y) (hs : Continuous S)
    (hz : parent β u (PinnedHeadTest4D.tilt Y 1) = parent β u (PinnedHeadTest4D.tilt S 1)) :
    held β u S ≤ average β 1 Y u Y := by
  let a := held β u S
  let T := PinnedHeadTest4D.tilt Y 1
  have ht : Continuous T := tilt_cont _ hy
  have hp := parent_one β u
  have ha : a * parent β u (fun _ ↦ 1) = parent β u S := by
    rw [show a = _ from held_eq β u S,div_mul_cancel₀ _ hp.ne']
  have he (x : ℝ) :
      Real.exp a * x + Real.exp a * (1-a) * 1 ≤ Real.exp (1*x) := by
    have ht' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-a)) (Real.exp_pos a).le
    rw [← Real.exp_add,show a + (x-a) = x by ring] at ht'
    rw [one_mul]
    linarith only [ht']
  have hl : Real.exp a * parent β u (fun _ ↦ 1) ≤ parent β u T := by
    change _ ≤ parent β u (PinnedHeadTest4D.tilt Y 1)
    rw [hz]
    have h := parent_mono β u
      ((continuous_const.mul hs).add (continuous_const.mul continuous_const))
      (tilt_cont 1 hs)
      (f := fun V ↦ Real.exp a * S V + (Real.exp a * (1-a)) * 1)
      (fun V ↦ he (S (fill u V)))
    rw [parent_linear β u hs continuous_const] at h
    have ha₁ := congrArg (Real.exp a * ·) ha
    linarith only [h,ha₁]
  have hl' : parent β u (fun V ↦ (1 + a) * T V + (-Real.exp a) * 1) ≤
      parent β u (fun V ↦ T V * Y V) := by
    refine parent_mono β u ((continuous_const.mul ht).add (continuous_const.mul continuous_const))
      (ht.mul hy) fun U ↦ ?_
    let y := Y (fill u U)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,show y + (a-y) = a by ring] at h
    simp only [T,PinnedHeadTest4D.tilt,one_mul]
    change (1 + a) * Real.exp y + -Real.exp a * 1 ≤ Real.exp y * y
    linarith
  rw [parent_linear β u ht continuous_const] at hl'
  change a ≤ parent β u (fun V ↦ T V * Y V) / parent β u T
  rw [le_div_iff₀ (show 0 < parent β u T from denominator_pos β 1 hy u)]
  linarith only [hl,hl']

def turnPins (u : L → Option G) (g : Λ → G) (l : L) :=
  (u l).map (acts g l)

omit [NeZero M] in
theorem turn_fill (u : L → Option G) (g : Λ → G) (U : Ω) :
    fill (turnPins u g) (gaugeTransform4D g U) = gaugeTransform4D g (fill u U) := by
  funext l
  cases h : u l <;> simp [fill,turnPins,gaugeTransform4D,acts,h]

theorem turn_partition (β : ℝ) (u : L → Option G) (g : Λ → G) {S : Ω → ℝ}
    (hi : unchanged S) (hf : ∀ W₀, S (fill u W₀) = S W₀) :
    parent β u (PinnedHeadTest4D.tilt (mixed β S u (turnPins u g)) 1) =
      parent β u (PinnedHeadTest4D.tilt S 1) := by
  let v := turnPins u g
  have hv (U : Ω) : fill v (fill u U) = fill v U := by
    funext l
    cases h : u l <;> simp [fill,v,turnPins,h]
  have hu (U : Ω) : fill u (fill u U) = fill u U := by
    funext l
    cases h : u l <;> simp [fill,h]
  let T := fun U ↦ W β (fill v U) * Real.exp (S U)
  have hp : parent β u (PinnedHeadTest4D.tilt (mixed β S u v) 1) = ∫ U, T U ∂π₀ := by
    refine integral_congr_ae (.of_forall fun U ↦ ?_)
    change W β (fill u U) * Real.exp (1 * mixed β S u v (fill u U)) = T U
    rw [one_mul,mixed,boundaryLog,boundaryLog,hv,hu,hf,Real.exp_sub,Real.exp_add,
      Real.exp_log (wilsonBoltzmann4D_pos _ _ _),Real.exp_log (wilsonBoltzmann4D_pos _ _ _)]
    unfold T
    have hx := (wilsonBoltzmann4D_pos χ β (fill u U)).ne'
    field_simp
  change parent β u (PinnedHeadTest4D.tilt (mixed β S u v) 1) = _
  rw [hp, parent_form]
  set me := (gaugeHomeomorph4D G g).toMeasurableEquiv
  have hmp : MeasurePreserving me π₀ π₀ := measurePreserving_gaugeTransform4D G g
  conv_lhs => rw [← hmp.map_eq,me.measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  change W β (fill (turnPins u g) (gaugeTransform4D g U)) * Real.exp (S (gaugeTransform4D g U)) =
    W β (fill u U) * Real.exp (1 * S (fill u U))
  rw [turn_fill,wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj G su2FundRep),hi,hf,one_mul]

/-- Sum of the six actual incident characters, counting each positive face once. -/
def hit (e : L) (U : Ω) :=
  ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
    χ (plaquetteHolonomy4D U p)

theorem hit_cont (e : L) : Continuous (hit e) :=
  continuous_finsetSum _ fun p _ ↦
    (continuous_charPlaq G su2FundRep).comp (continuous_plaquetteHolonomy4D G p)

theorem hit_sum (hM : 2 ≤ M) (U : Ω) :
    ∑ e, hit e U = 4 * Klitys.plaqSum χ U := by
  simp only [hit,Finset.sum_filter]
  rw [Finset.sum_comm,Klitys.plaqSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun l : L ↦ l ∈ plaqBoundary p) = plaqBoundary p := by
    ext l; simp
  rw [he,sum_plaqBoundary (fun i ↦ show 2 ≤ N i from hM)]

theorem hit_change (hM : 2 ≤ M) (e : L) (U : Ω) :
    Klitys.plaqSum χ (Function.update U e (U e * su2NegOne)) - Klitys.plaqSum χ U =
      -2 * hit e U := by
  obtain ⟨r,w,_,_,_,h⟩ := star_value hM e U
  have hn := h (U e * su2NegOne)
  rw [← mul_assoc,Subgroup.mem_center_iff.mp su2NegOne_mem_center (w * U e),
    charPlaq_negOne_mul] at hn
  have hu := h (U e)
  have hf := plaqSum_update_eq χ U e (U e)
  rw [Function.update_eq_self] at hf
  rw [plaqSum_update_eq,hf,hn,hu]
  unfold Aperanton.Su2OneLinkSharpRow4D.stapleEnergy at hu
  rw [Function.update_eq_self] at hu
  unfold hit
  rw [hu]
  ring

theorem strong_link :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∃ e : Link4D (cube4 m), 6 ≤ held β (fun _ ↦ none) (hit e) := by
  have hc := continuous_charPlaq G su2FundRep
  have hx (g) : χ g ≤ χ 1 := by
    rw [charPlaq_one]
    exact (le_abs_self _).trans (su2_abs_charPlaq_le_two g)
  obtain ⟨β₀,h₀,h⟩ := plaquette_floor_uniform hc hx zero_lt_one
  refine ⟨β₀,h₀,?_⟩
  intro β hb m hm hM
  have hf := h β hb (cube4 m)
  rw [charPlaq_one] at hf
  let F := fun l : Link4D (cube4 m) ↦ ymExpect4D G χ β (cube4 m) (hit l)
  have eq : ∑ l, F l = 4 * ymExpect4D G χ β (cube4 m) (Klitys.plaqSum χ) := by
    have hi (l : Link4D (cube4 m)) (_ : l ∈ Finset.univ) :
        Integrable (fun U ↦ W β U * hit l U) (linkHaar4D G (cube4 m)) :=
      integrable_cont ((continuous_wilsonBoltzmann4D G hc β).mul (hit_cont l))
    unfold F ymExpect4D
    rw [← Finset.sum_div, ← integral_finsetSum _ hi, ← mul_div_assoc, ← integral_const_mul]
    apply congrArg (· / wilsonPartition4D G χ β (cube4 m))
    refine integral_congr_ae (.of_forall fun U ↦ ?_)
    simp only [← Finset.mul_sum,hit_sum hM]
    ring
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨l,?_⟩
  rw [held_empty]
  change 6 ≤ F l
  have ht : ∑ e, F e ≤ ∑ _e : Link4D (cube4 m), F l := Finset.sum_le_sum hl
  rw [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,card_link4D] at ht
  rw [card_plaquette4D] at hf
  push_cast at hf ht
  have hp : 0 < (∏ i, ((cube4 m i : ℕ) : ℝ)) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hf,ht]

/-- Choosing a held exterior by the tower identity, with no added observation. -/
theorem strong_record (β : ℝ) (e : L) (A : Finset L)
    (he : 6 ≤ held β (fun _ ↦ none) (hit e)) :
    ∃ U : Ω, 6 ≤ held β (fasten A (fun _ ↦ none) U) (hit e) := by
  let u : L → Option G := fun _ ↦ none
  let f := redraw β 0 (fun _ ↦ 0) A u (hit e)
  have hc : Continuous f := redraw_cont β 0 continuous_const (hit_cont e) A u
  obtain ⟨V,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have ht : held β u (hit e) = held β u f := by
    simpa only [Set.indicator_univ,held,f] using
      redraw_mask β 0 (Y := fun _ ↦ 0) continuous_const (hit_cont e)
        A u u (fun _ _ ↦ rfl) MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
  refine ⟨V,he.trans (ht.le.trans ?_)⟩
  change held β u f ≤ f V
  rw [held_eq,div_le_iff₀ (parent_one β u)]
  refine (parent_mono β u hc (continuous_const (y := f V)) (fun U ↦
    hm (Set.mem_univ (fill u U)))).trans_eq ?_
  rw [parent_form,parent_form,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  dsimp only
  ring

def ahead (r : ℕ) (e : L) : Λ :=
  Function.update e.1 e.2 (e.1 e.2 + ((r+1 : ℕ) : ZMod (N e.2)))

def tip (e : L) := shiftSite4D e.1 e.2

def phase (e : L) (x : Λ) : G := if x = tip e then su2NegOne else 1

omit [NeZero M] in
theorem cut_geometry (e : L) {r : ℕ} (hr : 1 ≤ r) (hm : 2 * (r + 1) < M) :
    r < torusInfDist M (ahead r e) e.1 ∧
    torusInfDist M (ahead r e) (tip e) ≤ r ∧
    ∀ l : L, shiftSite4D l.1 l.2 = tip e → l ≠ e →
      torusInfDist M (ahead r e) l.1 ≤ r := by
  have step (i : Fin 4) :
      torusCoordDist M (tip e i) (ahead r e i) ≤ r := by
    by_cases hi : i = e.2
    · subst i
      simp only [tip,ahead,shiftSite4D,Function.update_self]
      let y : ZMod M := e.1 e.2
      change torusCoordDist M (y+1) (y + ((r+1:ℕ):ZMod M)) ≤ r
      rw [show y + ((r+1:ℕ):ZMod M) = y + 1 + r by push_cast; ring,
        coord_add _ (by omega : 2*r < M)]
    simp only [tip,ahead,shiftSite4D,Function.update_of_ne hi]
    exact (show ∀ y : ZMod M, torusCoordDist M y y ≤ r by
      intro y; simp [torusCoordDist]) _
  refine ⟨?_,?_,?_⟩
  · rw [torusInfDist_symm]
    have h := Finset.le_sup (f := fun i ↦ torusCoordDist M (e.1 i) (ahead r e i))
      (Finset.mem_univ e.2)
    rw [show ahead r e e.2 = e.1 e.2 + ((r+1 : ℕ) : ZMod (N e.2)) by
      simp [ahead]] at h
    have hh := coord_add (M := M) (e.1 e.2) hm
    exact Nat.lt_of_succ_le (le_trans hh.ge h)
  · rw [torusInfDist_symm]
    exact Finset.sup_le fun i _ ↦ step i
  intro l hl hn
  have hd : l.2 ≠ e.2 := by
    intro he
    apply hn
    refine Prod.ext ?_ he
    rw [he] at hl
    funext i
    have ht := congrFun hl i
    by_cases hi : i = e.2
    · subst i
      simp only [tip,shiftSite4D,Function.update_self] at ht
      exact add_right_cancel ht
    simpa [tip,shiftSite4D,hi] using ht
  rw [torusInfDist_symm]
  refine Finset.sup_le fun i _ ↦ ?_
  by_cases hi : i = l.2
  · subst i
    have ht := congrFun hl l.2
    simp only [tip,shiftSite4D,Function.update_self,Function.update_of_ne hd] at ht
    rw [show ahead r e l.2 = e.1 l.2 by simp [ahead,hd], ← ht]
    have hg := coord_add (M := M) (l.1 l.2) (by omega : 2*1 < M)
    simp only [Nat.cast_one] at hg
    exact hg.le.trans hr
  have ht := congrFun hl i
  simp only [shiftSite4D,Function.update_of_ne hi] at ht
  rw [ht]
  exact step i

omit [NeZero M] in
theorem twist (e : L) {r : ℕ} (hr : 1 ≤ r) (hm : 2 * (r + 1) < M)
    (u : L → Option G) (hu : throughRadius (ahead r e) r u) :
    throughRadius (ahead r e) r (turnPins u (phase e)) ∧
    ∀ V, fill (turnPins u (phase e)) (fill u V) =
      Function.update (fill u V) e (fill u V e * su2NegOne) := by
  obtain ⟨ho,hi,hf⟩ := cut_geometry e hr hm
  constructor
  · intro l
    rw [← hu l]
    cases h : u l <;> simp [turnPins,h]
  intro V
  funext l
  by_cases hl : l = e
  · subst l
    have hn : e.1 ≠ tip e := by intro h; rw [h] at ho; omega
    have hp : u e ≠ none := fun h ↦ ho.not_ge ((hu e).mp h)
    obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hp
    have hneg : su2NegOne⁻¹ = su2NegOne :=
      (inv_eq_of_mul_eq_one_right su2NegOne_mul_self)
    have hx : phase e e.1 = 1 := ite_eq_right hn
    have hz : phase e (shiftSite4D e.1 e.2) = su2NegOne := ite_eq_left rfl
    simp [fill,turnPins,acts,hg,hx,hz,hneg]
  rw [Function.update_of_ne hl]
  cases h : u l with
  | none => simp [fill,turnPins,h]
  | some a =>
    have hn : ¬torusInfDist M (ahead r e) l.1 ≤ r := by
      intro hx
      have := (hu l).mpr hx
      rw [h] at this
      contradiction
    have ha : l.1 ≠ tip e := fun hg ↦ hn (hg.symm ▸ hi)
    have hb : shiftSite4D l.1 l.2 ≠ tip e := fun hg ↦ hn (hf l hg hl)
    simp [fill,turnPins,acts,h,phase,ha,hb]

theorem turn_price (β : ℝ) (hβ : 0 ≤ β) (e : L) {r : ℕ} (hr : 1 ≤ r)
    (hm : 2 * (r + 1) < M) (u : L → Option G) (hu : throughRadius (ahead r e) r u)
    (hsix : 6 ≤ held β u (hit e)) {S : Ω → ℝ}
    (hs : Continuous S) (hi : unchanged S) (hf : ∀ V, S (fill u V) = S V) :
    let Y := mixed β S u (turnPins u (phase e))
    12 * β ≤ ∫ t in (0 : ℝ)..1, remaining β t Y u := by
  intro Y
  have hc : Continuous Y := mixed_cont β hs _ _
  have he : held β u Y = held β u S + (-2*β) * held β u (hit e) := by
    have hp : parent β u Y =
        parent β u (fun V ↦ 1 * S V + (-2*β) * hit e V) := by
      refine integral_congr_ae (.of_forall fun V ↦ congrArg (W β (fill u V) * ·) ?_)
      change Y (fill u V) = 1 * S (fill u V) + (-2*β)*hit e (fill u V)
      have hh : fill u (fill u V) = fill u V := by
        funext l
        cases h : u l <;> simp [fill,h]
      have hw := hit_change (by omega : 2 ≤ M) e (fill u V)
      unfold Y mixed boundaryLog
      rw [(twist e hr hm u hu).2,hh,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
        Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,Real.log_exp,Real.log_exp]
      linarith only [congrArg (β * ·) hw]
    rw [held_eq,held_eq,held_eq,hp,parent_linear β u hs (hit_cont e)]
    ring
  have hz : average β 0 Y u Y = held β u Y := by
    unfold held average
    have h : PinnedHeadTest4D.tilt Y 0 = PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) 0 := by
      funext U; simp [PinnedHeadTest4D.tilt]
    rw [h]
  have h₁ := tilt_mean_ge β u hc hs (turn_partition β u (phase e) hi hf)
  have hj := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) hj,hz,he]
  linarith only [h₁,mul_le_mul_of_nonneg_left hsix hβ]

/-- The same two held fields work for both head types, both signs
and every scale factor. Here the statistic is the actual one-origin
sum rather than an extra observation inside the separating layer. -/
theorem single_origin_lower :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ (M : ℕ) [NeZero M] (R : ℕ),
    16 ≤ R → 2*(4*R/5+1) < M →
    ∃ (z : Site4D (cube4 M)) (u v : Link4D (cube4 M) → Option G),
      throughRadius z (4*R/5) u ∧ throughRadius z (4*R/5) v ∧
      ∀ (c : Bool → ℝ) (b σ : Bool),
      let Y := HeldOriginWilson4D.origin β R c b σ z u v
      12*β ≤ ∫ s in (0 : ℝ)..1, remaining β (1-s) Y u := by
  obtain ⟨β₀,hβ₀,hβ⟩ := strong_link
  refine ⟨β₀,hβ₀,?_⟩
  intro β hb M _ R hR hm
  obtain ⟨e,he⟩ := hβ β hb M (by omega)
  let r := 4*R/5
  let z := ahead r e
  let A := Finset.univ.filter (fun l : Link4D (cube4 M) ↦ r < torusInfDist M z l.1)
  obtain ⟨V,hV⟩ := strong_record β e A he
  let u := fasten A (fun _ ↦ none) V
  have hu : throughRadius z r u := by
    intro l
    by_cases hl : torusInfDist M z l.1 ≤ r
    · simp [hl,u,fasten,A,not_lt.mpr hl]
    simp [hl,u,fasten,A,lt_of_not_ge hl]
  have hr : 1 ≤ r := by unfold r; omega
  refine ⟨z,u,turnPins u (phase e),hu,(twist e hr hm u hu).1,?_⟩
  intro c b σ Y
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ remaining β t Y u),
    sub_self,sub_zero]
  apply turn_price β (hβ₀.le.trans hb) e hr hm u hu hV
    (source_cont β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ z))
    (full_source_invariant _ _ _ _ _ _)
  intro U
  apply filled_read
  intro l h _
  have hh := mt (hu l).mpr h
  unfold r at hh
  omega

open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
  (twoLoopSpacing twoLoopTorusSide twoLoopBetaSchedule twoLoopBetaSchedule_pos_and_tendsto_atTop)
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)

theorem physical_start {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ} [NeZero M₁]
    {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (H : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    ∃ (z : Site4D (cube4 M₂)) (u v : Link4D (cube4 M₂) → Option G),
      throughRadius z (4*R/5) u ∧ throughRadius z (4*R/5) v ∧
      ∀ (c : Bool → ℝ) (b σ : Bool),
      let Y := HeldOriginWilson4D.origin β R c b σ z u v
      H < ∫ s in (0 : ℝ)..1, remaining β (1-s) Y u := by
  let K' := fun m ↦ K m - 3
  have hk' : Tendsto K' atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [hK.eventually (eventually_ge_atTop (n + 3))] with m hm
    unfold K'
    omega
  obtain ⟨β₀,_,hw⟩ := single_origin_lower
  have ht := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hk',
    hK.eventually (eventually_ge_atTop 3), eventually_ge_atTop 32,
    ht.eventually (eventually_ge_atTop β₀),
    ht.eventually (eventually_gt_atTop (H/12))] with m h h₃ h₀ hβ hH
  intro R β M₂
  have hr : m + R/2 ≤ R+2 := h.2.1
  have hi : R/2 < twoLoopTorusSide M₁ K' m := h.2.2.1
  have he : M₂ = 8 * twoLoopTorusSide M₁ K' m := by
    change twoLoopTorusSide M₁ K m = _
    unfold twoLoopTorusSide
    rw [show K m = K' m + 3 from (Nat.sub_add_cancel h₃).symm,pow_add]
    ring
  obtain ⟨z,u,v,hu,hv,hp⟩ := hw β hβ M₂ R (by omega) (by omega)
  refine ⟨z,u,v,hu,hv,fun c b σ ↦ ?_⟩
  intro Y
  exact lt_of_lt_of_le (by change H/12 < β at hH; linarith : H < 12*β) (hp c b σ)

end
end Aperanton.WilsonStartingVariance4D
