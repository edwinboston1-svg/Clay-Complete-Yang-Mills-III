import Aperanton.TheFifthWilsonWallAfterAShrinkingInitialTiltForBothSignedElectricHeads4D

/-!
# Removing the transmitted boundary score at surface cost

The observation can first be enlarged to all outer links. At this record
the two fixed assignments shift the inner tilt by a constant. The inner
mean then reads one shell. Its centering and the integral of its square
still use the original mixed law. Only the signed cross term and the
boundary square together yield the endpoint estimate.
-/

namespace Aperanton.WilsonInnerRecord4D
open Aperanton.CornerResponseWilson4D (center_redraw)
open Aperanton.WilsonLateTilt4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle)
open Aperanton.CollarSurfaceDQDZZeroBlowup4D (plaqDistShell_surface_card_le_cubic)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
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


def shell (x : Λ) (k : ℕ) :=
  Finset.univ.filter (fun l : L ↦ torusInfDist M x l.1 = k)

def outer (x : Λ) (k : ℕ) :=
  Finset.univ.filter (fun l : L ↦ k ≤ torusInfDist M x l.1)

theorem outer_screen (x : Λ) (k : ℕ) :
    screened (outer x (k+1)) (outer x k) ∧
    outer x k \ outer x (k+1) = shell x k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_succ_le (Finset.mem_filter.mp hl).2⟩
  · rintro p ⟨l,hl,hl'⟩ e he
    have ha := (Finset.mem_filter.mp hl').2
    have hb := face_dist p he hl
    have h := torusInfDist_triangle x e.1 l.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  ext l
  simp only [Finset.mem_sdiff,outer,shell,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem inside_rim (x : Λ) (R d : ℕ) :
    rim x R d ⊆ outer x (3*R/5-d) := by
  intro l hl
  have h := (rim_mem x R d l).mp hl
  unfold radius Nat.dist at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

def edge (β : ℝ) (u v : L → Option G) := mixed β (fun _ ↦ 0) u v

theorem edge_cont (β : ℝ) (u v : L → Option G) :
    Continuous (edge β u v) := mixed_cont β continuous_const u v

theorem mix (β : ℝ) (S : Ω → ℝ) (u v : L → Option G) (U : Ω) :
    mixed β S u v U = S U + edge β u v U := by unfold edge mixed; ring

set_option maxHeartbeats 600000 in
-- Compare the two fillings on each of the four ordered plaquette links.
/-- A crossing plaquette cannot touch a base strictly inside k. The
argument uses the periodic distance on the four ordered link bases. -/
theorem edge_fixed (β : ℝ) {x : Λ} {k r : ℕ} (hk : k ≤ r) {u v : L → Option G}
    (hu : throughRadius x r u) (hv : throughRadius x r v) (V W : Ω) :
    edge β u v (fill (fasten (outer x k) u V) W) = edge β u v V := by
  let U := fill (fasten (outer x k) u V) W
  unfold edge
  rw [face_sum,face_sum]
  simp only [zero_add]
  apply congrArg (fun z : ℝ ↦ β*z)
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∀ l ∈ plaqBoundary p, l ∈ outer x k
  · have he (w : L → Option G) :
        plaquetteHolonomy4D (fill w U) p = plaquetteHolonomy4D (fill w V) p := by
      exact face_local _ _ _ (fun l hl ↦ by simp [U,fill,fasten,h l hl])
    change edgeTerm u v U p = _
    rw [edgeTerm,edgeTerm,he,he]
  push Not at h
  obtain ⟨l,hl,hl'⟩ := h
  have hh : torusInfDist M x l.1 < k := by simpa [outer] using hl'
  have he (Z : Ω) : plaquetteHolonomy4D (fill v Z) p = plaquetteHolonomy4D (fill u Z) p := by
    apply face_local
    intro e he
    have h₁ := face_dist p hl he
    have h₂ := torusInfDist_triangle x l.1 e.1
    have h₃ : torusInfDist M x e.1 ≤ r := by omega
    simp [fill,(hu e).mpr h₃,(hv e).mpr h₃]
  simp only [edgeTerm,he,sub_self]

theorem edge_range (β : ℝ) {x : Λ} {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M)
    {u v : L → Option G} (hu : throughRadius x (4 * R / 5) u)
    (hv : throughRadius x (4 * R / 5) v) (U V : Ω) :
    |edge β u v U - edge β u v V| ≤ 20736 * |β| * (R:ℝ)^3 := by
  have he := mixed_range β hR (fun _ ↦ 0) (fun _ : Fin 0 ↦ false)
    (fun _ ↦ false) (fun _ ↦ x) (outer_cover hu hv) U V
  simp only [countPrice,Finset.univ_eq_empty,Finset.sum_empty,zero_add] at he
  refine he.trans ?_
  have hs (r : ℕ) (hl : 1 ≤ r) (hu' : r ≤ R) : (skin x r).card ≤ 1296 * R^3 := by
    refine (plaqDistShell_surface_card_le_cubic.2.2.1 (fun _ : Fin 1 ↦ x) hl).trans ?_
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' _)
  have hp : (skin x (4*R/5) ∪ skin x (4*R/5+1)).card ≤ 2592 * R^3 := by
    refine (Finset.card_union_le _ _).trans ?_
    have := hs (4*R/5) (by omega) (by omega)
    have := hs (4*R/5+1) (by omega) (by omega)
    omega
  have hp' : ((skin x (4*R/5) ∪ skin x (4*R/5+1)).card : ℝ) ≤ 2592 * (R:ℝ)^3 :=
    by exact_mod_cast hp
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp' (by norm_num : (0:ℝ) ≤ 8)) (abs_nonneg β)).trans_eq ?_
  ring

def localHead (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) :=
  source β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x)

theorem head_cont (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) :
    Continuous (localHead β R c b σ x) := source_cont _ _ _ _ _ _

theorem head_shield (β t : ℝ) {R k : ℕ} (hk : R / 2 + 2 ≤ k)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) (u : L → Option G) :
    let S := localHead β R c b σ x
    redraw β t S (outer x k) u S = redraw β t S (shell x k) u S := by
  intro S
  obtain ⟨hs,he⟩ := outer_screen x k
  rw [← he]
  symm
  refine wall_thin β t (head_cont β R c b σ x) (head_cont β R c b σ x) hs u ?_
  intro U V h
  have hh : S U = S V := by
    apply outside_fixed (· ∈ outer x (k+1)) _ U V h
    intro l hl
    have h₀ := (Finset.mem_filter.mp hl).2
    exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) l
      (fun _ ↦ show R / 2 + 2 < torusInfDist M x l.1 by omega)).2
  exact ⟨hh,hh⟩

/-- The inner conditional mean has its own conditional denominator.
Its centre is the expectation of the head in the mixed experiment. -/
def core (β t : ℝ) (S : Ω → ℝ) (u v : L → Option G) (T : Finset L) (V : Ω) :=
  redraw β t S T u S V - average β t (mixed β S u v) u S

theorem core_cont (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (u v : L → Option G) (T : Finset L) :
    Continuous (core β t S u v T) :=
  (redraw_cont β t hc hc T u).sub continuous_const

theorem center_sum (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u v : L → Option G) :
    let Y := mixed β S u v
    average β t Y u Y = average β t Y u S + average β t Y u (edge β u v) := by
  intro Y
  have h : Y = fun V ↦ S V + edge β u v V := funext (mix β S u v)
  exact (congrArg (average β t Y u) h).trans
    (expectation_add β t (mixed_cont β hc u v) u hc (edge_cont β u v))

theorem at_record (β t : ℝ) {R k : ℕ} (hk : R / 2 + 2 ≤ k) (hk' : k ≤ 4 * R / 5)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) (V : Ω) :
    let Y := origin β R c b σ x u v
    let S := localHead β R c b σ x
    wallSignal β t Y u (outer x k) V =
      core β t S u v (shell x k) V + (edge β u v V - average β t Y u (edge β u v)) := by
  intro Y S
  have hc : Continuous S := head_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hc u v
  have h : shiftOn (fasten (outer x k) u V) Y S (edge β u v V) := by
    intro W
    change mixed β S u v _ = _
    rw [mix,edge_fixed β hk' hu hv]
  have hh := congrFun (head_shield β t hk c b σ x u) V
  change average β t S (fasten (outer x k) u V) S =
    redraw β t S (shell x k) u S V at hh
  rw [center_redraw β t hy,h.center β t hc,hh]
  have hm : average β t Y u Y =
      average β t Y u S + average β t Y u (edge β u v) := center_sum β t hc u v
  rw [hm]
  unfold core
  change _ = redraw β t S (shell x k) u S V - average β t Y u S + _
  ring

def innerEnergy (β t : ℝ) (S : Ω → ℝ) (u v : L → Option G) (T : Finset L) :=
  average β t (mixed β S u v) u (fun V ↦ core β t S u v T V ^ 2)

theorem square_pos (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) :
    0 ≤ average β t Y u (fun V ↦ f V ^ 2) := by
  have h := ordered_mean β t hc u (f := fun _ ↦ 0) (g := fun V ↦ f V ^ 2)
    continuous_const (hf.pow 2) (fun _ ↦ sq_nonneg _)
  rw [mean_on_fiber β t hc u _ 0 (fun _ ↦ rfl)] at h
  exact h

theorem signed_squares (β t : ℝ) {Y B C : Ω → ℝ} (hc : Continuous Y)
    (hb : Continuous B) (hC : Continuous C) (u : L → Option G) (A : Finset L)
    (fixed : ∀ V W, B (fill (fasten A u V) W) = B V)
    (hs : ∀ V, wallSignal β t Y u A V = C V + (B V - average β t Y u B)) :
    let b := average β t Y u B
    wallEnergy β t Y u A + average β t Y u (fun U ↦ (B U - b)^2) =
      average β t Y u (fun U ↦ C U ^ 2) + 2 * covPath β Y u Set.univ B t := by
  intro b
  let X := wallSignal β t Y u A
  let Z := fun V ↦ B V - b
  have hx : Continuous X := wallSignal_cont β t hc u _
  have hz : Continuous Z := hb.sub continuous_const
  have hk : average β t Y u (fun V ↦ Z V * X V) = covPath β Y u Set.univ B t := by
    have h : (fun V ↦ Z V * X V) = fun V ↦ 1 * (B V * X V) + (-b)*X V := by
      funext V
      unfold Z
      ring
    rw [h,mean_linear β t hc u (f := fun V ↦ B V * X V) (hb.mul hx) hx,
      wall_test β t hc hb u A fixed]
    have h₀ : average β t Y u X = 0 := signal_zero β t hc u _
    rw [h₀,mul_zero,add_zero,one_mul]
  have he : (fun U ↦ X U ^ 2 + Z U ^ 2) =
      fun U ↦ 1 * (C U ^ 2) + 2 * (Z U * X U) := by
    funext U
    have h : X U = C U + Z U := hs U
    rw [h]
    ring
  change average β t Y u (fun U ↦ X U ^ 2) + average β t Y u (fun U ↦ Z U ^ 2) = _
  erw [← expectation_add β t hc u (hx.pow 2) (hz.pow 2),he,
    mean_linear β t hc u (f := fun V ↦ C V ^ 2) (hC.pow 2) (hz.mul hx),hk,one_mul]

theorem inner_bound (β t : ℝ) {R d : ℕ} (hr : 128 ≤ R) (hd : d ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let S := localHead β R c b σ x
    let k := 3 * R / 5 - d
    wallEnergy β t Y u (rim x R d) ≤ innerEnergy β t S u v (shell x k)
      + 2 * covPath β Y u Set.univ (edge β u v) t := by
  intro Y S k
  have hk : R/2+2 ≤ k := by unfold k; omega
  have hk' : k ≤ 4*R/5 := by unfold k; omega
  have hc : Continuous S := head_cont _ _ _ _ _ _
  have hy : Continuous Y := mixed_cont β hc u v
  have hb := edge_cont β u v
  have he := signed_squares β t hy hb (core_cont β t hc u v (shell x k)) u (outer x k)
    (edge_fixed β hk' hu hv) (at_record β t hk hk' c b σ x hu hv)
  have h₁ := square_pos β t hy u (f := fun V ↦ edge β u v V - average β t Y u (edge β u v))
    (hb.sub continuous_const)
  have h₂ := square_pos β t hy u
    (f := fun V ↦ wallSignal β t Y u (outer x k) V - wallSignal β t Y u (rim x R d) V)
    ((wallSignal_cont β t hy u _).sub (wallSignal_cont β t hy u _))
  have h₃ := loss β t hy u (inside_rim x R d)
  change _ ≤ average β t Y u (fun V ↦ core β t S u v (shell x k) V ^ 2) + _
  apply le_trans (b := wallEnergy β t Y u (outer x k))
  · exact sub_nonneg.mp (h₂.trans_eq h₃)
  exact (le_add_of_nonneg_right h₁).trans_eq he

set_option maxHeartbeats 800000 in
-- Two nested parameter integrals have different tilts and normalizers.
theorem inner_integrable (β : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u v : L → Option G)
    (B : Finset L) :
    IntervalIntegrable (fun t ↦ innerEnergy β t S u v B) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  let I := Set.Icc (0:ℝ) 1
  let Y := mixed β S u v
  have hy : Continuous Y := mixed_cont β hc u v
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
  have hf : Continuous (fun z : I × Ω ↦ redraw β z.1 S B u S z.2) :=
    integrate_parameter β hc htc (h := fun z ↦ fasten B u z.2) hpin
      (f := fun _ ↦ S) (hc.comp continuous_snd)
  have hm : Continuous (fun z : I × Ω ↦ average β z.1 Y u S) :=
    fixed_parameter β hy htc u (f := fun _ ↦ S) (hc.comp continuous_snd)
  have hh : Continuous (fun z : I × Ω ↦ core β z.1 S u v B z.2 ^ 2) :=
    (hf.sub hm).pow 2
  exact fixed_parameter β hy (t := fun t : I ↦ (t:ℝ)) continuous_subtype_val u
    (f := fun t V ↦ core β (t:ℝ) S u v B V ^ 2) hh

theorem integrated_cross (β : ℝ) {Y B : Ω → ℝ} (hc : Continuous Y) (hb : Continuous B)
    (u : L → Option G) {a b H : ℝ} (ho : ∀ U V, |B U - B V| ≤ H) :
    (∫ t in a..b, covPath β Y u Set.univ B t) ≤ H := by
  have hi := (cov_cont β u hc hb MeasurableSet.univ).intervalIntegrable
    (μ := MeasureTheory.volume) a b
  have hd (t : ℝ) : HasDerivAt (fun s ↦ average β s Y u B) (covPath β Y u Set.univ B t) t := by
    simpa only [Set.indicator_univ] using average_deriv β u hc hb MeasurableSet.univ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi]
  obtain ⟨U,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hb.continuousOn
  obtain ⟨V,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hb.continuousOn
  have h₁ := ordered_mean β b hc u hb (g := fun _ ↦ B U) continuous_const
    (fun W ↦ hu (Set.mem_univ W))
  have h₂ := ordered_mean β a hc u (f := fun _ ↦ B V) continuous_const hb
    (fun W ↦ hv (Set.mem_univ W))
  rw [mean_on_fiber β b hc u (fun _ ↦ B U) (B U) (fun _ ↦ rfl)] at h₁
  rw [mean_on_fiber β a hc u (fun _ ↦ B V) (B V) (fun _ ↦ rfl)] at h₂
  exact (sub_le_sub h₁ h₂).trans (abs_le.mp (ho U V)).2

def innerCost (β a : ℝ) (R d : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    (u v : L → Option G) :=
  ∫ t in (0:ℝ)..a,
    innerEnergy β t (localHead β R c b σ x) u v (shell x (3*R/5-d))

theorem integrated_wall (β : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {R d : ℕ}
    (hr : 128 ≤ R) (hR : R / 2 < M) (hd : d ≤ R / 32) (c : Bool → ℝ) (b σ : Bool)
    (x : Λ) {u v : L → Option G} (hu : throughRadius x (4 * R / 5) u)
    (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    (∫ t in (0:ℝ)..a, wallEnergy β t Y u (rim x R d)) ≤
      innerCost β a R d c b σ x u v + 41472 * |β| * (R:ℝ)^3 := by
  intro Y
  let S := localHead β R c b σ x
  have hs : Continuous S := head_cont _ _ _ _ _ _
  have hc : Continuous Y := mixed_cont β hs u v
  have ho := one_range β hr hR c b σ x hu hv
  let F := fun t ↦ wallEnergy β t Y u (rim x R d)
  have hv₀ := rim_order hr x hu hd
  have hi : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    have h₁ : F = fun t ↦
        runCost β Y u (1/10) true (rim x R d).toList u t +
        runCost β Y u (1/10) false (rim x R d).toList u t :=
      funext fun t ↦ (pass_energy β t hc u (1/10) ho hv₀
        (fun _ h ↦ Finset.mem_toList.mpr h)).symm
    rw [h₁]
    exact (time_integrable β hc u _ ho hv₀ true).add (time_integrable β hc u _ ho hv₀ false)
  have hsub : Set.uIcc (0:ℝ) a ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le ha,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ha'
  have hj := (inner_integrable β hs u v (shell x (3*R/5-d))).mono_set hsub
  have hk := ((cov_cont β u hc (edge_cont β u v) MeasurableSet.univ).intervalIntegrable
    (μ := MeasureTheory.volume) 0 a).const_mul 2
  have hh := intervalIntegral.integral_mono_on ha (hi.mono_set hsub) (hj.add hk)
    (fun t _ ↦ inner_bound β t hr hd c b σ x hu hv)
  rw [intervalIntegral.integral_add hj hk, intervalIntegral.integral_const_mul] at hh
  have hl := integrated_cross β hc (edge_cont β u v) u (a := 0) (b := a) (edge_range β hr hR hu hv)
  refine hh.trans (add_le_add le_rfl ?_)
  linarith only [hl]

/-- Only the last two walls have enough powers of q to pay the whole
endpoint boundary difference with its surface multiplicity. -/
def reduced (β q : ℝ) (R D : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    (u v : L → Option G) :=
  wallPrice β q (origin β R c b σ x u v) u 3 (nearPair x R D) +
    q^3 * innerCost β 1 R (3*D) c b σ x u v +
    q^4 * innerCost β (start β) R (4*D) c b σ x u v

theorem surface_price {β q : ℝ} {R : ℕ} (hb : 1 ≤ β) (hr : 1 ≤ R)
    (hq : 0 ≤ q) (hp : q * R ≤ start β) :
    (q ^ 3 + q ^ 4) * (41472 * |β| * (R:ℝ)^3) ≤ 82944000 * start β := by
  have hb₀ := zero_le_one.trans hb
  obtain ⟨hs,hs'⟩ := start_mem hb₀
  have hq' : q ≤ 1 := le_trans (le_mul_of_one_le_right hq
    (show 1 ≤ (R:ℝ) by exact_mod_cast hr)) (hp.trans hs')
  have hb' : β * start β ≤ 1000 := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (β/1000)]
  rw [abs_of_nonneg hb₀]
  calc
    _ ≤ (q^3 + q^3) * (41472 * β * (R:ℝ)^3) := by
      have h : q^4 ≤ q^3 := by
        rw [show q^4 = q^3*q by ring]
        exact mul_le_of_le_one_right (by positivity) hq'
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (by positivity)
    _ = 82944 * β * (q*R)^3 := by ring
    _ ≤ 82944 * β * (start β)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 3) (by positivity)
    _ = 82944 * (β * start β) * start β * start β := by ring
    _ ≤ 82944 * 1000 * 1 * start β :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hb' (by norm_num))
        hs' hs.le (by norm_num)) hs.le
    _ = _ := by ring

theorem boundary_paid {β q : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) {R D : ℕ}
    (hr : 128 ≤ R) (hR : R / 2 < M) (hp : q * R ≤ start β) (hd : 4 * D ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    openPrice β q (origin β R c b σ x u v) u x R D ≤
      reduced β q R D c b σ x u v + 82944000 * start β := by
  let Y := origin β R c b σ x u v
  obtain ⟨ht,ht'⟩ := start_mem (zero_le_one.trans hb)
  have h₄ : front β Y u (rim x R (4*D)) ≤ innerCost β (start β) R (4*D) c b σ x u v +
      41472 * |β| * (R:ℝ)^3 := integrated_wall β ht.le ht' hr hR hd c b σ x hu hv
  have h₃ : (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (nearPair x R D 3)) ≤
      innerCost β 1 R (3*D) c b σ x u v + 41472 * |β| * (R:ℝ)^3 := by
    have he : nearPair x R D 3 = rim x R (3*D) := by
      ext l
      simp only [rim_mem,nearPair,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [he,intervalIntegral.integral_comp_sub_left
      (f := fun t ↦ wallEnergy β t Y u (rim x R (3*D))),sub_self,sub_zero]
    exact integrated_wall β zero_le_one le_rfl hr hR (by omega) c b σ x hu hv
  have hh : wallPrice β q Y u 4 (nearPair x R D) =
      wallPrice β q Y u 3 (nearPair x R D) +
        q^3 * (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (nearPair x R D 3)) :=
    Finset.sum_range_succ _ _
  change openPrice β q Y u x R D ≤ _
  unfold openPrice reduced
  rw [hh]
  change wallPrice β q Y u 3 _ + _ + _ ≤ wallPrice β q Y u 3 _ + _ + _ + _
  linarith only [mul_le_mul_of_nonneg_left h₃ (pow_nonneg hq 3),
    mul_le_mul_of_nonneg_left h₄ (pow_nonneg hq 4),surface_price hb (by omega) hq hp]

set_option maxHeartbeats 800000 in
-- Keep the five passes and assemble the common eventual threshold before the tuple.
/-- After the time split and the signed exterior subtraction, the two
outermost debits of the ledger only require the centered core responses
on the inner shells. The first three original passes remain. -/
theorem signed_surface {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    q * R ≤ start β ∧ 4 * D < R / 32 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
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
    let due := ∑ j, reduced β q R D c (b j) (σ j) (x j) (u j) (v j)
    wall ≤ due + ε*n ∧ clean ≤ 3/2 * due + ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := fifth_after_start (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c (ε/4) (by positivity),eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (1000 * (82944000/(ε/4)))),
    eventually_ge_atTop 256] with m hm hz hb' hb'' hm'
  intro R β M₂ q
  have h₀ : m + R/2 ≤ R + 2 := hz.2.1
  have hM : R/2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have h₁ : 82944000 * start β ≤ ε/4 := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (ε/4),
      ← div_le_iff₀ (by positivity : 0 < ε/4)]
    have h₂ : 1000 * (82944000/(ε/4)) ≤ β := hb''
    linarith only [h₂,Real.add_one_le_exp (β/1000)]
  refine ⟨hm.1,hm.2.1,?_⟩
  intro n b σ x sep u v hu hv E he Y Z clean wall due
  let O := ∑ j, openPrice β q (Z j) (u j) (x j) R D
  have hO : O ≤ due + (ε/4)*n := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      (boundary_paid hb' hq hR hM hm.1 hm.2.1.le c (b j) (σ j) (x j) (hu j) (hv j)).trans
        (add_le_add le_rfl h₁)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_comm (n:ℝ)] at hh
    exact hh
  obtain ⟨ha,hb₁,_⟩ := hm.2.2 n b σ x sep u v hu hv E he
  change wall ≤ O + (ε/4)*n at ha
  change clean ≤ 3/2 * O + (ε/4)*n at hb₁
  constructor <;> linarith only [ha,hb₁,hO,mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

end
end Aperanton.WilsonInnerRecord4D
