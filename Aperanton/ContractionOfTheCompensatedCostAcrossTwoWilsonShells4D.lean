import Aperanton.TheSignedCostOfSeparatedWilsonSourcesAtOneCommonShellRecord4D

/-!
# Transport of the compensated Wilson costs

Transport the two endpoint losses and the variance excess under the
same conditional probability. Keep the square of the difference of
the two intermediate means. The explicit contraction from direct
comparison of action weights deteriorates at large coupling.
-/

namespace Aperanton.WilsonPriceTransport4D
open Aperanton.WilsonLocalDebit4D
open Aperanton.WilsonPeak4D
open Aperanton.WilsonInnerRecord4D (localHead shell outer inside_rim outer_screen
  edge edge_cont mix)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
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

def Room (H : Ω → ℝ) (T Z : Finset L) : Prop :=
  ∃ J A : Finset L, screened J A ∧ T ⊆ J ∧ A \ J = Z ∧
    ∀ U V : Ω, (∀ l ∉ J, U l = V l) → H U = H V

omit [NeZero M] in
theorem free {H : Ω → ℝ} {T Z : Finset L} (h : Room H T Z) :
    (∀ l ∈ Z, l ∉ T) ∧ (∀ U V : Ω, (∀ l ∉ T, U l = V l) → H U = H V) := by
  obtain ⟨J,A,_,ht,rfl,hh⟩ := h
  exact ⟨fun _ hl he ↦ (Finset.mem_sdiff.mp hl).2 (ht he),
    fun U V e ↦ hh U V fun l hl ↦ e l fun k ↦ hl (ht k)⟩

theorem screen (β t : ℝ) {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    {T Z : Finset L} (h : Room H T Z) (V : Ω) {f : ℝ → ℝ} (hf : Continuous f) :
    let F := fun U ↦ f (H U)
    redraw β t H T u F V =
      average β t H (fasten T u V) (redraw β t H Z u F) := by
  intro F
  obtain ⟨J,A,ha,ht,rfl,he⟩ := h
  have hc : Continuous F := hf.comp hh
  have hm := wall_thin β t hh hc ha u
    (fun U W e ↦ ⟨he U W e,congrArg f (he U W e)⟩)
  rw [hm]
  have hp (l : L) (hl : l ∉ A) : fasten T u V l = u l := by
    simp [fasten,show l ∉ T from fun k ↦ hl (ha.1 (ht k))]
  simpa only [Set.indicator_univ,redraw] using
    redraw_mask β t hh hc A u (fasten T u V) hp MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)

def lower (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (A : Finset L) :=
  sInf (redraw β 0 H A u H '' Set.univ)

def upper (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (A : Finset L) :=
  sSup (redraw β 1 H A u H '' Set.univ)

def enter (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (Z : Finset L) (U : Ω) :=
  redraw β 0 H Z u H U - lower β H u Z

def leave (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (Z : Finset L) (U : Ω) :=
  upper β H u Z - redraw β 1 H Z u H U

def spread (β t : ℝ) (H : Ω → ℝ) (u : L → Option G) (Z : Finset L) (a : ℝ) (U : Ω) :=
  vWall β t H u Z U - floorV β H u Z t + (redraw β t H Z u H U - a)^2

theorem endpoints (β : ℝ) {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    {T Z : Finset L} (h : Room H T Z) (V : Ω) :
    average β 0 H (fasten T u V) (enter β H u Z) =
      redraw β 0 H T u H V - lower β H u Z ∧
    average β 1 H (fasten T u V) (leave β H u Z) =
      upper β H u Z - redraw β 1 H T u H V := by
  have e (t : ℝ) : redraw β t H T u H V =
      average β t H (fasten T u V) (redraw β t H Z u H) :=
    screen β t hh u h V (f := fun x ↦ x) continuous_id
  unfold enter leave
  rw [avg_sub β 0 hh _ (redraw_cont β 0 hh hh Z u) (continuous_const (y := lower β H u Z)),
    avg_sub β 1 hh _ (continuous_const (y := upper β H u Z)) (redraw_cont β 1 hh hh Z u),
    mean_on_fiber β 0 hh _ (fun _ ↦ lower β H u Z) _ (fun _ ↦ rfl),
    mean_on_fiber β 1 hh _ (fun _ ↦ upper β H u Z) _ (fun _ ↦ rfl),← e,← e]
  exact ⟨rfl,rfl⟩

theorem shifted (β t : ℝ) {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    {T Z : Finset L} (h : Room H T Z) (V : Ω) (a : ℝ) :
    average β t H (fasten T u V) (spread β t H u Z a) =
      vWall β t H u T V - floorV β H u Z t + (redraw β t H T u H V - a)^2 := by
  let F := fun W ↦ (H W - a)^2
  have hf : Continuous F := (hh.sub continuous_const).pow 2
  have he (A : Finset L) (U : Ω) :
      redraw β t H A u F U =
        vWall β t H u A U + (redraw β t H A u H U - a)^2 :=
    shifted_square β t hh (fasten A u U) hh a
  have hp : spread β t H u Z a =
      fun U ↦ redraw β t H Z u F U - floorV β H u Z t := by
    funext U
    rw [spread,he]
    ring
  have hc : redraw β t H T u F V =
      average β t H (fasten T u V) (redraw β t H Z u F) :=
    screen β t hh u h V (f := fun r ↦ (r-a)^2) (by fun_prop)
  rw [hp,avg_sub β t hh _ (redraw_cont β t hh hf Z u)
    (continuous_const (y := floorV β H u Z t)),
    mean_on_fiber β t hh _ (fun _ ↦ floorV β H u Z t) _ (fun _ ↦ rfl),← hc,he]
  ring

/-- A test comparison with one fixed shell record at every clock value.
The freely chosen center in the third comparison is the current mean. -/
def Pass (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (T Z : Finset L)
    (κ : ℝ) (W : Ω) : Prop :=
  ∀ V : Ω,
    κ * redraw β 0 H T u (enter β H u Z) W ≤ redraw β 0 H T u (enter β H u Z) V ∧
    κ * redraw β 1 H T u (leave β H u Z) W ≤ redraw β 1 H T u (leave β H u Z) V ∧
    ∀ t : ℝ, t ∈ I₁ →
      let f := spread β t H u Z (redraw β t H T u H V)
      κ * redraw β t H T u f W ≤ redraw β t H T u f V

def gain (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (T : Finset L) (V W : Ω) :=
  ∫ t in (0:ℝ)..1, (redraw β t H T u H V - redraw β t H T u H W)^2

theorem prices (β : ℝ) {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    {T Z : Finset L} (h : Room H T Z) {κ : ℝ} {W : Ω} (hw : Pass β H u T Z κ W) :
    κ * (upper β H u Z - redraw β 1 H T u H W) ≤ upper β H u Z - upper β H u T ∧
    κ * (redraw β 0 H T u H W - lower β H u Z) ≤ lower β H u T - lower β H u Z ∧
    ∀ (t : ℝ), t ∈ I₁ → ∀ V,
      κ * (vWall β t H u T W - floorV β H u Z t +
        (redraw β t H T u H W - redraw β t H T u H V)^2) ≤
          vWall β t H u T V - floorV β H u Z t := by
  constructor
  · rw [le_sub_comm]
    apply csSup_le (Set.univ_nonempty.image _)
    rintro _ ⟨V,_,rfl⟩
    rw [le_sub_comm]
    have e := (hw V).2.1
    unfold redraw at e
    rw [(endpoints β hh u h W).2,(endpoints β hh u h V).2] at e
    exact e
  constructor
  · rw [le_sub_iff_add_le]
    apply le_csInf (Set.univ_nonempty.image _)
    rintro _ ⟨V,_,rfl⟩
    rw [← le_sub_iff_add_le]
    have e := (hw V).1
    unfold redraw at e
    rw [(endpoints β hh u h W).1,(endpoints β hh u h V).1] at e
    exact e
  intro t ht V
  have e := (hw V).2.2 t ht
  dsimp only at e
  change κ * average β t H (fasten T u W) (spread β t H u Z _) ≤
    average β t H (fasten T u V) (spread β t H u Z _) at e
  rw [shifted β t hh u h,shifted β t hh u h,sub_self,zero_pow (by decide : 2 ≠ 0),
    add_zero] at e
  exact e

theorem lower_cost (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : Finset L) : 0 ≤ localPrice β H u T := by
  refine le_trans ?_ (paid β hh hh u T)
  rw [← whole β hh]
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hh u _)

theorem shrink (β : ℝ) {H : Ω → ℝ} (hh : Continuous H) (u : L → Option G)
    {T Z : Finset L} (h : Room H T Z) {κ : ℝ} (hk : 0 ≤ κ)
    {V W : Ω} (hv : Pass β H u T Z κ V) (hw : Pass β H u T Z κ W) :
    localPrice β H u T + κ/4 * gain β H u T V W ≤
      (1-κ) * localPrice β H u Z := by
  obtain ⟨v₁,v₀,v₂⟩ := prices β hh u h hv
  obtain ⟨w₁,w₀,w₂⟩ := prices β hh u h hw
  let D := fun t : ℝ ↦ (redraw β t H T u H V - redraw β t H T u H W)^2
  have hc (U : Ω) : Continuous (fun t ↦ redraw β t H T u H U) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β (fasten T u U) hh t).continuousAt
  have hd : IntervalIntegrable D volume 0 1 :=
    (((hc V).sub (hc W)).pow 2).intervalIntegrable _ _
  have hi (U : Ω) : IntervalIntegrable (fun t ↦ vWall β t H u T U) volume 0 1 :=
    (remaining_cont β hh (fasten T u U)).intervalIntegrable _ _
  have he (U : Ω) : (∫ t in (0:ℝ)..1, vWall β t H u T U) =
      redraw β 1 H T u H U - redraw β 0 H T u H U :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ mean_deriv β (fasten T u U) hh t) (hi U)
  have hz := (local_floor β hh u Z).1
  have ht := (local_floor β hh u T).1
  have ha := ((hi V).add (hi W)).const_mul (κ/2)
  have hb := hd.const_mul (κ/4)
  have h₀ := hz.const_mul (1-κ)
  have e : (∫ t in (0:ℝ)..1, (κ/2 * (vWall β t H u T V + vWall β t H u T W) +
      κ/4 * D t + (1-κ) * floorV β H u Z t)) ≤ ∫ t in (0:ℝ)..1, floorV β H u T t := by
    apply intervalIntegral.integral_mono_on zero_le_one ((ha.add hb).add h₀) ht
    intro t et
    apply le_csInf (Set.univ_nonempty.image _)
    rintro _ ⟨U,_,rfl⟩
    have sq := mul_nonneg hk (sq_nonneg (redraw β t H T u H V +
      redraw β t H T u H W - 2 * redraw β t H T u H U))
    unfold D
    linarith only [v₂ t et U,w₂ t et U,sq]
  rw [intervalIntegral.integral_add (ha.add hb) h₀,intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hi V) (hi W),he,he,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  change upper β H u T - lower β H u T - _ + κ/4 * (∫ t in (0:ℝ)..1, D t) ≤
    (1-κ) * (upper β H u Z - lower β H u Z - _)
  linarith only [v₁,w₁,v₀,w₀,e]

/-- The comparison at a fixed record is made before dividing by the
two partition functions. A positive test need only ignore T. -/
theorem raw (β t : ℝ) {H f : Ω → ℝ} (hh : Continuous H)
    (hf : Continuous f) (hp : ∀ U, 0 ≤ f U)
    (u : L → Option G) {T Z : Finset L} (h : Room H T Z)
    (hx : ∀ U V : Ω, (∀ l ∉ T, U l = V l) → f U = f V) (V W : Ω) :
    let g := fun U ↦ PinnedHeadTest4D.tilt H t U * f U
    parent β (fasten T u W) g ≤ ratio β T * parent β (fasten T u V) g := by
  intro g
  have hc : Continuous g := (tilt_cont t hh).mul hf
  let F := fun U ↦ wilsonBoltzmann4D χ β U * g U
  have hw : Continuous F :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul hc
  have hi (A : Ω) : Integrable (fun U ↦ F (fill (fasten T u A) U)) π₀ :=
    integrable_cont (hw.comp (pin_field _))
  unfold parent
  rw [← integral_const_mul]
  apply integral_mono (hi W) ((hi V).const_mul _)
  intro U
  let P := fun A ↦ fill (fasten T u A) U
  have he (l : L) (hl : l ∉ T) : P W l = P V l := by simp [P,fasten,fill,hl]
  have hg : g (P W) = g (P V) := by
    unfold g PinnedHeadTest4D.tilt
    rw [(free h).2 _ _ he,hx _ _ he]
  change wilsonBoltzmann4D χ β (P W) * g (P W) ≤
    ratio β T * (wilsonBoltzmann4D χ β (P V) * g (P V))
  rw [hg,← mul_assoc (ratio β T)]
  exact mul_le_mul_of_nonneg_right (raw_ratio β T _ _ he)
    (mul_nonneg (Real.exp_pos _).le (hp _))

def fraction (β : ℝ) (T : Finset L) := ((ratio β T)^2)⁻¹

theorem range_fraction (β : ℝ) (T : Finset L) : 0 < fraction β T ∧ fraction β T ≤ 1 := by
  have h : 1 ≤ ratio β T := Real.one_le_exp_iff.mpr (by positivity)
  rw [fraction]
  exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ h)⟩

theorem compare_record (β t : ℝ) {H f : Ω → ℝ} (hh : Continuous H)
    (hf : Continuous f) (hp : ∀ U, 0 ≤ f U)
    (u : L → Option G) {T Z : Finset L} (h : Room H T Z)
    (hx : ∀ U V : Ω, (∀ l ∉ T, U l = V l) → f U = f V) (V W : Ω) :
    fraction β T * redraw β t H T u f W ≤ redraw β t H T u f V := by
  let N := fun A ↦ parent β (fasten T u A) (fun U ↦ PinnedHeadTest4D.tilt H t U * f U)
  let D := fun A ↦ parent β (fasten T u A) (PinnedHeadTest4D.tilt H t)
  have hd (A) : 0 < D A := denominator_pos β t hh _
  have hv : 0 ≤ N V := by
    unfold N parent
    exact integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
      (mul_nonneg (Real.exp_pos _).le (hp _))
  have hr : 0 < ratio β T := Real.exp_pos _
  have h₁ : N W ≤ ratio β T * N V := raw β t hh hf hp u h hx V W
  have h₂ : D V ≤ ratio β T * D W := by
    simpa only [D,mul_one] using raw β t hh (f := fun _ ↦ 1) continuous_const
      (fun _ ↦ zero_le_one) u h (fun _ _ _ ↦ rfl) W V
  change ((ratio β T)^2)⁻¹ * (N W / D W) ≤ N V / D V
  rw [inv_mul_le_iff₀ (by positivity),← mul_div_assoc,div_le_div_iff₀ (hd W) (hd V)]
  exact (mul_le_mul h₁ h₂ (hd V).le (mul_nonneg hr.le hv)).trans_eq (by ring)

theorem honest (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) {T Z : Finset L} (h : Room H T Z) (W : Ω) :
    Pass β H u T Z (fraction β T) W := by
  have hx (U V : Ω) (he : ∀ l ∉ T, U l = V l) : fasten Z u U = fasten Z u V := by
    funext l
    by_cases hl : l ∈ Z
    · simp [fasten,hl,he l ((free h).1 l hl)]
    simp [fasten,hl]
  have hc (t : ℝ) := redraw_cont β t hh hh Z u
  intro V
  constructor
  · refine compare_record β 0 hh (f := enter β H u Z) ((hc 0).sub continuous_const) ?_ u h ?_ V W
    · intro U
      exact sub_nonneg.mpr (csInf_le (isCompact_univ.image (hc 0)).bddBelow
        (Set.mem_image_of_mem _ (Set.mem_univ U)))
    intro U V he
    simp only [enter,redraw,hx U V he]
  constructor
  · refine compare_record β 1 hh (f := leave β H u Z) (continuous_const.sub (hc 1)) ?_ u h ?_ V W
    · intro U
      exact sub_nonneg.mpr (le_csSup (isCompact_univ.image (hc 1)).bddAbove
        (Set.mem_image_of_mem _ (Set.mem_univ U)))
    intro U V he
    simp only [leave,redraw,hx U V he]
  intro t _ f
  have hf : Continuous f := ((vWall_cont β t hh u Z).sub continuous_const).add
    (((hc t).sub continuous_const).pow 2)
  refine compare_record β t hh hf ?_ u h ?_ V W
  · intro U
    exact add_nonneg (sub_nonneg.mpr ((local_floor β hh u Z).2 t U)) (sq_nonneg _)
  intro U V he
  simp only [f,spread,vWall,redraw,hx U V he]

def inward (R i : ℕ) (x : Λ) := shell x (3*R/5-i)
def outward (R i : ℕ) (x : Λ) := shell x (3*R/5+i)

theorem inside (β : ℝ) {R i j : ℕ} (hr : 128 ≤ R) (hij : i < j) (hj : j ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) :
    Room (localHead β R c b σ x) (inward R i x) (inward R j x) := by
  let k := 3*R/5-j
  obtain ⟨ha,he⟩ := outer_screen x k
  refine ⟨_,_,ha,?_,he,?_⟩
  · intro l hl
    have hd := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold k;omega⟩
  intro U V h
  apply outside_fixed (· ∈ outer x (k+1)) _ U V h
  intro l hl
  have ho := (Finset.mem_filter.mp hl).2
  exact (both_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ)
    (fun _ ↦ x) l (fun _ ↦ show R/2+2 < torusInfDist M x l.1 by unfold k at ho;omega)).2

theorem outside (β : ℝ) {R i j : ℕ} (hij : i < j) (hj : j ≤ R / 32)
    (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    Room (edge β u v) (outward R i x) (outward R j x) := by
  let k := 3*R/5+j
  obtain ⟨ha,he⟩ := disk_screen x k
  refine ⟨_,_,ha,?_,he,?_⟩
  · intro l hl
    have hd := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold k;omega⟩
  intro U W h
  have eq : fasten (outer x k) u U = fasten (outer x k) u W := by
    funext l
    by_cases hl : l ∈ outer x k
    · have h₀ := (Finset.mem_filter.mp hl).2
      have hn : l ∉ deep x k := fun hf ↦ (not_lt.mpr h₀) (Finset.mem_filter.mp hf).2
      simp [fasten,hl,h l hn]
    simp [fasten,hl]
  have hk : k ≤ 4 * R / 5 := by unfold k; omega
  rw [← WilsonInnerRecord4D.edge_fixed β hk hu hv U 1,eq,
    WilsonInnerRecord4D.edge_fixed β hk hu hv W 1]

theorem two_prices (β : ℝ) {R i j : ℕ} (hr : 128 ≤ R) (hij : i < j) (hj : j ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (V W : Ω) :
    let S := localHead β R c b σ x
    let B := edge β u v
    let a := fraction β (inward R i x)
    let z := fraction β (outward R i x)
    innerPrice β R i c b σ x + a/4 * gain β S blank (inward R i x) V W ≤
        (1-a) * innerPrice β R j c b σ x ∧
    outerPrice β R i x u v + z/4 * gain β B u (outward R i x) V W ≤
        (1-z) * outerPrice β R j x u v := by
  intro S B a z
  have hs : Continuous S := source_cont _ _ _ _ _ _
  have hb : Continuous B := edge_cont β u v
  have h₁ := inside β hr hij hj c b σ x
  have h₂ := outside β hij hj x hu hv
  exact ⟨shrink β hs blank h₁ (range_fraction _ _).1.le
      (honest β hs blank h₁ V) (honest β hs blank h₁ W),
    shrink β hb u h₂ (range_fraction _ _).1.le (honest β hb u h₂ V) (honest β hb u h₂ W)⟩

/-- Keep all intermediate differences of means. Each may be tested by
its own two assignments. None of the assignments varies with the clock. -/
def keep (β : ℝ) (T : ℕ → Finset L) (d a : ℕ) :=
  ∏ i ∈ Finset.range a, (1 - fraction β (T (d + i)))

def credit (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (d a : ℕ) (V W : ℕ → Ω) :=
  ∑ i ∈ Finset.range a, keep β T d i * (fraction β (T (d + i)) / 4 *
    gain β H u (T (d + i)) (V i) (W i))

theorem keep_range (β : ℝ) (T : ℕ → Finset L) (d a : ℕ) :
    0 ≤ keep β T d a ∧ keep β T d a ≤ 1 := by
  have hn (i : ℕ) : 0 ≤ 1 - fraction β (T (d + i)) :=
    sub_nonneg.mpr (range_fraction _ _).2
  induction a with
  | zero => simp [keep]
  | succ a ih =>
    rw [keep,Finset.prod_range_succ]
    exact ⟨mul_nonneg ih.1 (hn a),
      (mul_le_of_le_one_right ih.1 (sub_le_self _ (range_fraction _ _).1.le)).trans ih.2⟩

theorem credit_nonneg (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (d a : ℕ) (V W : ℕ → Ω) : 0 ≤ credit β H u T d a V W := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (keep_range β T d i).1 (mul_nonneg
    (div_nonneg (range_fraction _ _).1.le (by norm_num))
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ sq_nonneg _)))

theorem transport (β : ℝ) {H : Ω → ℝ} (hh : Continuous H)
    (u : L → Option G) (T : ℕ → Finset L) (d a : ℕ)
    (h : ∀ i < a, Room H (T (d + i)) (T (d + (i + 1)))) (V W : ℕ → Ω) :
    localPrice β H u (T d) + credit β H u T d a V W ≤
      keep β T d a * localPrice β H u (T (d+a)) := by
  induction a with
  | zero => simp [credit, keep]
  | succ a ih =>
    have hi := ih fun i hi ↦ h i (by omega)
    have he := h a (Nat.lt_succ_self _)
    have hj := mul_le_mul_of_nonneg_left (shrink β hh u he (range_fraction _ _).1.le
      (honest β hh u he (V a)) (honest β hh u he (W a))) (keep_range β T d a).1
    have hk : keep β T d (a+1) = keep β T d a * (1 - fraction β (T (d+a))) :=
      Finset.prod_range_succ _ _
    rw [hk,credit,Finset.sum_range_succ]
    unfold credit at hi
    linarith only [hi,hj]

theorem nonempty_shell (x : Λ) {a : ℕ} (ha : 0 < a) (h₂ : 2 * a ≤ M) :
    (shell x a).Nonempty := by
  have h₁ : a < M := by omega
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
  exact ⟨(y+x,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩

theorem small_fraction {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) {T : Finset L} (ht : T.Nonempty) :
    fraction β T ≤ 1 / (P * (R:ℝ)^4)^2 := by
  have he : β * (53899 / 2500) ≤ 4 * |β| * (touches T).card := by
    have h : (6:ℝ) ≤ (touches T).card := by exact_mod_cast six_faces hM ht
    linarith only [le_abs_self β,mul_le_mul_of_nonneg_left h (abs_nonneg β),abs_nonneg β]
  have hu : P * (R:ℝ)^4 ≤ ratio β T := by
    rw [Real.exp_neg] at hq
    refine le_trans ?_ (Real.exp_le_exp.mpr he)
    rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv]
    linarith only [hq]
  rw [fraction,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hu 2)

theorem survives {P β : ℝ} (hp : 0 < P) {R : ℕ} (hr : 0 < R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 ≤ M) (T : ℕ → Finset L) (d a : ℕ)
    (ha : a ≤ R) (ht : ∀ i < a, (T (d + i)).Nonempty) :
    1 - 1 / (P^2 * (R:ℝ)^7) ≤ keep β T d a := by
  let y := 1 / (P * (R:ℝ)^4)^2
  have hy : 0 ≤ y := by unfold y; positivity
  have h (b : ℕ) (hb : b ≤ a) : 1 - (b:ℝ)*y ≤ keep β T d b := by
    induction b with
    | zero => simp [keep]
    | succ b ih =>
      have hk : keep β T d (b+1) = keep β T d b * (1 - fraction β (T (d+b))) :=
        Finset.prod_range_succ _ _
      have h₀ : fraction β (T (d+b)) ≤ y :=
        small_fraction hp hr hq hM (ht b hb)
      have h₁ := mul_le_mul (keep_range β T d b).2 h₀ (range_fraction _ _).1.le zero_le_one
      rw [hk,Nat.cast_succ]
      linarith only [ih (by omega),h₁]
  have he : (R:ℝ)*y = 1 / (P^2 * (R:ℝ)^7) := by
    unfold y
    field_simp
  rw [← he]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hy) _).trans
    (h a le_rfl)

def balance (β : ℝ) (H : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (d a : ℕ) (V W : ℕ → Ω) :=
  keep β T d a * localPrice β H u (T (d+a)) - credit β H u T d a V W

theorem one_source {P β : ℝ} (hp : 0 < P) {R d a : ℕ} (hr : 128 ≤ R)
    (hq : P * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1)
    (hM : 2 * R ≤ M) (hd : d + a ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) (V W : ℕ → Ω) :
    let T := fun i ↦ inward R i x
    let Z := fun i ↦ outward R i x
    let z := 1 - 1 / (P^2 * (R:ℝ)^7)
    z ≤ keep β T d a ∧ z ≤ keep β Z d a ∧
    innerPrice β R d c b σ x ≤ balance β (localHead β R c b σ x) blank T d a V W ∧
    ∀ {u v : L → Option G}, throughRadius x (4 * R / 5) u →
      throughRadius x (4 * R / 5) v →
      outerPrice β R d x u v ≤ balance β (edge β u v) u Z d a V W := by
  intro T Z z
  refine ⟨survives hp (by omega) hq (by omega) T d a (by omega) ?_,
    survives hp (by omega) hq (by omega) Z d a (by omega) ?_,?_,?_⟩
  · intro i hi
    exact nonempty_shell x (a := 3*R/5-(d+i)) (by omega) (by omega)
  · intro i hi
    exact nonempty_shell x (a := 3*R/5+(d+i)) (by omega) (by omega)
  · have hc : Continuous (localHead β R c b σ x) := source_cont _ _ _ _ _ _
    exact le_sub_iff_add_le.mpr (transport β hc blank T d a
      (fun i hi ↦ inside β hr (by omega) (by omega) c b σ x) V W)
  intro u v hu hv
  exact le_sub_iff_add_le.mpr (transport β (edge_cont β u v) u Z d a
    (fun i hi ↦ outside β (by omega) (by omega) x hu hv) V W)

/- Both clocks at the physical cutoffs. The bound subtracts all the
intermediate squared differences of predictions. The lower bound on
the two product coefficients measures the limitation of the bare
density comparison. There is no uniform estimate of the balances here. -/
set_option maxHeartbeats 1800000 in
-- Elaborate the common schedule and the two lists of normalized prices together.
theorem physical_transport {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    let J := R / 32 - 4 * D
    q * R ≤ 1 ∧ 0 < J ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (V W : Fin n → ℕ → Link4D (cube4 M₂) → G),
    let T := fun j i ↦ inward R i (x j)
    let Z' := fun j i ↦ outward R i (x j)
    let z := 1 - 1 / (P^2 * (R:ℝ)^7)
    let B := ∑ j, balance β (localHead β R c (b j) (σ j) (x j)) blank
      (T j) (4*D) J (V j) (W j)
    (∀ j, z ≤ keep β (T j) (4*D) J ∧ z ≤ keep β (Z' j) (4*D) J) ∧
    allEnds β q (source β R c b σ x) blank (fun i ↦ joined x R (i * D)) ≤ 2*B ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let B' := ∑ j, balance β (edge β (u j) (v j)) (u j) (Z' j) (4*D) J (V j) (W j)
    A ≤ 2*(B + B') ∧ C ≤ 6*(B + B') + ε*n/4 := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_local (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,late_geometry (M₁ := M₁) hℓ hδ hK D hP] with m hm hg
  intro R β M₂ q J
  have hr : 128 ≤ R := hg.1
  have hj : 32 ≤ J := hg.2.1
  have hM : 2*R ≤ M₂ := hg.2.2.1
  have hq : q*R ≤ 1 := hm.1
  have hj' : 4*D + J ≤ R/32 := by unfold J at hj ⊢; omega
  refine ⟨hq,by omega,?_⟩
  intro n b σ x sep V W T Z' z B
  have e (j : Fin n) := one_source hP hr hq hM hj' c (b j) (σ j) (x j) (V j) (W j)
  have h₁ := hm.2.2 n b σ x sep (4*D) le_rfl (by omega)
  have h₂ : (∑ j, innerPrice β R (4*D) c (b j) (σ j) (x j)) ≤ B :=
    Finset.sum_le_sum fun j _ ↦ (e j).2.2.1
  refine ⟨fun j ↦ ⟨(e j).1,(e j).2.1⟩, h₁.1.trans (mul_le_mul_of_nonneg_left h₂
    (by norm_num)),?_⟩
  intro u v hu hv E he Y Z A C B'
  have h₃ : (∑ j, outerPrice β R (4*D) (x j) (u j) (v j)) ≤ B' :=
    Finset.sum_le_sum fun j _ ↦ (e j).2.2.2 (hu j) (hv j)
  have h₄ := h₁.2 u v hu hv E he
  exact ⟨h₄.1.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by norm_num)),
    h₄.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃)
      (by norm_num)) _)⟩

end
end Aperanton.WilsonPriceTransport4D
