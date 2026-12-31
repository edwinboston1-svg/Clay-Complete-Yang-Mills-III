import Aperanton.TheSignedWilsonWallEntropyAndTheHiddenVarianceOfBothElectricHeads4D

/-!
# The signed energy lost across an ordinary Wilson ring

The two draws of the ends come from the same normalized mixed tilt.
Inside each free ring, both row densities are ordinary Wilson densities.
The averaged estimate weights the squared difference of predictions
by half the triangular discrimination. The product estimate instead
uses an overlap for two opposite predictions with mean zero.
Both estimates apply to the full five-pass cost. Their finite-volume
prices do not establish uniform decay along the physical schedule.

-/

namespace Aperanton.WilsonRingLoss4D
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

/-- All coordinates off J are held. The extra Haar coordinates in a
density of the trial T have mass one. -/
def outside (J : Finset L) (U : Ω) := fasten Jᶜ (fun _ ↦ none) U

def row (β : ℝ) (J T : Finset L) (U : Ω) :=
  density β 0 (fun _ ↦ 0) (outside J U) T

def common (β : ℝ) (J T : Finset L) (U V : Ω) :=
  ∫ W, row β J T U W * row β J T V W /
    (row β J T U W + row β J T V W) ∂π₀

theorem row_pos (β : ℝ) (J T : Finset L) (U W : Ω) :
    0 < row β J T U W := Real.exp_pos _

theorem row_one (β : ℝ) {J T : Finset L} (ht : T ⊆ J) (U : Ω) :
    (∫ W, row β J T U W ∂π₀) = 1 := by
  refine density_one β 0 continuous_const _ T ?_
  intro l hl
  simp [outside,fasten,ht hl]

theorem row_cont (β : ℝ) (J T : Finset L) (U : Ω) :
    Continuous (row β J T U) :=
  (SignedOrderWilson4D.log_cont β 0 continuous_const (outside J U) T).rexp

theorem row_joint (β : ℝ) (J T : Finset L) :
    Continuous (fun p : Ω × Ω ↦ row β J T p.1 p.2) := by
  let h := fun p : Ω × Ω ↦ fasten T (outside J p.1) p.2
  let k := fun p : Ω × Ω ↦ outside J p.1
  have hp : Continuous (fun p : (Ω × Ω) × Ω ↦ fill (h p.1) p.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ T
    · simp only [h,fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (continuous_snd.comp continuous_fst)
    by_cases hj : l ∈ Jᶜ
    · simp only [h,fill,outside,fasten,ite_eq_right hl,ite_eq_left hj,Option.getD_some]
      exact (continuous_apply l).comp (continuous_fst.comp continuous_fst)
    simp only [h,fill,outside,fasten,ite_eq_right hl,ite_eq_right hj,Option.getD_none]
    exact (continuous_apply l).comp continuous_snd
  have hk : Continuous (fun p : (Ω × Ω) × Ω ↦ fill (k p.1) p.2) := by
    apply continuous_pi
    intro l
    by_cases hj : l ∈ Jᶜ
    · simp only [k,fill,outside,fasten,ite_eq_left hj,Option.getD_some]
      exact (continuous_apply l).comp (continuous_fst.comp continuous_fst)
    simp only [k,fill,outside,fasten,ite_eq_right hj,Option.getD_none]
    exact (continuous_apply l).comp continuous_snd
  let Y := fun _ : Ω ↦ (0 : ℝ)
  have hc : Continuous Y := continuous_const
  have cf : Continuous (fun U : Ω ↦ wilsonBoltzmann4D χ β U * PinnedHeadTest4D.tilt Y 0 U) :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul (tilt_cont 0 hc)
  have cont (g : Ω × Ω → L → Option G)
      (hg : Continuous (fun p : (Ω × Ω) × Ω ↦ fill (g p.1) p.2)) :
      Continuous (fun p ↦ Real.log (parent β (g p) (PinnedHeadTest4D.tilt Y 0))) := by
    have ca : Continuous (fun p ↦ parent β (g p) (PinnedHeadTest4D.tilt Y 0)) :=
      continuous_integral_compact π₀ _ (cf.comp hg)
    exact ca.log (fun _ ↦ (denominator_pos β 0 hc _).ne')
  exact ((cont h hp).sub (cont k hk)).rexp

theorem common_cont (β : ℝ) (J T : Finset L) :
    Continuous (fun p : Ω × Ω ↦ common β J T p.1 p.2) := by
  have h := row_joint β J T
  have h₁ : Continuous (fun p : (Ω × Ω) × Ω ↦ row β J T p.1.1 p.2) :=
    h.comp (f := fun p : (Ω × Ω) × Ω ↦ (p.1.1,p.2))
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous (fun p : (Ω × Ω) × Ω ↦ row β J T p.1.2 p.2) :=
    h.comp (f := fun p : (Ω × Ω) × Ω ↦ (p.1.2,p.2))
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact continuous_integral_compact π₀ _
    ((h₁.mul h₂).div (h₁.add h₂) (fun _ ↦ (add_pos
      (row_pos β J T _ _) (row_pos β J T _ _)).ne'))

def floorMass (β : ℝ) (J T : Finset L) := ⨅ p : Ω × Ω, common β J T p.1 p.2

theorem floor_le (β : ℝ) (J T : Finset L) (U V : Ω) :
    floorMass β J T ≤ common β J T U V :=
  ciInf_le (isCompact_range (common_cont β J T)).bddBelow (U,V)

theorem floor_bounds (β : ℝ) {J T : Finset L} (ht : T ⊆ J) :
    0 < floorMass β J T ∧ floorMass β J T ≤ 1 / 2 := by
  constructor
  · obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (common_cont β J T).continuousOn
    refine lt_of_lt_of_le (b := common β J T p.1 p.2) ?_ (le_ciInf fun v ↦ hp (Set.mem_univ v))
    have h := row_cont β J T p.1
    have k := row_cont β J T p.2
    exact integral_pos_cont ((h.mul k).div (h.add k) (fun _ ↦
      (add_pos (row_pos β J T _ _) (row_pos β J T _ _)).ne'))
      (fun W ↦ div_pos (mul_pos (row_pos β J T p.1 W) (row_pos β J T p.2 W))
        (add_pos (row_pos β J T p.1 W) (row_pos β J T p.2 W)))
  refine (floor_le β J T 1 1).trans_eq ?_
  rw [common,show (1:ℝ) / 2 = (∫ W, row β J T 1 W ∂π₀) / 2 by rw [row_one β ht 1],← integral_div]
  refine integral_congr_ae (.of_forall fun W ↦ ?_)
  have hw := row_pos β J T 1 W
  field_simp; ring

theorem two_rows (β : ℝ) (J T : Finset L) (U V : Ω) {f : Ω → ℝ} (hf : Continuous f)
    (x y : ℝ) :
    common β J T U V * (x-y)^2 ≤
      (∫ W, row β J T U W * (x - f W)^2 ∂π₀) +
      (∫ W, row β J T V W * (y - f W)^2 ∂π₀) := by
  have h := row_cont β J T U
  have k := row_cont β J T V
  have ha := (h.mul k).div (h.add k) (fun _ ↦
    (add_pos (row_pos β J T _ _) (row_pos β J T _ _)).ne')
  have hi := integrable_cont (ν := π₀) (h.mul (((continuous_const (y := x)).sub hf).pow 2))
  have hj := integrable_cont (ν := π₀) (k.mul (((continuous_const (y := y)).sub hf).pow 2))
  erw [common, ← integral_mul_const, ← integral_add hi hj]
  refine integral_mono ((integrable_cont ha).mul_const _) (hi.add hj) fun W ↦ ?_
  change row β J T U W * row β J T V W / (row β J T U W + row β J T V W) * (x-y)^2 ≤
    row β J T U W * (x-f W)^2 + row β J T V W * (y-f W)^2
  generalize hx : row β J T U W = a
  generalize hy : row β J T V W = b
  have hp : 0 < a + b := by rw [← hx,← hy]; exact add_pos (row_pos ..) (row_pos ..)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [sq_nonneg (a * (x-f W) + b * (y-f W))]

theorem expectation_add (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) :
    average β t Y u (fun V ↦ f V + g V) = average β t Y u f + average β t Y u g := by
  simpa only [one_mul] using mean_linear β t hc u hf hg 1 1

theorem expectation_scale (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (x : ℝ) :
    average β t Y u (fun V ↦ x * f V) = x * average β t Y u f := by
  simpa only [zero_mul,add_zero] using mean_linear β t hc u hf hf x 0

theorem signal_fixed (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) {T A : Finset L}
    (ht : T ⊆ A) (h : L → Option G) (U V : Ω) :
    wallSignal β t Y u T (fill (fasten A h U) V) = wallSignal β t Y u T U := by
  have he : fasten T u (fill (fasten A h U) V) = fasten T u U := by
    funext l
    by_cases hl : l ∈ T
    · simp [fasten,hl,ht hl,fill]
    simp [fasten,hl]
  simp only [wallSignal,redraw,he]

theorem signal_zero (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) :
    average β t Y u (wallSignal β t Y u A) = 0 := by
  have he := wall_test β t hc (continuous_const (y := (1:ℝ))) u A (fun _ _ ↦ rfl)
  simp only [covPath,Set.indicator_univ,one_mul] at he
  rw [mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl),one_mul,sub_self] at he
  exact he.symm

theorem move_through (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (hf : Continuous f)
    (u : L → Option G) (T : Finset L) :
    average β t Y u (redraw β t Y T u f) = average β t Y u f := by
  have h := redraw_mask β t hc hf T u u (fun _ _ ↦ rfl) MeasurableSet.univ
    (fun _ _ _ ↦ Iff.rfl)
  rw [Set.indicator_univ,Set.indicator_univ] at h
  exact h.symm

/-- Loss for two nested records. The mixed expectation is evaluated
by testing against the smaller prediction at both records. -/
theorem loss (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {T A : Finset L} (ht : T ⊆ A) :
    let F := wallSignal β t Y u T
    let X := wallSignal β t Y u A
    average β t Y u (fun V ↦ (X V - F V)^2) =
      wallEnergy β t Y u A - wallEnergy β t Y u T := by
  intro F X
  have hf : Continuous F := wallSignal_cont β t hc u T
  have hx : Continuous X := wallSignal_cont β t hc u A
  have hm : average β t Y u (fun V ↦ F V * X V) = wallEnergy β t Y u T := by
    have h := (wall_test β t hc hf u A (signal_fixed β t Y u ht u)).symm.trans
      (wall_test β t hc hf u T (signal_fixed β t Y u (Finset.Subset.refl T) u))
    simpa only [wallEnergy,sq,F,X] using h
  have hi : (fun V ↦ (X V - F V)^2) = fun V ↦
      (X V)^2 + ((-2:ℝ) * (F V * X V) + 1 * (F V)^2) := by funext; ring
  erw [hi,expectation_add β t hc u (hx.pow 2)
    (((continuous_const (y := (-2:ℝ))).mul (hf.mul hx)).add
       ((continuous_const (y := (1:ℝ))).mul (hf.pow 2))),
    mean_linear β t hc u (hf.mul hx) (hf.pow 2),hm]
  change wallEnergy β t Y u A + (-2 * _ + 1 * wallEnergy β t Y u T) = _
  ring

/-- Exact bare kernel. The slope Y is constant only in the open ring
J. No constant is taken through a different exterior. -/
theorem bare (β t : ℝ) {Y : Ω → ℝ} (u : L → Option G) {J T : Finset L}
    (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V)
    {f : Ω → ℝ} (hf : Continuous f)
    (fixed : ∀ (h : L → Option G) U V, f (fill (fasten T h U) V) = f U) (U : Ω) :
    redraw β t Y Jᶜ u f U = ∫ W, row β J T U W * f W ∂π₀ := by
  have he : fasten Jᶜ u U = outside J U := by
    funext l
    by_cases hl : l ∈ J
    · simp [outside,fasten,hl,hu l hl]
    simp [outside,fasten,hl]
  have h₀ : shiftOn (outside J U) Y (fun _ ↦ 0) (Y U) := by
    intro V
    rw [zero_add]
    exact hy _ U fun l hl ↦ by simp [fill,outside,fasten,hl]
  rw [redraw,he,h₀.test β t (g := f) (fun _ ↦ rfl)]
  have hw : PinnedHeadTest4D.tilt (fun _ : Ω ↦ 0) t =
      PinnedHeadTest4D.tilt (fun _ ↦ 0) 0 := by funext V; simp [PinnedHeadTest4D.tilt]
  have h₁ : average β t (fun _ ↦ 0) (outside J U) f =
      average β 0 (fun _ ↦ 0) (outside J U) f := by rw [average,average,hw]
  rw [h₁]
  exact density_test β 0 continuous_const hf _ T
    (fun l hl ↦ by simp [outside,fasten,ht hl]) (fixed _)

def missed (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (J T A : Finset L) :=
  redraw β t Y Jᶜ u (fun V ↦ (wallSignal β t Y u A V - wallSignal β t Y u T V)^2)

theorem missed_cont (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (J T A : Finset L) : Continuous (missed β t Y u J T A) :=
  redraw_cont β t hc (((wallSignal_cont β t hc u A).sub (wallSignal_cont β t hc u T)).pow 2)
    Jᶜ u

set_option maxHeartbeats 600000 in
-- Use the two original partitions before cancelling a common factor.
theorem missed_formula (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A)
    (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) (U : Ω) :
    missed β t Y u J T A U = ∫ W, row β J T U W *
      (wallSignal β t Y u A U - wallSignal β t Y u T W)^2 ∂π₀ := by
  let X := wallSignal β t Y u A
  let F := wallSignal β t Y u T
  have hf : Continuous F := wallSignal_cont β t hc u T
  have hb := bare β t u hu ht hy
    (f := fun W ↦ (X U - F W)^2) ((continuous_const.sub hf).pow 2)
    (fun h V Z ↦ by rw [show F _ = F V from
      signal_fixed β t Y u (Finset.Subset.refl T) h V Z]) U
  refine Eq.trans ?_ hb
  unfold missed
  unfold redraw average meanAt
  refine congrArg (· / parent β (fasten Jᶜ u U) (PinnedHeadTest4D.tilt Y t))
    (integral_congr_ae (.of_forall fun V ↦ ?_))
  let H := fill (fasten Jᶜ u U) V
  change wilsonBoltzmann4D χ β H * (PinnedHeadTest4D.tilt Y t H * (X H - F H)^2) =
    wilsonBoltzmann4D χ β H * (PinnedHeadTest4D.tilt Y t H * (X U - F H)^2)
  have hx : X H = X U := by
    refine redraw_wall β t (Y := Y) (f := fun V ↦ Y V - average β t Y u Y) hs u
      (fun V W h ↦ ⟨hy V W h,by rw [hy V W h]⟩) H U ?_
    intro l _ hl
    simp [H,fill,fasten,hl]
  rw [hx]

theorem two_ends (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) (U V : Ω) :
    let X := wallSignal β t Y u (A \ J)
    common β J T U V * (X U - X V)^2 ≤
      missed β t Y u J T A U + missed β t Y u J T A V := by
  intro X
  have he : X = wallSignal β t Y u A := by
    exact wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y)
      (hc.sub continuous_const) hs u
      (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
  rw [missed_formula β t hc u hs hu ht hy U,missed_formula β t hc u hs hu ht hy V,he]
  exact two_rows β J T U V (wallSignal_cont β t hc u T) _ _

theorem missed_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) :
    average β t Y u (missed β t Y u J T A) =
      wallEnergy β t Y u (A \ J) - wallEnergy β t Y u T := by
  have he : wallSignal β t Y u (A \ J) = wallSignal β t Y u A :=
    wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y) (hc.sub continuous_const) hs u
      (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
  have hw : wallEnergy β t Y u (A \ J) = wallEnergy β t Y u A := by
    rw [wallEnergy,wallEnergy,he]
  rw [missed,move_through β t hc (f := fun V ↦
    (wallSignal β t Y u A V - wallSignal β t Y u T V)^2)
    (((wallSignal_cont β t hc u A).sub (wallSignal_cont β t hc u T)).pow 2),hw]
  exact loss β t hc u (ht.trans hs.1)

set_option maxHeartbeats 800000 in
-- The nested wall densities use all copies of the finite product law.
/-- A source-weighted loss. The two ends need not satisfy any
uniform condition. The square inside includes the exterior change. -/
theorem signed_drop (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) :
    let X := wallSignal β t Y u (A \ J)
    let P := fun U V ↦ common β J T U V * (X U - X V)^2
    average β t Y u (fun U ↦ average β t Y u (P U)) ≤
      2 * (wallEnergy β t Y u (A \ J) - wallEnergy β t Y u T) := by
  intro X P
  let g := missed β t Y u J T A
  let m := average β t Y u g
  have hg := missed_cont β t hc u J T A
  have hx : Continuous X := wallSignal_cont β t hc u _
  have cp : Continuous (fun p : Ω × Ω ↦ P p.1 p.2) :=
    (common_cont β J T).mul (((hx.comp continuous_fst).sub (hx.comp continuous_snd)).pow 2)
  have hi : Continuous (fun U ↦ average β t Y u (P U)) := by
    let w := fun V ↦ wilsonBoltzmann4D χ β (fill u V) * PinnedHeadTest4D.tilt Y t (fill u V)
    have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field u)
    have cc : Continuous (fun p : Ω × Ω ↦ w p.2 * P p.1 (fill u p.2)) :=
      (cw.comp continuous_snd).mul (cp.comp (f := fun z : Ω × Ω ↦ (z.1,fill u z.2))
        (continuous_fst.prodMk ((pin_field u).comp continuous_snd)))
    have ct : Continuous (fun U ↦ ∫ V, w V * P U (fill u V) ∂π₀) :=
      continuous_integral_compact π₀ _ cc
    simp only [average,meanAt,parent,← mul_assoc]
    exact ct.div_const _
  have h (U : Ω) : average β t Y u (P U) ≤ g U + m := by
    have h₁ : Continuous (P U) := cp.comp (f := fun V : Ω ↦ (U,V))
        ((continuous_const (y := U)).prodMk continuous_id)
    refine (ordered_mean β t hc u h₁
      ((continuous_const (y := g U)).add hg) (two_ends β t hc u hs hu ht hy U)).trans_eq ?_
    change average β t Y u (fun V ↦ g U + g V) = g U + m
    rw [expectation_add β t hc u (continuous_const (y := g U)) hg,
      mean_on_fiber β t hc u (fun _ ↦ g U) (g U) (fun _ ↦ rfl)]
  refine (ordered_mean β t hc u hi (hg.add (continuous_const (y := m))) h).trans_eq ?_
  change average β t Y u (fun V ↦ g V + m) = _
  rw [expectation_add β t hc u hg (continuous_const (y := m)),
    mean_on_fiber β t hc u (fun _ ↦ m) m (fun _ ↦ rfl),
    ← missed_mean β t hc u hs ht hy]
  change m + m = 2 * m
  ring

theorem shift_square (β : ℝ) {J T : Finset L} (ht : T ⊆ J)
    (U : Ω) {f : Ω → ℝ} (hf : Continuous f) (x y : ℝ) :
    (∫ W, row β J T U W * (x - y - f W)^2 ∂π₀) =
      (∫ W, row β J T U W * (x - f W)^2 ∂π₀) +
      ((y^2-2*y*x) + 2*y*(∫ W, row β J T U W * f W ∂π₀)) := by
  let k := row β J T U
  have h := row_cont β J T U
  have e : (fun W ↦ k W * (x - y - f W)^2) =
      fun W ↦ k W * (x - f W)^2 + ((y^2-2*y*x) * k W + 2*y*(k W * f W)) := by
    funext W; ring
  have h₀ := integrable_cont (ν := π₀) (h.mul (((continuous_const (y := x)).sub hf).pow 2))
  have h₁ := (integrable_cont (ν := π₀) h).const_mul (y^2-2*y*x)
  have h₂ := (integrable_cont (ν := π₀) (h.mul hf)).const_mul (2*y)
  unfold k at e
  erw [e,integral_add h₀ (h₁.add h₂),integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,row_one β ht U,mul_one]
  rfl

def pairPrice (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (J T A : Finset L) :=
  let X := wallSignal β t Y u (A \ J)
  average β t Y u (fun U ↦ average β t Y u (fun V ↦
    (1 - 2 * common β J T U V) * (X U - X V)^2))

theorem integrate_parameter {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {t : P → ℝ} (ht : Continuous t)
    {h : P → L → Option G} (hh : Continuous (fun z : P × Ω ↦ fill (h z.1) z.2))
    {f : P → Ω → ℝ} (hf : Continuous (fun z : P × Ω ↦ f z.1 z.2)) :
    Continuous (fun p ↦ average β (t p) Y (h p) (f p)) := by
  have hk : Continuous (fun z : P × Ω ↦
      wilsonBoltzmann4D χ β (fill (h z.1) z.2)) :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp hh
  have ha : Continuous (fun z : P × Ω ↦ PinnedHeadTest4D.tilt Y (t z.1) (fill (h z.1) z.2)) :=
    ((ht.comp continuous_fst).mul (hc.comp hh)).rexp
  have hb : Continuous (fun z : P × Ω ↦ f z.1 (fill (h z.1) z.2)) :=
    hf.comp (f := fun z : P × Ω ↦ (z.1,fill (h z.1) z.2)) (continuous_fst.prodMk hh)
  unfold average meanAt parent
  exact (continuous_integral_compact π₀ _ (hk.mul (ha.mul hb))).div
    (continuous_integral_compact π₀ _ (hk.mul ha)) (fun _ ↦ (denominator_pos β _ hc _).ne')

theorem fixed_parameter {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {t : P → ℝ} (ht : Continuous t) (u : L → Option G)
    {f : P → Ω → ℝ} (hf : Continuous (fun z : P × Ω ↦ f z.1 z.2)) :
    Continuous (fun p ↦ average β (t p) Y u (f p)) :=
  integrate_parameter β hc ht (h := fun _ ↦ u) ((pin_field u).comp continuous_snd) hf

set_option maxHeartbeats 800000 in
-- The square expansion involves two independently normalized averages.
/-- The tilted pair integral retains the sign through the difference.
The two mixed terms integrate to zero because of the starting center.
No minimum over exteriors enters this inequality. -/
theorem averaged_rows (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) :
    wallEnergy β t Y u T ≤ pairPrice β t Y u J T A := by
  let X := wallSignal β t Y u (A \ J)
  let F := wallSignal β t Y u T
  let Z := redraw β t Y Jᶜ u F
  let P := fun U V ↦ (1 - 2 * common β J T U V) * (X U - X V)^2
  let g := missed β t Y u J T A
  let a := fun U ↦ (1/2:ℝ) * (X U)^2 + (-1/2:ℝ) * g U
  let b := wallEnergy β t Y u T / 2
  have hx : Continuous X := wallSignal_cont β t hc u _
  have hf : Continuous F := wallSignal_cont β t hc u _
  have hz : Continuous Z := redraw_cont β t hc hf _ _
  have hg : Continuous g := missed_cont β t hc u J T A
  have ha : Continuous a := (continuous_const.mul (hx.pow 2)).add (continuous_const.mul hg)
  have hp : Continuous (fun p : Ω × Ω ↦ P p.1 p.2) :=
    (continuous_const.sub (continuous_const.mul (common_cont β J T))).mul
      (((hx.comp continuous_fst).sub (hx.comp continuous_snd)).pow 2)
  have h₁ : average β t Y u X = 0 := signal_zero β t hc u _
  have h₂ : average β t Y u Z = 0 :=
    (move_through β t hc hf u Jᶜ).trans (signal_zero β t hc u _)
  have h₃ : average β t Y u a = b := by
    unfold a g
    erw [mean_linear β t hc u (hx.pow 2) hg,missed_mean β t hc u hs ht hy]
    change 1/2 * wallEnergy β t Y u (A \ J) + -1/2 * _ = _
    unfold b
    ring
  have hs₀ (U V : Ω) :
      (∫ W, row β J T U W * (X U - X V - F W)^2 ∂π₀) =
      g U + ((X V)^2 - 2 * X V * X U + 2 * X V * Z U) := by
    have he : X = wallSignal β t Y u A :=
      wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y) (hc.sub continuous_const) hs u
        (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
    have h := bare β t u hu ht hy hf (signal_fixed β t Y u (Finset.Subset.refl T)) U
    rw [shift_square β ht U hf,← h]
    unfold g
    rw [missed_formula β t hc u hs hu ht hy,he]
  have hv (U V : Ω) :
      a U + a V + ((-Z U) * X V + (-X U) * Z V) ≤ P U V := by
    have h := two_rows β J T U V hf (X U - X V) (X V - X U)
    rw [hs₀ U V,hs₀ V U] at h
    unfold a P
    linarith only [h]
  have hm (U : Ω) : a U + b ≤ average β t Y u (P U) := by
    have cp : Continuous (P U) := hp.comp (f := fun V : Ω ↦ (U,V))
        ((continuous_const (y := U)).prodMk continuous_id)
    have c₁ := (continuous_const (y := a U)).add ha
    have c₂ := ((continuous_const (y := -Z U)).mul hx).add ((continuous_const (y := -X U)).mul hz)
    refine le_trans (le_of_eq ?_) (ordered_mean β t hc u (c₁.add c₂) cp (hv U))
    change _ = average β t Y u (fun V ↦ a U + a V + (-Z U * X V + -X U * Z V))
    rw [expectation_add β t hc u (f := fun V ↦ a U + a V)
      (g := fun V ↦ -Z U * X V + -X U * Z V) c₁ c₂,
      expectation_add β t hc u (continuous_const (y := a U)) ha,mean_linear β t hc u hx hz,
      mean_on_fiber β t hc u (fun _ ↦ a U) (a U) (fun _ ↦ rfl),h₁,h₂,h₃]
    ring
  have hi : Continuous (fun U ↦ average β t Y u (P U)) :=
    fixed_parameter β hc continuous_const u (f := P) hp
  refine le_trans (le_of_eq ?_) (ordered_mean β t hc u
    (ha.add (continuous_const (y := b))) hi hm)
  change _ = average β t Y u (fun V ↦ a V + b)
  rw [expectation_add β t hc u ha (continuous_const (y := b)),h₃,
    mean_on_fiber β t hc u (fun _ ↦ b) b (fun _ ↦ rfl)]
  unfold b
  ring

theorem price_integrable (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (J T A : Finset L) :
    IntervalIntegrable (fun t ↦ pairPrice β t Y u J T A) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  let I := Set.Icc (0:ℝ) 1
  let B := A \ J
  let X := fun t ↦ wallSignal β t Y u B
  let Q := fun t U V ↦ (1 - 2 * common β J T U V) * (X t U - X t V)^2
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
    have hd : Continuous (fun z : (I × Ω) × Ω ↦ common β J T z.1.2 z.2) :=
      (common_cont β J T).comp (f := fun z : (I × Ω) × Ω ↦ (z.1.2,z.2))
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_const.sub (continuous_const.mul hd)).mul
      (((hx.comp continuous_fst).sub
        (hx.comp (f := fun z : (I × Ω) × Ω ↦ (z.1.1,z.2))
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).pow 2)
  exact fixed_parameter (P := I) β hc (t := fun r ↦ (r : ℝ)) continuous_subtype_val u
    (f := fun (t : I) U ↦ average β t Y u (Q t U))
    (fixed_parameter β hc htc u (f := fun z ↦ Q z.1 z.2) hq)

/-- For an opposite pair of readings x and -y, with x,y positive,
use the unique probabilities making their common mean zero. The
two row normalizers stay separate. -/
def binaryMass (β : ℝ) (J T : Finset L) (U V : Ω) (x y : ℝ) :=
  ∫ W, (x+y) * row β J T U W * row β J T V W /
    (y * row β J T U W + x * row β J T V W) ∂π₀

def possible (β : ℝ) (J T : Finset L) : Set ℝ :=
  {a | ∃ (U V : Ω) (x y : ℝ), 0 < x ∧ 0 < y ∧ a = binaryMass β J T U V x y}

def guaranteed (β : ℝ) (J T : Finset L) : ℝ := sInf (possible β J T)

theorem binary_cont (β : ℝ) (J T : Finset L) (U V : Ω) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Continuous (fun W ↦ (x+y) * row β J T U W * row β J T V W /
      (y * row β J T U W + x * row β J T V W)) := by
  have h := row_cont β J T U
  have k := row_cont β J T V
  exact ((continuous_const.mul h).mul k).div
    ((continuous_const.mul h).add (continuous_const.mul k))
    fun W ↦ (add_pos (mul_pos hy (row_pos β J T U W)) (mul_pos hx (row_pos β J T V W))).ne'

theorem protected_mass (β : ℝ) (J T : Finset L) :
    floorMass β J T ∈ lowerBounds (possible β J T) := by
  rintro _ ⟨U,V,x,y,hx,hy,rfl⟩
  refine (floor_le β J T U V).trans ?_
  have h := row_cont β J T U
  have k := row_cont β J T V
  have c := (h.mul k).div (h.add k) (fun W ↦
    (add_pos (row_pos β J T U W) (row_pos β J T V W)).ne')
  refine integral_mono (integrable_cont c) (integrable_cont (binary_cont β J T U V hx hy))
    fun W ↦ ?_
  have ha := row_pos β J T U W
  have hb := row_pos β J T V W
  rw [div_le_div_iff₀ (add_pos ha hb) (add_pos (mul_pos hy ha) (mul_pos hx hb))]
  linarith only [mul_nonneg (mul_nonneg hx.le (sq_nonneg (row β J T U W))) hb.le,
    mul_nonneg (mul_nonneg hy.le (sq_nonneg (row β J T V W))) ha.le]

theorem guaranteed_le (β : ℝ) (J T : Finset L) (U V : Ω) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    guaranteed β J T ≤ binaryMass β J T U V x y :=
  csInf_le ⟨_,protected_mass β J T⟩ ⟨U,V,x,y,hx,hy,rfl⟩

theorem same_row (β : ℝ) {J T : Finset L} (ht : T ⊆ J) {U V : Ω}
    (h : row β J T U = row β J T V) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    binaryMass β J T U V x y = 1 := by
  unfold binaryMass
  rw [h]
  refine Eq.trans (integral_congr_ae (.of_forall fun W ↦ ?_)) (row_one β ht V)
  have hp := row_pos β J T V W
  rw [div_eq_iff (add_pos (mul_pos hy hp) (mul_pos hx hp)).ne']
  ring

theorem guaranteed_bounds (β : ℝ) {J T : Finset L} (ht : T ⊆ J) :
    0 < guaranteed β J T ∧ guaranteed β J T ≤ 1 := by
  have h := same_row β ht (U := 1) (V := 1) rfl zero_lt_one zero_lt_one
  have hm : (1:ℝ) ∈ possible β J T := ⟨1,1,1,1,zero_lt_one,zero_lt_one,h.symm⟩
  exact ⟨(floor_bounds β ht).1.trans_le
    (le_csInf ⟨1,hm⟩ (protected_mass β J T)),csInf_le ⟨_,protected_mass β J T⟩ hm⟩

theorem binary_loss (β : ℝ) (J T : Finset L) (U V : Ω) {f : Ω → ℝ} (hf : Continuous f)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    binaryMass β J T U V x y * (x * y * (x+y)) ≤
      y * (∫ W, row β J T U W * (x - f W)^2 ∂π₀) +
      x * (∫ W, row β J T V W * (-y - f W)^2 ∂π₀) := by
  have hi := integrable_cont (ν := π₀)
    ((row_cont β J T U).mul (((continuous_const (y := x)).sub hf).pow 2))
  have hj := integrable_cont (ν := π₀)
    ((row_cont β J T V).mul (((continuous_const (y := -y)).sub hf).pow 2))
  erw [binaryMass, ← integral_mul_const, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul y) (hj.const_mul x)]
  refine integral_mono ((integrable_cont (binary_cont β J T U V hx hy)).mul_const _)
    ((hi.const_mul y).add (hj.const_mul x)) fun W ↦ ?_
  have ha := row_pos β J T U W
  have hb := row_pos β J T V W
  rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (mul_pos hy ha) (mul_pos hx hb))]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  linarith only [sq_nonneg (y * row β J T U W * (x-f W) +
    x * row β J T V W * (-y-f W))]

omit [NeZero M] in
/-- A single affine minorant through the zero of the score replaces
pairwise averaging. One-sided ranges and zeros are allowed. -/
theorem support_line {X g : Ω → ℝ} (hx : Continuous X) (hg : ∀ U, 0 ≤ g U)
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ U V, 0 < X U → X V < 0 →
      p * (X U * (-X V) * (X U + -X V)) ≤ (-X V) * g U + X U * g V) :
    ∃ b : ℝ, ∀ U, p * X U ^ 2 + b * X U ≤ g U := by
  obtain ⟨l,_,hl⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hx.continuousOn
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hx.continuousOn
  let S := {a : ℝ | a = -p * X r ∨ ∃ V, X V < 0 ∧ a = (g V - p * X V ^ 2) / X V}
  have hs : S.Nonempty := ⟨-p * X r,Or.inl rfl⟩
  have hb : BddAbove S := by
    refine ⟨-p * X l,?_⟩
    rintro _ (rfl|⟨V,hv,rfl⟩)
    · exact mul_le_mul_of_nonpos_left (hl (Set.mem_univ _)) (neg_nonpos.mpr hp)
    rw [div_le_iff_of_neg hv]
    have hv' : X l ≤ X V := hl (Set.mem_univ V)
    linarith only [hg V,mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hv') (neg_pos.mpr hv).le)]
  refine ⟨sSup S,fun U ↦ ?_⟩
  rcases lt_trichotomy (X U) 0 with hu|hu|hu
  · have hs' : (g U - p * X U ^ 2) / X U ≤ sSup S :=
      le_csSup hb (Or.inr ⟨U,hu,rfl⟩ : (g U - p * X U ^ 2) / X U ∈ S)
    linarith only [(div_le_iff_of_neg hu).mp hs']
  · simpa only [hu,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using hg U
  suffices sSup S ≤ (g U - p * X U ^ 2) / X U by
    linarith only [(le_div_iff₀ hu).mp this]
  apply csSup_le hs
  rintro _ (rfl|⟨V,hv,rfl⟩)
  · rw [le_div_iff₀ hu]
    have hu' : X U ≤ X r := hr (Set.mem_univ U)
    linarith only [hg U,mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hu') hu.le)]
  rw [div_le_iff_of_neg hv,div_mul_eq_mul_div,div_le_iff₀ hu]
  linarith only [h U V hu hv]

set_option maxHeartbeats 800000 in
-- Expand the opposite-sign payments on the normalized fibers.
theorem signed_contraction (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V)
    {p : ℝ} (hp : 0 ≤ p)
    (hpass : ∀ U V, 0 < wallSignal β t Y u A U → wallSignal β t Y u A V < 0 →
      p ≤ binaryMass β J T U V (wallSignal β t Y u A U) (-wallSignal β t Y u A V)) :
    wallEnergy β t Y u T ≤ (1 - p) * wallEnergy β t Y u (A \ J) := by
  let X := wallSignal β t Y u A
  let g := missed β t Y u J T A
  have hx := wallSignal_cont β t hc u A
  have hg := missed_cont β t hc u J T A
  have hn (U : Ω) : 0 ≤ g U := by
    have he := two_ends β t hc u hs hu ht hy U U
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
    unfold g
    linarith only [he]
  have hop (U V : Ω) (h₁ : 0 < X U) (h₂ : X V < 0) :
      p * (X U * (-X V) * (X U + -X V)) ≤ (-X V) * g U + X U * g V := by
    have h := binary_loss β J T U V (wallSignal_cont β t hc u T) h₁ (neg_pos.mpr h₂)
    rw [neg_neg] at h
    unfold g
    rw [missed_formula β t hc u hs hu ht hy U,missed_formula β t hc u hs hu ht hy V]
    exact (mul_le_mul_of_nonneg_right (hpass U V h₁ h₂)
      (mul_nonneg (mul_nonneg h₁.le (neg_pos.mpr h₂).le) (add_pos h₁ (neg_pos.mpr h₂)).le)).trans h
  obtain ⟨b,hb⟩ := support_line hx hn hp hop
  have h := ordered_mean β t hc u
    (((continuous_const (y := p)).mul (hx.pow 2)).add ((continuous_const (y := b)).mul hx)) hg hb
  change average β t Y u (fun V ↦ p * X V ^ 2 + b * X V) ≤ average β t Y u g at h
  rw [mean_linear β t hc u (f := fun V ↦ X V ^ 2) (hx.pow 2) hx,
    signal_zero β t hc u A,mul_zero,add_zero,missed_mean β t hc u hs ht hy] at h
  have he : wallSignal β t Y u (A \ J) = wallSignal β t Y u A :=
    wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y) (hc.sub continuous_const) hs u
      (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
  have hw : wallEnergy β t Y u (A \ J) = wallEnergy β t Y u A := by
    rw [wallEnergy,wallEnergy,he]
  change p * wallEnergy β t Y u A ≤ _ at h
  rw [← hw] at h
  linarith only [h]

theorem across (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T A : Finset L} (hs : screened J A) (hu : ∀ e ∈ J, u e = none) (ht : T ⊆ J)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V) :
    wallEnergy β t Y u T ≤ (1 - guaranteed β J T) * wallEnergy β t Y u (A \ J) :=
  signed_contraction β t hc u hs hu ht hy (guaranteed_bounds β ht).1.le
    fun U V hx hy' ↦ guaranteed_le β J T U V hx (neg_pos.mpr hy')

/-- Width is measured from the central radius, on both sides. -/
def belt (x : Λ) (R b : ℕ) := insidePair x R b 0

def rim (x : Λ) (R a : ℕ) := nearPair x R a 1

def transmissionLoss (β : ℝ) (x : Λ) (R a b : ℕ) :=
  guaranteed β (belt x R b) (rim x R a)

theorem rim_mem (x : Λ) (R a : ℕ) (l : L) :
    l ∈ rim x R a ↔ radius x R l = a := by simp [rim,nearPair]

theorem inclusion (x : Λ) (R : ℕ) {a b : ℕ} (hab : a < b) :
    rim x R a ⊆ belt x R b := by
  intro l hl
  simpa [belt,insidePair,(rim_mem _ _ _ _).mp hl] using hab

theorem one_ring (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {r s : ℕ} (hlt : r < s) (hs : s ≤ R / 32) :
    let Y := origin β R c b σ x u v
    wallEnergy β t Y u (rim x R r) ≤ (1 - transmissionLoss β x R r s) *
      wallEnergy β t Y u (rim x R s) := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hi : (0+1)*s ≤ R/32 := by simpa using hs
  obtain ⟨h₁,h₂⟩ := pair_buffer hr hi hu hv
  obtain ⟨h₃,h₄⟩ := pair_screen x R s 0
  have hy (U V : Ω) (h : ∀ l ∉ insidePair x R s 0, U l = V l) : Y U = Y V :=
    buffered_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) h₁
      (fun l hl _ ↦ (h₂ l hl).2 x (Or.inl rfl)) U V h
  have ho := across β t hc u h₃ (fun e he ↦ (h₂ e he).1)
    (inclusion x R hlt) hy
  rw [← h₄] at ho
  exact ho

def sumLoss (β : ℝ) (x : Λ) (R m : ℕ) (r : ℕ → ℕ) :=
  ∑ j ∈ Finset.range m, transmissionLoss β x R (r j) (r (j + 1))

def passed (β : ℝ) (x : Λ) (R m : ℕ) (r : ℕ → ℕ) :=
  ∏ j ∈ Finset.range m, (1 - transmissionLoss β x R (r j) (r (j + 1)))

theorem passed_nonneg (β : ℝ) (x : Λ) (R m : ℕ) (r : ℕ → ℕ)
    (hs : ∀ j < m, r j < r (j + 1)) :
    0 ≤ passed β x R m r :=
  Finset.prod_nonneg fun j hj ↦
    sub_nonneg.mpr (guaranteed_bounds β (inclusion x R (hs j (Finset.mem_range.mp hj)))).2

theorem exp_along (β : ℝ) (x : Λ) (R m : ℕ) (r : ℕ → ℕ)
    (hs : ∀ j < m, r j < r (j + 1)) :
    passed β x R m r ≤ Real.exp (-sumLoss β x R m r) := by
  unfold sumLoss
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr
    (guaranteed_bounds β (inclusion x R (hs j (Finset.mem_range.mp hj)))).2) fun j _ ↦ ?_
  simpa only [sub_eq_add_neg,add_comm] using
    Real.add_one_le_exp (-transmissionLoss β x R (r j) (r (j + 1)))

set_option maxHeartbeats 800000 in
-- The nested wall densities use all copies of the finite product law.
/-- The width of each ring can be chosen separately. No independent
copy of the physical source or restart of its law occurs here. -/
theorem many_rings (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (m : ℕ) (r : ℕ → ℕ) (hs : ∀ j < m, r j < r (j + 1)) (he : r m ≤ R / 32) :
    let Y := origin β R c b σ x u v
    wallEnergy β t Y u (rim x R (r 0)) ≤ passed β x R m r *
      wallEnergy β t Y u (rim x R (r m)) := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  induction m with
  | zero => simp [passed]
  | succ m ih =>
    have hp := hs m (Nat.lt_succ_self m)
    have h₀ := ih (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)) (hp.le.trans he)
    have h₁ := one_ring β t hr c b σ x hu hv hp he
    have hm : passed β x R (m+1) r = passed β x R m r *
        (1 - transmissionLoss β x R (r m) (r (m+1))) := Finset.prod_range_succ _ m
    rw [hm,mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_left h₁
      (passed_nonneg β x R m r (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))))

theorem rim_order {R : ℕ} (hr : 128 ≤ R) (x : Λ) {u : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) {r : ℕ} (hr' : r ≤ R / 32) :
    admissibleOrder (rim x R r).toList u (rim x R r) := by
  refine ⟨Finset.nodup_toList _,?_⟩
  intro l hl
  have hm := Finset.mem_toList.mp hl
  have hh := (rim_mem _ _ _ _).mp hm
  unfold radius Nat.dist at hh
  exact ⟨(hu l).mpr (by omega),hm⟩

def observedPrice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (x : Λ) (R a b : ℕ) :=
  ∫ t in (0:ℝ)..1, pairPrice β t Y u (belt x R b) (rim x R a) (throughPair x R b 0)

theorem observed_pass (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {d a r : ℕ} (hd : d ≤ a) (ha : a < r) (hr' : r ≤ R / 32) :
    let Y := origin β R c b σ x u v
    (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (rim x R d)) ≤ observedPrice β Y u x R a r := by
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
  refine intervalIntegral.integral_mono_on zero_le_one hi
    (price_integrable β hc u (belt x R r) (rim x R a) (throughPair x R r 0)) ?_
  intro t _
  have hs : F t ≤ wallEnergy β t Y u (rim x R a) := by
    rcases hd.eq_or_lt with he|hlt
    · rw [← he]
    exact (one_ring β t hr c b σ x hu hv hlt (ha.le.trans hr')).trans
      (mul_le_of_le_one_left (wall_nonneg β t hc u _)
        (sub_le_self _ (guaranteed_bounds β (inclusion x R hlt)).1.le))
  exact hs.trans (averaged_rows β t hc u (pair_screen x R r 0).1
    (fun l hl ↦ (h₂ l hl).1) (inclusion x R ha) hy)

theorem paid_pass (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {a : ℕ} (m : ℕ) (r : ℕ → ℕ) (ha : a < r 0)
    (hs : ∀ j < m, r j < r (j + 1)) (he : r m ≤ R / 32) :
    let Y := origin β R c b σ x u v
    (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (rim x R a)) ≤
      passed β x R m r * scalePrice β R c := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := one_range β hr hR c b σ x hu hv
  have h₀ : r 0 ≤ R / 32 := by
    suffices ∀ j ≤ m, r 0 ≤ r j from (this m le_rfl).trans he
    intro j
    induction j with
    | zero => exact fun _ ↦ le_rfl
    | succ j ih => exact fun h ↦ (ih (by omega)).trans (hs j h).le
  let F := fun t ↦ wallEnergy β t Y u (rim x R a)
  have hv₀ := rim_order hr x hu (ha.le.trans h₀)
  have hi : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    have h₁ : F = fun t ↦
        runCost β Y u (1/10) true (rim x R a).toList u t +
        runCost β Y u (1/10) false (rim x R a).toList u t :=
      funext fun t ↦ (pass_energy β t hc u (1/10) ho hv₀
        (fun _ h ↦ Finset.mem_toList.mpr h)).symm
    rw [h₁]
    exact (time_integrable β hc u _ ho hv₀ true).add (time_integrable β hc u _ ho hv₀ false)
  let p := passed β x R m r
  have hp : 0 ≤ p := passed_nonneg β x R m r hs
  have step (t : ℝ) : F t ≤ p * remaining β t Y u := by
    have h₁ := one_ring β t hr c b σ x hu hv ha h₀
    have h₂ := (guaranteed_bounds β (inclusion x R ha)).1
    have h₃ : F t ≤ wallEnergy β t Y u (rim x R (r 0)) :=
      h₁.trans (mul_le_of_le_one_left (wall_nonneg β t hc u _)
        (sub_le_self _ h₂.le))
    refine h₃.trans ((many_rings β t hr c b σ x hu hv m r hs he).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (wall_le β t hc u 0 ho (rim_order hr x hu he) (fun _ h ↦ Finset.mem_toList.mpr h)) hp
  have hj := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hh := intervalIntegral.integral_mono_on zero_le_one hi (hj.const_mul p)
    (fun t _ ↦ step t)
  rw [intervalIntegral.integral_const_mul] at hh
  change (∫ s in (0:ℝ)..1, F (1-s)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left (f := F),sub_self,sub_zero]
  exact hh.trans (mul_le_mul_of_nonneg_left (held_pressure β hc u ho) hp)

theorem five_weights {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1 / 2) :
    ∑ i ∈ Finset.range 5, q^i ≤ 2 := by
  refine (Finset.sum_le_sum (s := Finset.range 5)
    fun i _ ↦ pow_le_pow_left₀ hq h i).trans ?_
  norm_num [Finset.sum_range_succ]

theorem reduce_passes (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {R D : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (m : ℕ) (r : ℕ → ℕ) (ha : 4 * D < r 0) (hs : ∀ j < m, r j < r (j + 1))
    (he : r m ≤ R / 32) :
    wallPrice β q (origin β R c b σ x u v) u 5 (nearPair x R D) ≤
      2 * min (passed β x R m r * scalePrice β R c)
        (observedPrice β (origin β R c b σ x u v) u x R (4*D) (r 0)) := by
  let H := min (passed β x R m r * scalePrice β R c)
        (observedPrice β (origin β R c b σ x u v) u x R (4*D) (r 0))
  have h₀ : r 0 ≤ R / 32 := by
    suffices ∀ j ≤ m, r 0 ≤ r j from (this m le_rfl).trans he
    intro j
    induction j with
    | zero => exact fun _ ↦ le_rfl
    | succ j ih => exact fun h ↦ (ih (by omega)).trans (hs j h).le
  have both (d : ℕ) (hd : d ≤ 4 * D) :
      (∫ s in (0:ℝ)..1, wallEnergy β (1-s) (origin β R c b σ x u v) u (rim x R d)) ≤ H :=
    le_min (paid_pass β hr hR c b σ x hu hv m r (lt_of_le_of_lt hd ha) hs he)
      (observed_pass β hr hR c b σ x hu hv hd ha h₀)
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
-- The nested wall densities use all copies of the finite product law.
/-- A bound on the literal five clean integrals from ordinary free
rings alone. The offsets may vary with the origin. The logarithmic
test in the last clause is sufficient. Positivity at fixed cutoff
does not establish its growth. -/
theorem five_rings {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    q * R ≤ 1 ∧ ∀ (n : ℕ) (b σ : Fin n → Bool)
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
    ∀ (N : Fin n → ℕ) (r : Fin n → ℕ → ℕ),
      (∀ j, 4 * D < r j 0) → (∀ j k, k < N j → r j k < r j (k+1)) →
      (∀ j, r j (N j) ≤ R / 32) →
      let B := ∑ j, min (passed β (x j) R (N j) (r j) * scalePrice β R c)
        (observedPrice β (Z j) (u j) (x j) R (4*D) (r j 0))
      wall ≤ 2*B ∧ clean ≤ 3*B + ε*n/4 ∧
      ((∀ j, Real.log (scalePrice β R c) ≤ sumLoss β (x j) R (N j) (r j)) →
        clean ≤ (3 + ε/4)*n) := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (1/5) (by norm_num) (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hz hm'
  intro R β M₂ q
  refine ⟨hm.1,?_⟩
  intro n b σ x sep u v hu hv E he Y Z clean wall N r ha hs hend B
  have h₀ : m + R/2 ≤ R + 2 := hz.2.1
  have h₁ : R/2 < M₂ := hz.2.2.1
  have h₂ : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : (2:ℝ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
  have hq' : q ≤ 1 / 2 := by
    have hl : q * R ≤ 1 := hm.1
    linarith only [hl,mul_le_mul_of_nonneg_left hr hq]
  have hw : wall ≤ 2*B := by
    unfold B
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ reduce_passes β hq hq' h₂ h₁ c
      (b j) (σ j) (x j) (hu j) (hv j) (N j) (r j) (ha j) (hs j) (hend j)
  have hc : clean ≤ 3*B + ε*n/4 := by
    obtain ⟨h₃,h₄⟩ := hm.2 n b σ x sep u v hu hv E he
    have hh : |wall - clean| ≤ 1/5 * (clean + wall + ε*n) := h₃.trans h₄
    linarith only [(abs_le.mp hh).1,hw]
  refine ⟨hw,hc,?_⟩
  intro hl
  have hcost (j : Fin n) :
      min (passed β (x j) R (N j) (r j) * scalePrice β R c)
        (observedPrice β (Z j) (u j) (x j) R (4*D) (r j 0)) ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (exp_along β (x j) R (N j) (r j) (hs j))
      (show 0 ≤ scalePrice β R c by unfold scalePrice; positivity)).trans ?_
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (hl j))
  have hB : B ≤ n := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hcost j)
  linarith only [hc,hB]

end
end Aperanton.WilsonRingLoss4D
