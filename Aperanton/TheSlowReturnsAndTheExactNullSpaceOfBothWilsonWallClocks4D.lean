import Aperanton.NeighborhoodsOfPrescribedExteriorsAndTheGrowthOfFiveWilsonWalls4D

/-!
# Returns on an entire pair of walls

The exterior assignment is the same throughout an experiment. The Gibbs
density is compared only along the free recorded coordinates, so that
the part of the log weight outside the shell need not be bounded.
-/

namespace Aperanton.WilsonReturnBand4D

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

def cost2 (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (f : Ω → ℝ) :=
  pairing β t Y u f f

theorem sub_left (β t : ℝ) {Y f g h : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    pairing β t Y u (fun V ↦ f V - g V) h = pairing β t Y u f h - pairing β t Y u g h := by
  unfold pairing
  simp only [sub_mul]
  exact avg_sub β t hc u (hf.mul hh) (hg.mul hh)

theorem sub_right (β t : ℝ) {Y f g h : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    pairing β t Y u h (fun V ↦ f V - g V) = pairing β t Y u h f - pairing β t Y u h g := by
  unfold pairing
  simp only [mul_sub]
  exact avg_sub β t hc u (hh.mul hf) (hh.mul hg)

theorem defect (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (hf : Continuous f) (A : Finset L) :
    cost2 β t Y u (fun V ↦ f V - redraw β t Y A u f V) =
      cost2 β t Y u f - pairing β t Y u f (redraw β t Y A u f) := by
  have hg := redraw_cont β t hc hf A u
  unfold cost2
  rw [sub_left β t (h := fun V ↦ f V - redraw β t Y A u f V) hc u hf hg (hf.sub hg),
    sub_right β t hc u hf hg hf,
    sub_right β t hc u hf hg hg,
    WilsonWallNeighborhood4D.flip β t Y u (redraw β t Y A u f) f,
    ← paired_redraw β t hc u A hf hf]
  ring

theorem redraw_symmetric (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (hf : Continuous f) (hg : Continuous g) (A : Finset L) :
    pairing β t Y u (redraw β t Y A u f) g = pairing β t Y u f (redraw β t Y A u g) := by
  rw [WilsonWallNeighborhood4D.flip β t Y u _ g,paired_redraw β t hc u A hg hf,
    paired_redraw β t hc u A hf hg,WilsonWallNeighborhood4D.flip]

/-- On the reference conditional Haar space, a function that misses B
gets the same mean from records A and A minus B. No assertion about
commuting Wilson redraws is used. -/
theorem forget (u : L → Option G) (A B : Finset L) {g : Ω → ℝ}
    (hg : ∀ U V : Ω, (∀ l ∉ B, U l = V l) → g U = g V) :
    redraw 0 0 (fun _ ↦ 0) A u g = redraw 0 0 (fun _ ↦ 0) (A \ B) u g := by
  funext U
  unfold redraw average meanAt parent
  have he (V : Ω) : g (fill (fasten A u U) V) = g (fill (fasten (A \ B) u U) V) := by
    apply hg
    intro l hl
    simp [fill,fasten,hl]
  simp only [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,zero_mul,PinnedHeadTest4D.tilt]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun V ↦ ?_
  change Real.exp 0 * (Real.exp 0 * g (fill (fasten A u U) V)) =
    Real.exp 0 * (Real.exp 0 * g (fill (fasten (A \ B) u U) V))
  rw [he]

theorem haar_step (u : L → Option G) (A B : Finset L) {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ U V : Ω, (∀ l ∉ B, U l = V l) → g U = g V) :
    let Y : Ω → ℝ := fun _ ↦ 0
    let P := fun T ↦ redraw 0 0 Y T u f
    cost2 0 0 Y u (P A) ≤ cost2 0 0 Y u (P (A \ B)) + cost2 0 0 Y u (fun U ↦ f U - g U) := by
  intro Y P
  let Z := A \ B
  have hc : Continuous Y := continuous_const
  have ha : Continuous (P A) := redraw_cont 0 0 hc hf _ _
  have hz : Continuous (P Z) := redraw_cont 0 0 hc hf _ _
  have h1 : pairing 0 0 Y u (P Z) (P A) = pairing 0 0 Y u (P Z) f := by
    apply pull 0 0 hc u A hz hf
    intro U V
    change average 0 0 Y (fasten Z u (fill (fasten A u U) V)) f = _
    have e : fasten Z u (fill (fasten A u U) V) = fasten Z u U := by
      ext l
      by_cases hl : l ∈ Z
      · simp [fasten,fill,hl,(Finset.mem_sdiff.mp hl).1]
      simp [fasten,hl]
    rw [e]; rfl
  have h2 : pairing 0 0 Y u (P A) g = pairing 0 0 Y u (P Z) g := by
    unfold P Y Z
    rw [redraw_symmetric 0 0 continuous_const u hf hg,
      redraw_symmetric 0 0 continuous_const u hf hg (A \ B),forget u A B hn]
  have h3 : pairing 0 0 Y u (P A) f = pairing 0 0 Y u (P A) (P A) :=
    (WilsonWallNeighborhood4D.flip _ _ _ _ _ _).trans (paired_redraw _ _ hc u _ hf hf)
  have h4 : pairing 0 0 Y u (P Z) f = pairing 0 0 Y u (P Z) (P Z) :=
    (WilsonWallNeighborhood4D.flip _ _ _ _ _ _).trans (paired_redraw _ _ hc u _ hf hf)
  have h := square_minorant 0 0 hc u (ha.sub hz) (hf.sub hg) 1
  change 2 * 1 * pairing 0 0 Y u (fun V ↦ P A V - P Z V) (fun V ↦ f V - g V) -
    1^2 * pairing 0 0 Y u (fun V ↦ P A V - P Z V) (fun V ↦ P A V - P Z V) ≤ _ at h
  rw [sub_left 0 0 (h := fun V ↦ f V - g V) hc u ha hz (hf.sub hg),sub_right 0 0 hc u hf hg ha,
    sub_right 0 0 hc u hf hg hz,sub_left 0 0 (h := fun V ↦ P A V - P Z V) hc u ha hz (ha.sub hz),
    sub_right 0 0 hc u ha hz ha,sub_right 0 0 hc u ha hz hz,
    WilsonWallNeighborhood4D.flip 0 0 Y u (P A) (P Z),h1,h2,h3,h4] at h
  change pairing 0 0 Y u (P A) (P A) ≤ pairing 0 0 Y u (P Z) (P Z) + _
  change pairing 0 0 Y u (P A) (P A) ≤ pairing 0 0 Y u (P Z) (P Z) +
    pairing 0 0 Y u (f - g) (f - g)
  linarith only [h]


def Covers (T : Finset L) (B : Fin 19 → Finset L) :=
  (∀ d, B d ⊆ T) ∧ ∀ e ∈ T, ∃ d, e ∈ B d

def Reads (T : Finset L) (f : Ω → ℝ) :=
  ∀ U V : Ω, (∀ e ∈ T, U e = V e) → f U = f V

theorem haar_cover (u : L → Option G) {T : Finset L} {B : Fin 19 → Finset L}
    (hv : Covers T B) {f : Ω → ℝ} (hf : Continuous f) (hr : Reads T f)
    {g : Fin 19 → Ω → ℝ} (hg : ∀ d, Continuous (g d))
    (hn : ∀ d (U V : Ω), (∀ l ∉ B d, U l = V l) → g d U = g d V) :
    let Y : Ω → ℝ := fun _ ↦ 0
    let m := average 0 0 Y u f
    average 0 0 Y u (fun U ↦ (f U - m)^2) ≤
      average 0 0 Y u (fun U ↦ ∑ d, (f U - g d U)^2) := by
  intro Y m
  have hc : Continuous Y := continuous_const
  let W := fun s : Finset (Fin 19) ↦ T \ s.biUnion B
  let C := fun A ↦ cost2 0 0 Y u (redraw 0 0 Y A u f)
  let Z := fun d ↦ cost2 0 0 Y u (fun U ↦ f U - g d U)
  have hs (s : Finset (Fin 19)) : C T ≤ C (W s) + ∑ d ∈ s, Z d := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | @insert d s hd ih =>
      have h : C (W s) ≤ C (W s \ B d) + Z d := haar_step u (W s) (B d) hf (hg d) (hn d)
      have he : W (insert d s) = W s \ B d := by
        ext l
        simp [W]
        tauto
      rw [he, Finset.sum_insert hd, ← add_assoc]
      exact ih.trans (add_le_add_left h _)
  have he : W Finset.univ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hl
    obtain ⟨i,hi⟩ := hv.2 l ha
    exact hb (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have ha : redraw 0 0 Y T u f = f := by
    funext U
    exact mean_on_fiber 0 0 hc _ _ _ fun V ↦ hr _ _ fun e h ↦ by simp [fill,fasten,h]
  have hb : redraw 0 0 Y ∅ u f = fun _ ↦ m := by
    funext U
    rw [redraw,show fasten ∅ u U = u by ext; simp [fasten]]
  have h := hs Finset.univ
  rw [he] at h
  unfold C cost2 pairing at h
  rw [ha,hb,mean_on_fiber 0 0 hc u (fun _ ↦ m * m) (m * m) (fun _ ↦ rfl)] at h
  rw [shifted_square 0 0 hc u hf,draw_sum 0 0 hc u
    (g := fun d V ↦ (f V - g d V)^2) (fun d ↦ (hf.sub (hg d)).pow 2)]
  unfold scatter m
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,pow_two]
  exact sub_le_iff_le_add'.mpr h

def touches (T : Finset L) :=
  Finset.univ.filter (fun p : Plaquette4D (cube4 M) ↦ ∃ e ∈ plaqBoundary p, e ∈ T)

def ratio (β : ℝ) (T : Finset L) := Real.exp (4 * |β| * (touches T).card)

theorem raw_ratio (β : ℝ) (T : Finset L) (U V : Ω) (h : ∀ l ∉ T, U l = V l) :
    wilsonBoltzmann4D χ β U ≤ ratio β T * wilsonBoltzmann4D χ β V := by
  let d := fun p ↦ χ (plaquetteHolonomy4D U p) - χ (plaquetteHolonomy4D V p)
  have he : ∑ p, d p = ∑ p ∈ touches T, d p := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p hp hn ↦ ?_
    have hw := face_local U V p fun e hl ↦ h e
      (fun h' ↦ hn (Finset.mem_filter.mpr ⟨hp,e,hl,h'⟩))
    unfold d
    rw [hw,sub_self]
  have h₁ : β * ∑ p, d p ≤ 4 * |β| * (touches T).card := by
    rw [he,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ |β| * 4) ?_) ?_
    · intro p _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add (su2_abs_charPlaq_le_two _)
        (su2_abs_charPlaq_le_two _)).trans (by norm_num))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
    ratio,← Real.exp_add,Real.exp_le_exp]
  simp only [d,Finset.sum_sub_distrib] at h₁
  unfold Klitys.plaqSum
  linarith only [h₁]


theorem haar_formula (u : L → Option G) (f : Ω → ℝ) :
    average 0 0 (fun _ ↦ 0) u f = ∫ V, f (fill u V) ∂π₀ := by
  unfold average meanAt parent
  simp [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,PinnedHeadTest4D.tilt]
  rfl

def FreeShell (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  (∀ e ∈ T, u e = none) ∧ ∀ U V : Ω, (∀ e ∉ T, U e = V e) → Y U = Y V

theorem compare (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    (hf : Continuous f) (hg : Continuous g) (hp : ∀ U, 0 ≤ f U) (hq : ∀ U, 0 ≤ g U)
    (h : ∀ U, average 0 0 (fun _ ↦ 0) (fasten Tᶜ u U) f ≤
      average 0 0 (fun _ ↦ 0) (fasten Tᶜ u U) g) :
    average β t Y u f ≤ ratio β T * average β t Y u g := by
  rw [← move_through β t hc hf u Tᶜ, ← move_through β t hc hg u Tᶜ,
    ← expectation_scale β t hc u (redraw_cont β t hc hg _ _)]
  refine ordered_mean β t hc u (redraw_cont β t hc hf _ _)
    (continuous_const.mul (redraw_cont β t hc hg _ _)) ?_
  intro U
  let k := fasten Tᶜ u U
  let w := fun V ↦ wilsonBoltzmann4D χ β (fill k V) * PinnedHeadTest4D.tilt Y t (fill k V)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field k)
  obtain ⟨V,_,hm⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set Ω).Nonempty) hw.continuousOn
  have hz : 0 < w V := mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _)
  have hr : 0 < ratio β T := Real.exp_pos _
  have h₁ (W : Ω) : w W ≤ ratio β T * w V := by
    have e (l) (hl : l ∉ T) : fill k W l = fill k V l := by simp [fill,k,fasten,hl]
    unfold w PinnedHeadTest4D.tilt
    rw [hs.2 _ _ e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (raw_ratio β T _ _ e) (Real.exp_pos _).le
  have hi : (∫ W, f (fill k W) ∂π₀) ≤ ∫ W, g (fill k W) ∂π₀ := by
    simpa only [haar_formula] using h U
  have cf : Continuous (fun W ↦ f (fill k W)) := hf.comp (pin_field k)
  have cg : Continuous (fun W ↦ g (fill k W)) := hg.comp (pin_field k)
  have hi₁ : (∫ W, w W * f (fill k W) ∂π₀) ≤
      ratio β T * ∫ W, w W * g (fill k W) ∂π₀ := by
    calc
      _ ≤ ∫ W, ratio β T * w V * f (fill k W) ∂π₀ :=
        integral_mono (integrable_cont (hw.mul cf)) (integrable_cont (continuous_const.mul cf))
          fun W ↦ mul_le_mul_of_nonneg_right (h₁ W) (hp _)
      _ = ratio β T * w V * ∫ W, f (fill k W) ∂π₀ := integral_const_mul _ _
      _ ≤ ratio β T * w V * ∫ W, g (fill k W) ∂π₀ :=
        mul_le_mul_of_nonneg_left hi (mul_pos hr hz).le
      _ ≤ _ := by
        rw [mul_assoc,← integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono (integrable_cont (continuous_const.mul cg))
          (integrable_cont (hw.mul cg)) fun W ↦
            mul_le_mul_of_nonneg_right (hm (Set.mem_univ W)) (hq _)) hr.le
  change average β t Y k f ≤ ratio β T * average β t Y k g
  unfold average meanAt
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (denominator_pos β t hc k).le
  simp only [parent,w,mul_assoc] at hi₁ ⊢
  exact hi₁


theorem comparison (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (hf : Continuous f) (hr : Reads T f) (hz : average β t Y u f = 0) :
    cost2 β t Y u f ≤ ratio β T * ∑ d,
      cost2 β t Y u (fun V ↦ f V - redraw β t Y (Finset.univ \ B d) u f V) := by
  let g := fun d ↦ redraw β t Y (Finset.univ \ B d) u f
  have hg (d) : Continuous (g d) := redraw_cont β t hc hf _ _
  have hn (d) (U V : Ω) (h : ∀ l ∉ B d, U l = V l) : g d U = g d V := by
    have e : fasten (Finset.univ \ B d) u U = fasten (Finset.univ \ B d) u V := by
      funext l
      by_cases hl : l ∈ B d
      · simp [fasten,hl]
      simp [fasten,hl,h l hl]
    unfold g redraw
    rw [e]
  let m := average 0 0 (fun _ ↦ 0) u f
  let a := fun U ↦ (f U - m)^2
  let b := fun U ↦ ∑ d, (f U - g d U)^2
  have ca : Continuous a := (hf.sub continuous_const).pow 2
  have cb : Continuous b := continuous_finsetSum _ (fun d _ ↦ (hf.sub (hg d)).pow 2)
  have h (U : Ω) : average 0 0 (fun _ ↦ 0) (fasten Tᶜ u U) a ≤
      average 0 0 (fun _ ↦ 0) (fasten Tᶜ u U) b := by
    have e : average 0 0 (fun _ ↦ 0) (fasten Tᶜ u U) f = m := by
      unfold m
      rw [haar_formula,haar_formula]
      apply integral_congr_ae
      refine .of_forall fun W ↦ hr _ _ (fun l hl ↦ ?_)
      simp [fill,fasten,hl]
    have h₁ := haar_cover (fasten Tᶜ u U) hv hf hr hg hn
    dsimp only at h₁
    rw [e] at h₁
    exact h₁
  have he := compare β t hc hs ca cb (fun _ ↦ sq_nonneg _) (fun _ ↦
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) h
  unfold a b at he
  rw [draw_sum β t hc u (g := fun d V ↦ (f V - g d V)^2)
    (fun d ↦ (hf.sub (hg d)).pow 2),shifted_square β t hc u hf] at he
  unfold scatter at he
  rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,zero_sub] at he
  simp only [pow_two] at he
  exact (le_add_of_nonneg_right (mul_self_nonneg (-m))).trans he

def gap (β : ℝ) (T : Finset L) := (19 * ratio β T)⁻¹

theorem gap_bounds (β : ℝ) (T : Finset L) : 0 < gap β T ∧ gap β T ≤ 1 / 19 := by
  have h : 1 ≤ ratio β T := Real.one_le_exp (by positivity)
  have hp : 0 < ratio β T := zero_lt_one.trans_le h
  unfold gap
  refine ⟨by positivity,?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h])

omit [NeZero M] in
theorem fixed_by (T : Finset L) {f : Ω → ℝ} (hr : Reads T f) (u : L → Option G)
    (U V : Ω) : f (fill (fasten T u U) V) = f U :=
  hr _ _ fun l hl ↦ by simp [fill,fasten,hl]

theorem rayleigh (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (hf : Continuous f) (hr : Reads T f) (hz : average β t Y u f = 0) :
    pairing β t Y u f (shellOp β t Y u T B f) ≤ (1 - gap β T) * cost2 β t Y u f := by
  have h := comparison β t hc hs hv hf hr hz
  simp_rw [defect β t hc u hf] at h
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [op_pair β t hc u T B hf hf (fixed_by T hr u)]
  have hp : 0 < ratio β T := Real.exp_pos _
  unfold gap
  field_simp
  linarith only [h]


theorem op_square (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L)
    (hf : Continuous f) (hr : Reads T f) :
    cost2 β t Y u (shellOp β t Y u T B f) ≤ pairing β t Y u f (shellOp β t Y u T B f) := by
  let g := shellOp β t Y u T B f
  let F := fun d ↦ redraw β t Y (Finset.univ \ B d) u f
  have cg : Continuous g := op_ct β t hc u T B hf
  have h (d) : 2 * pairing β t Y u g (F d) - pairing β t Y u g g ≤
      pairing β t Y u f (F d) := by
    have h := square_minorant β t hc u cg
      (redraw_cont β t hc hf (Finset.univ \ B d) u) 1
    unfold F
    rw [paired_redraw β t hc u _ hf hf]
    linarith only [h]
  have e : pairing β t Y u g g = (1 / 19:ℝ) * ∑ d, pairing β t Y u g (F d) :=
    op_pair β t hc u T B cg hf (fixed_read _ _ _ _ T _)
  have w := Finset.sum_le_sum (s := Finset.univ) fun d _ ↦ h d
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at w
  rw [op_pair β t hc u T B hf hf (fixed_by T hr u)]
  change pairing β t Y u g g ≤ (1 / 19:ℝ) * ∑ d, pairing β t Y u f (F d)
  linarith only [w,e]


theorem chain_reads (β t : ℝ) (Y : Ω → ℝ)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) :
    Reads T (WilsonWallNeighborhood4D.chain β t Y u T B n) := by
  intro U V h
  have he : fasten T u U = fasten T u V := by
    funext l
    by_cases hl : l ∈ T
    · simp [fasten,hl,h l hl]
    simp [fasten,hl]
  rw [← chain_fixed β t Y u T B n U 1,he,chain_fixed]

theorem geometric (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B) (n : ℕ) :
    traceAt β t Y u T B (n + 1) ≤ (1 - gap β T) * traceAt β t Y u T B n := by
  have hf := chain_ct β t hc u T B n
  have hr := chain_reads β t Y u T B n
  exact (op_square β t hc u T B hf hr).trans
    (rayleigh β t hc hs hv hf hr (trace_zero β t hc u T B n))

theorem return_pos (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) :
    0 ≤ returns β Y u T B n := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  have h := chain_ct β t hc u T B n
  have he := ordered_mean β t hc u (f := fun _ ↦ 0) (g := fun V ↦
    WilsonWallNeighborhood4D.chain β t Y u T B n V *
      WilsonWallNeighborhood4D.chain β t Y u T B n V) continuous_const
    (h.mul h) (fun _ ↦ mul_self_nonneg _)
  rw [mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)] at he
  exact he

theorem ceiling (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B) (n : ℕ) :
    returns β Y u T B n ≤ (1 - gap β T)^n * amount β Y u T := by
  induction n with
  | zero =>
    simp only [returns,amount,traceAt,WilsonWallNeighborhood4D.chain,pairing,
      wallEnergy,sq,pow_zero,one_mul]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    have h : 0 ≤ 1 - gap β T := by linarith only [(gap_bounds β T).2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih h)
    unfold returns
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (trace_time β hc u T B _)
      ((trace_time β hc u T B _).const_mul _) fun t _ ↦ geometric β t hc hs hv _

theorem tendsto_zero (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B) :
    Tendsto (returns β Y u T B) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith only [(gap_bounds β T).2] : 0 ≤ 1 - gap β T)
    (by linarith only [(gap_bounds β T).1])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using h.mul_const (amount β Y u T))
    (return_pos β hc u T B) (ceiling β hc hs hv)

theorem held_free (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i : ℕ} (hi : i < R / 32) :
    FreeShell (origin β R c b σ x u v) u (rim x R i) := by
  have hj : (0 + 1) * (i + 1) ≤ R / 32 := by omega
  obtain ⟨ha,hb⟩ := pair_buffer hr hj hu hv
  have hh := inclusion x R (Nat.lt_succ_self i)
  refine ⟨fun l hl ↦ (hb l (hh hl)).1,?_⟩
  intro U V h
  exact buffered_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x)
    ha (fun l hl _ ↦ (hb l hl).2 x (Or.inl rfl)) U V
    (fun l hl ↦ h l (fun hl' ↦ hl (hh hl')))

theorem joined_free (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    {i : ℕ} (hi : i < R / 32) :
    FreeShell (source β R c b σ x) blank (joined x R i) := by
  refine ⟨fun _ _ ↦ rfl,?_⟩
  apply outside_fixed (· ∈ joined x R i)
  intro l h
  obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp h
  refine (both_miss β R c b σ x l ?_).2
  have hh := (pair_buffer hr (i := 0) (D := i + 1) (by omega)
    (cover (x k) R 1) (cover (x k) R 1)).2 l (inclusion (x k) R (Nat.lt_succ_self i) he)
  intro a
  by_cases eq : a = k
  · exact hh.2 (x a) (.inl (congrArg x eq))
  exact hh.2 (x a) (.inr (sep a k eq))


theorem fixed_iff (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (hf : Continuous f) (hr : Reads T f) (hz : average β t Y u f = 0) :
    shellOp β t Y u T B f = f ↔ ∀ U, f U = 0 := by
  constructor
  · intro he U
    have h := rayleigh β t hc hs hv hf hr hz
    rw [he] at h
    change cost2 β t Y u f ≤ _ at h
    by_contra hn
    have ha : f (fill u U) = f U := hr _ _ fun l hl ↦ by simp [fill,hs.1 l hl]
    have hp : 0 < cost2 β t Y u f := positive_of_compatible β t hc u
      (f := fun V ↦ f V * f V) (hf.mul hf) (fun _ ↦ mul_self_nonneg _) (V := U)
      (by rw [ha,← pow_two]; exact sq_pos_of_ne_zero hn)
    linarith only [h,mul_pos (gap_bounds β T).1 hp]
  intro he
  funext U
  rw [he,shellOp,redraw]
  apply mean_on_fiber β t hc
  intro V
  have h (d) (W : Ω) : redraw β t Y (Finset.univ \ B d) u f W = 0 :=
    mean_on_fiber β t hc _ _ _ (fun _ ↦ he _)
  simp only [h,Finset.sum_const_zero,mul_zero]

/-- The actual finite signed residual. The factor j+7 keeps the fast
power at six, one degree above the terminal scale. -/
def slow (H : ℕ → ℝ) (j : ℕ) : ℝ :=
  max 0 ((((j:ℝ) + 7) * H (j + 1) - (j + 1:ℝ) * H j) / 6)

def w (j : ℕ) : ℝ :=
  ((j:ℝ) + 1) * ((j:ℝ) + 2) * ((j:ℝ) + 3) * ((j:ℝ) + 4) * ((j:ℝ) + 5) * ((j:ℝ) + 6)

def load5 (j : ℕ) : ℝ :=
  6 * ((j:ℝ) + 2) * ((j:ℝ) + 3) * ((j:ℝ) + 4) * ((j:ℝ) + 5) * ((j:ℝ) + 6)

def band (H : ℕ → ℝ) (b : ℕ) :=
  ∑ j ∈ Finset.range b, load5 j * slow H j

theorem telescope (H : ℕ → ℝ) (b : ℕ) :
    w b * H b ≤ 720 * H 0 + band H b := by
  have h (j : ℕ) : w (j + 1) * H (j + 1) - w j * H j ≤ load5 j * slow H j := by
    have he : 0 ≤ load5 j := by unfold load5; positivity
    unfold slow
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) he)
    unfold w load5
    push_cast
    ring
  have hh := Finset.sum_le_sum (s := Finset.range b) (fun j _ ↦ h j)
  rw [Finset.sum_range_sub (fun j ↦ w j * H j),show w 0 = 720 by norm_num [w]] at hh
  exact sub_le_iff_le_add'.mp hh


/-- A moment representation is only needed to use spectral distribution
information. The actual finite return test below uses no spectral oracle. -/
def moment (x : I₁) (j : ℕ) := (1 - (x:ℝ))^(2 * j)
def Represents (H : ℕ → ℝ) (μ : Measure I₁) :=
  ∀ j, H j = ∫ x, moment x j ∂μ

theorem atom (H : ℕ → ℝ) (μ : Measure I₁) [IsFiniteMeasure μ]
    (hm : Represents H μ) (hd : Tendsto H atTop (𝓝 0)) :
    μ.real {x | (x:ℝ) = 0} = 0 := by
  let A := {x : I₁ | (x:ℝ) = 0}
  have ha : MeasurableSet A := isClosed_eq continuous_subtype_val continuous_const |>.measurableSet
  have hh (j) : μ.real A ≤ H j := by
    rw [hm,← integral_indicator_one ha]
    have hc : Continuous (fun x : I₁ ↦ moment x j) :=
      (continuous_const.sub continuous_subtype_val).pow _
    refine integral_mono ((integrable_const _).indicator ha) (integrable_cont hc) ?_
    intro x
    by_cases h : (x:ℝ) = 0
    · rw [Set.indicator_of_mem (show x ∈ A from h),Pi.one_apply]
      simp [h,moment]
    rw [Set.indicator_of_notMem (show x ∉ A from h)]
    exact pow_nonneg (sub_nonneg.mpr x.property.2) _
  exact le_antisymm (ge_of_tendsto hd (Filter.Eventually.of_forall hh)) measureReal_nonneg

theorem band_moment (H : ℕ → ℝ) (μ : Measure I₁) [IsFiniteMeasure μ]
    (hm : Represents H μ) (j : ℕ) :
    slow H j ≤ μ.real {x | (x:ℝ) ≤ 6 / (j + 7:ℝ)} := by
  let A := {x : I₁ | (x:ℝ) ≤ 6 / (j + 7:ℝ)}
  have ha : MeasurableSet A := isClosed_le continuous_subtype_val continuous_const |>.measurableSet
  have hi (k : ℕ) : Integrable (fun x : I₁ ↦ moment x k) μ :=
    integrable_cont (show Continuous (fun x : I₁ ↦ moment x k) from
      (continuous_const.sub continuous_subtype_val).pow _)
  refine max_le measureReal_nonneg ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6),hm,hm,← integral_indicator_one ha,
    ← integral_const_mul,← integral_const_mul,← integral_sub ((hi _).const_mul _)
      ((hi _).const_mul _),← integral_mul_const]
  refine integral_mono (((hi _).const_mul _).sub ((hi _).const_mul _))
    (((integrable_const _).indicator ha).mul_const _) fun x ↦ ?_
  have hx : 0 ≤ 1 - (x:ℝ) := sub_nonneg.mpr x.property.2
  have he : 1 - (x:ℝ) ≤ 1 := sub_le_self _ x.property.1
  have hp : 0 ≤ moment x j := pow_nonneg hx _
  have hu : moment x j ≤ 1 := pow_le_one₀ hx he
  have e : moment x (j + 1) = moment x j * (1 - (x:ℝ))^2 := by
    unfold moment
    rw [Nat.mul_add,Nat.mul_one,pow_add]
  have eq : ((j:ℝ) + 7) * moment x (j + 1) - ((j:ℝ) + 1) * moment x j =
      (6 - ((j:ℝ) + 7) * (x:ℝ) * (2 - (x:ℝ))) * moment x j := by rw [e]; ring
  rw [eq]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h,Pi.one_apply]
    have h₁ : 0 ≤ ((j:ℝ) + 7) * (x:ℝ) * (2 - (x:ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) x.property.1) (by linarith only [hx])
    linarith only [mul_nonneg h₁ hp,hu]
  rw [Set.indicator_of_notMem h,zero_mul]
  apply mul_nonpos_of_nonpos_of_nonneg _ hp
  have h₁ : 6 < (x:ℝ) * ((j:ℝ) + 7) :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < j + 7)).mp (lt_of_not_ge h)
  have h₂ := mul_nonneg (show 0 ≤ (x:ℝ) * ((j:ℝ) + 7) from le_trans (by norm_num) h₁.le) hx
  linarith only [h₁,h₂]


def factor : ℝ := 6 * 28^5

theorem one_slice (k : ℕ) (H : ℕ → ℝ) (hn : ∀ j, 0 ≤ H j) :
    slice5 k * H (horizon k) ≤
      factor * (720 * H 0 + band H (horizon k) / horizon k) := by
  let b := horizon k
  have hb : (1:ℝ) ≤ b := by
    exact_mod_cast (show 1 ≤ b by unfold b horizon; omega)
  have hp : (0:ℝ) < b := zero_lt_one.trans_le hb
  have hk : (k:ℝ) + 17 ≤ 28 * b := by
    exact_mod_cast (show k + 17 ≤ 28 * b by unfold b horizon; omega)
  have hs : slice5 k ≤ factor * (b:ℝ)^5 := by
    have h : slice5 k ≤ 6 * ((k:ℝ) + 17)^5 := by
      apply sub_nonneg.mp
      unfold slice5
      ring_nf
      positivity
    refine h.trans ?_
    unfold factor
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 5) (by norm_num)
  have ht : (b:ℝ)^6 ≤ w b := by
    unfold w
    apply sub_nonneg.mp
    ring_nf
    positivity
  refine (mul_le_mul_of_nonneg_right hs (hn b)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_div_cancel₀ _ hp.ne']
  have hu : 720 * H 0 ≤ (b:ℝ) * (720 * H 0) :=
    le_mul_of_one_le_left (mul_nonneg (by norm_num) (hn _)) hb
  linarith only [hu,mul_le_mul_of_nonneg_right ht (hn b),telescope H b]

def excess (H : ℕ → ℝ) (A : ℝ) (b : ℕ) :=
  (∑ j ∈ Finset.range b,
    load5 j * max 0 (slow H j - A * (6 / (j + 7:ℝ))^5)) / b

theorem clipped (H : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A) {b : ℕ} (hb : 0 < b) :
    band H b / b ≤ 6^6 * A + excess H A b := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  unfold excess band
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hp,← Finset.sum_sub_distrib]
  have h (j : ℕ) :
      load5 j * slow H j - load5 j * max 0 (slow H j - A * (6 / (j + 7:ℝ))^5) ≤
      6^6 * A := by
    rw [← mul_sub]
    have hm : load5 j ≤ 6 * ((j:ℝ) + 7)^5 := by
      unfold load5
      apply sub_nonneg.mp
      ring_nf
      positivity
    refine (mul_le_mul_of_nonneg_left
      (show slow H j - max 0 (slow H j - A * (6 / (j + 7:ℝ))^5) ≤ A * (6 / (j + 7:ℝ))^5
        by linarith only [le_max_right (0:ℝ) (slow H j - A * (6 / (j + 7:ℝ))^5)])
      (by unfold load5; positivity : 0 ≤ load5 j)).trans ?_
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ A * (6 / (j + 7:ℝ))^5)).trans ?_
    apply le_of_eq
    field_simp
  refine (Finset.sum_le_sum fun j _ ↦ h j).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]


theorem spectral_test (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T : Finset L} (hs : FreeShell Y u T)
    {B : Fin 19 → Finset L} (hv : Covers T B)
    (μ : Measure I₁) [IsFiniteMeasure μ] (hm : Represents (returns β Y u T B) μ)
    {A : ℝ} {b : ℕ}
    (hl : ∀ j < b, μ.real {x | 0 < (x:ℝ) ∧ (x:ℝ) ≤ 6 / (j + 7:ℝ)} ≤
      A * (6 / (j + 7 : ℝ)) ^ 5) :
    excess (returns β Y u T B) A b = 0 := by
  have hz := atom _ μ hm (tendsto_zero β hc hs hv)
  unfold excess
  refine (congrArg (· / (b:ℝ)) (Finset.sum_eq_zero ?_)).trans (zero_div _)
  intro j hj
  let a := 6 / (j + 7:ℝ)
  have he : {x : I₁ | (x:ℝ) ≤ a} ⊆
      {x : I₁ | (x:ℝ) = 0} ∪ {x : I₁ | 0 < (x:ℝ) ∧ (x:ℝ) ≤ a} := by
    intro x hx
    exact x.property.1.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h,hx⟩)
  have h := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  rw [hz,zero_add] at h
  have hh := (band_moment _ μ hm j).trans (h.trans (hl j (Finset.mem_range.mp hj)))
  rw [max_eq_left (sub_nonpos.mpr hh),mul_zero]

def unpaid (β : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ) (A : ℝ) :=
  ∑ i ∈ Finset.range J,
    excess (returns β Y u (T i) (B i)) A (horizon (J - (i + 1)))

theorem delay_upper (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ)
    {A : ℝ} (ha : 0 ≤ A) (ht : ∀ i < J, amount β Y u (T i) ≤ A) :
    delayed β Y u T B J ≤
      factor * ((720 + 6^6) * A * J + unpaid β Y u T B J A) := by
  have h (i : ℕ) (hi : i ∈ Finset.range J) :
      let H := returns β Y u (T i) (B i)
      let k := J - (i + 1)
      slice5 k * H (horizon k) ≤
        factor * ((720 + 6^6) * A + excess H A (horizon k)) := by
    intro H k
    have he : H 0 = amount β Y u (T i) := by
      simp only [H,returns,amount,traceAt,WilsonWallNeighborhood4D.chain,pairing,wallEnergy,sq]
    refine (one_slice k H (return_pos β hc u _ _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity)
    linarith only [he,ht i (Finset.mem_range.mp hi),
      clipped H ha (show 0 < horizon k by unfold horizon; omega)]
  unfold delayed unpaid
  refine (Finset.sum_le_sum (s := Finset.range J) h).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)


local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

def budget (c : Bool → ℝ) (b₀ : ℝ) :=
  (1024 * (|(c false)⁻¹| + |(c true)⁻¹|) + 20736 * |costSlope b₀|) * 64^5

theorem total_scale {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ} (hb : 2 * slopeC ≤ b₀)
    (hd : ∀ m, -slopeC ≤ db m) (ht : Tendsto db atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (D : ℕ) (c : Bool → ℝ) :
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let J := R / 32 - 4 * D
      scalePrice (sched b₀ db m) R c * J ≤ budget c b₀ * weight6 J := by
  let A := 1024 * (|(c false)⁻¹| + |(c true)⁻¹|)
  let B := |costSlope b₀|
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (256 * D + 256)]
      with m hR hp hm
  intro R J
  have hz : m + R / 2 ≤ R + 2 := hR.2.1
  have hr : 128 ≤ R := by omega
  have he : (R:ℝ) ≤ 64 * J := by exact_mod_cast (show R ≤ 64 * J by unfold J; omega)
  have hb' := beta_band hb hd (show m ≤ R + 2 by omega) (by omega) (le_of_lt hp)
  have htop : |sched b₀ db m| * (R:ℝ)^3 ≤ B * (R:ℝ)^5 := by
    have hl : |sched b₀ db m| ≤ B * R := hb'.trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (by positivity))
    refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (R:ℝ)^3)).trans ?_
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ R by omega)) (by decide : 3 + 1 ≤ 5)) (abs_nonneg _)
  have ht' : scalePrice (sched b₀ db m) R c ≤ (A + 20736 * B) * (R:ℝ)^5 := by
    unfold scalePrice A
    linarith only [htop]
  have hw : (J:ℝ)^6 ≤ weight6 J := by
    unfold weight6
    apply sub_nonneg.mp
    ring_nf
    positivity
  refine (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg J)).trans ?_
  have h₁ : (R:ℝ)^5 * J ≤ 64^5 * weight6 J := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 5)
      (Nat.cast_nonneg J)).trans ?_
    rw [mul_pow,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  change (A + 20736 * B) * (R:ℝ)^5 * J ≤ (A + 20736 * B) * 64^5 * weight6 J
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (by unfold A B; positivity)


/-- Both five-pass costs and the retained signed sum. The only unpaid
terms are the positive excesses of finite signed differences. -/
theorem physical_excess {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
      let A := scalePrice β R c * n
      let L₀ := factor * (720 + 6^6) * budget c b₀
      weight6 J * allEnds β q Z blank (fun i ↦ T (i * D)) ≤
        (ε / 4 + 2 * L₀) * n * weight6 J +
        2 * factor * unpaid β Z blank (fun i ↦ T (4 * D + i)) B J A) ∧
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
    let L₀ := factor * (720 + 6^6) * budget c b₀
    let U := ∑ j, unpaid β (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i))
      (B j) J (scalePrice β R c)
    weight6 J * A ≤ (ε / 4 + 2 * L₀) * n * weight6 J + 2 * factor * U ∧
    weight6 J * C ≤ (ε + 6 * L₀) * n * weight6 J + 6 * factor * U) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_delayed (M₁ := M₁) hℓ hδ hb hd ht hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    total_scale (M₁ := M₁) hℓ hδ hb hd ht hK D c, eventually_ge_atTop 256]
    with m hm hx hscale hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hM : R / 2 < M₂ := hx.2.2.1
  have he : scalePrice β R c * J ≤ budget c b₀ * weight6 J := hscale
  have hp : 0 ≤ scalePrice β R c := by unfold scalePrice; positivity
  have hf : 0 ≤ factor := by unfold factor; positivity
  refine ⟨hm.1,hm.2.1,?_⟩
  intro n b σ x sep
  obtain ⟨h₁,h₂⟩ := hm.2.2 n b σ x sep
  constructor
  · intro B hB Z T A L₀
    have htop : ∀ i < J, amount β Z blank (T (4 * D + i)) ≤ A :=
      fun _ _ ↦ torus_top β hr hM c b σ x _
    have hdel := delay_upper β (source_cont β R c b σ x) blank (fun i ↦ T (4 * D + i))
      B J (mul_nonneg hp (Nat.cast_nonneg n)) htop
    have ha := h₁ B hB
    change weight6 J * allEnds β q Z blank (fun i ↦ T (i * D)) ≤
      ε / 4 * n * weight6 J + 2 * delayed β Z blank (fun i ↦ T (4 * D + i)) B J at ha
    refine ha.trans ?_
    unfold L₀ A
    have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ factor * (720 + 6^6) * n by positivity)
    linarith only [hdel,hs]
  intro u v hu hv E hE B hB Y Z A C L₀ U
  let W := fun j i ↦ rim (x j) R (4 * D + i)
  let F := fun j ↦ delayed β (Z j) (u j) (W j) (B j) J
  let H := fun j ↦ unpaid β (Z j) (u j) (W j) (B j) J (scalePrice β R c)
  have hj (j) : F j ≤ L₀ * weight6 J + factor * H j := by
    have hc : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    have htop : ∀ i < J, amount β (Z j) (u j) (W j i) ≤ scalePrice β R c :=
      fun i hi ↦ held_top β hr hM c (b j) (σ j) (x j) (hu j) (hv j)
        (k := 4 * D + i) (by unfold J at hi; omega)
    refine (delay_upper β hc (u j) (W j) (B j) J hp htop).trans ?_
    have hs := mul_le_mul_of_nonneg_left he (show 0 ≤ factor * (720 + 6^6) by positivity)
    unfold H L₀
    linarith only [hs]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hj j
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hsum
  change ∑ j, F j ≤ n * (L₀ * weight6 J) + factor * U at hsum
  have h₃ : weight6 J * A ≤ ε / 4 * n * weight6 J + 2 * ∑ j, F j ∧
      weight6 J * C ≤ ε * n * weight6 J + 6 * ∑ j, F j := h₂ u v hu hv E hE B hB
  constructor
  · linarith only [h₃.1,hsum]
  · linarith only [h₃.2,hsum]

end
end Aperanton.WilsonReturnBand4D
