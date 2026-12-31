import Aperanton.TheTwoSignsOfTheWilsonPredictionTransportedAcrossAnOrdinaryRing4D
import Aperanton.PlaquetteLargeFieldRate4D
import Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D

/-!
# The action remaining after a positive tilt of either signed Wilson source

All local changes count only the links that are free under the first assignment.
The second boundary action is kept in the score.
-/

namespace Aperanton.WilsonLateTilt4D
open Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D
  (abs_sum_plaquettes_sub_le)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (icnrParTransSpatialPlaq)
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
  (card_coreBox)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D (coreBoxAt)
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

def arc (a b : G) := su2Angle (a⁻¹*b)

theorem commute_angle (a b : G) : su2Angle (a*b) = su2Angle (b*a) := by
  have h := charPlaq_conj G su2FundRep a (b*a)
  have he : χ (a*b) = χ (b*a) := by
    simpa only [← mul_assoc, mul_inv_cancel_right] using h
  rw [su2_charPlaq_eq_two_cos,su2_charPlaq_eq_two_cos] at he
  have hf : Real.cos (su2Angle (a*b)) = Real.cos (su2Angle (b*a)) := by linarith
  simpa only [Real.arccos_cos (su2Angle_nonneg _) (su2Angle_le_pi _)]
    using congrArg Real.arccos hf

theorem arc_inv (a b : G) : arc a⁻¹ b⁻¹ = arc a b := by
  unfold arc
  rw [inv_inv,commute_angle, ← su2Angle_inv (b⁻¹*a),mul_inv_rev,inv_inv]

theorem arc_mul (a b c d : G) : arc (a*b) (c*d) ≤ arc a c + arc b d := by
  have h := su2_angle_mul_le (b⁻¹ * (a⁻¹*c) * b) (b⁻¹*d)
  rw [commute_angle (b⁻¹ * (a⁻¹*c)) b,← mul_assoc b b⁻¹,mul_inv_cancel,one_mul] at h
  unfold arc
  exact le_trans (le_of_eq (congrArg su2Angle (by group :
    (a*b)⁻¹ * (c*d) = b⁻¹ * (a⁻¹*c) * b * (b⁻¹*d)))) h

theorem arc_trace (a b : G) : |χ a - χ b| ≤ 2 * arc a b := by
  have h := su2_angle_mul_le a (a⁻¹*b)
  have k := su2_angle_mul_le b (a⁻¹*b)⁻¹
  rw [mul_inv_cancel_left] at h
  rw [su2Angle_inv, mul_inv_rev,inv_inv,mul_inv_cancel_left] at k
  rw [su2_charPlaq_eq_two_cos,su2_charPlaq_eq_two_cos,← mul_sub,abs_mul,abs_of_pos
    (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_) (by norm_num)
  unfold arc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem arc_bilin (a b c d : G) :
    |curvBilinear χ a b - curvBilinear χ c d| ≤ 4*(arc a c + arc b d) := by
  have h := arc_mul a⁻¹ b c⁻¹ d
  rw [arc_inv] at h
  unfold curvBilinear
  have hi := abs_le.mp (arc_trace (a⁻¹*b) (c⁻¹*d))
  have hj := abs_le.mp (arc_trace (a*b) (c*d))
  exact abs_le.mpr ⟨by linarith [arc_mul a b c d],by linarith [arc_mul a b c d]⟩

omit [NeZero M] in
theorem arc_face {r : ℝ} {U V : Ω} (h : ∀ e, arc (U e) (V e) ≤ r)
    (z : Λ) (i j : Fin 4) :
    arc (orientedPlaqHolonomy4D U z i j) (orientedPlaqHolonomy4D V z i j) ≤ 4*r := by
  unfold orientedPlaqHolonomy4D
  refine le_trans (arc_mul _ _ _ _) ?_
  rw [arc_inv]
  rw [show 4*r = (r+r+r)+r by ring]
  refine add_le_add ((arc_mul _ _ _ _).trans ?_) (h _)
  rw [arc_inv]
  exact add_le_add ((arc_mul _ _ _ _).trans (add_le_add (h _) (h _))) (h _)

omit [NeZero M] in
theorem arc_head {r : ℝ} {U V : Ω} (h : ∀ e, arc (U e) (V e) ≤ r)
    (z : Λ) (b : Bool) :
    |electricMagnetic b z U - electricMagnetic b z V| ≤ 144*r := by
  let i : Fin 4 := if b then 2 else 1
  let j : Fin 4 := if b then 3 else 2
  let A := fun W : Ω ↦ orientedPlaqHolonomy4D W z 0 1
  let B := fun W : Ω ↦ orientedPlaqHolonomy4D W z i j
  let C := fun W : Ω ↦ icnrParTransSpatialPlaq W z i j
  have h₁ : arc (A U) (A V) ≤ 4*r := arc_face h z 0 1
  have h₂ : arc (B U) (B V) ≤ 4*r := arc_face h z i j
  have h₃ : arc (C U) (C V) ≤ 6*r := by
    unfold C icnrParTransSpatialPlaq
    refine le_trans (arc_mul _ _ _ _) ?_
    rw [arc_inv,show 6*r = r+4*r+r by ring]
    exact add_le_add ((arc_mul _ _ _ _).trans (add_le_add (h _) (arc_face h _ i j))) (h _)
  change |WilsonContactHead.raw i j z U - WilsonContactHead.raw i j z V| ≤ _
  rw [WilsonContactHead.raw_eq,WilsonContactHead.raw_eq]
  change |(2*curvBilinear χ (A U) (C U) - 2*curvBilinear χ (A U) (B U)) -
    (2*curvBilinear χ (A V) (C V) - 2*curvBilinear χ (A V) (B V))| ≤ _
  have ha := abs_le.mp (arc_bilin (A U) (C U) (A V) (C V))
  have hb := abs_le.mp (arc_bilin (A U) (B U) (A V) (B V))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def free (x : Λ) (R : ℕ) :=
  Finset.univ.filter (fun l : L ↦ torusInfDist M x l.1 ≤ 4 * R / 5)

theorem free_card (x : Λ) {R : ℕ} (hR : 1 ≤ R) :
    (free x R).card ≤ 10368 * R^4 := by
  let B := (Finset.range (R+1)).biUnion (skin x)
  let f := fun l : L ↦ (((l.1, ⟨(0,1),by decide⟩) : Plaquette4D (cube4 M)), l.2)
  have hc : (free x R).card ≤ (B ×ˢ (Finset.univ : Finset (Fin 4))).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro l hl
      have hd := (Finset.mem_filter.mp hl).2
      refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨torusInfDist M x l.1,Finset.mem_range.mpr (by omega),?_⟩,Finset.mem_univ _⟩
      exact (skin_mem x _ _).mpr rfl
    intro l _ k _ he
    exact Prod.ext (congrArg (fun p ↦ p.1.1) he) (congrArg (fun p ↦ p.2) he)
  have hk : B.card ≤ (R+1) * (48 * (3*R)^3) := by
    refine (Finset.card_biUnion_le).trans ?_
    have h (i : ℕ) (hi : i ∈ Finset.range (R+1)) : (skin x i).card ≤ 48 * (3*R)^3 := by
      have hi' := Finset.mem_range.mp hi
      refine (plaqDistShell_surface_card_le_cubic.2.1 (fun _ : Fin 1 ↦ x) i).trans ?_
      rw [mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    simpa using Finset.sum_le_sum h
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hc
  refine hc.trans ((Nat.mul_le_mul_right 4 hk).trans ?_)
  calc
    _ ≤ 2*R * (48*(3*R)^3) * 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem action_change {x : Λ} {R : ℕ} {u : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (U V : Ω) :
    |Klitys.plaqSum χ (fill u U) - Klitys.plaqSum χ (fill u V)| ≤
      24 * ((free x R).card : ℝ) := by
  have h (a b c d a' b' c' d' : G) :
      |χ (a'*b'*c'⁻¹*d'⁻¹) - χ (a*b*c⁻¹*d⁻¹)| ≤ 4 :=
    (abs_sub _ _).trans ((add_le_add (su2_abs_charPlaq_le_two _)
      (su2_abs_charPlaq_le_two _)).trans (by norm_num))
  refine le_trans (abs_sum_plaquettes_sub_le (s := χ) (M := Set.univ)
    (show (0:ℝ) ≤ 4 by norm_num) (Set.mem_univ _)
    (fun a b c d a' b' c' d' _ _ _ _ ↦ h a b c d a' b' c' d')
    (fun l : L ↦ torusInfDist M x l.1 ≤ 4 * R / 5)
    (U₁ := fill u V) (U₂ := fill u U) ?_ (fun _ _ ↦ Set.mem_univ _)) ?_
  · intro l hl
    cases he : u l with
    | none => exact False.elim (hl ((hu l).mp he))
    | some a => simp [fill,he]
  unfold free
  exact le_of_eq (by ring)

def neighborhood (x : Λ) (R : ℕ) (U : Ω) (r : ℝ) : Set Ω :=
  (free x R : Set L).pi fun e ↦ (fun g ↦ (U e)⁻¹ * g) ⁻¹' {g : G | su2Angle g < r}

theorem neighborhood_mass (x : Λ) (R : ℕ) (U : Ω) {r : ℝ} (hr : 0 < r)
    (hp : r ≤ Real.pi) :
    (r^3/(6*Real.pi^3))^(free x R).card ≤ (π₀).real (neighborhood x R U r) := by
  unfold neighborhood
  rw [measureReal_def,linkHaar4D,Measure.pi_pi_finset]
  simp_rw [measure_preimage_mul]
  rw [Finset.prod_const,ENNReal.toReal_pow]
  exact pow_le_pow_left₀ (by positivity) (su2_ball_mass_ge hr hp) _

theorem close_fill {x : Λ} {R : ℕ} {u : L → Option G} (hu : throughRadius x (4 * R / 5) u)
    {U V : Ω} {r : ℝ} (hr : 0 < r) (hv : V ∈ neighborhood x R U r) (l : L) :
    arc (fill u U l) (fill u V l) ≤ r := by
  by_cases hl : torusInfDist M x l.1 ≤ 4 * R / 5
  · simpa only [fill,(hu l).mpr hl,Option.getD_none] using
      (show arc (U l) (V l) < r from hv l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)).le
  cases he : u l with
  | none => exact False.elim (hl ((hu l).mp he))
  | some a => simpa [fill,he,arc,su2Angle_one] using hr.le


theorem source_change (β : ℝ) {R : ℕ} (hR : 1 ≤ R) (hM : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {U V : Ω} {r : ℝ}
    (ht : (R : ℝ) * r ≤ 1) (h : ∀ e, arc (U e) (V e) ≤ r) :
    let S := source β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x)
    |S U - S V| ≤ 4608 * |(c b)⁻¹| * (R:ℝ)^4 := by
  intro S
  have h₁ (z : Λ) : |centeredHead β b z U - centeredHead β b z V| ≤ 144*r := by
    unfold centeredHead
    rw [sub_sub_sub_cancel_right]
    exact arc_head h z b
  have h₂ : |amplitude R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) 0| =
      (R:ℝ)*32*|(c b)⁻¹| := by
    cases σ <;> simp [amplitude,div_eq_mul_inv,abs_mul,mul_comm (32:ℝ)]
  simp only [S,source,Fin.sum_univ_one,← mul_sub,abs_mul,h₂,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun z _ ↦ h₁ z))) (by positivity)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,coreBoxAt,Finset.card_map,card_coreBox hM]
  have hk : (((R / 2 + 1)^4:ℕ):ℝ) ≤ (R:ℝ)^4 := by
    exact_mod_cast Nat.pow_le_pow_left (show R/2+1 ≤ R by omega) 4
  calc
    _ = 4608 * |(c b)⁻¹| * (((R / 2 + 1)^4:ℕ):ℝ) * (R*r) := by ring
    _ ≤ 4608 * |(c b)⁻¹| * (R:ℝ)^4 * 1 :=
      (mul_le_mul_of_nonneg_left ht (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) zero_le_one)
    _ = _ := mul_one _

theorem origin_change {β : ℝ} (hb : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) (hM : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {U V : Ω} {r : ℝ} (hr : 0 < r) (ht : (R : ℝ) * r ≤ 1) (h : V ∈ neighborhood x R U r) :
    let Y := origin β R c b σ x u v
    Y (fill u U) - Y (fill u V) ≤
      4608 * |(c b)⁻¹| * (R:ℝ)^4 + 48*β*(free x R).card := by
  intro Y
  have h₁ := (abs_le.mp (source_change β hR hM c b σ x ht (close_fill hu hr h))).2
  have h₂ := mul_le_mul_of_nonneg_left
    (abs_le.mp (action_change hv (fill u U) (fill u V))).2 hb
  have h₃ := mul_le_mul_of_nonneg_left
    (abs_le.mp (action_change hu (fill u V) (fill u U))).2 hb
  simp only [Y,origin,mixed,boundaryLog,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,Real.log_exp]
  linarith only [h₁,h₂,h₃]

/-- The underlying reference keeps the first exterior on every pinned coordinate.
The discarded Haar coordinates integrate to one. -/
def base (β : ℝ) (u : L → Option G) (U : Ω) :=
  wilsonBoltzmann4D χ β (fill u U)

theorem base_cont (β : ℝ) (u : L → Option G) : Continuous (base β u) :=
  (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp (pin_field u)

theorem base_pos (β : ℝ) (u : L → Option G) :
    0 < ∫ U, base β u U ∂π₀ :=
  integral_pos_cont (base_cont β u) (fun _ ↦ wilsonBoltzmann4D_pos _ _ _)

/-- No normalizer has been set to one. This is the upper tangent estimate at
the actual tilted conditional mean, with its ordinary partition retained. -/
theorem tangent (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) :
    parent β u (PinnedHeadTest4D.tilt Y t) ≤
      (∫ U, base β u U ∂π₀) * Real.exp (t * average β t Y u Y) := by
  let w := fun U ↦ base β u U * PinnedHeadTest4D.tilt Y t (fill u U)
  let f := fun U ↦ Y (fill u U)
  let m := average β t Y u Y
  have hw : Continuous w :=
    (base_cont β u).mul ((PinnedHeadTest4D.tilt_cont t hc).comp (pin_field u))
  have hf : Continuous f := hc.comp (pin_field u)
  have hm : (∫ U, w U * f U ∂π₀) = m * (∫ U, w U ∂π₀) := by
    have hm' : m = (∫ U, w U * f U ∂π₀) / ∫ U, w U ∂π₀ := by
      simp only [m,w,f,base,average,meanAt,parent,mul_assoc]
      rfl
    exact ((eq_div_iff (ne_of_gt (show 0 < ∫ U, w U ∂π₀ from
      denominator_pos β t hc u))).mp hm').symm
  have h (U : Ω) : w U * (1 + t*m) - w U * f U * t ≤ base β u U * Real.exp (t*m) := by
    calc
      _ = w U * (t*(m-f U)+1) := by ring
      _ ≤ w U * Real.exp (t*(m-f U)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
          (mul_pos (wilsonBoltzmann4D_pos χ β (fill u U)) (Real.exp_pos (t * f U))).le
      _ = _ := by
        change base β u U * Real.exp (t*f U) * _ = _
        rw [mul_assoc,← Real.exp_add,show t*f U + t*(m-f U) = t*m by ring]
  have hi := integral_mono (μ := π₀)
    (((integrable_cont hw).mul_const (1+t*m)).sub
      ((integrable_cont (hw.mul hf)).mul_const t))
    ((integrable_cont (base_cont β u)).mul_const (Real.exp (t*m))) h
  simp only [Pi.sub_apply,Pi.mul_apply] at hi
  rw [integral_sub ((integrable_cont hw).mul_const _)
    ((integrable_cont (f := fun U ↦ w U * f U) (hw.mul hf)).mul_const _),
    integral_mul_const,integral_mul_const,
    integral_mul_const,hm] at hi
  change (∫ U, w U ∂π₀) ≤ (∫ U, base β u U ∂π₀) * Real.exp (t*m)
  linarith only [hi]

theorem base_floor {β : ℝ} (hb : 0 ≤ β) {x : Λ} {R : ℕ}
    {u : L → Option G} (hu : throughRadius x (4 * R / 5) u) (V : Ω) :
    (∫ U, base β u U ∂π₀) * Real.exp (-(24*β*(free x R).card)) ≤ base β u V := by
  let z := Real.exp (-(24*β*(free x R).card))
  have h (U : Ω) : base β u U * z ≤ base β u V := by
    unfold base z
    rw [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
      ← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (action_change hu U V)).2 hb]
  have hi := integral_mono (μ := π₀)
    ((integrable_cont (base_cont β u)).mul_const z) (integrable_const (base β u V)) h
  rw [integral_mul_const,integral_const,probReal_univ,one_smul] at hi
  exact hi

theorem tube_measurable (x : Λ) (R : ℕ) (U : Ω) (r : ℝ) :
    MeasurableSet (neighborhood x R U r) := by
  refine MeasurableSet.pi (Set.to_countable _) (fun l _ ↦ ?_)
  exact (isOpen_lt continuous_su2Angle continuous_const).measurableSet.preimage
    (continuous_const.mul continuous_id).measurable

theorem cap_volume {β : ℝ} (hb : 1 ≤ β) (x : Λ) (R : ℕ) (U : Ω) :
    Real.exp (-(418*β*(free x R).card)) ≤
      (π₀).real (neighborhood x R U (Real.exp (-6 * β))) := by
  have hπ : 6 * Real.pi ^ 3 ≤ Real.exp (400*β) := by
    have hk := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 3
    linarith only [hb,hk,Real.add_one_le_exp (400*β)]
  have hr : Real.exp (-6 * β) ≤ Real.pi :=
    (Real.exp_le_one_iff.mpr (by linarith)).trans (by linarith [Real.pi_gt_three])
  refine le_trans ?_ (neighborhood_mass x R U (Real.exp_pos _) hr)
  rw [show -(418*β*((free x R).card:ℝ)) = (free x R).card * (-418*β) by ring,
    Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hπ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,show -418*β + 400*β = (↑(3:ℕ):ℝ)*(-6 * β) by ring]

/-- A lower bound under the ordinary conditional Wilson law, for every
exterior and every centre configuration. All crossing faces are included. -/
theorem ordinary_tube {β : ℝ} (hb : 1 ≤ β) {x : Λ} {R : ℕ} {u : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (U : Ω) :
    (∫ V, base β u V ∂π₀) * Real.exp (-(442*β*(free x R).card)) ≤
      ∫ V in neighborhood x R U (Real.exp (-6 * β)), base β u V ∂π₀ := by
  let C := ∫ V, base β u V ∂π₀
  let A := neighborhood x R U (Real.exp (-6 * β))
  let y := C * Real.exp (-(24*β*(free x R).card))
  have hy : 0 ≤ y := mul_nonneg (base_pos β u).le (Real.exp_pos _).le
  calc
    _ = Real.exp (-(418*β*(free x R).card)) * y := by
      unfold y C
      rw [mul_left_comm,← Real.exp_add]
      congr 2
      ring
    _ ≤ (π₀).real A * y := mul_le_mul_of_nonneg_right (cap_volume hb x R U) hy
    _ = ∫ _ in A, y ∂π₀ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ _ := setIntegral_mono_on (integrable_const _)
      (integrable_cont (base_cont β u)).integrableOn (tube_measurable _ _ _ _)
      (fun V _ ↦ base_floor (zero_le_one.trans hb) hu V)

theorem tilted_tube_lower {β t : ℝ} (hb : 1 ≤ β) (ht : 0 ≤ t) {x : Λ} {R : ℕ}
    {u : L → Option G} (hu : throughRadius x (4 * R / 5) u) {Y : Ω → ℝ}
    (hc : Continuous Y) (U : Ω) {H : ℝ}
    (h : ∀ V ∈ neighborhood x R U (Real.exp (-6 * β)),
      Y (fill u U) - Y (fill u V) ≤ H) :
    (∫ V, base β u V ∂π₀) * Real.exp (t*(Y (fill u U)-H) - 442*β*(free x R).card) ≤
      ∫ V in neighborhood x R U (Real.exp (-6 * β)),
        base β u V * PinnedHeadTest4D.tilt Y t (fill u V) ∂π₀ := by
  let z := Real.exp (t*(Y (fill u U)-H))
  let w := fun V ↦ base β u V * PinnedHeadTest4D.tilt Y t (fill u V)
  have hw : Integrable w π₀ :=
    integrable_cont ((base_cont β u).mul ((PinnedHeadTest4D.tilt_cont t hc).comp (pin_field u)))
  rw [show t*(Y (fill u U)-H) - 442*β*((free x R).card:ℝ) =
    -(442*β*(free x R).card) + t*(Y (fill u U)-H) by ring,Real.exp_add,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (ordinary_tube hb hu U) (Real.exp_pos _).le).trans ?_
  rw [← integral_mul_const]
  refine setIntegral_mono_on ((integrable_cont (base_cont β u)).mul_const z).integrableOn
      hw.integrableOn (tube_measurable _ _ _ _) ?_
  intro V hv
  exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h V hv]) ht))
      (wilsonBoltzmann4D_pos _ _ _).le

/-- The mass under the tilted conditional *probability*. The base measure
is product Haar before filling. The ordinary density and its tilt are kept. -/
theorem tilted_tube {β t : ℝ} (hb : 1 ≤ β) (ht : 0 ≤ t) {x : Λ} {R : ℕ}
    {u : L → Option G} (hu : throughRadius x (4 * R / 5) u) {Y : Ω → ℝ}
    (hc : Continuous Y) (U : Ω) (hmax : ∀ V, Y (fill u V) ≤ Y (fill u U)) {H : ℝ}
    (h : ∀ V ∈ neighborhood x R U (Real.exp (-6 * β)),
      Y (fill u U) - Y (fill u V) ≤ H) :
    Real.exp (-(442*β*(free x R).card + t*H)) ≤
      (∫ V in neighborhood x R U (Real.exp (-6 * β)),
        base β u V * PinnedHeadTest4D.tilt Y t (fill u V) ∂π₀) /
      parent β u (PinnedHeadTest4D.tilt Y t) := by
  have hh : parent β u (PinnedHeadTest4D.tilt Y t) ≤
      (∫ V, base β u V ∂π₀) * Real.exp (t*Y (fill u U)) := by
    rw [← integral_mul_const]
    refine integral_mono (integrable_cont
      ((base_cont β u).mul ((PinnedHeadTest4D.tilt_cont t hc).comp (pin_field u))))
      ((integrable_cont (base_cont β u)).mul_const _) (fun V ↦ ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax V) ht))
      (wilsonBoltzmann4D_pos _ _ _).le
  rw [le_div_iff₀ (denominator_pos β t hc u)]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add,show -(442*β*((free x R).card:ℝ)+t*H)+t*Y (fill u U) =
    t*(Y (fill u U)-H) - 442*β*(free x R).card by ring]
  exact tilted_tube_lower hb ht hu hc U h

theorem tube_pressure {β t : ℝ} (hb : 1 ≤ β) (ht : 0 ≤ t) {x : Λ} {R : ℕ}
    {u : L → Option G} (hu : throughRadius x (4 * R / 5) u) {Y : Ω → ℝ}
    (hc : Continuous Y) (U : Ω) {H : ℝ}
    (h : ∀ V ∈ neighborhood x R U (Real.exp (-6 * β)),
      Y (fill u U) - Y (fill u V) ≤ H) :
    t * (Y (fill u U) - average β t Y u Y) ≤ 442*β*(free x R).card + t*H := by
  let w := fun V ↦ base β u V * PinnedHeadTest4D.tilt Y t (fill u V)
  have hw : Integrable w π₀ :=
    integrable_cont ((base_cont β u).mul ((PinnedHeadTest4D.tilt_cont t hc).comp (pin_field u)))
  have h₁ := (tilted_tube_lower hb ht hu hc U h).trans
    ((setIntegral_le_integral hw (ae_of_all _ fun V ↦
      (mul_pos (wilsonBoltzmann4D_pos χ β (fill u V)) (Real.exp_pos (t * Y (fill u V)))).le)).trans
        (tangent β t hc u))
  have h₂ := Real.exp_le_exp.mp (le_of_mul_le_mul_left h₁ (base_pos β u))
  linarith only [h₂]

def cost (c : Bool → ℝ) : ℝ := 4608 * (|(c false)⁻¹| + |(c true)⁻¹|) + 490 * 10368

theorem cost_pos (c : Bool → ℝ) : 0 < cost c := by unfold cost; positivity

/-- The mean gained from t to one uses the complete mixed exponent.
The centre is an actual maximizer on the pinned fibre. -/
theorem recovered {β t : ℝ} (hb : 1 ≤ β) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {R : ℕ} (hR : 1 ≤ R) (hM : R / 2 < M) (hr : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    t * (∫ s in t..1, remaining β s Y u) ≤ cost c * β * (R:ℝ)^4 := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hi := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) t 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ mean_deriv β u hc z) hi]
  obtain ⟨U,_,hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc.comp (pin_field u)).continuousOn
  have hp : average β 1 Y u Y ≤ Y (fill u U) := by
    have hz := denominator_pos β 1 hc u
    unfold average meanAt
    rw [div_le_iff₀ hz]
    let P := fill u
    have cp : Continuous P := pin_field u
    let w := fun V ↦ wilsonBoltzmann4D χ β (P V) * PinnedHeadTest4D.tilt Y 1 (P V)
    have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul (PinnedHeadTest4D.tilt_cont 1 hc)).comp cp
    have hh : parent β u (fun V ↦ PinnedHeadTest4D.tilt Y 1 V * Y V) = ∫ V, w V * Y (P V) ∂π₀ := by
      simp only [w, P, parent, mul_assoc]
      rfl
    rw [hh]
    change _ ≤ Y (fill u U) * ∫ V, w V ∂π₀
    rw [← integral_const_mul]
    refine integral_mono (integrable_cont (cw.mul (hc.comp cp)))
      ((integrable_cont cw).const_mul _) fun V ↦ ?_
    rw [mul_comm (Y (fill u U))]
    exact mul_le_mul_of_nonneg_left (hmax (Set.mem_univ _))
      (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le)
  let H := 4608 * |(c b)⁻¹| * (R:ℝ)^4 + 48*β*(free x R).card
  have hH : 0 ≤ H := by unfold H; have := zero_le_one.trans hb; positivity
  have h₁ := tube_pressure hb ht hu hc U (H := H) (fun _ hv' ↦
    origin_change (zero_le_one.trans hb) hR hM c b σ x hu hv (Real.exp_pos _) hr hv')
  have h₂ : ((free x R).card:ℝ) ≤ 10368 * (R:ℝ)^4 := by exact_mod_cast free_card x hR
  have h₃ : |(c b)⁻¹| ≤ |(c false)⁻¹| + |(c true)⁻¹| := by
    cases b <;> simp
  have h₄ := mul_le_mul_of_nonneg_right
    (h₃.trans (le_mul_of_one_le_right (by positivity) hb))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) R) 4)
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_right hp _) ht).trans
  refine h₁.trans ?_
  refine (add_le_add le_rfl (mul_le_of_le_one_left hH ht')).trans ?_
  unfold H cost
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hb)]

open Aperanton.WilsonOppositeFlow4D

theorem unpaid_le (β : ℝ) {J T : Finset L} (ht : T ⊆ J) (U V : Ω) {d : ℝ}
    (hd : 0 ≤ d) (x y : ℝ) :
    unpaid β J T U V d x y ≤ size x + size y := by
  have hx := size_pos x
  have hy := size_pos y
  have h : 0 ≤ binaryMass β J T U V (size x) (size y) :=
    (floor_bounds β ht).1.le.trans
      (protected_mass β J T ⟨U,V,size x,size y,hx,hy,rfl⟩)
  refine max_le (by positivity) ?_
  unfold discrepancy
  linarith only [mul_nonneg (add_pos hx hy).le h,div_nonneg hd hx.le,div_nonneg hd hy.le]

set_option maxHeartbeats 800000 in
-- Expand the two normalized ordered draws before bounding the signed transport.
theorem excess_le (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {J T : Finset L} (ht : T ⊆ J) (A : Finset L) {d : ℝ} (hd : 0 ≤ d) :
    excess β t Y u J T A d ≤ 2 + 2 * wallEnergy β t Y u (A \ J) := by
  let X := wallSignal β t Y u (A \ J)
  let P := fun U V ↦ unpaid β J T U V d (X U) (X V)
  have hx : Continuous X := wallSignal_cont β t hc u _
  have hz : average β t Y u X = 0 := signal_zero β t hc u _
  have hp : Continuous (fun z : Ω × Ω ↦ P z.1 z.2) :=
    unpaid_cont β J T d continuous_fst continuous_snd
      (hx.comp continuous_fst) (hx.comp continuous_snd)
  let l := fun U ↦ size (X U)
  have hl : Continuous l := size_cont.comp hx
  let p := fun U ↦ plus (X U)
  let n := fun U ↦ minus (X U)
  let f := fun U V ↦ p U * n V * (l U + l V)
  let g := fun U V ↦ n U * p V * (l U + l V)
  let Q := fun U V ↦ net (X U) (X V) * P U V
  have cp : Continuous p := plus_cont.comp hx
  have cn : Continuous n := minus_cont.comp hx
  have cf : Continuous (fun z : Ω × Ω ↦ f z.1 z.2) :=
    ((cp.comp continuous_fst).mul (cn.comp continuous_snd)).mul
      ((hl.comp continuous_fst).add (hl.comp continuous_snd))
  have cg : Continuous (fun z : Ω × Ω ↦ g z.1 z.2) :=
    ((cn.comp continuous_fst).mul (cp.comp continuous_snd)).mul
      ((hl.comp continuous_fst).add (hl.comp continuous_snd))
  have cq : Continuous (fun z : Ω × Ω ↦ Q z.1 z.2) :=
    (net_cont.comp ((hx.comp continuous_fst).prodMk (hx.comp continuous_snd))).mul hp
  have hp₀ (U : Ω) : 0 ≤ p U := (by norm_num : (0:ℝ) ≤ 1/2).trans (plus_floor _)
  have hn₀ (U : Ω) : 0 ≤ n U := (by norm_num : (0:ℝ) ≤ 1/2).trans (minus_floor _)
  have hi (U V : Ω) : Q U V ≤ f U V + g U V := by
    unfold Q f g
    rw [← add_mul]
    refine mul_le_mul ?_ (unpaid_le β ht U V hd _ _) (le_max_left _ _)
      (add_nonneg (mul_nonneg (hp₀ U) (hn₀ V)) (mul_nonneg (hn₀ U) (hp₀ V)))
    exact (abs_sub _ _).trans_eq (by
      change |p U * n V| + |n U * p V| = _
      rw [abs_of_nonneg (mul_nonneg (hp₀ U) (hn₀ V)),abs_of_nonneg (mul_nonneg (hn₀ U) (hp₀ V))])
  have hh := paired_mono β t hc u (f := Q) (g := fun U V ↦ f U V + g U V) cq (cf.add cg) hi
  rw [paired_add β t hc u (f := f) (g := g) cf cg] at hh
  have hm : average β t Y u p = mass β t Y u X := rfl
  have hn : average β t Y u n = mass β t Y u X := balanced β t hc u hx hz
  unfold f g at hh
  rw [product_test β t hc u cp cn hl hl hm hn,product_test β t hc u cn cp hl hl hn hm,
    show (fun U ↦ n U*l U + p U*l U) = fun U ↦ p U*l U + n U*l U from
      funext fun _ ↦ add_comm _ _] at hh
  have hs : WilsonOppositeFlow4D.transport β t Y u X P ≤
      average β t Y u (fun U ↦ p U*l U + n U*l U) := by
    unfold WilsonOppositeFlow4D.transport
    apply (div_le_iff₀ (mul_pos (by norm_num) (mass_pos β t hc u hx))).mpr
    refine hh.trans_eq ?_
    ring
  have h := ordered_mean β t hc u (f := fun U ↦ p U*l U + n U*l U)
    (g := fun U ↦ 2*(1:ℝ)+2*(X U)^2) ((cp.mul hl).add (cn.mul hl))
    (continuous_const.add (continuous_const.mul (hx.pow 2))) (fun U ↦ by
      unfold p n l plus minus size
      nlinarith only [sq_nonneg (|X U|-1),sq_abs (X U)])
  rw [mean_linear β t hc u (f := fun _ ↦ 1) (g := fun U ↦ (X U)^2)
    continuous_const (hx.pow 2),mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl),mul_one] at h
  exact hs.trans h

theorem reserve {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
      ∀ J : ℝ, 0 ≤ J → J ≤ C * (R:ℝ)^3 →
        J * Real.exp (-(β * (53896 / 2500))) * R ≤ ε := by
  let c := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  let a : ℝ := 53896 / 2500
  have hp : 0 < c := (Aperanton.TwoLoopRescaledSchedule4D.oneLoopSlope_and_dyadicStep_pos
    G su2IsCompactConnectedSimpleLieGroup).1
  have ha : 0 < a := by unfold a; norm_num
  have hm : 4 < a * c := by
    have hl : 11 / (6 * (22 / 7:ℝ)^2) ≤ c := by
      unfold c
      rw [oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2]
      have hπ : Real.pi ≤ 22 / 7 := by linarith only [Real.pi_lt_d4]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le hπ 2) (by norm_num))
    exact (show 4 < a * (11 / (6 * (22 / 7:ℝ)^2)) by unfold a; norm_num).trans_le
      (mul_le_mul_of_nonneg_left hl ha.le)
  let D := δ * M₁ / (16*ℓ)
  have hD : 0 < D := div_pos (mul_pos hδ (Nat.cast_pos.mpr (NeZero.pos M₁))) (by positivity)
  let z := Real.exp ((4-a * c) * Real.log 2)
  have hz : z < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (sub_neg.mpr hm) (Real.log_pos (by norm_num)))
  have hlim : Tendsto (fun m : ℕ ↦ (C * D^4) * z^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos _).le hz).const_mul (C * D^4)
  have hb' (m : ℕ) : (m:ℝ) * (c * Real.log 2) ≤
      twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m := by
    have hl := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
      su2IsCompactConnectedSimpleLieGroup hb hd).1 m
    have hn : 0 ≤ c * (51 / 121 : ℝ) * Real.log (b₀ / c + (m:ℝ) * Real.log 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_two.trans hl))
    change 2 * c ≤ b₀ at hb
    have h₁ : -c ≤ db m := hd m
    change _ ≤ b₀ + (m:ℝ) * (c * Real.log 2) +
      c * (51 / 121:ℝ) * Real.log (b₀/c + (m:ℝ) * Real.log 2) + db m
    linarith only [hb,hp,h₁,hn]
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m h
  intro R β J _ hJ
  have hR : (R : ℝ) ≤ D * (2:ℝ)^m := by
    have ht : 0 < twoLoopSpacing ℓ M₁ m :=
      (Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m
    refine (Nat.floor_le (show 0 ≤ δ / (16 * twoLoopSpacing ℓ M₁ m) by positivity)).trans_eq ?_
    unfold D twoLoopSpacing dyadicConfBase
    push_cast
    field_simp
  have hx : -(β*a) ≤ -((m:ℝ) * (c * Real.log 2) * a) :=
    neg_le_neg (mul_le_mul_of_nonneg_right (hb' m) ha.le)
  calc
    _ ≤ C * (R:ℝ)^3 * Real.exp (-(β*a)) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le)
        (by positivity)
    _ = C * (R:ℝ)^4 * Real.exp (-(β*a)) := by ring
    _ ≤ C * (D * 2^m)^4 * Real.exp (-((m:ℝ) * (c * Real.log 2) * a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 4) hC.le)
        (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (by positivity)
    _ = (C * D^4) * z^m := by
      have hw : (2:ℝ)^m = Real.exp ((m:ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
      rw [hw, mul_pow, ← mul_assoc, ← Real.exp_nat_mul, mul_assoc (C * D^4), ← Real.exp_add]
      unfold z
      rw [← Real.exp_nat_mul]
      congr 2
      norm_num
      ring
    _ ≤ ε := le_of_lt h

def start (β : ℝ) := Real.exp (-(β / 1000))

theorem start_mem {β : ℝ} (hb : 0 ≤ β) : 0 < start β ∧ start β ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩

theorem pair_slack {P R β : ℝ} (hp : 0 ≤ P) (hr : 0 ≤ R) (hb : 0 ≤ β)
    (hh : P * R ^ 3 * Real.exp (-(β * (53896 / 2500))) * R ≤ 1) :
    P * R^3 * Real.exp (-(β*(53899/2500))) * R ≤ start β := by
  calc
    _ ≤ P * R^3 * Real.exp (-(β*(53896/2500)) + -(β/1000)) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hb])) (by positivity)) hr
    _ = (P * R ^ 3 * Real.exp (-(β * (53896 / 2500))) * R) * start β := by
      rw [Real.exp_add]
      unfold start
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hh

theorem small_arc {R β : ℝ} (hb : 0 ≤ β)
    (hh : 1 * R ^ 3 * Real.exp (-(β * (53896 / 2500))) * R ≤ 1) :
    R * Real.exp (-6 * β) ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
  rw [one_pow,mul_pow,← Real.exp_nat_mul]
  refine le_trans (b := R^4 * Real.exp (-(β*(53896/2500)))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  linarith only [hh]

theorem late_price {β q H : ℝ} {R : ℕ} (hb : 1 ≤ β) (hq : 0 ≤ q)
    (hp : q * R ≤ start β) (c : Bool → ℝ)
    (he : start β * H ≤ cost c * β * (R : ℝ) ^ 4) :
    q^4 * H ≤ 1000 * cost c * start β := by
  obtain ⟨hs,h₁⟩ := start_mem (zero_le_one.trans hb)
  have hb' := zero_le_one.trans hb
  have hc := cost_pos c
  have hr : 0 ≤ (R:ℝ) := by positivity
  have hs' : β * start β ≤ 1000 := by
    unfold start
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (β/1000)]
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = q^4 * (start β * H) := by ring
    _ ≤ q^4 * (cost c * β * (R:ℝ)^4) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = cost c * β * (q*R)^4 := by ring
    _ ≤ cost c * β * (start β)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hq hr) hp 4) (by positivity)
    _ = (cost c * (start β)^2) * (β * start β) * start β := by ring
    _ ≤ cost c * (start β)^2 * 1000 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs' (by positivity)) h₁ hs.le (by positivity)
    _ = _ := by ring

theorem late_mono {f : ℝ → ℝ} (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IntervalIntegrable f MeasureTheory.volume t 1 := by
  apply hf.mono_set
  rw [Set.uIcc_of_le ht',Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ht le_rfl

def front (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ t in (0:ℝ)..start β, wallEnergy β t Y u T

def back (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (x : Λ) (R a r : ℕ) (d : ℝ) :=
  ∫ t in start β..1, excess β t Y u (belt x R r) (rim x R a) (throughPair x R r 0) d

theorem last_wall {β q : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q)
    {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M) (hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (hp : q * R ≤ start β) (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {d : ℕ} (hd : d ≤ R / 32) :
    let Y := origin β R c b σ x u v
    q ^ 4 * (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (rim x R d)) ≤
      q ^ 4 * front β Y u (rim x R d) + 1000 * cost c * start β := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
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
  obtain ⟨ht,ht'⟩ := start_mem (zero_le_one.trans hb)
  have hi₁ := late_mono hi ht.le ht'
  have hi₀ : IntervalIntegrable F MeasureTheory.volume 0 (start β) := by
    apply hi.mono_set
    rw [Set.uIcc_of_le ht.le,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl ht'
  change q^4 * (∫ s in (0:ℝ)..1, F (1-s)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left (f := F),sub_self,sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,mul_add]
  apply add_le_add le_rfl
  apply late_price hb hq hp
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    (recovered hb ht.le ht' (by omega) hR hcap c b σ x hu hv)
  refine intervalIntegral.integral_mono_on ht' hi₁
    ((remaining_cont β hc u).intervalIntegrable _ _) ?_
  exact fun t _ ↦ wall_le β t hc u (1/10) ho hv₀ (fun _ h ↦ Finset.mem_toList.mpr h)

theorem last_excess {β q w : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q) (hw : 0 ≤ w)
    {R : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M) (hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (hp : q * R ≤ start β) (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {a r : ℕ} (ha : a < r) (he : r ≤ R / 32) :
    let Y := origin β R c b σ x u v
    q ^ 4 * back β Y u x R a r w ≤ (2 + 2000 * cost c) * start β := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := one_range β hr hR c b σ x hu hv
  have hv₀ := rim_order hr x hu he
  obtain ⟨ht,ht'⟩ := start_mem (zero_le_one.trans hb)
  have hi := late_mono
    (excess_integrable β hc u (belt x R r) (rim x R a) (throughPair x R r 0) w) ht.le ht'
  have hi₀ : IntervalIntegrable (fun _ ↦ (2:ℝ)) MeasureTheory.volume (start β) 1 :=
    intervalIntegrable_const
  have hi₁ := ((remaining_cont β hc u).intervalIntegrable
    (μ := MeasureTheory.volume) (start β) 1).const_mul 2
  have h₁ : throughPair x R r 0 \ belt x R r = rim x R r := by
    ext l
    simp only [Finset.mem_sdiff,throughPair,belt,insidePair,Finset.mem_filter,Finset.mem_univ,
      true_and,rim_mem,zero_add,one_mul]
    omega
  have hh : back β Y u x R a r w ≤
      ∫ t in start β..1, (2 + 2 * remaining β t Y u) := by
    refine intervalIntegral.integral_mono_on ht' hi (hi₀.add hi₁) ?_
    intro t _
    have hm := excess_le β t hc u (inclusion x R ha) (throughPair x R r 0) hw
    rw [h₁] at hm
    exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (wall_le β t hc u (1/10) ho hv₀ (fun _ h ↦ Finset.mem_toList.mpr h)) (by norm_num)))
  rw [intervalIntegral.integral_add hi₀ hi₁,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul] at hh
  have hq' : q ≤ start β := (le_mul_of_one_le_right hq
    (show 1 ≤ (R:ℝ) by exact_mod_cast (show 1 ≤ R by omega))).trans hp
  have hq₄ : q ^ 4 ≤ start β :=
    (pow_le_of_le_one hq (hq'.trans ht') (show (4:ℕ) ≠ 0 by decide)).trans hq'
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hq 4)).trans ?_
  have hz := late_price hb hq hp c (recovered hb ht.le ht' (by omega) hR hcap c b σ x hu hv)
  linarith only [hz,hq₄,mul_nonneg (pow_nonneg hq 4) ht.le]

theorem small_price {β ε : ℝ} (he : 0 < ε) (c : Bool → ℝ)
    (hb : 1000 * ((2 + 2000 * cost c) / ε) ≤ β) :
    (2 + 2000 * cost c) * start β ≤ ε := by
  unfold start
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm ε,
    ← div_le_iff₀ he]
  linarith only [hb, Real.add_one_le_exp (β/1000)]

def openPrice (β q : ℝ) (Y : Ω → ℝ) (u : L → Option G) (x : Λ) (R D : ℕ) :=
  wallPrice β q Y u 4 (nearPair x R D) + q^4 * front β Y u (rim x R (4*D))

theorem short_price {β q : ℝ} (hb : 1 ≤ β) (hq : 0 ≤ q)
    {R D : ℕ} (hr : 128 ≤ R) (hR : R / 2 < M) (hcap : (R : ℝ) * Real.exp (-6 * β) ≤ 1)
    (hp : q * R ≤ start β) (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    (hd : 4 * D ≤ R / 32) :
    let Y := origin β R c b σ x u v
    wallPrice β q Y u 5 (nearPair x R D) ≤
      openPrice β q Y u x R D + 1000 * cost c * start β := by
  intro Y
  have he : nearPair x R D 4 = rim x R (4*D) := by
    ext l
    simp only [rim_mem,nearPair,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold openPrice wallPrice SignedOrderWilson4D.total
  rw [show 5 = 4 + 1 from rfl,Finset.sum_range_succ,add_assoc]
  simp only [he]
  exact add_le_add le_rfl (last_wall hb hq hr hR hcap hp c b σ x hu hv hd)

set_option maxHeartbeats 900000 in
-- Use the same eventual onset for the two comparison integrals and the flag change.
/-- The last wall after start β and its weighted two-copy excess are negligible
per insertion. The other four full walls and the initial part of the fifth
remain in openPrice, with no uniform bound on their sum assumed. -/
theorem fifth_after_start {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    let due := ∑ j, openPrice β q (Z j) (u j) (x j) R D
    wall ≤ due + ε*n ∧ clean ≤ 3/2 * due + ε*n ∧
    ∀ (w : ℝ), 0 ≤ w → ∀ (r : Fin n → ℕ),
      (∀ j, 4 * D < r j) → (∀ j, r j ≤ R / 32) →
      (∑ j, q^4 * back β (Z j) (u j) (x j) R (4*D) (r j) w) ≤ ε*n := by
  obtain ⟨D,P,hD,hP,h⟩ := orders (1/5) (by norm_num) (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hβ := (twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.2
  filter_upwards [h c ε hε, eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    reserve (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    reserve (M₁ := M₁) hℓ hδ hb hd zero_lt_one zero_lt_one,
    hβ.eventually (eventually_ge_atTop 1),
    hβ.eventually (eventually_ge_atTop (1000 * ((2 + 2000 * cost c) / ε))),
    eventually_ge_atTop (256 + 160 * D)] with m hm hz h₁ h₂ h₃ h₄ hm'
  intro R β M₂ q
  have h₀ : m + R/2 ≤ R + 2 := hz.2.1
  have hM : R/2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have hD' : 4 * D < R / 32 := by omega
  have hb' : 1 ≤ β := h₃
  have hb₀ := zero_le_one.trans hb'
  have hp : q * R ≤ start β := pair_slack hP.le (by positivity) hb₀
    (h₁ _ (by positivity) le_rfl)
  have hcap : (R:ℝ) * Real.exp (-6*β) ≤ 1 := small_arc hb₀ (h₂ _ (by positivity) le_rfl)
  have hε' : (2 + 2000 * cost c) * start β ≤ ε := small_price hε c h₄
  refine ⟨hp,hD',?_⟩
  intro n b σ x sep u v hu hv E he Y Z clean wall due
  have hq : 0 ≤ q := by unfold q; positivity
  have hs : 0 ≤ start β := (start_mem hb₀).1.le
  have hsum : wall ≤ due + (1000 * cost c * start β) * n := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      short_price hb' hq hR hM hcap hp c (b j) (σ j) (x j) (hu j) (hv j) hD'.le
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_comm (n:ℝ)] at hh
    exact hh
  obtain ⟨h₅,h₆⟩ := hm.2 n b σ x sep u v hu hv E he
  have hh : |wall - clean| ≤ 1/5 * (clean + wall + ε*n) := h₅.trans h₆
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h₇ : 1000 * cost c * start β ≤ ε/2 := by linarith only [hs,hε']
  have h₈ := mul_le_mul_of_nonneg_right h₇ hn
  refine ⟨by linarith only [hsum,h₈,mul_nonneg hε.le hn],?_,?_⟩
  · linarith only [hsum,h₈,(abs_le.mp hh).1]
  intro w hw r ha hend
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    (last_excess hb' hq hw hR hM hcap hp c (b j) (σ j) (x j) (hu j) (hv j)
      (ha j) (hend j)).trans hε'
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] at hh'
  exact hh'

end
end Aperanton.WilsonLateTilt4D
