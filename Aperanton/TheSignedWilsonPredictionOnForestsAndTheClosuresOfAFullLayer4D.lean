import Aperanton.CollarSurfaceDQDZZeroBlowup4D
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.SixStaplesAtEveryOutsideOfAFreeWilsonWindow4D
import Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
import Aperanton.ColdSetStructure4D
import Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D
import Aperanton.TheFlaggedEnergyOfASingleSharedWilsonReading4D
import Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
import Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D

/-!
# Signed finite tests with every pin and the growing head tilt

The single trial is integrated with the original Wilson action, without
discarding the partition at the pinned parent. The two test insertions
may come with any sign pattern. The flag acts on the latent field before
the trial. The bound is on the residual from replacing the quotient by
a finite test. The size of the test itself remains to be estimated.
-/

namespace Aperanton.PinnedHeadTest4D
open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.PredictiveAngular4D
open Aperanton.Su2OneLinkSharpRow4D (plaqSum_update_eq)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat)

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

def logWeight (β : ℝ) (H : Ω → ℝ) (h : L → Option G) (e : L) (q : G) (U : Ω) :=
  β * Klitys.plaqSum χ (pin h e q U) + H (pin h e q U)

def child (β : ℝ) (H : Ω → ℝ) (h : L → Option G) (e : L) (q : G) (U : Ω) :=
  Real.exp (logWeight β H h e q U)

theorem child_eq (β : ℝ) (H : Ω → ℝ) (h : L → Option G) (e : L) (q : G) (U : Ω) :
    child β H h e q U =
      wilsonBoltzmann4D χ β (pin h e q U) * Real.exp (H (pin h e q U)) := by
  rw [child, logWeight, Real.exp_add, Klitys.wilsonBoltzmann4D_eq_exp_plaqSum]

theorem child_cont (β : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (h : L → Option G) (e : L) (q : G) : Continuous (child β H h e q) := by
  rw [show child β H h e q = fun U ↦
      wilsonBoltzmann4D χ β (pin h e q U) * Real.exp (H (pin h e q U)) from
        funext (child_eq β H h e q)]
  exact ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul
    (Real.continuous_exp.comp hc)).comp (pin_cont h e q)

theorem partitions (β : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (h : L → Option G) (e : L) (he : h e = none) :
    let W := fun U ↦ Real.exp (H U)
    (∀ q, 0 < ∫ U, child β H h e q U ∂π₀) ∧
    (∀ q, (∫ U, child β H h e q U ∂π₀) = mass β h e W q) ∧
    (∫ q, (∫ U, child β H h e q U ∂π₀) ∂probHaar G) = parent β h W ∧
    0 < parent β h W := by
  intro W
  have cw : Continuous W := Real.continuous_exp.comp hc
  have hm : ∀ q, (∫ U, child β H h e q U ∂π₀) = mass β h e W q := by
    intro q
    exact integral_congr_ae (.of_forall (child_eq β H h e q))
  have hp := mass_pos β h e cw (fun _ ↦ Real.exp_pos _)
  rw [parent_mass β h e he cw]
  exact ⟨fun q ↦ (hp q).trans_eq (hm q).symm, hm,
    integral_congr_ae (.of_forall hm), integral_pos_cont (mass_cont β h e cw) hp⟩

omit [NeZero M] in
theorem pin_one (h : L → Option G) (e : L) (q : G) (U : Ω) :
    pin h e q U = Function.update (pin h e 1 U) e q := by
  funext l
  by_cases hl : l = e
  · subst l
    simp [pin]
  simp [pin, hl]

omit [NeZero M] in
theorem fixed {H : Ω → ℝ} (h : L → Option G) {e : L}
    (he : Misses e H) (q : G) (U : Ω) :
    H (pin h e q U) = H (pin h e 1 U) := by
  simpa only [← pin_right, one_mul] using he (pin h e 1 U) q

theorem log_change (hM : 2 ≤ M) (β : ℝ) {H : Ω → ℝ} (h : L → Option G)
    {e : L} (he : Misses e H) (q v : G) (U : Ω) :
    |logWeight β H h e q U - logWeight β H h e v U| ≤
      12 * |β| * ‖quat q - quat v‖ := by
  rw [logWeight, logWeight, fixed h he q, fixed h he v, add_sub_add_right_eq_sub,
    pin_one h e q, pin_one h e v, plaqSum_update_eq, plaqSum_update_eq,
    mul_add, mul_add, add_sub_add_right_eq_sub]
  exact star_lipschitz (fun i ↦ show 2 ≤ cube4 M i from hM) _ _ _ _ _

def series (β : ℝ) (H : Ω → ℝ) (h : L → Option G) (e : L) (q v : G) (m : ℕ)
    (U : Ω) := localRow (logWeight β H h e q U) (logWeight β H h e v U) 1 m

theorem log_cont (β : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (h : L → Option G) (e : L) (q : G) : Continuous (logWeight β H h e q) := by
  have hh := (child_cont β hc h e q).log (fun _ ↦ (Real.exp_pos _).ne')
  change Continuous (fun U ↦ Real.log (Real.exp (logWeight β H h e q U))) at hh
  simpa only [Real.log_exp] using hh

theorem series_cont (β : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (h : L → Option G) (e : L) (q v : G) (m : ℕ) :
    Continuous (series β H h e q v m) := by
  have hq := log_cont β hc h e q
  have hv := log_cont β hc h e v
  unfold series localRow
  exact ((Real.continuous_exp.comp hv).mul
    (continuous_finsetSum _ fun j _ ↦ ((hq.sub hv).pow j).div_const _)).div_const _

/-- Products against the same latent flag use the two continuous pieces
on the flag and on its complement. -/
theorem pieces {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    [CompactSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {B : Set Y} (hB : MeasurableSet B) {g : Y → ℝ} (hg : Continuous g)
    (m : ℝ) (f : ℝ → ℝ) (hf : Continuous f) {w : Y → ℝ} (hw : Continuous w) :
    Integrable (fun y ↦ f (B.indicator g y - m) * w y) μ := by
  have hfg := (hf.comp (hg.sub (continuous_const (y := m)))).mul hw
  have hh := ((integrable_cont (ν := μ) hfg).indicator hB).add
    ((integrable_cont ((continuous_const (y := f (0 - m))).mul hw)).indicator hB.compl)
  convert hh using 1
  ext y
  by_cases hy : y ∈ B <;> simp [hy]

def error (m d : ℕ) := (1 / 2 : ℝ) ^ d + 4 * (3 * (1 / 4 : ℝ) ^ m)

/-- Both powers appear at the squared error, measured with the exact
parent and child. No constant depending on a ratio of extremal masses. -/
theorem pinned (hM : 2 ≤ M) (β : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (h : L → Option G) (e : L) (he : h e = none) (hx : Misses e H)
    (q v : G) (hdist : 12 * |β| * ‖quat q - quat v‖ ≤ 1 / 4)
    {B : Set Ω} (hB : MeasurableSet B) {g : Ω → ℝ} (hg : Continuous g) (r : ℝ)
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    let W := fun U ↦ Real.exp (H U)
    let p := fun z ↦ mass β h e W z
    let K := child β H h e q
    let J := series β H h e q v m
    let a := fun U ↦ B.indicator g U - r
    let u := (∫ U, a U * K U ∂π₀) / p q
    let w := finiteTest π₀ a J (p v)⁻¹ d
    p q / parent β h W * (u - w)^2 ≤
      error m d ^ 2 * ((∫ U, a U ^ 2 * K U ∂π₀) / parent β h W) := by
  intro W p K J a u w
  obtain ⟨hp, hp', _, hp0⟩ := partitions β hc h e he
  have ck := child_cont β hc h e q
  have cj := series_cont β hc h e q v m
  let ε := 3 * (1 / 4 : ℝ)^m
  have hh := three_terms hm
  have hr (U : Ω) : |J U - K U| ≤ ε * K U := by
    simpa only [div_one, J, K, series, child, ε] using
      local_error (m := m) (by omega) (Z := 1) one_pos
      ((log_change hM β h hx q v U).trans hdist)
  have hcell : |1 - (p v)⁻¹ * (∫ U, J U ∂π₀)| ≤ 1 / 2 := by
    have hv (U : Ω) := (log_change hM β h hx q v U).trans hdist
    have hpv := hp v
    have hiv := integrable_cont (ν := π₀) (child_cont β hc h e v)
    have hh' := cell_scale (ν := π₀) (Z₀ := fun _ ↦ 1) (h := J)
      hh (fun _ ↦ one_pos) hv (by simp only [div_one]; exact hr)
      (integrable_cont cj) (by simp only [div_one]; exact hiv)
      (by simp only [div_one]; exact hpv)
    simp only [div_one] at hh'
    unfold p
    rw [← hp' v]
    exact hh'.trans (by norm_num)
  have bound := finite_quotient (ν := π₀) (k := K) (h := J) (a := a) (ε := ε)
    hd (by unfold ε; positivity) (hh.trans (by norm_num)) (fun _ ↦ (Real.exp_pos _).le)
    (hp q) (integrable_cont ck) (integrable_cont cj)
    (pieces hB hg r id continuous_id ck)
    (pieces hB hg r id continuous_id cj)
    (pieces hB hg r (fun x ↦ x^2) (continuous_id.pow 2) ck) hr hcell
  rw [div_mul_eq_mul_div, ← mul_div_assoc (error m d ^ 2)]
  apply div_le_div_of_nonneg_right _ hp0.le
  unfold u p
  rw [← hp' q]
  exact bound

variable {n : ℕ}

/-- The same assertion for each real tilt at the actual signed amplitude.
The score is centered before flagging. Then the flagged mean is subtracted.
The two scalar arguments can also be other prescribed centers. -/
theorem electric_test (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (h : L → Option G) (e : L)
    (he : h e = none) (hs : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    (q v : G) (hdist : 12 * |β| * ‖quat q - quat v‖ ≤ 1 / 4)
    {B : Set Ω} (hB : MeasurableSet B) (s r : ℝ)
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    let S := source β R c b σ x
    let H := fun U ↦ t * S U
    let W := fun U ↦ Real.exp (H U)
    let p := fun z ↦ mass β h e W z
    let K := child β H h e q
    let J := series β H h e q v m
    let a := fun U ↦ B.indicator (fun V ↦ S (pin h e q V) - s) U - r
    let u := (∫ U, a U * K U ∂π₀) / p q
    let w := finiteTest π₀ a J (p v)⁻¹ d
    p q / parent β h W * (u - w)^2 ≤
      error m d ^ 2 * ((∫ U, a U ^ 2 * K U ∂π₀) / parent β h W) := by
  intro S H W p K J
  have hf := (both_miss β R c b σ x e hs).2
  have hS := source_cont β R c b σ x
  have miss : Misses e H := fun U g ↦ congrArg (fun y ↦ t * y) (hf U g)
  have hq : (fun V ↦ S (pin h e q V) - s) =
      (fun V ↦ S (pin h e 1 V) - s) := by
    funext V
    exact congrArg (fun y ↦ y - s) (fixed h hf q V)
  simp only [hq]
  exact pinned hM β (H := H) (continuous_const.mul hS) h e he miss q v hdist hB
    (g := fun V ↦ S (pin h e 1 V) - s)
    ((hS.comp (pin_cont h e 1)).sub continuous_const) r hm hd

open Aperanton.Su2OneLinkSharpRow4D (stapleEnergy)
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D (staple_pole)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)

def star (e : L) (U : Ω) := sSup (stapleEnergy χ U e '' Set.univ)

theorem star_cont (e : L) : Continuous (star e) := by
  apply isCompact_univ.continuous_sSup (f := fun U q ↦ stapleEnergy χ U e q)
  unfold stapleEnergy
  exact continuous_finsetSum _ fun p _ ↦ (continuous_charPlaq G su2FundRep).comp
    ((continuous_plaquetteHolonomy4D G p).comp (continuous_update e))

theorem star_value (hM : 2 ≤ M) (e : L) (U : Ω) :
    ∃ (r : ℝ) (v : G), 0 ≤ r ∧ r ≤ 6 ∧ star e U = r * 2 ∧
      ∀ q, stapleEnergy χ U e q = r * χ (v * q) := by
  obtain ⟨r,v,hr,h₆,he⟩ := staple_pole (fun i ↦ show 2 ≤ cube4 M i from hM) U e
  have hh : χ 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char
    rw [su2FundRep.ρ_one]
    simp
  refine ⟨r, v, hr, h₆, ?_, he⟩
  have h : IsGreatest (stapleEnergy χ U e '' Set.univ) (r * 2) := by
    refine ⟨⟨v⁻¹, Set.mem_univ _, by rw [he, mul_inv_cancel, hh]⟩, ?_⟩
    rintro _ ⟨q,_,rfl⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (su2_abs_charPlaq_le_two _)) hr
  exact h.csSup_eq

theorem star_fixed (h : L → Option G) (e : L) (q : G) (U : Ω) :
    star e (pin h e q U) = star e (pin h e 1 U) := by
  rw [pin_one h e q]
  have hh (V : Ω) : stapleEnergy χ (Function.update V e q) e = stapleEnergy χ V e := by
    funext g
    simp only [stapleEnergy, Function.update_idem]
  rw [star, star, hh]

def goodStar (e : L) (δ : ℝ) := {U : Ω | 2 * δ < star e U}

def meanAt (β : ℝ) (h : L → Option G) (W f : Ω → ℝ) :=
  parent β h (fun V ↦ W V * f V) / parent β h W

/-- The clean score at an actual pinned link. The tilt includes every head
and sign at its own amplitude. Neither partition contains the flag. -/
theorem clean_score (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (h : L → Option G) (e : L)
    (he : h e = none) (hs : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    (q v : G) (hdist : 12 * |β| * ‖quat q - quat v‖ ≤ 1 / 4)
    (δ : ℝ) {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    let S := source β R c b σ x
    let H := fun U ↦ t * S U
    let W := fun U ↦ Real.exp (H U)
    let s := meanAt β (fun _ ↦ none) W S
    let g := (goodStar e δ).indicator (fun V ↦ S V - s)
    let r := meanAt β h W g
    let a := fun U ↦ g (pin h e q U) - r
    let p := fun z ↦ mass β h e W z
    let K := child β H h e q
    let J := series β H h e q v m
    let u := (∫ U, a U * K U ∂π₀) / p q
    let w := finiteTest π₀ a J (p v)⁻¹ d
    p q / parent β h W * (u - w)^2 ≤
      error m d ^ 2 * ((∫ U, a U ^ 2 * K U ∂π₀) / parent β h W) := by
  intro S H W s g r a
  let B := {U | 2 * δ < star e (pin h e 1 U)}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const ((star_cont e).comp (pin_cont h e 1)).measurable
  have ha : a = fun U ↦ B.indicator (fun V ↦ S (pin h e q V) - s) U - r := by
    funext U
    simp only [a, g, Set.indicator, B, goodStar, Set.mem_ofPred_eq, star_fixed h e q]
  have hh := electric_test hM β t R c b σ x h e he hs q v hdist hB s r hm hd
  rw [ha]
  exact hh

def countPrice (R : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool) :=
  ∑ j, |amplitude R c b σ j| * (((R / 2 + 1) ^ 4 : ℕ) : ℝ) * 32

open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D (abs_raw)
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
  (card_coreBox)
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D (electricMagnetic centeredHead)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D (coreBoxAt)

/-- Charge only the difference of the exponents. No estimate of the
ordinary mean at the origin is needed. -/
theorem oscillation (β : ℝ) {R : ℕ} (hM : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ) (U V : Ω) :
    |source β R c b σ x U - source β R c b σ x V| ≤ countPrice R c b σ := by
  have h (i : Bool) (z : Λ) (W : Ω) : |electricMagnetic i z W| ≤ 16 :=
    abs_raw (if i then 2 else 1) (if i then 3 else 2) z W
  unfold source countPrice
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub, abs_mul, mul_assoc, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hf (z : Λ) : |centeredHead β (b j) z U - centeredHead β (b j) z V| ≤ 32 := by
    unfold centeredHead
    rw [sub_sub_sub_cancel_right]
    exact (abs_sub _ _).trans (by linarith only [h (b j) z U, h (b j) z V])
  refine (Finset.sum_le_sum (s := coreBoxAt M R (x j)) fun z _ ↦ hf z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, coreBoxAt, Finset.card_map, card_coreBox hM]

omit [NeZero M] in
theorem pin_field (h : L → Option G) : Continuous (fun U : Ω ↦ fun l ↦ (h l).getD (U l)) := by
  refine continuous_pi fun l ↦ ?_
  cases h l with
  | none => exact continuous_apply l
  | some _ => exact continuous_const

theorem mean_bound (β : ℝ) (h : L → Option G) {W f : Ω → ℝ}
    (hw : Continuous W) (hp : ∀ U, 0 < W U) {c : ℝ} (hc : ∀ U, |f U| ≤ c) :
    |meanAt β h W f| ≤ c := by
  let u := fun U : Ω ↦ fun l ↦ (h l).getD (U l)
  let w := fun U ↦ wilsonBoltzmann4D χ β (u U) * W (u U)
  have h1 : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul hw).comp (pin_field h)
  have h2 (U) : 0 < w U := mul_pos (wilsonBoltzmann4D_pos _ _ _) (hp _)
  have h3 := integral_pos_cont (ν := π₀) h1 h2
  have he : parent β h (fun V ↦ W V * f V) = ∫ U, f (u U) * w U ∂π₀ := by
    unfold parent
    refine integral_congr_ae (.of_forall fun U ↦ ?_)
    unfold w u
    ring
  rw [meanAt, he, abs_div, abs_of_pos (show 0 < parent β h W from h3),
    div_le_iff₀ (show 0 < parent β h W from h3)]
  change _ ≤ c * ∫ U, w U ∂π₀
  rw [← integral_const_mul]
  by_cases hi : Integrable (fun U ↦ f (u U) * w U) π₀
  · refine abs_integral_le_integral_abs.trans
      (integral_mono hi.abs ((integrable_cont h1).const_mul _) fun U ↦ ?_)
    rw [abs_mul, abs_of_pos (h2 U)]
    exact mul_le_mul_of_nonneg_right (hc _) (h2 U).le
  · rw [integral_undef hi, abs_zero]
    exact integral_nonneg fun U ↦ mul_nonneg ((abs_nonneg _).trans (hc U)) (h2 U).le

theorem center_cost (β : ℝ) {S W : Ω → ℝ} (hw : Continuous W) (hp : ∀ U, 0 < W U)
    (hc : Continuous S) {c : ℝ} (hs : ∀ U V, |S U - S V| ≤ c) (U : Ω) :
    |S U - meanAt β (fun _ ↦ none) W S| ≤ c := by
  have hh := mean_bound β (fun _ ↦ none) hw hp (f := fun V ↦ S U - S V) (hs U)
  let w := fun V ↦ wilsonBoltzmann4D χ β V * W V
  have h1 : Continuous w :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul hw
  have h2 : 0 < ∫ V, w V ∂π₀ :=
    integral_pos_cont h1 fun _ ↦ mul_pos (wilsonBoltzmann4D_pos _ _ _) (hp _)
  have he (f : Ω → ℝ) : meanAt β (fun _ ↦ none) W f =
      (∫ V, w V * f V ∂π₀) / ∫ V, w V ∂π₀ := by
    simp only [meanAt, parent, Option.getD_none, w, mul_assoc]
  rw [he, show (fun V ↦ w V * (S U - S V)) = fun V ↦
    S U * w V - w V * S V by ext; ring, integral_sub
      ((integrable_cont h1).const_mul _)
      (integrable_cont (show Continuous (fun V ↦ w V * S V) from h1.mul hc)),
      integral_const_mul, sub_div, mul_div_cancel_right₀ _ h2.ne'] at hh
  rw [he]
  exact hh

theorem finite_average {K a : Ω → ℝ} (hk : Continuous K) (hp : ∀ U, 0 ≤ K U)
    {c : ℝ} (hc : ∀ U, |a U| ≤ c) :
    (∫ U, a U ^ 2 * K U ∂π₀) ≤ c^2 * ∫ U, K U ∂π₀ := by
  rw [← integral_const_mul]
  by_cases hi : Integrable (fun U ↦ a U ^ 2 * K U) π₀
  · apply integral_mono hi ((integrable_cont hk).const_mul _)
    intro U
    exact mul_le_mul_of_nonneg_right
      ((sq_abs (a U)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hc U) _)) (hp U)
  · rw [integral_undef hi]
    exact integral_nonneg fun U ↦ mul_nonneg (sq_nonneg _) (hp U)

theorem uniform_cost (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (hR : R / 2 < M)
    (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (h : L → Option G) (e : L)
    (he : h e = none) (hs : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    (q v : G) (hdist : 12 * |β| * ‖quat q - quat v‖ ≤ 1 / 4)
    (δ : ℝ) {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    let S := source β R c b σ x
    let H := fun U ↦ t * S U
    let W := fun U ↦ Real.exp (H U)
    let s := meanAt β (fun _ ↦ none) W S
    let g := (goodStar e δ).indicator (fun V ↦ S V - s)
    let r := meanAt β h W g
    let a := fun U ↦ g (pin h e q U) - r
    let p := fun z ↦ mass β h e W z
    let K := child β H h e q
    let J := series β H h e q v m
    let u := (∫ U, a U * K U ∂π₀) / p q
    let w := finiteTest π₀ a J (p v)⁻¹ d
    (u - w)^2 ≤ error m d ^ 2 * (2 * countPrice R c b σ)^2 := by
  intro S H W s g r a p K J u w
  have hc : Continuous S := source_cont β R c b σ x
  have ht : Continuous H := continuous_const.mul hc
  have hw : Continuous W := Real.continuous_exp.comp ht
  have hp : ∀ V, 0 < W V := fun _ ↦ Real.exp_pos _
  have hx (V : Ω) : |S V - s| ≤ countPrice R c b σ :=
    center_cost β hw hp hc (oscillation β hR c b σ x) V
  have hg (V) : |g V| ≤ countPrice R c b σ := by
    by_cases hv : V ∈ goodStar e δ
    · simpa only [g, Set.indicator_of_mem hv] using hx V
    · rw [show g V = 0 from Set.indicator_of_notMem hv _, abs_zero]
      exact (abs_nonneg _).trans (hx V)
  have hr : |r| ≤ countPrice R c b σ := mean_bound β h hw hp hg
  have ha (V : Ω) : |a V| ≤ 2 * countPrice R c b σ :=
    (abs_sub _ _).trans ((add_le_add (hg _) hr).trans_eq (by ring))
  have hi := finite_average (child_cont β ht h e q) (fun _ ↦ (Real.exp_pos _).le) ha
  obtain ⟨hp',hpm,_,hp0⟩ := partitions β ht h e he
  rw [hpm q] at hi
  have hpp : 0 < p q := (hp' q).trans_eq (hpm q)
  apply le_of_mul_le_mul_left _ (div_pos hpp hp0)
  refine (clean_score hM β t R c b σ x h e he hs q v hdist δ hm hd).trans ?_
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi hp0.le)
    (sq_nonneg (error m d))).trans_eq (by unfold p; ring)

open Aperanton.ClayCompleteJaffeWittenTarget4D (orientedPlaqHolonomy4D_gaugeTransform)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear_conj)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (icnrParTransSpatialPlaq)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)

/-- Each actual oriented value, including every exterior pin, must be fixed. -/
def fixes (h : L → Option G) (g : Λ → G) : Prop :=
  ∀ l v, h l = some v → g l.1 * v * (g (shiftSite4D l.1 l.2))⁻¹ = v

def acts (g : Λ → G) (e : L) (q : G) :=
  g e.1 * q * (g (shiftSite4D e.1 e.2))⁻¹

def transitive (h : L → Option G) (e : L) : Prop :=
  ∀ q v, ∃ g : Λ → G, fixes h g ∧ acts g e q = v

def unchanged (f : Ω → ℝ) : Prop := ∀ g U, f (gaugeTransform4D g U) = f U

section Frames
omit [NeZero M]

theorem transport (g : Λ → G) (e : L) (q : G) (U : Ω) :
    Function.update (gaugeTransform4D g U) e (acts g e q) =
      gaugeTransform4D g (Function.update U e q) := by
  funext l
  by_cases hl : l = e
  · subst l
    simp [acts, gaugeTransform4D]
  simp [gaugeTransform4D, hl]

theorem fixes_pin {h : L → Option G} {g : Λ → G} (hf : fixes h g) (e : L) (q : G) (U : Ω) :
    pin h e (acts g e q) (gaugeTransform4D g U) = gaugeTransform4D g (pin h e q U) := by
  funext l
  by_cases hl : l = e
  · subst l
    simp [pin, acts, gaugeTransform4D]
  cases hv : h l with
  | none => simp [pin, gaugeTransform4D, hl, hv]
  | some v => simp [pin, gaugeTransform4D, hl, hv, hf l v hv]

theorem electric_invariant (i : Bool) (y : Λ) : unchanged (electricMagnetic i y) := by
  intro g U
  have loop (a b : Fin 4) :
      icnrParTransSpatialPlaq (gaugeTransform4D g U) y a b =
        g y * icnrParTransSpatialPlaq U y a b * (g y)⁻¹ := by
    rw [icnrParTransSpatialPlaq, orientedPlaqHolonomy4D_gaugeTransform, icnrParTransSpatialPlaq]
    simp only [gaugeTransform4D]
    group
  let k : Fin 4 := if i then 2 else 1
  let l : Fin 4 := if i then 3 else 2
  change WilsonContactHead.raw k l y (gaugeTransform4D g U) = WilsonContactHead.raw k l y U
  simp only [WilsonContactHead.raw_eq, loop, orientedPlaqHolonomy4D_gaugeTransform,
    curvBilinear_conj χ (charPlaq_conj G su2FundRep)]

/-- An acyclic pinned component admits such frames by transport from
a root. The condition is imposed only on the chosen side of the cut.
There is no restriction on holonomies on its other side. -/
theorem across_cut {h : L → Option G} (e : L) (C : Set Λ) (w : Λ → G)
    (he : e.1 ∈ C) (hy : shiftSite4D e.1 e.2 ∉ C)
    (hc : ∀ l v, h l = some v → (l.1 ∈ C ↔ shiftSite4D l.1 l.2 ∈ C))
    (hw : ∀ l v, h l = some v → l.1 ∈ C → v = w l.1 * (w (shiftSite4D l.1 l.2))⁻¹) :
    transitive h e := by
  classical
  intro q v
  let a := (w e.1)⁻¹ * v * q⁻¹ * w e.1
  let g (x : Λ) := if x ∈ C then w x * a * (w x)⁻¹ else 1
  refine ⟨g, ?_, ?_⟩
  · intro l u hu
    by_cases hl : l.1 ∈ C
    · have ht := (hc l u hu).mp hl
      rw [hw l u hu hl]
      simp only [g, ite_eq_left hl, ite_eq_left ht]
      group
    · have ht := mt (hc l u hu).mpr hl
      simp [g, hl, ht]
  · simp only [acts, g, ite_eq_left he, ite_eq_right hy, a]
    group

end Frames

omit [NeZero M] in
/-- In particular no cycle test is needed when the base is new. -/
theorem fresh_base (hM : 2 ≤ M) {h : L → Option G} (e : L)
    (hh : ∀ l v, h l = some v → l.1 ≠ e.1 ∧ shiftSite4D l.1 l.2 ≠ e.1) :
    transitive h e := by
  apply across_cut e {e.1} (fun _ ↦ 1) rfl (Psychrotes.shiftSite4D_ne_self e.1 e.2 hM)
  · intro l v hv
    simp [(hh l v hv).1, (hh l v hv).2]
  · intro l v hv hl
    exact ((hh l v hv).1 hl).elim

theorem full_source_invariant (β : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) : unchanged (source β R c b σ x) := by
  intro g U
  unfold source
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (amplitude R c b σ j * ·) ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [centeredHead, centeredHead, electric_invariant (b j) y g U]

theorem flag_preserved (g : Λ → G) (e : L) (U : Ω) :
    star e (gaugeTransform4D g U) = star e U := by
  have he (q : G) : stapleEnergy χ (gaugeTransform4D g U) e (acts g e q) =
      stapleEnergy χ U e q := by
    unfold stapleEnergy
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [transport, plaquetteHolonomy4D_gaugeTransform, charPlaq_conj]
  have him : stapleEnergy χ (gaugeTransform4D g U) e '' Set.univ =
      stapleEnergy χ U e '' Set.univ := by
    ext y
    constructor
    · rintro ⟨q, _, rfl⟩
      let v := (g e.1)⁻¹ * q * g (shiftSite4D e.1 e.2)
      have hv : acts g e v = q := by unfold acts v; group
      exact ⟨v, Set.mem_univ _, (he v).symm.trans (congrArg _ hv)⟩
    · rintro ⟨q, _, rfl⟩
      exact ⟨acts g e q, Set.mem_univ _, he q⟩
  rw [star, star, him]

/-- Gauge change of variables on the whole filling. No contribution is
removed from the input partition, even when the test contains a flag. -/
theorem orbit_mass (β : ℝ) {h : L → Option G} {g : Λ → G} (hf : fixes h g)
    (e : L) {f : Ω → ℝ}
    (hi : ∀ U, f (gaugeTransform4D g U) = f U) (q : G) :
    mass β h e f (acts g e q) = mass β h e f q := by
  set me := (gaugeHomeomorph4D G g).toMeasurableEquiv
  have hmp : MeasurePreserving me π₀ π₀ := measurePreserving_gaugeTransform4D G g
  unfold mass
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D χ β (pin h e (acts g e q) (gaugeTransform4D g U)) *
    f (pin h e (acts g e q) (gaugeTransform4D g U)) = _
  rw [fixes_pin hf, wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj G su2FundRep), hi]

theorem all_children (β : ℝ) {h : L → Option G} {e : L} (ht : transitive h e)
    {f : Ω → ℝ} (hi : unchanged f) (q v : G) :
    mass β h e f q = mass β h e f v := by
  obtain ⟨g,hg,rfl⟩ := ht v q
  exact orbit_mass β hg e (hi g) v

section Forest
omit [NeZero M]

/-- A cut of the recorded graph. Every recorded edge is tested,
including a possible held exterior. -/
def separated (h : L → Option G) (e : L) (C : Set Λ) : Prop :=
  e.1 ∈ C ∧ shiftSite4D e.1 e.2 ∉ C ∧
    ∀ l v, h l = some v → (l.1 ∈ C ↔ shiftSite4D l.1 l.2 ∈ C)

def framed (h : L → Option G) : Prop :=
  ∃ w : Λ → G, ∀ l v, h l = some v → v = w l.1 * (w (shiftSite4D l.1 l.2))⁻¹

/-- Generate exactly the records built by successive joins across
cuts. Values on the newly pinned links are arbitrary. -/
inductive Forest : (L → Option G) → Prop where
  | start : Forest (fun _ ↦ none)
  | join {h : L → Option G} {e : L} {C : Set Λ}
      (prev : Forest h) (cut : separated h e C) (v : G) :
      Forest (Function.update h e (some v))

theorem separated.fresh {h : L → Option G} {e : L} {C : Set Λ}
    (hc : separated h e C) : h e = none := by
  cases hv : h e with
  | none => rfl
  | some v => exact (hc.2.1 ((hc.2.2 e v hv).mp hc.1)).elim

theorem framed.join {h : L → Option G} {e : L} {C : Set Λ}
    (hh : framed h) (hc : separated h e C) (v : G) :
    framed (Function.update h e (some v)) := by
  classical
  obtain ⟨w, hw⟩ := hh
  let a := (w e.1)⁻¹ * v * w (shiftSite4D e.1 e.2)
  refine ⟨fun x ↦ if x ∈ C then w x * a else w x, ?_⟩
  intro l u hu
  by_cases hl : l = e
  · subst l
    rw [Function.update_self, Option.some.injEq] at hu
    subst u
    simp only [ite_eq_left hc.1, ite_eq_right hc.2.1, a]
    group
  rw [Function.update_of_ne hl] at hu
  rw [hw l u hu]
  by_cases h₀ : l.1 ∈ C
  · simp only [ite_eq_left h₀, ite_eq_left ((hc.2.2 l u hu).mp h₀)]
    group
  · simp only [ite_eq_right h₀, ite_eq_right (mt (hc.2.2 l u hu).mpr h₀)]

theorem Forest.frames {h : L → Option G} (hh : Forest h) : framed h := by
  induction hh with
  | start => exact ⟨fun _ ↦ 1, fun _ _ h ↦ by cases h⟩
  | join _ hc v ih => exact ih.join hc v

theorem Forest.action {h : L → Option G} {e : L} {C : Set Λ}
    (hh : Forest h) (hc : separated h e C) : transitive h e := by
  obtain ⟨w, hw⟩ := hh.frames
  exact across_cut e C w hc.1 hc.2.1 hc.2.2 (fun l v hv _ ↦ hw l v hv)

/-- Two pin sets can agree or meet at a vertex. Every fixed path
transports its endpoint rotations. A trial closing a fixed path can
only move by conjugation relative to that path. -/
def pinnedPath (h : L → Option G) (x y : Λ) (w : G) : Prop :=
  ∀ g, fixes h g → g x * w = w * g y

theorem pinned_edge {h : L → Option G} {l : L} {u : G} (hu : h l = some u) :
    pinnedPath h l.1 (shiftSite4D l.1 l.2) u := by
  intro g hg
  have he := hg l u hu
  calc
    _ = g l.1 * u * (g (shiftSite4D l.1 l.2))⁻¹ * g (shiftSite4D l.1 l.2) := by group
    _ = _ := by rw [he]

theorem pinnedPath.reverse {h : L → Option G} {x y : Λ} {u : G} (hu : pinnedPath h x y u) :
    pinnedPath h y x u⁻¹ := by
  intro g hg
  calc
    _ = u⁻¹ * (u * g y) * u⁻¹ := by group
    _ = _ := by rw [← hu g hg]; group

theorem pinnedPath.append {h : L → Option G} {x y z : Λ} {u v : G}
    (hu : pinnedPath h x y u) (hv : pinnedPath h y z v) :
    pinnedPath h x z (u * v) := by
  intro g hg
  rw [← mul_assoc, hu g hg, mul_assoc, hv g hg, mul_assoc]

theorem pinnedPath.closed {h : L → Option G} {e : L} {w : G}
    (hw : pinnedPath h e.1 (shiftSite4D e.1 e.2) w) {g : Λ → G} (hg : fixes h g) (q : G) :
    acts g e q * w⁻¹ = g e.1 * (q * w⁻¹) * (g e.1)⁻¹ := by
  have hi := congrArg Inv.inv (hw g hg)
  simp only [mul_inv_rev] at hi
  rw [acts, mul_assoc, ← hi]
  group

theorem pinnedPath.rigid {h : L → Option G} {e : L} {w : G}
    (hw : pinnedPath h e.1 (shiftSite4D e.1 e.2) w) {g : Λ → G} (hg : fixes h g) :
    acts g e w = w := by
  rw [acts, hw g hg, mul_inv_cancel_right]

end Forest

section Criterion
omit [NeZero M]

theorem closed_obstruction {h : L → Option G} {e : L} {w : G}
    (hw : pinnedPath h e.1 (shiftSite4D e.1 e.2) w) : ¬ transitive h e := by
  intro ht
  have hu (v : G) : v = w := by
    obtain ⟨g, hg, hh⟩ := ht w v
    exact hh.symm.trans (hw.rigid (e := e) hg)
  apply su2GaugeCarrier.not_mul_comm
  intro u v
  exact (hu _).trans (hu _).symm

theorem framed.criterion {h : L → Option G} (hf : framed h) (e : L) :
    transitive h e ↔ ¬ ∃ w : G, pinnedPath h e.1 (shiftSite4D e.1 e.2) w := by
  constructor
  · rintro ht ⟨w, hw⟩
    exact closed_obstruction (e := e) hw ht
  intro hw
  let C := {x : Λ | ∃ v : G, pinnedPath h e.1 x v}
  obtain ⟨u, hu⟩ := hf
  refine across_cut e C u ⟨1, fun g _ ↦ by simp⟩ hw ?_ (fun l v hv _ ↦ hu l v hv)
  intro l v hv
  have hv' := pinned_edge hv
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a * v, ha.append hv'⟩
  · rintro ⟨a, ha⟩
    exact ⟨a * v⁻¹, ha.append hv'.reverse⟩
end Criterion

/-- Parent to child Fubini for an actual measurable hard flag. -/
theorem parent_cut (β : ℝ) (h : L → Option G) (e : L) (he : h e = none)
    {f : Ω → ℝ} (hf : Continuous f) {B : Set Ω} (hB : MeasurableSet B) :
    parent β h (B.indicator f) =
      ∫ q, mass β h e (B.indicator f) q ∂probHaar G := by
  let J : Ω → ℝ := wilsonBoltzmann4D χ β
  let F := fun U ↦ J U * B.indicator f U
  have hJ : Continuous J := continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β
  have hr {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
      [CompactSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {u : Y → Ω} (hu : Continuous u) :
      Integrable (fun y ↦ F (u y)) μ := by
    have hh := (integrable_cont (ν := μ)
      ((hJ.mul hf).comp hu)).indicator (hB.preimage hu.measurable)
    convert hh using 1
    ext y
    by_cases hy : u y ∈ B <;> simp [F, hy]
  let P := fun U : Ω ↦ fun l ↦ (h l).getD (U l)
  have hm : Measurable F := hJ.measurable.mul (hf.measurable.indicator hB)
  have eq (U : Ω) (z : G) : P (Function.update U e z) = pin h e z U := by
    funext l
    by_cases hl : l = e
    · simp [P, pin, hl, he]
    simp [P, pin, hl]
  have ht := integral_eq_integral_integral_update
    (probHaar G) e (hm.comp (pin_field h).measurable) (hr (pin_field h))
  change (∫ U, F (P U) ∂π₀) = ∫ z, ∫ U, F (pin h e z U) ∂π₀ ∂probHaar G
  rw [integral_integral_swap (hr (pin_joint h e))]
  change (∫ U, F (P U) ∂π₀) = ∫ U, ∫ z, F (P (Function.update U e z)) ∂probHaar G ∂π₀ at ht
  simp only [eq] at ht
  exact ht

theorem invariant_parent (β : ℝ) {h : L → Option G} {e : L} (he : h e = none)
    (ht : transitive h e) {f : Ω → ℝ} (hf : Continuous f)
    {B : Set Ω} (hB : MeasurableSet B) (hi : unchanged (B.indicator f)) (q : G) :
    mass β h e (B.indicator f) q = parent β h (B.indicator f) := by
  rw [parent_cut β h e he hf hB, show mass β h e (B.indicator f) =
    (fun _ ↦ mass β h e (B.indicator f) q) from
      funext fun v ↦ all_children β ht hi v q]
  simp

/-- The predictive law is Haar. The clean signed numerator at each
trial is its parent value. It need not be zero. -/
theorem before_closure (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    {h : L → Option G} {e : L} (he : h e = none) (ht : transitive h e)
    (q : G) (δ s : ℝ) :
    let S := source β R c b σ x
    let W := fun U ↦ Real.exp (t * S U)
    let f := (goodStar e δ).indicator (fun V ↦ S V - s)
    mass β h e W q = parent β h W ∧ 0 < parent β h W ∧
    mass β h e (fun V ↦ W V * f V) q = parent β h (fun V ↦ W V * f V) := by
  intro S W f
  have cs : Continuous S := source_cont _ _ _ _ _ _
  have cw : Continuous W := Real.continuous_exp.comp (continuous_const.mul cs)
  have iw : unchanged W := by
    intro g U
    simp only [W, S, full_source_invariant β R c b σ x g U]
  have hw : mass β h e W q = parent β h W := by
    rw [parent_mass β h e he cw, show mass β h e W = (fun _ ↦ mass β h e W q)
      from funext fun v ↦ all_children β ht iw v q]
    simp
  refine ⟨hw, (mass_pos β h e cw (fun _ ↦ Real.exp_pos _) q).trans_eq hw, ?_⟩
  have hB : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  let Y := fun V ↦ W V * (S V - s)
  have hY : (fun V ↦ W V * f V) = (goodStar e δ).indicator Y := by
    funext V
    by_cases hv : V ∈ goodStar e δ <;> simp [Y, f, hv]
  rw [hY]
  apply invariant_parent β he ht (cw.mul (cs.sub continuous_const)) hB
  intro g V
  simp only [Pi.mul_apply, Pi.sub_apply, W, S, Set.indicator, goodStar, Set.mem_ofPred_eq,
    flag_preserved,
    full_source_invariant β R c b σ x g V]
  rfl
/-- Conditional prediction minus its exact flagged parent, with
the signed source centered globally first. The change of variables
moves the trial and preserves the insertion. -/
theorem empty_increment (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    {h : L → Option G} {e : L} (he : h e = none) (ht : transitive h e)
    (q : G) (δ : ℝ) :
    let S := source β R c b σ x
    let W := fun U ↦ Real.exp (t * S U)
    let s := meanAt β (fun _ ↦ none) W S
    let f := (goodStar e δ).indicator (fun V ↦ S V - s)
    mass β h e (fun V ↦ W V * f V) q / mass β h e W q - meanAt β h W f = 0 := by
  intro S W s f
  obtain ⟨h₁, _, h₂⟩ := before_closure β t R c b σ x he ht q δ s
  unfold meanAt
  exact sub_eq_zero.mpr (congrArg₂ (· / ·) h₂ h₁)

open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)

/-- A finite Borel chart selector. No choice of chart sees a latent
field. This set is shared across all pins, signs and amplitudes. -/
theorem charts (β : ℝ) :
    ∃ (V : Finset G) (v : G → G), Measurable v ∧
      ∀ q, v q ∈ V ∧ 12 * |β| * ‖quat q - quat (v q)‖ ≤ 1 / 4 := by
  classical
  let O (v : G) := {q : G | 12 * |β| * ‖quat q - quat v‖ < 1 / 4}
  have ho (v : G) : IsOpen (O v) := isOpen_lt
    (continuous_const.mul ((continuous_quat.sub continuous_const).norm)) continuous_const
  have hc : Set.univ ⊆ ⋃ v, O v := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, by simp [O]⟩
  obtain ⟨V, hV⟩ := isCompact_univ.elim_finite_subcover O ho hc
  have aux (T : Finset G) : ∃ v : G → G, Measurable v ∧
      ∀ q, (∃ y ∈ T, q ∈ O y) → v q ∈ T ∧ q ∈ O (v q) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 1, measurable_const, by simp⟩
    | @insert y T _ ih =>
      obtain ⟨v, hv, ht⟩ := ih
      refine ⟨(O y).piecewise (fun _ ↦ y) v,
        Measurable.piecewise (ho y).measurableSet measurable_const hv, ?_⟩
      intro q hq
      by_cases hy : q ∈ O y
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
        exact ⟨Finset.mem_insert_self _ _, hy⟩
      rw [Set.piecewise_eq_of_notMem _ _ _ hy]
      obtain ⟨z, hz, hqz⟩ := hq
      have hz' : z ∈ T := (Finset.mem_insert.mp hz).resolve_left fun he ↦ hy (he ▸ hqz)
      obtain ⟨h₁,h₂⟩ := ht q ⟨z, hz', hqz⟩
      exact ⟨Finset.mem_insert_of_mem h₁, h₂⟩
  obtain ⟨v,hv,ht⟩ := aux V
  refine ⟨V,v,hv,fun q ↦ ?_⟩
  have h := hV (Set.mem_univ q)
  simp only [Set.mem_iUnion, exists_prop] at h
  obtain ⟨h₁,h₂⟩ := ht q h
  exact ⟨h₁, le_of_lt h₂⟩

/-- Prediction at the child minus the flagged mean at that very parent. -/
def increment (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) (e : L) (q : G) (δ : ℝ) :=
  let W := fun V ↦ Real.exp (t * S V)
  let s := meanAt β (fun _ ↦ none) W S
  let f := (goodStar e δ).indicator (fun V ↦ S V - s)
  mass β h e (fun V ↦ W V * f V) q / mass β h e W q - meanAt β h W f

def approximant (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) (e : L) (q v : G)
    (δ : ℝ) (k : ℕ) :=
  let H := fun U ↦ t * S U
  let W := fun U ↦ Real.exp (H U)
  let s := meanAt β (fun _ ↦ none) W S
  let f := (goodStar e δ).indicator (fun V ↦ S V - s)
  let a := fun U ↦ f (pin h e q U) - meanAt β h W f
  finiteTest π₀ a (series β H h e q v k) (mass β h e W v)⁻¹ k

theorem quotient_increment (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (q : G) (δ : ℝ) :
    let H := fun V ↦ t * S V
    let W := fun V ↦ Real.exp (H V)
    let s := meanAt β (fun _ ↦ none) W S
    let f := (goodStar e δ).indicator (fun V ↦ S V - s)
    let a := fun U ↦ f (pin h e q U) - meanAt β h W f
    increment β t S h e q δ =
      (∫ U, a U * child β H h e q U ∂π₀) / mass β h e W q := by
  intro H W s f a
  let K := child β H h e q
  let V := pin h e q
  have cv : Continuous V := pin_cont h e q
  have ck : Continuous K := child_cont β (continuous_const.mul hc) h e q
  have cw : Continuous W := Real.continuous_exp.comp (continuous_const.mul hc)
  have hp := mass_pos β h e cw (fun _ ↦ Real.exp_pos _) q
  have hB : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  have hi : Integrable (fun U ↦ f (V U) * K U) π₀ := by
    have h' := (integrable_cont (ν := π₀) (((hc.comp cv).sub
      (continuous_const (y := s))).mul ck)).indicator (hB.preimage cv.measurable)
    convert h' using 1
    ext U
    by_cases hu : V U ∈ goodStar e δ <;> simp [f, hu]
  have h₁ : (∫ U, f (V U) * K U ∂π₀) = mass β h e (fun U ↦ W U * f U) q := by
    apply integral_congr_ae
    exact .of_forall fun U ↦ by simp only [K, V, child_eq, W]; ring
  have h₂ : (∫ U, K U ∂π₀) = mass β h e W q :=
    integral_congr_ae (.of_forall (child_eq β H h e q))
  have he : (fun U ↦ a U * child β H h e q U) =
      fun U ↦ f (V U) * K U - meanAt β h W f * K U := by
    funext U
    exact sub_mul _ _ _
  rw [he, integral_sub hi ((integrable_cont ck).const_mul _), integral_const_mul,
    h₁, h₂, sub_div, mul_div_cancel_right₀ _ hp.ne']
  rfl

/-- Same error bound after restoring the mass quotient in the
physical score. The estimate includes the whole signed tuple. -/
theorem one_visit (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ) (h : L → Option G) (e : L)
    (he : h e = none) (hs : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    (q v : G) (hdist : 12 * |β| * ‖quat q - quat v‖ ≤ 1 / 4)
    (δ : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    let S := source β R c b σ x
    (increment β t S h e q δ - approximant β t S h e q v δ k)^2 ≤
      (error k k)^2 * (2 * countPrice R c b σ)^2 := by
  intro S
  have hc : Continuous S := source_cont _ _ _ _ _ _
  rw [quotient_increment β t hc]
  exact uniform_cost hM β t R hR c b σ x h e he hs q v hdist δ hk (by omega)

open Filter Topology

def excess (a w : ℝ) : ℝ := a^2 - (2 * a * w - w^2)

theorem excess_sq (a w : ℝ) : excess a w = (a - w)^2 := by
  unfold excess
  ring

/-- One degree for all signs and head assignments, before the
interpolation, the choice of pins, and the observed values. -/
theorem common_degree (n R : ℕ) (c : Bool → ℝ) {η : ℝ} (hp : 0 < η) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ b σ : Fin n → Bool,
      3840 * (R : ℝ)^3 * ((error k k)^2 * (2 * countPrice R c b σ)^2) ≤ η := by
  have ht : Tendsto (fun k : ℕ ↦ error k k) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).add
      (((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul 3).const_mul 4)
    simpa only [mul_zero, add_zero, error] using h
  have he : ∀ᶠ k in atTop, ∀ b σ : Fin n → Bool,
      3840 * (R : ℝ)^3 * ((error k k)^2 * (2 * countPrice R c b σ)^2) ≤ η := by
    refine Filter.eventually_all.mpr fun b ↦ Filter.eventually_all.mpr fun σ ↦ ?_
    have h := ((ht.pow 2).mul_const ((2 * countPrice R c b σ)^2)).const_mul (3840 * (R : ℝ)^3)
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at h
    exact h.eventually (ge_mem_nhds hp)
  exact ((eventually_ge_atTop 3).and he).exists

/-- A realization of a finite list. Even the length, signs, pins,
interpolation and cutoff of the clean star may vary between visits.
The claimed budget is for the difference from the signed tests. -/
theorem signed_list (n R : ℕ) (c : Bool → ℝ) (β : ℝ) {η : ℝ} (hp : 0 < η) :
    ∃ (V : Finset G) (v : G → G) (k : ℕ), 3 ≤ k ∧ Measurable v ∧
      (∀ q, v q ∈ V) ∧
      ∀ {M : ℕ} [NeZero M], 2 ≤ M → R / 2 < M →
      ∀ {J : ℕ}, J ≤ 3840 * n * R^3 →
      ∀ (t δ : Fin J → ℝ) (b σ : Fin J → Fin n → Bool)
        (x : Fin J → Fin n → Site4D (cube4 M))
        (h : Fin J → Link4D (cube4 M) → Option G) (e : Fin J → Link4D (cube4 M))
        (q : Fin J → G),
      (∀ i, h i (e i) = none) →
      (∀ i j, R / 2 + 2 < torusInfDist M (x i j) (e i).1) →
      let S := fun i ↦ source β R c (b i) (σ i) (x i)
      let a := fun i ↦ increment β (t i) (S i) (h i) (e i) (q i) (δ i)
      let f := fun i ↦ approximant β (t i) (S i) (h i) (e i) (q i) (v (q i)) (δ i) k
      (∑ i, a i ^ 2) - (∑ i, (2 * a i * f i - f i ^ 2)) ∈ Set.Icc (0 : ℝ) (η * n) := by
  obtain ⟨V, v, hv, hc⟩ := charts β
  obtain ⟨k, hk, hd⟩ := common_degree n R c hp
  refine ⟨V, v, k, hk, hv, fun q ↦ (hc q).1, ?_⟩
  intro M' _ hM hR J hJ t δ b σ x h e q he hs S a f
  rw [← Finset.sum_sub_distrib]
  change (∑ i, excess (a i) (f i)) ∈ Set.Icc (0 : ℝ) (η * n)
  refine ⟨Finset.sum_nonneg fun i _ ↦ by rw [excess_sq]; positivity, ?_⟩
  have hh (i) : 3840 * (R : ℝ)^3 * excess (a i) (f i) ≤ η := by
    rw [excess_sq]
    exact (mul_le_mul_of_nonneg_left
      (one_visit hM β (t i) R hR c (b i) (σ i) (x i) (h i) (e i)
        (he i) (hs i) (q i) (v (q i)) (hc (q i)).2 (δ i) hk) (by positivity)).trans
      (hd (b i) (σ i))
  by_cases hr : R = 0
  · have hj : J = 0 := by simpa [hr] using hJ
    subst J
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    positivity
  have hr' : 0 < R := Nat.pos_of_ne_zero hr
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3840 * R^3 by positivity)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hh i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJ' : (J : ℝ) ≤ 3840 * n * (R : ℝ)^3 := by exact_mod_cast hJ
  exact (mul_le_mul_of_nonneg_right hJ' hp.le).trans_eq (by ring)

section Connectivity
omit [NeZero M]

/-- Undirected connectivity using only edges whose actual values are
fixed by this record. -/
inductive ConnectedBy (h : L → Option G) (x : Λ) : Λ → Prop where
  | base : ConnectedBy h x x
  | forward {l : L} {v : G} (p : ConnectedBy h x l.1) (hv : h l = some v) :
      ConnectedBy h x (shiftSite4D l.1 l.2)
  | backward {l : L} {v : G} (p : ConnectedBy h x (shiftSite4D l.1 l.2)) (hv : h l = some v) :
      ConnectedBy h x l.1

theorem ConnectedBy.word {h : L → Option G} {x y : Λ} (hp : ConnectedBy h x y) :
    ∃ w : G, pinnedPath h x y w := by
  induction hp with
  | base => exact ⟨1, fun _ _ ↦ by simp⟩
  | @forward l v _ hv ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w * v, hw.append (pinned_edge hv)⟩
  | @backward l v _ hv ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w * v⁻¹, hw.append (pinned_edge hv).reverse⟩

theorem component_cut {h : L → Option G} {e : L}
    (hd : ¬ ConnectedBy h e.1 (shiftSite4D e.1 e.2)) :
    separated h e {x | ConnectedBy h e.1 x} :=
  ⟨.base, hd, fun _ _ hv ↦ ⟨fun p ↦ ConnectedBy.forward p hv,
    fun p ↦ ConnectedBy.backward p hv⟩⟩

theorem graph_test {h : L → Option G} (hh : Forest h) (e : L) :
    transitive h e ↔ ¬ ConnectedBy h e.1 (shiftSite4D e.1 e.2) := by
  constructor
  · intro ht hp
    exact ((hh.frames.criterion e).mp ht) hp.word
  · intro hd
    exact hh.action (component_cut hd)

end Connectivity

/-- No restrictions on the size of the tilt, nor is a fresh
far-from-source condition needed for this exact symmetry. -/
theorem tree_increment (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    {h : L → Option G} (hh : Forest h) (e : L)
    (hd : ¬ ConnectedBy h e.1 (shiftSite4D e.1 e.2)) (q : G) (δ : ℝ) :
    increment β t (source β R c b σ x) h e q δ = 0 :=
  empty_increment β t R c b σ x (component_cut (e := e) hd).fresh
    ((graph_test hh e).mpr hd) q δ

theorem start_increment (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (e : L) (q : G) (δ : ℝ) :
    increment β t (source β R c b σ x) (fun _ ↦ none) e q δ = 0 :=
  empty_increment β t R c b σ x (h := fun _ ↦ none) (e := e) rfl
    (fresh_base hM e (fun _ _ he ↦ by cases he)) q δ

/-- Remove all transitive visits pointwise. The surviving sum keeps
every loop closure and also any merger not proved transitive. -/
theorem surviving_sum (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) {J : ℕ}
    (h : Fin J → L → Option G) (e : Fin J → L) (q : Fin J → G)
    (δ : ℝ) (he : ∀ i, h i (e i) = none) (T : Finset (Fin J))
    (ht : ∀ i, i ∉ T → transitive (h i) (e i)) :
    let a := fun i ↦ increment β t (source β R c b σ x) (h i) (e i) (q i) δ
    (∑ i, a i ^ 2) = ∑ i ∈ T, a i ^ 2 := by
  intro a
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have h₀ : a i = 0 := empty_increment β t R c b σ x (he i) (ht i hi) (q i) δ
  simp [h₀]

section Record
omit [NeZero M]

theorem pin_preserves {h : L → Option G} {e : L} (he : h e = none)
    (q : G) (U : Ω) :
    pin h e q U e = q ∧ ∀ l v, h l = some v → pin h e q U l = v := by
  refine ⟨by simp [pin], fun l v hv ↦ ?_⟩
  have hl : l ≠ e := by rintro rfl; simp [he] at hv
  simp [pin, hl, hv]

theorem pin_append (h : L → Option G) (e : L) (q : G) (U : Ω) :
    (fun l ↦ ((Function.update h e (some q)) l).getD (U l)) = pin h e q U := by
  funext l
  by_cases hl : l = e <;> simp [hl, pin]

theorem fresh_of_transitive {h : L → Option G} {e : L} (ht : transitive h e) :
    h e = none := by
  cases hv : h e with
  | none => rfl
  | some v => exact (closed_obstruction (e := e) (pinned_edge hv) ht).elim
end Record

theorem mass_append (β : ℝ) (h : L → Option G) (e : L) (f : Ω → ℝ) (q : G) :
    mass β h e f q = parent β (Function.update h e (some q)) f := by
  simp only [parent, pin_append, mass]

/-- The orbit condition itself ensures the trial is fresh. -/
theorem free_row (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    {h : L → Option G} {e : L} (ht : transitive h e)
    (q : G) (δ : ℝ) :
    let S := source β R c b σ x
    let W := fun U ↦ Real.exp (t * S U)
    h e = none ∧ (∀ U l v, h l = some v → pin h e q U l = v) ∧
    mass β h e W q / parent β h W = 1 ∧ increment β t S h e q δ = 0 := by
  intro S W
  have he := fresh_of_transitive ht
  obtain ⟨h₁,h₂,_⟩ := before_closure β t R c b σ x he ht q δ 0
  exact ⟨he, fun U ↦ (pin_preserves he q U).2, (div_eq_one_iff_eq h₂.ne').mpr h₁,
    empty_increment β t R c b σ x he ht q δ⟩

/-- The conditional normalizer and the signed child masses are
canonical at every trial value. The displayed integral is the
conditional probability of a Borel event in that fresh coordinate. -/
theorem child_event (β : ℝ) (h : L → Option G) (e : L) (he : h e = none)
    {W : Ω → ℝ} (hc : Continuous W) {A : Set G} (hA : MeasurableSet A) :
    parent β h (fun U ↦ A.indicator (fun _ ↦ W U) (U e)) / parent β h W =
      ∫ q in A, mass β h e W q / parent β h W ∂probHaar G := by
  let B := {U : Ω | U e ∈ A}
  have hB : MeasurableSet B := hA.preimage (measurable_pi_apply e)
  have hj : (fun U : Ω ↦ A.indicator (fun _ ↦ W U) (U e)) = B.indicator W := by
    ext U
    simp [B, Set.indicator]
  have hh : mass β h e (B.indicator W) = A.indicator (mass β h e W) := by
    funext q
    by_cases hq : q ∈ A <;> simp [mass, B, pin, Set.indicator, hq]
  rw [hj, parent_cut β h e he hc hB, hh, integral_indicator hA, integral_div]

theorem event_haar (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    {h : L → Option G} {e : L} (ht : transitive h e) {A : Set G} (hA : MeasurableSet A) :
    let W := fun U ↦ Real.exp (t * source β R c b σ x U)
    parent β h (fun U ↦ A.indicator (fun _ ↦ W U) (U e)) / parent β h W =
      (probHaar G).real A := by
  intro W
  have hw : Continuous W := Real.continuous_exp.comp
    (continuous_const.mul (source_cont _ _ _ _ _ _))
  rw [child_event β h e (fresh_of_transitive ht) hw hA]
  have hd : (fun q ↦ mass β h e W q / parent β h W) = (fun _ ↦ (1 : ℝ)) :=
    funext fun q ↦ (free_row β t R c b σ x ht q 0).2.2.1
  rw [hd, setIntegral_const, smul_eq_mul, mul_one]

/-- Haar density with the *entire* pinned normalizer. -/
def predictive (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) (e : L) (q : G) :=
  let W := fun U ↦ Real.exp (t * S U)
  mass β h e W q / parent β h W

theorem forecast (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (he : h e = none) :
    let p := predictive β t S h e
    Continuous p ∧ (∀ q, 0 < p q) ∧ (∫ q, p q ∂probHaar G) = 1 := by
  intro p
  let W := fun U ↦ Real.exp (t * S U)
  have cw : Continuous W := Real.continuous_exp.comp (continuous_const.mul hc)
  have hp : 0 < parent β h W :=
    (partitions β (H := fun V ↦ t * S V) (continuous_const.mul hc) h e he).2.2.2
  refine ⟨(mass_cont β h e cw).div_const _, fun q ↦
    div_pos (mass_pos β h e cw (fun _ ↦ Real.exp_pos _) q) hp, ?_⟩
  change (∫ q, mass β h e W q / parent β h W ∂probHaar G) = 1
  rw [integral_div, ← parent_mass β h e he cw, div_self hp.ne']

theorem measurable_increment (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (δ : ℝ) :
    Measurable (fun q ↦ increment β t S h e q δ) := by
  let W := fun V ↦ Real.exp (t * S V)
  let s := meanAt β (fun _ ↦ none) W S
  let f := (goodStar e δ).indicator (fun V ↦ S V - s)
  have hb : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  have hf : Measurable f := (hc.measurable.sub measurable_const).indicator hb
  have cw : Continuous W := Real.continuous_exp.comp (continuous_const.mul hc)
  have h₀ := ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
    β).measurable.mul (cw.measurable.mul hf)).comp (pin_joint h e).measurable
  have h₁ : Measurable (mass β h e (fun V ↦ W V * f V)) :=
    (h₀.stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable
  exact (h₁.div (mass_cont β h e cw).measurable).sub measurable_const

private theorem measurable_finite (a J : G → Ω → ℝ) (w : G → ℝ) (k : ℕ)
    (ha : Measurable (Function.uncurry a)) (hj : Measurable (Function.uncurry J))
    (hw : Measurable w) : Measurable (fun q ↦ finiteTest π₀ (a q) (J q) (w q) k) := by
  have hj₁ := (hj.stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable
  have hj₂ := ((ha.mul hj).stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable
  have hh : Measurable (fun q ↦ ∑ i ∈ Finset.range k,
      (1 - w q * ∫ U, J q U ∂π₀) ^ i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (measurable_const.sub (hw.mul hj₁)).pow_const i
  exact (hw.mul hh).mul hj₂

private theorem measurable_row {X : Type} [MeasurableSpace X] {u v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) (k : ℕ) :
    Measurable (fun x ↦ localRow (u x) (v x) 1 k) := by
  have hs : Measurable (fun x ↦ ∑ i ∈ Finset.range k,
      (u x - v x)^i / (i.factorial : ℝ)) :=
    Finset.measurable_fun_sum _ fun i _ ↦
      ((hu.sub hv).pow_const i).div_const (i.factorial : ℝ)
  exact (hv.exp.mul hs).div_const 1

private theorem measurable_logs (β : ℝ) {H : Ω → ℝ} (ch : Continuous H)
    (h : L → Option G) (e : L) :
    Measurable (fun z : G × Ω ↦ logWeight β H h e z.1 z.2) := by
  have hp : Continuous (fun z : G × Ω ↦ Klitys.plaqSum χ (pin h e z.1 z.2)) :=
    (Klitys.continuous_plaqSum (continuous_charPlaq G su2FundRep)).comp (pin_joint h e)
  exact (((continuous_const (y := β)).mul hp).add (ch.comp (pin_joint h e))).measurable

private theorem row_change {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → Y → ℝ) (hg : Measurable (fun z : X × Y ↦ g z.1 z.2))
    {v : X → X} (hv : Measurable v) (k : ℕ) :
    Measurable (fun z : X × Y ↦ localRow (g z.1 z.2) (g (v z.1) z.2) 1 k) := by
  have h : Measurable (fun z : X × Y ↦ (v z.1, z.2)) :=
    (hv.comp measurable_fst).prodMk measurable_snd
  exact measurable_row hg (hg.comp h) k

private theorem measurable_series (β : ℝ) {H : Ω → ℝ} (ch : Continuous H)
    (h : L → Option G) (e : L) (k : ℕ) {v : G → G} (hv : Measurable v) :
    Measurable (Function.uncurry (fun q ↦ series β H h e q (v q) k)) := by
  have heq : Function.uncurry (fun q ↦ series β H h e q (v q) k) =
      (fun z : G × Ω ↦ localRow (logWeight β H h e z.1 z.2)
        (logWeight β H h e (v z.1) z.2) 1 k) := by
    funext z
    rcases z with ⟨q,U⟩
    rw [Function.uncurry_apply_pair,series]
  rw [heq]
  exact row_change (logWeight β H h e) (measurable_logs β ch h e) hv k

theorem measurable_approximant (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (δ : ℝ) (k : ℕ) {v : G → G} (hv : Measurable v) :
    Measurable (fun q ↦ approximant β t S h e q (v q) δ k) := by
  let H := fun V ↦ t * S V
  let W := fun V ↦ Real.exp (H V)
  let s := meanAt β (fun _ ↦ none) W S
  let f := (goodStar e δ).indicator (fun V ↦ S V - s)
  let J := fun q ↦ series β H h e q (v q) k
  let a := fun q U ↦ f (pin h e q U) - meanAt β h W f
  have ch : Continuous H := continuous_const.mul hc
  have cw : Continuous W := Real.continuous_exp.comp ch
  have hb : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  have hf : Measurable f := (hc.measurable.sub measurable_const).indicator hb
  have ha : Measurable (Function.uncurry a) :=
    (hf.comp (pin_joint h e).measurable).sub measurable_const
  have hj : Measurable (Function.uncurry J) := measurable_series β ch h e k hv
  have hmass : Measurable (fun q ↦ (mass β h e W (v q))⁻¹) :=
    ((mass_cont β h e cw).measurable.comp hv).inv
  exact measurable_finite a J _ k ha hj hmass

theorem bounded_increment (β t : ℝ) (R : ℕ) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (h : L → Option G) (e : L) (q : G) (δ : ℝ) :
    |increment β t (source β R c b σ x) h e q δ| ≤ 2 * countPrice R c b σ := by
  let S := source β R c b σ x
  let W := fun V ↦ Real.exp (t * S V)
  let s := meanAt β (fun _ ↦ none) W S
  let f := (goodStar e δ).indicator (fun V ↦ S V - s)
  have cs : Continuous S := source_cont _ _ _ _ _ _
  have cw : Continuous W := Real.continuous_exp.comp (continuous_const.mul cs)
  have pw : ∀ V, 0 < W V := fun _ ↦ Real.exp_pos _
  have hf (U) : |f U| ≤ countPrice R c b σ := by
    have hu : |S U - s| ≤ countPrice R c b σ :=
      center_cost β cw pw cs (oscillation β hR c b σ x) U
    by_cases hb : U ∈ goodStar e δ
    · simpa only [f, Set.indicator_of_mem hb] using hu
    rw [show f U = 0 from Set.indicator_of_notMem hb _, abs_zero]
    exact (abs_nonneg _).trans hu
  unfold increment
  simp only [mass_append]
  exact (abs_sub _ _).trans
    ((add_le_add (mean_bound β (Function.update h e (some q)) cw pw hf)
      (mean_bound β h cw pw hf)).trans_eq (by ring))

theorem integrated_excess (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ) (h : L → Option G) (e : L)
    (he : h e = none) (hs : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    {v : G → G} (hv : Measurable v) (hd : ∀ q, 12 * |β| * ‖quat q - quat (v q)‖ ≤ 1 / 4)
    (δ : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    let S := source β R c b σ x
    let p := predictive β t S h e
    let u := fun q ↦ increment β t S h e q δ
    let w := fun q ↦ approximant β t S h e q (v q) δ k
    Integrable (fun q ↦ p q * u q ^ 2) (probHaar G) ∧
    Integrable (fun q ↦ p q * (2 * u q * w q - w q ^ 2)) (probHaar G) ∧
    ((∫ q, p q * u q ^ 2 ∂probHaar G) -
        ∫ q, p q * (2 * u q * w q - w q ^ 2) ∂probHaar G) ∈
      Set.Icc (0 : ℝ) ((error k k)^2 * (2 * countPrice R c b σ)^2) := by
  intro S p u w
  let B := (2 * countPrice R c b σ)^2
  let D := (error k k)^2 * B
  have hc : Continuous S := source_cont β R c b σ x
  have hm : Measurable u := measurable_increment β t hc h e δ
  have hw : Measurable w := measurable_approximant β t hc h e δ k hv
  obtain ⟨cp,hp,h₁⟩ := forecast β t hc h e he
  have hi : Integrable p (probHaar G) := integrable_cont cp
  have hi' (f : G → ℝ) (hf : Measurable f) (T : ℝ) (hb : ∀ q, f q ^ 2 ≤ T) :
      Integrable (fun q ↦ p q * f q ^ 2) (probHaar G) := by
    refine (hi.mul_const T).mono' (cp.measurable.mul (hf.pow_const 2)).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp q).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb q) (hp q).le
  have hu : Integrable (fun q ↦ p q * u q ^ 2) (probHaar G) := by
    refine hi' u hm B fun q ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (bounded_increment β t R hR c b σ x h e q δ) _
  have hq (q) : (u q - w q)^2 ≤ D :=
    one_visit hM β t R hR c b σ x h e he hs q (v q) (hd q) δ hk
  have hj : Integrable (fun q ↦ p q * (u q - w q)^2) (probHaar G) :=
    hi' _ (hm.sub hw) D hq
  have hh : (fun q ↦ p q * (2 * u q * w q - w q ^ 2)) =
      fun q ↦ p q * u q ^ 2 - p q * (u q - w q)^2 := by
    funext q
    ring
  rw [hh]
  refine ⟨hu,hu.sub hj,?_⟩
  rw [integral_sub hu hj, sub_sub_cancel]
  refine ⟨integral_nonneg fun q ↦ mul_nonneg (hp q).le (sq_nonneg _), ?_⟩
  refine (integral_mono hj (hi.mul_const D) fun q ↦
    mul_le_mul_of_nonneg_left (hq q) (hp q).le).trans_eq ?_
  change (∫ q, p q * D ∂probHaar G) = D
  rw [integral_mul_const, show (∫ q, p q ∂probHaar G) = 1 from h₁, one_mul]

/-! ## One pass through arbitrary raw pins

At each vertex keep a component label. A label is marked at its first
internal edge. On joining components the target label survives and
inherits either mark. Every edge in an unmarked component has its exact
ordered value represented by the vertex frames. -/

section Graph
omit [NeZero M]

theorem at_target {h : L → Option G} (e : L) (C : Set Λ) (w : Λ → G)
    (he : e.1 ∉ C) (hy : shiftSite4D e.1 e.2 ∈ C)
    (hc : ∀ l v, h l = some v → (l.1 ∈ C ↔ shiftSite4D l.1 l.2 ∈ C))
    (hw : ∀ l v, h l = some v → l.1 ∈ C → v = w l.1 * (w (shiftSite4D l.1 l.2))⁻¹) :
    transitive h e := by
  classical
  intro q v
  let y := shiftSite4D e.1 e.2
  let a := (w y)⁻¹ * v⁻¹ * q * w y
  let g (x : Λ) := if x ∈ C then w x * a * (w x)⁻¹ else 1
  refine ⟨g, ?_, ?_⟩
  · intro l u hu
    by_cases hl : l.1 ∈ C
    · have ht := (hc l u hu).mp hl
      rw [hw l u hu hl]
      simp only [g, ite_eq_left hl, ite_eq_left ht]
      group
    · have ht := mt (hc l u hu).mpr hl
      simp [g, hl, ht]
  · simp only [acts, g, ite_eq_right he, ite_eq_left hy, a, y]
    group

structure Labels (M : ℕ) where
  tag : Site4D (cube4 M) → Site4D (cube4 M)
  marked : Finset (Site4D (cube4 M))

def respects (h : L → Option G) (f : Λ → Λ) : Prop :=
  ∀ l v, h l = some v → f l.1 = f (shiftSite4D l.1 l.2)

structure Fits (h : L → Option G) (d : Labels M) : Prop where
  edges : respects h d.tag
  finest : ∀ f, respects h f → ∀ x y, d.tag x = d.tag y → f x = f y
  frames : ∃ w : Λ → G, ∀ l v, h l = some v → d.tag l.1 ∉ d.marked →
    v = w l.1 * (w (shiftSite4D l.1 l.2))⁻¹

def renameTag (a b x : Λ) : Λ := if x = a then b else x

def changeTags (d : Labels M) (e : L) : Labels M :=
  let a := d.tag e.1
  let b := d.tag (shiftSite4D e.1 e.2)
  ⟨renameTag a b ∘ d.tag, if a = b then insert b d.marked else
    if a ∈ d.marked then insert b (d.marked.erase a) else d.marked⟩

def joinPin (h : L → Option G) (e : L) (v : G) := Function.update h e (some v)

theorem Fits.next {h : L → Option G} {d : Labels M} (hf : Fits h d)
    {e : L} (he : h e = none) (v : G) : Fits (joinPin h e v) (changeTags d e) := by
  let x := e.1
  let y := shiftSite4D e.1 e.2
  let a := d.tag x
  let b := d.tag y
  have hn (z : Λ) : (changeTags d e).tag z = if d.tag z = a then b else d.tag z := rfl
  have hm : (changeTags d e).marked = if a = b then insert b d.marked else
      if a ∈ d.marked then insert b (d.marked.erase a) else d.marked := rfl
  constructor
  · intro l u hu
    by_cases hl : l = e
    · subst l
      rw [hn, hn]
      change (if a = a then b else a) = if b = a then b else b
      simp
    simp only [joinPin, Function.update_of_ne hl] at hu
    rw [hn, hn, hf.edges l u hu]
  · intro f hnew p q hpq
    have hfold : respects h f := by
      intro l u hu
      have hl : l ≠ e := by rintro rfl; simp [he] at hu
      exact hnew l u (by simp [joinPin, hl, hu])
    have hold := hf.finest f hfold
    have hxy : f x = f y := hnew e v (by simp [joinPin])
    rw [hn, hn] at hpq
    split_ifs at hpq with hp hq
    · exact hold _ _ (hp.trans hq.symm)
    · exact (hold p x hp).trans (hxy.trans (hold y q hpq))
    · exact (hold p y hpq).trans (hxy.symm.trans (hold x q (by symm; assumption)))
    · exact hold _ _ hpq
  · obtain ⟨w, hw⟩ := hf.frames
    let k := (w x)⁻¹ * v * w y
    refine ⟨fun z ↦ if d.tag z = a then w z * k else w z, ?_⟩
    intro l u hu hg
    rw [hn, hm] at hg
    by_cases hl : l = e
    · subst l
      have hn' : a ≠ b := by
        intro hab
        apply hg
        rw [ite_eq_left hab]
        change (if a = a then b else a) ∈ insert b d.marked
        simp
      simp only [joinPin, Function.update_self, Option.some.injEq] at hu
      subst u
      change v = (if a = a then w x * k else w x) *
        (if b = a then w y * k else w y)⁻¹
      rw [ite_eq_left rfl, ite_eq_right hn'.symm]
      unfold k
      group
    simp only [joinPin, Function.update_of_ne hl] at hu
    have ho : d.tag l.1 ∉ d.marked := by
      intro ho
      apply hg
      by_cases hs : a = b
      · rw [ite_eq_left hs]
        split
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ho
      rw [ite_eq_right hs]
      by_cases ha : d.tag l.1 = a
      · rw [ite_eq_left ha, ite_eq_left (ha ▸ ho)]
        exact Finset.mem_insert_self _ _
      rw [ite_eq_right ha]
      split
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha, ho⟩)
      · exact ho
    rw [hw l u hu ho]
    dsimp only
    rw [← hf.edges l u hu]
    split <;> group

def closes (d : Labels M) (e : L) : ℕ :=
  if d.tag e.1 = d.tag (shiftSite4D e.1 e.2) then 1 else 0

def oldClose (d : Labels M) (e : L) : ℕ :=
  if d.tag e.1 ∈ d.marked then closes d e else 0

def bothMarked (d : Labels M) (e : L) : ℕ :=
  if d.tag e.1 = d.tag (shiftSite4D e.1 e.2) then 0 else
    if d.tag e.1 ∈ d.marked ∧ d.tag (shiftSite4D e.1 e.2) ∈ d.marked then 1 else 0

theorem Fits.moves {h : L → Option G} {d : Labels M} (hf : Fits h d)
    (e : L) (hz : closes d e + bothMarked d e = 0) : transitive h e := by
  have hn : d.tag e.1 ≠ d.tag (shiftSite4D e.1 e.2) := by
    intro h₀
    simp [closes, h₀] at hz
  obtain ⟨w, hw⟩ := hf.frames
  by_cases ha : d.tag e.1 ∈ d.marked
  · have hb : d.tag (shiftSite4D e.1 e.2) ∉ d.marked := by
      simpa [closes, bothMarked, hn, ha] using hz
    refine at_target e {u | d.tag u = d.tag (shiftSite4D e.1 e.2)} w hn rfl ?_ ?_
    · intro l v h₀
      simp only [Set.mem_ofPred_eq, hf.edges l v h₀]
    · intro l v h₀ hu
      apply hw l v h₀
      rw [show d.tag l.1 = d.tag (shiftSite4D e.1 e.2) from hu]
      exact hb
  · refine across_cut e {u | d.tag u = d.tag e.1} w rfl hn.symm ?_ ?_
    · intro l v h₀
      simp only [Set.mem_ofPred_eq, hf.edges l v h₀]
    · intro l v h₀ hu
      exact hw l v h₀ (by rw [show d.tag l.1 = d.tag e.1 from hu]; exact ha)
end Graph

def components (d : Labels M) := Finset.univ.image d.tag

theorem component_move (d : Labels M) (e : L) :
    (components (changeTags d e)).card + 1 = (components d).card + closes d e := by
  let a := d.tag e.1
  let b := d.tag (shiftSite4D e.1 e.2)
  have hn (z : Λ) : (changeTags d e).tag z = if d.tag z = a then b else d.tag z := rfl
  by_cases hab : a = b
  · have he : (changeTags d e).tag = d.tag := by
      funext z
      rw [hn]
      split
      · exact hab.symm.trans (by assumption : d.tag z = a).symm
      · rfl
    have hc : closes d e = 1 := ite_eq_left hab
    rw [hc, components, components, he]
  have he : components (changeTags d e) = (components d).erase a := by
    ext u
    simp only [components, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      rw [hn]
      split
      · exact ⟨Ne.symm hab, shiftSite4D e.1 e.2, rfl⟩
      · exact ⟨by assumption, z, rfl⟩
    · rintro ⟨hu, z, rfl⟩
      exact ⟨z, (hn z).trans (ite_eq_right hu)⟩
  have hc : closes d e = 0 := ite_eq_right hab
  rw [he, hc, add_zero]
  exact Finset.card_erase_add_one (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩)

omit [NeZero M] in
theorem marked_move (d : Labels M) (e : L) :
    (changeTags d e).marked.card + oldClose d e + bothMarked d e =
      d.marked.card + closes d e := by
  by_cases hab : d.tag e.1 = d.tag (shiftSite4D e.1 e.2)
  · by_cases hb : d.tag (shiftSite4D e.1 e.2) ∈ d.marked
    · simp [changeTags, oldClose, bothMarked, closes, hab, hb]
    · simp [changeTags, oldClose, bothMarked, closes, hab, hb]
  by_cases ha : d.tag e.1 ∈ d.marked
  · have hc := Finset.card_erase_add_one ha
    by_cases hb : d.tag (shiftSite4D e.1 e.2) ∈ d.marked
    · have he := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
      simp only [changeTags, oldClose, bothMarked, closes, ite_eq_right hab, ite_eq_left ha,
        ite_eq_left (And.intro ha hb), Finset.insert_eq_of_mem he, add_zero]
      exact hc
    · have he : d.tag (shiftSite4D e.1 e.2) ∉ d.marked.erase (d.tag e.1) :=
        fun hx ↦ hb (Finset.mem_of_mem_erase hx)
      simp only [changeTags, oldClose, bothMarked, closes, ite_eq_right hab, ite_eq_left ha,
        ite_eq_right (fun h ↦ hb h.2 : ¬ (d.tag e.1 ∈ d.marked ∧
          d.tag (shiftSite4D e.1 e.2) ∈ d.marked)), Finset.card_insert_of_notMem he, add_zero]
      exact hc
  · simp [changeTags, oldClose, bothMarked, closes, hab, ha]

/-- Store a pass with the most recent trial at the head. The ordered
orientations are the positive raw coordinates even at a periodic join. -/
def pins : List (L × G) → L → Option G
  | [] => fun _ ↦ none
  | (e,v) :: l => joinPin (pins l) e v

def valid : List (L × G) → Prop
  | [] => True
  | (e,_) :: l => valid l ∧ pins l e = none

def colors : List (L × G) → Labels M
  | [] => ⟨id, ∅⟩
  | (e,_) :: l => changeTags (colors l) e

def countVisits (a : Labels M → L → ℕ) : List (L × G) → ℕ
  | [] => 0
  | (e,_) :: l => countVisits a l + a (colors l) e

omit [NeZero M] in
theorem pass_fits {l : List (L × G)} (hl : valid l) : Fits (pins l) (colors l) := by
  induction l with
  | nil =>
    refine ⟨?_,?_,⟨fun _ ↦ 1,?_⟩⟩
    · intro l v h; simp [pins] at h
    · intro f _ x y h; exact congrArg f h
    intro l v h; simp [pins] at h
  -- The first record is empty.
  | cons ev l ih =>
    obtain ⟨e,v⟩ := ev
    exact (ih hl.1).next hl.2 v

theorem count_pass (l : List (L × G)) :
    countVisits closes l + Fintype.card Λ = l.length + (components (colors l)).card ∧
    countVisits closes l =
      (colors l).marked.card + countVisits oldClose l + countVisits bothMarked l := by
  induction l with
  | nil => simp [countVisits, colors, components]
  | cons ev l ih =>
    obtain ⟨e,v⟩ := ev
    have hc := component_move (colors l) e
    have hm := marked_move (colors l) e
    simp only [countVisits, colors, List.length_cons]
    omega

theorem count_exceptions (l : List (L × G)) :
    countVisits closes l + countVisits bothMarked l ≤
      2 * (l.length + (components (colors l)).card - Fintype.card Λ) := by
  obtain ⟨h₁,h₂⟩ := count_pass l
  omega

def total (β t : ℝ) (S : Ω → ℝ) (δ : ℝ) : List (L × G) → ℝ
  | [] => 0
  | (e,q) :: l => total β t S δ l + (increment β t S (pins l) e q δ)^2

/-- A pointwise signed estimate for any legal pass, including a
stopped pass. The price of a retained trial is the square of the
full oscillation bound, which grows with the physical radius. -/
theorem by_rank (β t : ℝ) (R : ℕ) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (δ : ℝ) {l : List (L × G)} (hl : valid l) :
    total β t (source β R c b σ x) δ l ≤
      ((countVisits closes l + countVisits bothMarked l : ℕ) : ℝ) *
        (2 * countPrice R c b σ)^2 := by
  induction l with
  | nil => simp [total, countVisits]
  | cons ev l ih =>
    obtain ⟨e,q⟩ := ev
    have it := ih hl.1
    let D := closes (colors l) e + bothMarked (colors l) e
    have hq : (increment β t (source β R c b σ x) (pins l) e q δ)^2 ≤
        (D : ℝ) * (2 * countPrice R c b σ)^2 := by
      by_cases hd : D = 0
      · have ht := (pass_fits hl.1).moves e hd
        have hh : increment β t (source β R c b σ x) (pins l) e q δ = 0 :=
          empty_increment β t R c b σ x hl.2 ht q δ
        simp [hh,hd]
      have h₀ : 1 ≤ (D : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (bounded_increment β t R hR c b σ x (pins l) e q δ) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) h₀)
    rw [total, countVisits, countVisits, add_add_add_comm, Nat.cast_add, add_mul]
    exact add_le_add it hq

section Forced
omit [NeZero M]

theorem drop_inside (T : Finset Λ) (d : Labels M) (e : L) (h₀ : e.1 ∈ T)
    (h₁ : shiftSite4D e.1 e.2 ∈ T) :
    (T.image (changeTags d e).tag).card + 1 ≤ (T.image d.tag).card + closes d e := by
  let a := d.tag e.1
  let b := d.tag (shiftSite4D e.1 e.2)
  have hn (z : Λ) : (changeTags d e).tag z = if d.tag z = a then b else d.tag z := rfl
  by_cases hab : a = b
  · have he : (changeTags d e).tag = d.tag := by
      funext z
      rw [hn]
      split
      · exact hab.symm.trans (by assumption : d.tag z = a).symm
      · rfl
    rw [he, show closes d e = 1 from ite_eq_left hab]
  have he : T.image (changeTags d e).tag ⊆ (T.image d.tag).erase a := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    rw [hn, Finset.mem_erase]
    split
    · exact ⟨Ne.symm hab, Finset.mem_image_of_mem _ h₁⟩
    · exact ⟨by assumption, Finset.mem_image_of_mem _ hz⟩
  have hh : ((T.image d.tag).erase a).card + 1 = (T.image d.tag).card :=
    Finset.card_erase_add_one (Finset.mem_image_of_mem _ h₀)
  exact (Nat.add_le_add_right (Finset.card_le_card he) 1).trans (by omega)

/-- Even if other readings are interleaved, each internal edge
closes, or uses up one of the distinct labels visible in the set. -/
theorem forced (T : Finset Λ) (l : List (L × G)) (E : Finset L)
    (hs : ∀ e ∈ E, e.1 ∈ T ∧ shiftSite4D e.1 e.2 ∈ T)
    (hp : ∀ e ∈ E, pins l e ≠ none) :
    E.card + (T.image (colors l).tag).card ≤ T.card + countVisits closes l := by
  induction l generalizing E with
  | nil =>
    have he : E = ∅ := Finset.eq_empty_of_forall_notMem fun e h ↦ hp e h rfl
    simp [he, colors, countVisits]
  | cons ev l ih =>
    obtain ⟨e,v⟩ := ev
    have hprev (f : L) (hf : f ∈ E) (hne : f ≠ e) : pins l f ≠ none := by
      simpa only [pins, joinPin, Function.update_of_ne hne] using hp f hf
    rw [colors, countVisits]
    by_cases he : e ∈ E
    · have h := ih (E.erase e) (fun f hf ↦ hs f (Finset.mem_of_mem_erase hf))
        (fun f hf ↦ hprev f (Finset.mem_of_mem_erase hf) (Finset.mem_erase.mp hf).1)
      have h₁ := drop_inside T (colors l) e (hs e he).1 (hs e he).2
      have h₂ := Finset.card_erase_add_one he
      omega
    · have h := ih E hs (fun f hf ↦ hprev f hf (by rintro rfl; contradiction))
      have h₁ : (T.image (changeTags (colors l) e).tag).card ≤
          (T.image (colors l).tag).card := by
        simp only [changeTags, ← Finset.image_image]
        exact Finset.card_image_le
      omega
end Forced

open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)

omit [NeZero M] in
theorem coord_add (x : ZMod M) {r : ℕ} (hr : 2 * r < M) :
    torusCoordDist M x (x + (r : ZMod M)) = r := by
  rw [torusCoordDist, show x - (x + (r : ZMod M)) = -(r : ZMod M) by ring,
    add_sub_cancel_left, ZMod.val_natCast_of_lt (show r < M by omega)]
  by_cases h : r = 0
  · simp [h]
  have he : ((M - r : ℕ) : ZMod M) + (r : ZMod M) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : r ≤ M), ZMod.natCast_self]
  rw [← eq_neg_of_add_eq_zero_left he, ZMod.val_natCast_of_lt (by omega)]
  omega

def slab (z : Λ) (r : ℕ) (u : Fin 3 → ℕ) : Λ :=
  fun i ↦ (show ZMod M from z i) + ((Fin.cons (α := fun _ ↦ ℕ) r u i : ℕ) : ZMod M)

omit [NeZero M] in
theorem slab_dist (z : Λ) {r : ℕ} (hr : 2 * r < M) (u : Fin 3 → Fin r) :
    torusInfDist M z (slab z r (fun j ↦ (u j).val)) = r := by
  have hh (i : Fin 4) : Fin.cons (α := fun _ ↦ ℕ) r (fun j ↦ (u j).val) i ≤ r := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  unfold torusInfDist
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    unfold slab
    exact (coord_add (M := M) (z i)
      (r := Fin.cons (α := fun _ ↦ ℕ) r (fun j ↦ (u j).val) i)
      (by have := hh i; omega)).le.trans (hh i)
  · have h₁ := Finset.le_sup (f := fun i : Fin 4 ↦ torusCoordDist M (z i)
      (slab z r (fun j ↦ (u j).val) i)) (Finset.mem_univ (0 : Fin 4))
    exact (coord_add (M := M) (z 0) hr).ge.trans h₁

omit [NeZero M] in
theorem slab_shift (z : Λ) (r : ℕ) (u : Fin 3 → ℕ) (j : Fin 3) :
    shiftSite4D (slab z r u) j.succ = slab z r (Function.update u j (u j + 1)) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [shiftSite4D, Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
  | succ l =>
    by_cases h : l = j
    · subst l
      rw [shiftSite4D, Function.update_self]
      change (show ZMod M from z j.succ) + (u j : ZMod M) + 1 =
        (show ZMod M from z j.succ) + ((Function.update u j (u j + 1) j : ℕ) : ZMod M)
      rw [Function.update_self,Nat.cast_add,Nat.cast_one,add_assoc]
    · rw [shiftSite4D, Function.update_of_ne (mt Fin.succ_inj.mp h)]
      simp only [slab, Fin.cons_succ, Function.update_of_ne h]
      rfl

omit [NeZero M] in
/-- An actual shell of positive link bases forces cubically many
closures. No lower bound on the magnitude of their scores follows. -/
theorem shell_closures (z : Λ) {r : ℕ} (hr : 2 * r < M)
    (l : List (L × G))
    (hf : ∀ e : L, torusInfDist M z e.1 = r → pins l e ≠ none) :
    3 * r^3 ≤ (r + 1)^3 + countVisits closes l := by
  let loc (u : Fin 3 → Fin r) := slab z r (fun j ↦ (u j).val)
  let row (a : (Fin 3 → Fin r) × Fin 3) : L := (loc a.1, a.2.succ)
  let E := Finset.univ.image row
  let T := Finset.univ.image (fun u : Fin 3 → Fin (r + 1) ↦ slab z r (fun j ↦ (u j).val))
  have hloc : Function.Injective loc := by
    intro u v huv
    funext i
    have h := congrFun huv i.succ
    change (show ZMod M from z i.succ) + ((u i).val : ZMod M) =
      (show ZMod M from z i.succ) + ((v i).val : ZMod M) at h
    have hv := congrArg ZMod.val (add_left_cancel h)
    rw [ZMod.val_natCast_of_lt (show (u i).val < M by omega),
      ZMod.val_natCast_of_lt (show (v i).val < M by omega)] at hv
    exact Fin.ext hv
  have hinj : Function.Injective row := by
    rintro ⟨u,i⟩ ⟨v,j⟩ hh
    exact Prod.ext (hloc (congrArg Prod.fst hh)) (Fin.succ_injective _ (congrArg Prod.snd hh))
  have hT : T.card ≤ (r + 1)^3 := by
    refine Finset.card_image_le.trans ?_
    simp
  have hE : E.card = 3 * r^3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [mul_comm]
  have h' (u : Fin 3 → ℕ) (hu : ∀ j, u j ≤ r) : slab z r u ∈ T :=
    Finset.mem_image.mpr ⟨fun j ↦ ⟨u j, Nat.lt_succ_of_le (hu j)⟩, Finset.mem_univ _, rfl⟩
  have hi : ∀ e ∈ E, e.1 ∈ T ∧ shiftSite4D e.1 e.2 ∈ T := by
    intro e he
    obtain ⟨⟨u,i⟩, _, rfl⟩ := Finset.mem_image.mp he
    change loc u ∈ T ∧ shiftSite4D (loc u) i.succ ∈ T
    refine ⟨h' _ (fun j ↦ (u j).isLt.le), ?_⟩
    unfold loc
    rw [slab_shift]
    refine h' _ fun j ↦ ?_
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact (u i).isLt
    · rw [Function.update_of_ne hj]
      exact (u j).isLt.le
  have hp : ∀ e ∈ E, pins l e ≠ none := by
    intro e he
    obtain ⟨⟨u,_⟩, _, rfl⟩ := Finset.mem_image.mp he
    exact hf _ (slab_dist z hr u)
  have hl := forced T l E hi hp
  omega

omit [NeZero M] in
theorem many_closures (z : Λ) {r : ℕ} (hr : 2 * r < M) (h₈ : 4 ≤ r)
    (l : List (L × G))
    (hf : ∀ e : L, torusInfDist M z e.1 = r → pins l e ≠ none) :
    r^3 ≤ countVisits closes l := by
  have h := shell_closures z hr l hf
  have hk : (4 * (r + 1))^3 ≤ (5 * r)^3 :=
    Nat.pow_le_pow_left (by omega) _
  rw [mul_pow, mul_pow] at hk
  omega

open Aperanton.UVCompositeOperatorLocalization4D
  (torusInfDist_self torusInfDist_symm torusInfDist_triangle uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius torusInfDist_le_of_mem_coreBoxAt)
open Aperanton.TwoLoopRescaledSchedule4D (twoLoopSpacing twoLoopTorusSide)

/-- Ordered repetitions really do add before storage or projection.
The scalar multiplier has no averaging by tuple length. -/
theorem same_input (β : ℝ) (R : ℕ) (c : Bool → ℝ)
    (n : ℕ) (b σ : Bool) (x : Λ) (U : Ω) :
    source β R c (fun _ : Fin n ↦ b) (fun _ ↦ σ) (fun _ ↦ x) U =
      (n : ℝ) * (((if σ then 1 else -1) * 32 * (R : ℝ) / c b) *
        ∑ y ∈ coreBoxAt M R x, centeredHead β b y U) := by
  simp only [source, amplitude, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The physical separation forces injectivity even at equal labels.
The *whole* radius 2R neighborhoods of distinct centers are disjoint. -/
theorem distinct_inputs (R : ℕ) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) :
    Function.Injective x ∧ ∀ i j, i ≠ j → ∀ y : Λ,
      torusInfDist M (x i) y ≤ 2 * R → 2 * R < torusInfDist M (x j) y := by
  constructor
  · intro i j hij
    by_contra hi
    have h := hs i j hi
    rw [hij, torusInfDist_self] at h
    omega
  · intro i j hij y hy
    have h := torusInfDist_triangle (x i) y (x j)
    rw [torusInfDist_symm M y (x j)] at h
    have h' := hs i j hij
    omega

/-- The radii in this guard are distances of positive link bases.
The extra two include the transported spatial face. -/
theorem misses_every_head (R : ℕ) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (i : Fin n) (e : L) (hl : R / 2 + 2 < torusInfDist M (x i) e.1)
    (hr : torusInfDist M (x i) e.1 ≤ 2 * R) :
    (∀ j, R / 2 + 2 < torusInfDist M (x j) e.1) ∧
    (∀ j, ∀ y ∈ coreBoxAt M R (x j), 2 < torusInfDist M y e.1) := by
  have he (j) : R / 2 + 2 < torusInfDist M (x j) e.1 := by
    by_cases h : i = j
    · exact h ▸ hl
    exact hl.trans_le (hr.trans ((distinct_inputs R x hs).2 i j h e.1 hr).le)
  refine ⟨he, fun j y hy ↦ ?_⟩
  have hy' := torusInfDist_le_of_mem_coreBoxAt hy
  have h := torusInfDist_triangle (x j) y e.1
  have h' := he j
  omega

/-- Common onset before all placements and labels. -/
theorem at_physical_cutoffs {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop,
      let r := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let d := twoLoopTorusSide M₁ K m
      4 ≤ r ∧ r / 2 < d ∧
      ∀ (u : ℕ) (x : Fin u → Site4D (cube4 d)),
        (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist d (x i) (x j) : ℝ)) →
        Function.Injective x ∧ (∀ i j, i ≠ j → 4 * r < torusInfDist d (x i) (x j)) := by
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop 6] with m hm hm'
  obtain ⟨_,hc,hr,hsep⟩ := hm
  intro r d
  refine ⟨by unfold r; omega,hr,?_⟩
  intro u x hx
  have hi (i j) (h : i ≠ j) := hsep _ _ (hx i j h)
  exact ⟨(distinct_inputs r x hi).1,hi⟩

/-! ## Combining signs before paying for all visits -/

open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
  (torusTiltVar torusTiltMean torusTiltVar_eq_iteratedDeriv hasDerivAt_deriv_cgf
    continuous_iteratedDeriv_two_cgf wilsonLaw)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (torusTiltMean_eq_deriv_cgf)

def tilt (S : Ω → ℝ) (t : ℝ) (U : Ω) := Real.exp (t * S U)

def average (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) (f : Ω → ℝ) :=
  meanAt β h (tilt S t) f

def remaining (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) :=
  average β t S h (fun U ↦ S U ^ 2) - (average β t S h S)^2

omit [NeZero M] in
theorem tilt_cont (t : ℝ) {S : Ω → ℝ} (hc : Continuous S) :
    Continuous (tilt S t) := Real.continuous_exp.comp (continuous_const.mul hc)

theorem denominator_pos (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) : 0 < parent β h (tilt S t) :=
  integral_pos_cont (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep)
    β).mul (tilt_cont t hc)).comp (pin_field h))
    (fun _ ↦ mul_pos (wilsonBoltzmann4D_pos _ _ _) (Real.exp_pos _))

theorem residual_square (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (s : ℝ) :
    average β t S h (fun V ↦ (S V - s)^2) =
      remaining β t S h + (average β t S h S - s)^2 := by
  let P := fun U : Ω ↦ fun l ↦ (h l).getD (U l)
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt S t (P U)
  let Z := parent β h (tilt S t)
  have hz : 0 < Z := denominator_pos β t hc h
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field h)
  have cs : Continuous (fun U ↦ S (P U)) := hc.comp (pin_field h)
  have ha (f : Ω → ℝ) : average β t S h f = (∫ U, w U * f (P U) ∂π₀) / Z := by
    simp only [average, meanAt, parent, Z, w, P, mul_assoc]
  have h₁ : (fun U ↦ w U * (S (P U) - s)^2) = fun U ↦
      w U * S (P U)^2 - (2 * s) * (w U * S (P U)) + s^2 * w U := by
    funext U
    ring
  have hi : Integrable (fun U ↦ w U * S (P U)^2) π₀ :=
    integrable_cont (ν := π₀) (cw.mul (cs.pow 2))
  have hj : Integrable (fun U ↦ 2 * s * (w U * S (P U))) π₀ :=
    (integrable_cont (ν := π₀) (cw.mul cs)).const_mul (2 * s)
  erw [remaining, ha, ha, ha, h₁, integral_add (hi.sub hj)
    ((integrable_cont cw).const_mul _), integral_sub hi hj, integral_const_mul,
    integral_const_mul, show (∫ U, w U ∂π₀) = Z from rfl]
  rw [add_div, mul_div_cancel_right₀ _ hz.ne']
  ring

theorem remaining_nonneg (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) : 0 ≤ remaining β t S h := by
  have he := residual_square β t hc h (average β t S h S)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  rw [← he]
  exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) (denominator_pos β t hc h).le

theorem child_average (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) (e : L)
    (f : Ω → ℝ) (q : G) :
    average β t S (joinPin h e q) f =
      mass β h e (fun U ↦ tilt S t U * f U) q / mass β h e (tilt S t) q := by
  rw [mass_append, mass_append]
  rfl

theorem average_step (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (he : h e = none) {f : Ω → ℝ} (hf : Continuous f) :
    let F := fun q ↦ predictive β t S h e q * average β t S (joinPin h e q) f
    Continuous F ∧ (∫ q, F q ∂probHaar G) = average β t S h f := by
  intro F
  have hw := tilt_cont t hc
  have hm := hw.mul hf
  have hh : F = fun q ↦ mass β h e (fun V ↦ tilt S t V * f V) q /
      parent β h (tilt S t) := by
    funext q
    have hp := mass_pos β h e hw (fun _ ↦ Real.exp_pos _) q
    change mass β h e (tilt S t) q / parent β h (tilt S t) *
      average β t S (joinPin h e q) f = _
    rw [child_average, div_mul_div_comm, mul_comm (mass β h e (tilt S t) q),
      mul_div_mul_right _ _ hp.ne']
  rw [hh]
  refine ⟨(mass_cont β h e hm).div_const _, ?_⟩
  erw [integral_div, ← parent_mass β h e he hm]
  rfl

/-- A genuine variance identity under the full predictive density.
It spends the variation between the two pins exactly once. -/
theorem variance_step (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (he : h e = none) :
    let A := fun q ↦ predictive β t S h e q *
      ((average β t S (joinPin h e q) S - average β t S h S)^2 +
        remaining β t S (joinPin h e q))
    Continuous A ∧ (∫ q, A q ∂probHaar G) = remaining β t S h := by
  intro A
  let s := average β t S h S
  let f := fun U ↦ (S U - s)^2
  have cf : Continuous f := (hc.sub continuous_const).pow _
  have hi := average_step β t hc h e he cf
  have eq : A = fun q ↦ predictive β t S h e q * average β t S (joinPin h e q) f := by
    funext q
    unfold f
    rw [residual_square β t hc, add_comm]
  have hj : average β t S h f = remaining β t S h := by
    unfold f s
    rw [residual_square β t hc, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [eq, ← hj]
  exact hi

/-- The base record u fixes the first center for the entire pass.
At each visit the second mean uses the actual evolving raw record. -/
def retainedAt (β t : ℝ) (S : Ω → ℝ) (u h : L → Option G) (e : L) (q : G) (δ : ℝ) :=
  let s := average β t S u S
  let f := (goodStar e δ).indicator (fun V ↦ S V - s)
  mass β h e (fun V ↦ tilt S t V * f V) q / mass β h e (tilt S t) q - average β t S h f

theorem torus_trial (β t : ℝ) (S : Ω → ℝ) (h : L → Option G) (e : L) (q : G) (δ : ℝ) :
    retainedAt β t S (fun _ ↦ none) h e q δ = increment β t S h e q δ := rfl

/-- The complementary score, with the very same two centers. -/
def omitted (β t : ℝ) (S : Ω → ℝ) (u : L → Option G) (h : L → Option G) (e : L) (q : G) (δ : ℝ) :=
  let s := average β t S u S
  let f := (goodStar e δ)ᶜ.indicator (fun V ↦ S V - s)
  average β t S (joinPin h e q) f - average β t S h f

theorem split_average (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (s : ℝ) {B : Set Ω} (hb : MeasurableSet B) :
    average β t S h (B.indicator (fun V ↦ S V - s)) +
      average β t S h (Bᶜ.indicator (fun V ↦ S V - s)) =
      average β t S h S - s := by
  let P := fun U : Ω ↦ fun l ↦ (h l).getD (U l)
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt S t (P U)
  let Z := parent β h (tilt S t)
  have hz : 0 < Z := denominator_pos β t hc h
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field h)
  have cs : Continuous (fun U ↦ S (P U)) := hc.comp (pin_field h)
  have ha (f : Ω → ℝ) : average β t S h f = (∫ U, w U * f (P U) ∂π₀) / Z := by
    simp only [average, meanAt, parent, Z, w, P, mul_assoc]
  let g := fun U ↦ w U * S (P U) - s * w U
  have hi := integrable_cont (ν := π₀) (cw.mul cs)
  have hj := (integrable_cont (ν := π₀) cw).const_mul s
  have hg : Integrable g π₀ := hi.sub hj
  have hb' : MeasurableSet (P ⁻¹' B) := hb.preimage (pin_field h).measurable
  have he (A : Set Ω) : (fun U ↦ w U * A.indicator (fun V ↦ S V - s) (P U)) =
      (P ⁻¹' A).indicator g := by
    ext U
    by_cases h' : P U ∈ A <;> simp [g,h']
    ring
  rw [ha, ha, ha, he, he, Set.preimage_compl, ← add_div,
    ← integral_add (hg.indicator hb') (hg.indicator hb'.compl)]
  have ht : (fun U ↦ (P ⁻¹' B).indicator g U + (P ⁻¹' B)ᶜ.indicator g U) = g := by
    ext U
    by_cases h' : P U ∈ B <;> simp [h']
  rw [ht]
  unfold g
  erw [integral_sub hi hj, integral_const_mul, sub_div,
    show (∫ U, w U ∂π₀) = Z from rfl, mul_div_cancel_right₀ _ hz.ne']
  rfl

theorem together (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u : L → Option G)
    (h : L → Option G) (e : L) (q : G) (δ : ℝ) :
    retainedAt β t S u h e q δ + omitted β t S u h e q δ =
      average β t S (joinPin h e q) S - average β t S h S := by
  let s := average β t S u S
  let B := goodStar e δ
  let f := B.indicator (fun U ↦ S U - s)
  let g := Bᶜ.indicator (fun U ↦ S U - s)
  let j := joinPin h e q
  have hB : MeasurableSet B := measurableSet_lt measurable_const (star_cont e).measurable
  have hi : retainedAt β t S u h e q δ = average β t S j f - average β t S h f := by
    unfold j
    rw [child_average]
    rfl
  rw [hi]
  change _ - _ + (average β t S j g - average β t S h g) = _
  have hh (p : L → Option G) :
      average β t S p f + average β t S p g = average β t S p S - s :=
    split_average β t hc p s hB
  change _ = average β t S j S - average β t S h S
  linarith only [hh j, hh h]

/-- A finite stopped evaluation under the original predictive law.
The child strategy, including the stop, may depend on the actual
fresh value. The first output is the clean energy and the second
the sum of the bad square and twice the signed cross term. -/
inductive Account (β t : ℝ) (S : Ω → ℝ) (u : L → Option G) (δ : ℝ) : Finset L →
    (L → Option G) → ℝ → ℝ → Prop where
  | stop (T : Finset L) (h : L → Option G) : Account β t S u δ T h 0 0
  | visit {T : Finset L} {h : L → Option G} (e : L) (he : h e = none) (ht : e ∈ T)
      (a b : G → ℝ)
      (next : ∀ q, Account β t S u δ (T.erase e) (joinPin h e q) (a q) (b q))
      (ia : Integrable (fun q ↦ predictive β t S h e q *
        (retainedAt β t S u h e q δ ^ 2 + a q)) (probHaar G))
      (ib : Integrable (fun q ↦ predictive β t S h e q *
        (omitted β t S u h e q δ ^ 2 +
          2 * retainedAt β t S u h e q δ * omitted β t S u h e q δ + b q)) (probHaar G)) :
      Account β t S u δ T h
        (∫ q, predictive β t S h e q * (retainedAt β t S u h e q δ ^ 2 + a q) ∂probHaar G)
        (∫ q, predictive β t S h e q * (omitted β t S u h e q δ ^ 2 +
          2 * retainedAt β t S u h e q δ * omitted β t S u h e q δ + b q) ∂probHaar G)

theorem Account.bound {u : L → Option G} {β t : ℝ} {S : Ω → ℝ} (hc : Continuous S)
    {h : L → Option G} {a b δ : ℝ} {T : Finset L} (ha : Account β t S u δ T h a b) :
    a + b ≤ remaining β t S h := by
  induction ha with
  | stop T h => simpa only [zero_add] using remaining_nonneg β t hc h
  | @visit T h e he _ a b _ ia ib ih =>
    obtain ⟨h₁,h₂⟩ := variance_step β t hc h e he
    rw [← integral_add ia ib, ← h₂]
    refine integral_mono (ia.add ib) (integrable_cont h₁) fun q ↦ ?_
    rw [← mul_add, ← together β t hc u h e q δ]
    have hp : 0 < predictive β t S h e q := (forecast β t hc h e he).2.1 q
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [ih q]

theorem start_mean (β t : ℝ) (S f : Ω → ℝ) :
    average β t S (fun _ ↦ none) f = torusTiltMean G χ β S t f := by
  have hp := wilsonPartition4D_pos G (continuous_charPlaq G su2FundRep) β (cube4 M)
  rw [torusTiltMean, ymExpect4D, ymExpect4D, div_div_div_cancel_right₀ hp.ne']
  simp only [average, meanAt, parent, Option.getD_none, tilt, mul_comm (f _)]

theorem start_variance (β t : ℝ) (S : Ω → ℝ) :
    remaining β t S (fun _ ↦ none) = torusTiltVar G χ β S t := by
  rw [remaining, start_mean, start_mean, torusTiltVar]

theorem endpoint_range (β : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    {H : ℝ} (ho : ∀ U V, |S U - S V| ≤ H) :
    average β 1 S (fun _ ↦ none) S - average β 0 S (fun _ ↦ none) S ≤ H := by
  obtain ⟨U,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hp : ∀ t : ℝ, average β t S (fun _ ↦ none) S ≤ S U := by
    intro t
    have hz := denominator_pos β t hc (fun _ ↦ none)
    unfold average meanAt
    rw [div_le_iff₀ hz]
    simp only [parent, Option.getD_none]
    rw [← integral_const_mul]
    have hw : Continuous (fun U : Ω ↦ wilsonBoltzmann4D χ β U) :=
      continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β
    have hi := tilt_cont t hc
    refine integral_mono (integrable_cont (hw.mul (hi.mul hc)))
      ((integrable_cont (hw.mul hi)).const_mul _) fun V ↦ ?_
    rw [← mul_assoc, mul_comm (S U)]
    exact mul_le_mul_of_nonneg_left (hu (Set.mem_univ V))
      (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le)
  have he := center_cost β (tilt_cont 0 hc) (fun _ ↦ Real.exp_pos _) hc ho U
  exact (sub_le_sub (hp 1) le_rfl).trans ((le_abs_self _).trans he)

/-- Integrating the variance spends just one endpoint difference.
There is no change of observed law to a fixed ordinary prefix. -/
theorem pass_pressure (β : ℝ) (R : ℕ) (hR : R / 2 < M)
    (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Λ)
    (δ : ℝ) (T : Finset L) (a d : ℝ → ℝ)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Account β t (source β R c b σ x) (fun _ ↦ none) δ T (fun _ ↦ none) (a t) (d t))
    (hi : IntervalIntegrable (fun t ↦ a t + d t) MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, (a t + d t)) ≤ countPrice R c b σ := by
  let S := source β R c b σ x
  let μ := wilsonLaw G χ β (cube4 M)
  have hc : Continuous S := source_cont _ _ _ _ _ _
  have hχ := continuous_charPlaq G su2FundRep
  have : IsProbabilityMeasure μ :=
    ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D.isProbabilityMeasure_wilsonLaw
      hχ β
  have h₁ : Continuous (iteratedDeriv 2 (ProbabilityTheory.cgf S μ)) :=
    continuous_iteratedDeriv_two_cgf hc
  have h₂ (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      a t + d t ≤ iteratedDeriv 2 (ProbabilityTheory.cgf S μ) t := by
    have hh := Account.bound hc (ha t ht)
    rw [start_variance, torusTiltVar_eq_iteratedDeriv hχ β hc] at hh
    exact hh
  refine (intervalIntegral.integral_mono_on zero_le_one hi (h₁.intervalIntegrable _ _) h₂).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_deriv_cgf (μ := μ) hc t) (h₁.intervalIntegrable _ _)]
  have hh := endpoint_range β hc (oscillation β hR c b σ x)
  rw [start_mean, start_mean, torusTiltMean_eq_deriv_cgf hχ β hc,
    torusTiltMean_eq_deriv_cgf hχ β hc] at hh
  exact hh

/-- Tower identity for a hard flag. No continuity of the indicator
and no comparison with a reweighted marginal. -/
theorem mask_step (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) (e : L) (he : h e = none)
    {f : Ω → ℝ} (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) :
    let g := B.indicator f
    let u := fun q ↦ predictive β t S h e q * average β t S (joinPin h e q) g
    Integrable u (probHaar G) ∧ (∫ q, u q ∂probHaar G) = average β t S h g := by
  intro g u
  let w := fun U ↦ tilt S t U * f U
  have hw : Continuous w := (tilt_cont t hc).mul hf
  have h₀ : (fun U ↦ tilt S t U * g U) = B.indicator w := by
    ext U
    by_cases hu : U ∈ B <;> simp [g, w, hu]
  have hh : u = fun q ↦ mass β h e (B.indicator w) q / parent β h (tilt S t) := by
    funext q
    have hp := mass_pos β h e (tilt_cont t hc) (fun _ ↦ Real.exp_pos _) q
    change mass β h e (tilt S t) q / parent β h (tilt S t) *
      average β t S (joinPin h e q) g = _
    rw [child_average, h₀, div_mul_div_comm, mul_comm (mass β h e (tilt S t) q),
      mul_div_mul_right _ _ hp.ne']
  rw [hh]
  constructor
  · have hj : Integrable (fun z : G × Ω ↦
        wilsonBoltzmann4D χ β (pin h e z.1 z.2) * B.indicator w (pin h e z.1 z.2))
        ((probHaar G).prod π₀) := by
      have hi := (integrable_cont (ν := (probHaar G).prod π₀)
        (((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul hw).comp
          (pin_joint h e))).indicator (hb.preimage (pin_joint h e).measurable)
      convert hi using 1
      ext z
      by_cases hz : pin h e z.1 z.2 ∈ B <;> simp [hz]
    exact hj.integral_prod_left.div_const _
  rw [integral_div, ← parent_cut β h e he hw hb, average, meanAt, h₀]

theorem mask_jensen (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
    (h : L → Option G) {f : Ω → ℝ} (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) :
    average β t S h (B.indicator f) ^ 2 ≤
      average β t S h (B.indicator (fun U ↦ f U ^ 2)) := by
  let P := fun U : Ω ↦ fun l ↦ (h l).getD (U l)
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt S t (P U)
  let Z := parent β h (tilt S t)
  have hz : 0 < Z := denominator_pos β t hc h
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field h)
  let m := average β t S h (B.indicator f)
  let F := fun U ↦ B.indicator f (P U)
  have ha (k : Ω → ℝ) : average β t S h k = (∫ U, w U * k (P U) ∂π₀) / Z := by
    simp only [average, meanAt, parent, Z, w, P, mul_assoc]
  have hi : Integrable (fun U ↦ w U * F U) π₀ := by
    have hh := (integrable_cont (ν := π₀) (cw.mul (hf.comp (pin_field h)))).indicator
      (hb.preimage (pin_field h).measurable)
    convert hh using 1
    ext U
    by_cases hu : P U ∈ B <;> simp only [P] at hu <;> simp [F,P,hu]
  have hz' : (∫ U, w U * F U ∂π₀) = m * Z := (div_eq_iff hz.ne').mp (ha (B.indicator f)).symm
  have hi' : Integrable (fun U ↦ w U * (F U)^2) π₀ := by
    have hh := (integrable_cont (ν := π₀) (cw.mul ((hf.comp (pin_field h)).pow 2))).indicator
      (hb.preimage (pin_field h).measurable)
    convert hh using 1
    ext U
    by_cases hu : P U ∈ B <;> simp only [P] at hu <;> simp [F,P,hu]
  have hh : (∫ U, (2 * m) * (w U * F U) - m^2 * w U ∂π₀) ≤
      ∫ U, w U * (F U)^2 ∂π₀ := by
    refine integral_mono ((hi.const_mul _).sub ((integrable_cont cw).const_mul _)) hi'
      fun U ↦ ?_
    have hw : 0 ≤ w U := mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le
    linarith only [mul_nonneg hw (sq_nonneg (F U - m))]
  rw [integral_sub (hi.const_mul _) ((integrable_cont cw).const_mul _),
    integral_const_mul, integral_const_mul, hz', show (∫ U, w U ∂π₀) = Z from rfl] at hh
  have he : B.indicator (fun U ↦ f U ^ 2) = fun U ↦ (B.indicator f U)^2 := by
    ext U
    by_cases hu : U ∈ B <;> simp [hu]
  rw [he, ha (fun U ↦ (B.indicator f U)^2), le_div_iff₀ hz]
  exact le_trans (by exact le_of_eq (by ring : m^2 * Z = 2 * m * (m * Z) - m^2 * Z)) hh

def debit (β t : ℝ) (S : Ω → ℝ) (u : L → Option G) (δ : ℝ) (h : L → Option G) (e : L) :=
  let s := average β t S u S
  average β t S h ((goodStar e δ)ᶜ.indicator fun U ↦ (S U - s)^2)

theorem debit_pos (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u : L → Option G)
    (δ : ℝ) (h : L → Option G) (e : L) : 0 ≤ debit β t S u δ h e := by
  unfold debit average meanAt
  refine div_nonneg (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le ?_)) (denominator_pos β t hc h).le
  exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

theorem debit_step (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u : L → Option G) (δ : ℝ)
    (h : L → Option G) (e : L) (he : h e = none) (T : Finset L) :
    let y := fun q ↦ predictive β t S h e q * ∑ l ∈ T, debit β t S u δ (joinPin h e q) l
    Integrable y (probHaar G) ∧ (∫ q, y q ∂probHaar G) = ∑ l ∈ T, debit β t S u δ h l := by
  intro y
  have hl (l : L) := mask_step β t hc h e he
    ((hc.sub (continuous_const (y := average β t S u S))).pow 2)
    (B := (goodStar l δ)ᶜ) (measurableSet_lt measurable_const (star_cont l).measurable).compl
  simp only [y, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hl i).1, ?_⟩
  erw [integral_finsetSum _ fun i _ ↦ (hl i).1]
  exact Finset.sum_congr rfl fun i _ ↦ (hl i).2

set_option maxHeartbeats 500000 in
-- The conditional square involves three separate integrals at the true pins.
theorem omitted_step (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u : L → Option G)
    (h : L → Option G) (e : L) (he : h e = none) (δ : ℝ) :
    ∃ y : G → ℝ, Integrable y (probHaar G) ∧
      (∀ q, predictive β t S h e q * (omitted β t S u h e q δ)^2 ≤ y q) ∧
      (∫ q, y q ∂probHaar G) ≤ debit β t S u δ h e := by
  let f := fun U ↦ S U - average β t S u S
  let B := (goodStar e δ)ᶜ
  have hb : MeasurableSet B := (measurableSet_lt measurable_const (star_cont e).measurable).compl
  have hf : Continuous f := hc.sub continuous_const
  let g := B.indicator f
  let m := average β t S h g
  let p := predictive β t S h e
  let d := fun q ↦ p q * debit β t S u δ (joinPin h e q) e
  let a := fun q ↦ p q * average β t S (joinPin h e q) g
  have h₁ : Integrable d (probHaar G) ∧ (∫ q, d q ∂probHaar G) = debit β t S u δ h e :=
    mask_step β t hc h e he (f := fun U ↦ (f U)^2) (hf.pow 2) hb
  have h₂ : Integrable a (probHaar G) ∧ (∫ q, a q ∂probHaar G) = m :=
    mask_step β t hc h e he hf hb
  have h₃ : Integrable p (probHaar G) ∧ (∫ q, p q ∂probHaar G) = 1 :=
    ⟨integrable_cont (forecast β t hc h e he).1, (forecast β t hc h e he).2.2⟩
  have hi : Integrable (fun q ↦ d q - 2 * m * a q + m^2 * p q) (probHaar G) :=
    (h₁.1.sub (h₂.1.const_mul (2 * m))).add (h₃.1.const_mul (m^2))
  refine ⟨_, hi, ?_, ?_⟩
  · intro q
    have hp : 0 < p q := (forecast β t hc h e he).2.1 q
    have hu : p q * (average β t S (joinPin h e q) g)^2 ≤ d q :=
      mul_le_mul_of_nonneg_left (mask_jensen β t hc (joinPin h e q) hf hb) hp.le
    change p q * (average β t S (joinPin h e q) g - m)^2 ≤
      d q - 2 * m * (p q * average β t S (joinPin h e q) g) + m^2 * p q
    linarith only [hu]
  · erw [integral_add (h₁.1.sub (h₂.1.const_mul _)) (h₃.1.const_mul _),
      integral_sub h₁.1 (h₂.1.const_mul _), integral_const_mul, integral_const_mul,
      h₁.2, h₂.2, h₃.2]
    linarith only [sq_nonneg m]

/-- All overlaps are kept in the second moments. A visit removes
the current link from the remaining set on every branch. -/
theorem Account.compare {u : L → Option G} {β t δ : ℝ} {S : Ω → ℝ} (hc : Continuous S)
    {T : Finset L} {h : L → Option G} {a b : ℝ} (ha : Account β t S u δ T h a b)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hquad : ∀ x y : ℝ, x^2 ≤ A * (x + y)^2 + B * y^2) :
    a ≤ A * remaining β t S h + B * ∑ l ∈ T, debit β t S u δ h l := by
  induction ha with
  | stop T h =>
    exact add_nonneg (mul_nonneg hA (remaining_nonneg β t hc h))
      (mul_nonneg hB (Finset.sum_nonneg fun l _ ↦ debit_pos β t hc u δ h l))
  | @visit T h e he ht a b _ ia _ ih =>
    obtain ⟨y,hy,hq,hm⟩ := omitted_step β t hc u h e he δ
    let p := predictive β t S h e
    let D := fun q ↦ average β t S (joinPin h e q) S - average β t S h S
    let V := fun q ↦ p q * ((D q)^2 + remaining β t S (joinPin h e q))
    let W := fun q ↦ p q * ∑ l ∈ T.erase e, debit β t S u δ (joinPin h e q) l
    have h₁ : Integrable V (probHaar G) ∧ (∫ q, V q ∂probHaar G) = remaining β t S h :=
      ⟨integrable_cont (variance_step β t hc h e he).1, (variance_step β t hc h e he).2⟩
    have h₂ : Integrable W (probHaar G) ∧ (∫ q, W q ∂probHaar G) =
        ∑ l ∈ T.erase e, debit β t S u δ h l := debit_step β t hc u δ h e he _
    refine (integral_mono ia ((h₁.1.const_mul A).add ((h₂.1.add hy).const_mul B)) ?_).trans ?_
    · intro q
      have hp : 0 < p q := (forecast β t hc h e he).2.1 q
      have huv : retainedAt β t S u h e q δ ^ 2 + a q ≤
          A * ((D q)^2 + remaining β t S (joinPin h e q)) +
          B * ((∑ l ∈ T.erase e, debit β t S u δ (joinPin h e q) l)
            + omitted β t S u h e q δ ^ 2) := by
        unfold D
        rw [← together β t hc u h e q δ]
        linarith only [ih q, hquad (retainedAt β t S u h e q δ) (omitted β t S u h e q δ)]
      refine (mul_le_mul_of_nonneg_left huv hp.le).trans ?_
      change _ ≤ A * V q + B * (W q + y q)
      unfold V W
      linarith only [mul_le_mul_of_nonneg_left (hq q) hB]
    · change (∫ q, A * V q + B * (W q + y q) ∂probHaar G) ≤ _
      erw [integral_add (h₁.1.const_mul _) ((h₂.1.add hy).const_mul _),
        integral_const_mul, integral_const_mul, integral_add h₂.1 hy, h₁.2, h₂.2,
        ← Finset.sum_erase_add _ _ ht]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hB)

theorem Account.clean {u : L → Option G} {β t δ : ℝ} {S : Ω → ℝ} (hc : Continuous S)
    {T : Finset L} {h : L → Option G} {a b : ℝ} (ha : Account β t S u δ T h a b) :
    a ≤ 2 * (remaining β t S h + ∑ l ∈ T, debit β t S u δ h l) := by
  rw [mul_add]
  exact Account.compare hc ha zero_le_two zero_le_two
    (fun x y ↦ by nlinarith [sq_nonneg (x + 2 * y)])

theorem Account.relative {u : L → Option G} {β t δ : ℝ} {Y : Ω → ℝ} (hc : Continuous Y)
    {T : Finset L} {h : L → Option G} {a b : ℝ} (ha : Account β t Y u δ T h a b)
    {r : ℝ} (hr : 0 < r)
    (hd : ∑ e ∈ T, debit β t Y u δ h e ≤ r ^ 2 * remaining β t Y h) :
    a ≤ (1 + r)^2 * remaining β t Y h := by
  have hi : 0 ≤ 1 + 1 / r := by positivity
  have hq (x y : ℝ) : x^2 ≤ (1 + r) * (x + y)^2 + (1 + 1 / r) * y^2 := by
    field_simp
    linarith only [sq_nonneg (r * (x + y) + y)]
  refine (Account.compare hc ha (by positivity) hi hq).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hi)).trans_eq ?_
  field_simp
  ring

/-! ## Held interpolation with two exterior assignments -/

/-- Overwriting a prescribed set of exterior links. -/
def fill (u : L → Option G) (U : Ω) : Ω := fun l ↦ (u l).getD (U l)

def boundaryLog (β : ℝ) (u : L → Option G) (U : Ω) :=
  Real.log (wilsonBoltzmann4D χ β (fill u U))

/-- Relative to the ordinary filling at u, the changed score
includes the difference of boundary actions. Exterior-only
constant terms are kept and cancel in the normalized law. -/
def mixed (β : ℝ) (S : Ω → ℝ) (u v : L → Option G) (U : Ω) :=
  S U + boundaryLog β v U - boundaryLog β u U

theorem mixed_cont (β : ℝ) {S : Ω → ℝ} (hc : Continuous S) (u v : L → Option G) :
    Continuous (mixed β S u v) := by
  have h (w : L → Option G) : Continuous (boundaryLog β w) :=
    ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp
      (pin_field w)).log fun _ ↦ (wilsonBoltzmann4D_pos _ _ _).ne'
  exact (hc.add (h v)).sub (h u)

/-- The actual log weight, retaining all constants of both exteriors.
The prescribed base record u must still be present at the trial. -/
theorem held_weight (β t : ℝ) (S : Ω → ℝ) (u v h : L → Option G)
    (hh : ∀ l z, u l = some z → h l = some z)
    (e : L) (he : h e = none) (q : G) (U : Ω) :
    let V := pin h e q U
    child β (fun X ↦ t * mixed β S u v X) h e q U =
      Real.exp ((1-t) * boundaryLog β u V + t * (S V + boundaryLog β v V)) := by
  intro V
  have hu : fill u V = V := by
    funext l
    unfold fill
    cases h₀ : u l with
    | none => rfl
    | some z => exact ((pin_preserves he q U).2 l z (hh l z h₀)).symm
  rw [child_eq]
  change wilsonBoltzmann4D χ β V * Real.exp (t * mixed β S u v V) = _
  have h₁ : wilsonBoltzmann4D χ β V = Real.exp (boundaryLog β u V) := by
    rw [boundaryLog, hu, Real.exp_log (wilsonBoltzmann4D_pos _ _ _)]
  rw [h₁, ← Real.exp_add, mixed]
  congr 1
  ring

omit [NeZero M] in
theorem fixed_fill {g : Λ → G} {u : L → Option G} (hu : fixes u g) (U : Ω) :
    fill u (gaugeTransform4D g U) = gaugeTransform4D g (fill u U) := by
  funext l
  cases h₀ : u l with
  | none => simp [fill, gaugeTransform4D, h₀]
  | some z => simp [fill, gaugeTransform4D, h₀, hu l z h₀]

theorem mixed_invariant (β : ℝ) {S : Ω → ℝ} (hi : unchanged S)
    {g : Λ → G} {u v : L → Option G} (hu : fixes u g) (hv : fixes v g) (U : Ω) :
    mixed β S u v (gaugeTransform4D g U) = mixed β S u v U := by
  simp only [mixed, boundaryLog, hi g, fixed_fill hu, fixed_fill hv,
    wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj G su2FundRep)]

def compatible (h u v : L → Option G) (e : L) : Prop :=
  ∀ q z, ∃ g, fixes h g ∧ fixes u g ∧ fixes v g ∧ acts g e q = z

omit [NeZero M] in
theorem interior_component {h u v : L → Option G} (e : L) (C : Set Λ) (w : Λ → G)
    (he : e.1 ∈ C) (hy : shiftSite4D e.1 e.2 ∉ C)
    (hc : ∀ l z, h l = some z → (l.1 ∈ C ↔ shiftSite4D l.1 l.2 ∈ C))
    (hw : ∀ l z, h l = some z → l.1 ∈ C → z = w l.1 * (w (shiftSite4D l.1 l.2))⁻¹)
    (free : ∀ l z, u l = some z ∨ v l = some z →
      l.1 ∉ C ∧ shiftSite4D l.1 l.2 ∉ C) : compatible h u v e := by
  classical
  intro q z
  let a := (w e.1)⁻¹ * z * q⁻¹ * w e.1
  let g (x : Λ) := if x ∈ C then w x * a * (w x)⁻¹ else 1
  have hx (l : L) (y : G) (hl : u l = some y ∨ v l = some y) :
      g l.1 * y * (g (shiftSite4D l.1 l.2))⁻¹ = y := by
    simp [g, (free l y hl).1, (free l y hl).2]
  refine ⟨g, ?_, fun l y hl ↦ hx l y (.inl hl), fun l y hl ↦ hx l y (.inr hl), ?_⟩
  · intro l y hh
    by_cases hl : l.1 ∈ C
    · have ht := (hc l y hh).mp hl
      rw [hw l y hh hl]
      simp only [g, ite_eq_left hl, ite_eq_left ht]
      group
    · have ht := mt (hc l y hh).mpr hl
      simp [g, hl, ht]
  · simp only [acts, g, ite_eq_left he, ite_eq_right hy, a]
    group

/-- The child density and the clean change of prediction on the mixed
law when both fixed assignments allow the same moves. The first mean
is at the prescribed exterior, before the extra pins of this record. -/
theorem held_cancel (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ)
    {h u v : L → Option G} {e : L} (hk : compatible h u v e)
    (q : G) (δ : ℝ) :
    let S := source β R c b σ x
    let A := mixed β S u v
    let W := tilt A t
    let s := meanAt β u W A
    let f := (goodStar e δ).indicator (fun V ↦ A V - s)
    h e = none ∧ mass β h e W q / parent β h W = 1 ∧
    mass β h e (fun V ↦ W V * f V) q / mass β h e W q - meanAt β h W f = 0 := by
  intro S A W s f
  have he : h e = none := fresh_of_transitive fun q' v' ↦ by
    obtain ⟨g,hg,_,_,hg'⟩ := hk q' v'
    exact ⟨g,hg,hg'⟩
  have ca : Continuous A := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have cw : Continuous W := tilt_cont t ca
  let B := goodStar e δ
  let Y := fun V ↦ W V * (A V - s)
  have hb : MeasurableSet B := measurableSet_lt measurable_const (star_cont e).measurable
  have htest : (fun V ↦ W V * f V) = B.indicator Y := by
    ext V
    by_cases h₀ : V ∈ goodStar e δ <;> simp [Y,f,B,h₀]
  have hpair (z) : mass β h e W z = mass β h e W q ∧
      mass β h e (B.indicator Y) z = mass β h e (B.indicator Y) q := by
    obtain ⟨g,hg,hu,hv,rfl⟩ := hk q z
    have h₀ (U) : A (gaugeTransform4D g U) = A U :=
      mixed_invariant β (full_source_invariant β R c b σ x) hu hv U
    constructor
    · apply orbit_mass β hg
      intro U
      simp only [W, tilt, h₀]
    · apply orbit_mass β hg
      intro U
      simp only [B, Y, W, tilt, goodStar, Set.indicator, Set.mem_ofPred_eq, h₀, flag_preserved]
  have h₁ : parent β h W = mass β h e W q := by
    rw [parent_mass β h e he cw, show mass β h e W =
      (fun _ ↦ mass β h e W q) from funext fun z ↦ (hpair z).1]
    simp
  have h₂ : parent β h (B.indicator Y) = mass β h e (B.indicator Y) q := by
    erw [parent_cut β h e he (cw.mul (ca.sub continuous_const)) hb,
      show mass β h e (B.indicator Y) =
        (fun _ ↦ mass β h e (B.indicator Y) q) from funext fun z ↦ (hpair z).2]
    simp
  refine ⟨he, (div_eq_one_iff_eq (denominator_pos β t ca h).ne').mpr h₁.symm, ?_⟩
  rw [meanAt, htest, h₁, h₂, sub_self]

/-! ## Differentiating hard observations along the true two-boundary path -/

def maskedMass (β : ℝ) (h : L → Option G) (S : Ω → ℝ) (B : Set Ω)
    (f : Ω → ℝ) (t : ℝ) :=
  parent β h (fun U ↦ tilt S t U * B.indicator f U)

private theorem fixed_derivative {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {w S f : X → ℝ} (hw : Continuous w) (hc : Continuous S) (hf : Continuous f)
    (s : ℝ) : HasDerivAt
      (fun t ↦ ∫ U, w U * (Real.exp (t * S U) * f U) ∂μ)
      (∫ U, w U * (Real.exp (s * S U) * (f U * S U)) ∂μ) s := by
  let F := fun t U ↦ w U * (Real.exp (t * S U) * f U)
  let dF := fun t U ↦ w U * (Real.exp (t * S U) * (f U * S U))
  have ct (t) : Continuous (F t) :=
    hw.mul ((Real.continuous_exp.comp (continuous_const.mul hc)).mul hf)
  have cd : Continuous (Function.uncurry dF) :=
    (hw.comp continuous_snd).mul ((Real.continuous_exp.comp
      (continuous_fst.mul (hc.comp continuous_snd))).mul
        ((hf.mul hc).comp continuous_snd))
  have ider (U t) : HasDerivAt (fun x ↦ F x U) (dF t U) t := by
    refine (((hasDerivAt_mul_const (x := t) (S U)).exp.mul_const (f U)).const_mul
      (w U)).congr_deriv ?_
    unfold dF
    ring
  obtain ⟨D,hD⟩ := ((isCompact_closedBall s 1).prod isCompact_univ
    ).exists_bound_of_continuousOn cd.continuousOn
  have hcd : Continuous (dF s) :=
    cd.comp (show Continuous (fun U : X ↦ (s,U)) from continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := s) (F := F) (F' := dF) (bound := fun _ ↦ D)
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun t ↦ (ct t).aestronglyMeasurable)
    ((ct s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcd.aestronglyMeasurable
    (Eventually.of_forall fun U t ht ↦
      hD (t, U) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ U⟩)
    (integrable_const _) (Eventually.of_forall fun U t _ ↦ ider U t)).2

theorem mask_deriv (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) (s : ℝ) :
    HasDerivAt (maskedMass β h S B f)
      (maskedMass β h S B (fun V ↦ f V * S V) s) s := by
  let P := fill h
  have cp : Continuous P := pin_field h
  let μ := Measure.restrict π₀ (P ⁻¹' B)
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U)
  let F := fun t U ↦ w U * (tilt S t (P U) * f (P U))
  have hw : Continuous w := (continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).comp cp
  have hi := fixed_derivative μ hw (hc.comp cp) (hf.comp cp) s
  have he (g : Ω → ℝ) (t) : maskedMass β h S B g t =
      ∫ U, w U * (tilt S t (P U) * g (P U)) ∂μ := by
    unfold μ
    rw [← integral_indicator (hb.preimage cp.measurable)]
    apply integral_congr_ae
    filter_upwards with U
    change w U * (tilt S t (P U) * B.indicator g (P U)) = _
    by_cases hx : P U ∈ B <;> simp [hx]
  have hfirst : maskedMass β h S B f = (fun t ↦ ∫ U, F t U ∂μ) := funext (he f)
  rw [hfirst, he]
  exact hi

theorem partition_deriv (β : ℝ) (h : L → Option G) {S : Ω → ℝ} (hc : Continuous S)
    (s : ℝ) :
    HasDerivAt (fun t ↦ parent β h (tilt S t))
      (parent β h (fun U ↦ tilt S s U * S U)) s := by
  simpa only [show maskedMass β h S Set.univ (fun _ ↦ 1) = (fun t ↦ parent β h (tilt S t)) by
    ext t; simp [maskedMass], maskedMass, Set.indicator_univ, one_mul, mul_one] using
    mask_deriv β h hc (continuous_const (y := (1 : ℝ))) MeasurableSet.univ s

def covPath (β : ℝ) (S : Ω → ℝ) (h : L → Option G) (B : Set Ω) (f : Ω → ℝ)
    (t : ℝ) :=
  average β t S h (B.indicator (fun V ↦ f V * S V)) -
    average β t S h (B.indicator f) * average β t S h S

theorem average_deriv (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) (t : ℝ) :
    HasDerivAt (fun s ↦ average β s S h (B.indicator f)) (covPath β S h B f t) t := by
  have hz := (denominator_pos β t hc h).ne'
  refine ((mask_deriv β h hc hf hb t).div (partition_deriv β h hc t) hz).congr_deriv ?_
  unfold covPath average meanAt maskedMass
  field_simp

theorem masked_cont (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) :
    Continuous (fun s ↦ average β s S h (B.indicator f)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (average_deriv β h hc hf hb t).continuousAt

theorem mean_deriv (β : ℝ) (h : L → Option G) {S : Ω → ℝ} (hc : Continuous S)
    (t : ℝ) :
    HasDerivAt (fun s ↦ average β s S h S) (remaining β t S h) t := by
  simpa only [covPath, remaining, Set.indicator_univ, sq] using
    average_deriv β h hc hc MeasurableSet.univ t

theorem cov_cont (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) :
    Continuous (covPath β S h B f) := by
  have h₁ : Continuous (fun t ↦ average β t S h S) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β h hc t).continuousAt
  exact (masked_cont β h hc (hf.mul hc) hb).sub ((masked_cont β h hc hf hb).mul h₁)

/-- No change of marginal for the flag. Both pin records have their
own full normalizer, even at the ends of the interval. -/
theorem cov_transport (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) :
    (∫ t in (0 : ℝ)..1, covPath β S h B f t) =
      average β 1 S h (B.indicator f) - average β 0 S h (B.indicator f) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ average_deriv β h hc hf hb t) ((cov_cont β h hc hf hb).intervalIntegrable _ _)

theorem gram_three {X : Type*} [MeasurableSpace X] (μ : Measure X) (w y z : X → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hi : Integrable w μ)
    (hy : Integrable (fun u ↦ w u * y u) μ) (hz : Integrable (fun u ↦ w u * z u) μ)
    (hyy : Integrable (fun u ↦ w u * (y u ^ 2)) μ)
    (hyz : Integrable (fun u ↦ w u * (y u * z u)) μ)
    (hzz : Integrable (fun u ↦ w u * (z u ^ 2)) μ)
    (hp : 0 < ∫ u, w u ∂μ) :
    let E := fun (f : X → ℝ) ↦ (∫ u, w u * f u ∂μ) / ∫ u, w u ∂μ
    (E (fun u ↦ y u * z u) - E y * E z)^2 ≤
      (E (fun u ↦ y u ^ 2) - (E y)^2) * (E (fun u ↦ z u ^ 2) - (E z)^2) := by
  intro E
  let Z := ∫ u, w u ∂μ
  have he (f : X → ℝ) : (∫ u, w u * f u ∂μ) = E f * Z :=
    (div_eq_iff hp.ne').mp rfl
  have h (r : ℝ) : 0 ≤
      (E (fun u ↦ y u ^ 2) - (E y)^2) * (r * r) +
      2 * (E (fun u ↦ y u * z u) - E y * E z) * r +
      (E (fun u ↦ z u ^ 2) - (E z)^2) := by
    let m := r * E y + E z
    have H : 0 ≤ ∫ u,
        ((r * r) * (w u * (y u ^ 2)) + (2 * r) * (w u * (y u * z u)) + w u * (z u ^ 2)) -
        (2 * m) * (r * (w u * y u) + w u * z u) + m^2 * w u ∂μ := by
      refine integral_nonneg fun u ↦ ?_
      simp only [Pi.zero_apply]
      linarith only [mul_nonneg (hw u) (sq_nonneg (r * y u + z u - m))]
    erw [integral_add ((((hyy.const_mul _).add (hyz.const_mul _)).add hzz).sub
      (((hy.const_mul _).add hz).const_mul _)) (hi.const_mul _),
      integral_sub (((hyy.const_mul _).add (hyz.const_mul _)).add hzz)
        (((hy.const_mul _).add hz).const_mul _),
      integral_add ((hyy.const_mul _).add (hyz.const_mul _)) hzz,
      integral_add (hyy.const_mul _) (hyz.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hy.const_mul _) hz, integral_const_mul, integral_const_mul,
      he (fun u ↦ y u ^ 2), he (fun u ↦ y u * z u), he (fun u ↦ z u ^ 2), he y, he z,
      show (∫ u, w u ∂μ) = Z from rfl] at H
    apply nonneg_of_mul_nonneg_left _ (show 0 < Z from hp)
    unfold m at H
    linarith only [H]
  have H := discrim_le_zero h
  unfold discrim at H
  linarith only [H]

def flaggedVar (β : ℝ) (S : Ω → ℝ) (h : L → Option G) (B : Set Ω) (f : Ω → ℝ)
    (t : ℝ) :=
  average β t S h (B.indicator (fun V ↦ f V ^ 2)) - (average β t S h (B.indicator f)) ^ 2

theorem cov_price (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) (t : ℝ) :
    covPath β S h B f t ^ 2 ≤ flaggedVar β S h B f t * remaining β t S h := by
  let P := fill h
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt S t (P U)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp (pin_field h)
  let y := fun U ↦ B.indicator f (P U)
  let z := fun U ↦ S (P U)
  have cz : Continuous z := hc.comp (pin_field h)
  have ha (g : Ω → ℝ) : average β t S h g =
      (∫ U, w U * g (P U) ∂π₀) / ∫ U, w U ∂π₀ := by
    simp only [average, meanAt, parent, w, P, mul_assoc]
    rfl
  have he (g : Ω → ℝ) : (fun U ↦ w U * B.indicator g (P U)) =
      (P ⁻¹' B).indicator (fun U ↦ w U * g (P U)) := by
    ext U
    by_cases hu : P U ∈ B <;> simp [hu]
  have hi (g : Ω → ℝ) (cg : Continuous g) :
      Integrable (fun U ↦ w U * B.indicator g (P U)) π₀ := by
    rw [he]
    exact (integrable_cont (hw.mul (cg.comp (pin_field h)))).indicator
      (hb.preimage (pin_field h).measurable)
  have hyy : B.indicator (fun U ↦ f U ^ 2) = fun U ↦ (B.indicator f U)^2 := by
    ext U
    by_cases hu : U ∈ B <;> simp [hu]
  have hyz : B.indicator (fun U ↦ f U * S U) = fun U ↦ B.indicator f U * S U := by
    ext U
    by_cases hu : U ∈ B <;> simp [hu]
  have iy := hi (fun U ↦ f U ^ 2) (hf.pow 2)
  have iyz := hi (fun U ↦ f U * S U) (hf.mul hc)
  rw [hyy] at iy
  rw [hyz] at iyz
  unfold covPath flaggedVar remaining
  simp only [hyy, hyz, ha]
  exact gram_three π₀ w y z (fun _ ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (Real.exp_pos _).le) (integrable_cont hw) (hi f hf) (integrable_cont (hw.mul cz))
      iy iyz (integrable_cont (hw.mul (cz.pow 2))) (denominator_pos β t hc h)

theorem unit_jensen {f : ℝ → ℝ} (hc : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t)^2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  let m := ∫ t in (0 : ℝ)..1, f t
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hj : IntervalIntegrable (fun t ↦ f t ^ 2) MeasureTheory.volume 0 1 :=
    (hc.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hk : IntervalIntegrable (fun _ ↦ m^2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((hi.const_mul (2 * m)).sub hk) hj (fun t _ ↦ by
      change 2 * m * f t - m^2 ≤ (f t)^2
      linarith only [sq_nonneg (m - f t)])
  rw [intervalIntegral.integral_sub (hi.const_mul _) hk, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul] at h
  change 2 * m * m - m^2 ≤ _ at h
  change m^2 ≤ _
  linarith only [h]

theorem transport_sq (β : ℝ) (h : L → Option G) {S f : Ω → ℝ} (hc : Continuous S)
    (hf : Continuous f) {B : Set Ω} (hb : MeasurableSet B) :
    (average β 1 S h (B.indicator f) - average β 0 S h (B.indicator f))^2 ≤
      ∫ t in (0 : ℝ)..1, flaggedVar β S h B f t * remaining β t S h := by
  have hv : Continuous (flaggedVar β S h B f) :=
    (masked_cont β h hc (hf.pow 2) hb).sub ((masked_cont β h hc hf hb).pow 2)
  have hr : Continuous (fun t ↦ remaining β t S h) := by
    have h' := (masked_cont β h hc (hc.pow 2) MeasurableSet.univ).sub
      ((masked_cont β h hc hc MeasurableSet.univ).pow 2)
    change Continuous (fun t ↦ average β t S h (Set.univ.indicator (S^2)) -
      (average β t S h (Set.univ.indicator S))^2) at h'
    simp only [Set.indicator_univ] at h'
    exact h'
  rw [← cov_transport β h hc hf hb]
  have hh := cov_cont β h hc hf hb
  exact (unit_jensen hh).trans (intervalIntegral.integral_mono_on zero_le_one
    ((hh.pow 2).intervalIntegrable _ _) ((hv.mul hr).intervalIntegrable _ _)
    (fun t _ ↦ cov_price β h hc hf hb t))

theorem held_center_cost (β : ℝ) (h : L → Option G) {S W : Ω → ℝ} (hw : Continuous W)
    (hp : ∀ U, 0 < W U) (hc : Continuous S) {c : ℝ}
    (hs : ∀ U V, |S U - S V| ≤ c) (U : Ω) : |S U - meanAt β h W S| ≤ c := by
  have hh := mean_bound β h hw hp (f := fun V ↦ S U - S V) (hs U)
  let P := fill h
  have hm : Continuous P := pin_field h
  let w := fun V ↦ wilsonBoltzmann4D χ β (P V) * W (P V)
  have h1 : Continuous w :=
    ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).mul hw).comp hm
  have h2 : 0 < ∫ V, w V ∂π₀ :=
    integral_pos_cont h1 fun _ ↦ mul_pos (wilsonBoltzmann4D_pos _ _ _) (hp _)
  have he (f : Ω → ℝ) : meanAt β h W f =
      (∫ V, w V * f (P V) ∂π₀) / ∫ V, w V ∂π₀ := by
    simp only [meanAt, parent, w, P, mul_assoc]
    rfl
  erw [he, show (fun V ↦ w V * (S U - S (P V))) = fun V ↦
    S U * w V - w V * S (P V) by ext; ring, integral_sub
      ((integrable_cont h1).const_mul _) (integrable_cont (h1.mul (hc.comp hm))),
      integral_const_mul, sub_div, mul_div_cancel_right₀ _ h2.ne'] at hh
  rw [he]
  exact hh

theorem on_mask (β t : ℝ) (Y : Ω → ℝ) (h : L → Option G) {B : Set Ω}
    (hb : MeasurableSet B) (g : Ω → ℝ) :
    average β t Y h (B.indicator g) =
      (∫ U in (fill h) ⁻¹' B,
        wilsonBoltzmann4D χ β (fill h U) * tilt Y t (fill h U) * g (fill h U) ∂π₀) /
        parent β h (tilt Y t) := by
  have hp : Continuous (fill h) := pin_field h
  rw [← integral_indicator (hb.preimage hp.measurable)]
  unfold average meanAt
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  change wilsonBoltzmann4D χ β (fill h U) * (tilt Y t (fill h U) *
    B.indicator g (fill h U)) = _
  by_cases hx : fill h U ∈ B <;> simp [hx,mul_assoc]

/-- Original direction of the contact interpolation. u is ordinary
and v is the tilted anchor. Ramp the reverse statistic Y at 1−t.
Thus the forward log score is −Y, including the exterior constants. -/
theorem contact_fiber (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (u v h : L → Option G)
    (hh : ∀ l z, u l = some z → h l = some z)
    (e : L) (he : h e = none) (q : G) (U : Ω) :
    let S := source β R c b σ x
    let V := pin h e q U
    let Y := mixed β S u v
    let L₀ := S V + boundaryLog β v V
    let L₁ := boundaryLog β u V
    child β (fun X ↦ (1-t) * Y X) h e q U = Real.exp ((1-t) * L₀+t * L₁) ∧
      -Y V = L₁ - L₀ := by
  intro S V Y L₀ L₁
  constructor
  · rw [held_weight β (1-t) S u v h hh e he q U]
    change Real.exp ((1-(1-t)) * L₁+(1-t) * L₀) = _
    congr 1
    ring
  · unfold Y L₀ L₁ mixed
    ring

def signedFlag (β : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (B : Set Ω) (t : ℝ) :=
  average β t Y h (B.indicator (fun V ↦ Y V - average β t Y u Y))

def flagSlope (β : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (B : Set Ω) (t : ℝ) :=
  covPath β Y h B Y t -
    (remaining β t Y u * average β t Y h (B.indicator (fun _ ↦ 1)) +
      average β t Y u Y * covPath β Y h B (fun _ ↦ 1) t)

theorem center_mask (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (h : L → Option G)
    (s : ℝ) {B : Set Ω} (hb : MeasurableSet B) :
    average β t Y h (B.indicator (fun V ↦ Y V - s)) =
      average β t Y h (B.indicator Y) - s * average β t Y h (B.indicator (fun _ ↦ 1)) := by
  let P := fill h
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt Y t (P U)
  have hp : Continuous P := pin_field h
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp hp
  have he (g : Ω → ℝ) : average β t Y h (B.indicator g) =
      (∫ U in P ⁻¹' B, w U * g (P U) ∂π₀) / parent β h (tilt Y t) :=
    on_mask β t Y h hb g
  rw [he, he, he]
  simp only [mul_sub, mul_one]
  erw [integral_sub (integrable_cont (hw.mul (hc.comp hp)))
    ((integrable_cont hw).mul_const _), integral_mul_const]
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

theorem signedFlag_deriv (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) (t : ℝ) :
    HasDerivAt (signedFlag β Y u h B) (flagSlope β Y u h B t) t := by
  have he : signedFlag β Y u h B = fun r ↦ average β r Y h (B.indicator Y) -
      average β r Y u Y * average β r Y h (B.indicator (fun _ ↦ 1)) :=
    funext fun r ↦ center_mask β r hc h _ hb
  rw [he]
  exact (average_deriv β h hc hc hb t).sub ((mean_deriv β u hc t).mul
    (average_deriv β h hc continuous_const hb t))

theorem flagSlope_cont (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) : Continuous (flagSlope β Y u h B) := by
  have hr : Continuous (fun t ↦ remaining β t Y u) := by
    have h' := cov_cont β u hc hc MeasurableSet.univ
    unfold covPath at h'
    simpa only [remaining, Set.indicator_univ, sq] using h'
  have hm : Continuous (fun t ↦ average β t Y u Y) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β u hc t).continuousAt
  exact (cov_cont β h hc hc hb).sub ((hr.mul (masked_cont β h hc continuous_const hb)).add
    (hm.mul (cov_cont β h hc continuous_const hb)))

/-- Reattaching the prediction never tilts by the flag. -/
theorem pred_slope (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (h : L → Option G)
    (e : L) (q : G) (t : ℝ) :
    HasDerivAt (fun r ↦ predictive β r Y h e q)
      (predictive β t Y h e q * (average β t Y (joinPin h e q) Y - average β t Y h Y)) t := by
  let j := joinPin h e q
  have he (r) : predictive β r Y h e q = parent β j (tilt Y r) / parent β h (tilt Y r) :=
    congrArg (· / parent β h (tilt Y r)) (mass_append β h e (tilt Y r) q)
  rw [funext he, he]
  have hp := (denominator_pos β t hc h).ne'
  have hq := (denominator_pos β t hc j).ne'
  refine ((partition_deriv β j hc t).div (partition_deriv β h hc t) hp).congr_deriv ?_
  change _ = _ * (average β t Y j Y - _)
  unfold average meanAt
  field_simp

def jointFlag (β : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (e : L) (q : G)
    (B : Set Ω) (t : ℝ) :=
  predictive β t Y h e q * (signedFlag β Y u (joinPin h e q) B t - signedFlag β Y u h B t)

def jointSlope (β : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (e : L) (q : G)
    (B : Set Ω) (t : ℝ) :=
  let j := joinPin h e q
  let D := average β t Y j Y - average β t Y h Y
  let p := predictive β t Y h e q
  let J := signedFlag β Y u j B t - signedFlag β Y u h B t
  p * D * J + p * (flagSlope β Y u j B t - flagSlope β Y u h B t)

theorem joint_deriv (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (q : G) {B : Set Ω} (hb : MeasurableSet B) (t : ℝ) :
    HasDerivAt (jointFlag β Y u h e q B) (jointSlope β Y u h e q B t) t :=
  (pred_slope β hc h e q t).mul ((signedFlag_deriv β hc u _ hb t).sub
    (signedFlag_deriv β hc u h hb t))

theorem joint_cont (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (q : G) {B : Set Ω} (hb : MeasurableSet B) :
    Continuous (jointSlope β Y u h e q B) := by
  let j := joinPin h e q
  have hm (k : L → Option G) : Continuous (fun t ↦ average β t Y k Y) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β k hc t).continuousAt
  have hp : Continuous (fun t ↦ predictive β t Y h e q) :=
    continuous_iff_continuousAt.mpr fun t ↦ (pred_slope β hc h e q t).continuousAt
  have hs (k : L → Option G) : Continuous (signedFlag β Y u k B) :=
    continuous_iff_continuousAt.mpr fun t ↦ (signedFlag_deriv β hc u k hb t).continuousAt
  exact ((hp.mul ((hm j).sub (hm h))).mul ((hs j).sub (hs h))).add
    (hp.mul ((flagSlope_cont β hc u j hb).sub (flagSlope_cont β hc u h hb)))

/-- The forward score on the anchor-to-ordinary interpolation.
For the correct sign the derivative of −J(1−t) is J'(1−t).
The record h is fixed throughout, with its own normalizer. -/
theorem contact_change (β : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (u v h : L → Option G)
    (e : L) (he : h e = none) (q : G) (δ : ℝ) :
    let Y := mixed β (source β R c b σ x) u v
    let B := goodStar e δ
    let J := jointFlag β Y u h e q B
    let D := jointSlope β Y u h e q B
    (∀ t, 0 < predictive β (1-t) Y h e q) ∧
    (∀ t, HasDerivAt (fun r ↦ -J (1-r)) (D (1-t)) t) ∧
    (∫ t in (0 : ℝ)..1, D (1-t)) = -J 0 - -J 1 := by
  intro Y B J D
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hb : MeasurableSet B := measurableSet_lt measurable_const (star_cont e).measurable
  have hd (t : ℝ) : HasDerivAt (fun r ↦ -J (1-r)) (D (1-t)) t := by
    have hi : HasDerivAt (fun r : ℝ ↦ 1-r) (-1) t := (hasDerivAt_id' t).const_sub 1
    refine ((joint_deriv β hc u h e q hb (1-t)).comp t hi).neg.congr_deriv ?_
    change -(D (1-t) * -1) = D (1-t)
    ring
  refine ⟨fun t ↦ (forecast β (1-t) hc h e he).2.1 q, hd, ?_⟩
  have hh : Continuous (fun t ↦ D (1-t)) :=
    (joint_cont β hc u h e q hb).comp (continuous_const.sub continuous_id)
  simpa only [sub_self, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hh.intervalIntegrable 0 1)

/-- Identity with the original quotient at every fresh value, also
when the score is centered at a nonempty prescribed exterior u. -/
theorem joint_price (β t : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (e : L) (q : G)
    (δ : ℝ) :
    jointFlag β Y u h e q (goodStar e δ) t =
      predictive β t Y h e q * retainedAt β t Y u h e q δ := by
  unfold jointFlag signedFlag
  rw [child_average]
  rfl

/-- Integrated cost of a changing family of fixed masks. At the
starting record the debit is the derivative of a centered, signed
expectation plus the *same-mask* probability times the full variance. -/
theorem priced (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (δ : ℝ) (e : L) :
    let B := (goodStar e δ)ᶜ
    debit β t Y u δ u e = flagSlope β Y u u B t +
      remaining β t Y u * average β t Y u (B.indicator (fun _ ↦ 1)) := by
  intro B
  let m := average β t Y u Y
  let P := fill u
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt Y t (P U)
  let d := P ⁻¹' B
  have hb : MeasurableSet B := (measurableSet_lt measurable_const (star_cont e).measurable).compl
  have hp : Continuous P := pin_field u
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp hp
  have he (g : Ω → ℝ) : average β t Y u (B.indicator g) =
      (∫ U in d, w U * g (P U) ∂π₀) / parent β u (tilt Y t) :=
    on_mask β t Y u hb g
  have hi : Integrable w (Measure.restrict π₀ d) := integrable_cont hw
  have hy : Continuous (fun U ↦ Y (P U)) := hc.comp hp
  have hj : Integrable (fun U ↦ w U * Y (P U)) (Measure.restrict π₀ d) :=
    integrable_cont (hw.mul hy)
  have hk : Integrable (fun U ↦ w U * (Y (P U) * Y (P U))) (Measure.restrict π₀ d) :=
    integrable_cont (hw.mul (hy.mul hy))
  have ee (U) : w U * (Y (P U) - m)^2 =
      w U * (Y (P U) * Y (P U)) - 2 * m * (w U * Y (P U)) + m^2 * w U := by ring
  change average β t Y u (B.indicator (fun V ↦ (Y V - m)^2)) = _
  unfold flagSlope covPath
  simp only [one_mul, he, mul_one, ee]
  erw [integral_add (hk.sub (hj.const_mul _)) (hi.const_mul _),
    integral_sub hk (hj.const_mul _), integral_const_mul, integral_const_mul]
  unfold m
  ring

theorem remaining_cont (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) :
    Continuous (fun t ↦ remaining β t Y u) := by
  have h' := cov_cont β u hc hc MeasurableSet.univ
  unfold covPath at h'
  simpa only [remaining, Set.indicator_univ, sq] using h'

def chance (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (B : Set Ω) (t : ℝ) :=
  average β t Y u (B.indicator (fun _ ↦ 1))

theorem chance_cont (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) : Continuous (chance β Y u B) :=
  masked_cont β u hc continuous_const hb

theorem debit_cont (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (δ : ℝ) (e : L) : Continuous (fun t ↦ debit β t Y u δ u e) := by
  have hb : MeasurableSet (goodStar e δ)ᶜ :=
    (measurableSet_lt measurable_const (star_cont e).measurable).compl
  simp_rw [priced β _ hc u δ e]
  exact (flagSlope_cont β hc u u hb).add ((remaining_cont β hc u).mul (chance_cont β hc u hb))

theorem debit_integral (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (δ : ℝ) (e : L) :
    let B := (goodStar e δ)ᶜ
    (∫ t in (0 : ℝ)..1, debit β t Y u δ u e) =
      signedFlag β Y u u B 1 - signedFlag β Y u u B 0 +
        ∫ t in (0 : ℝ)..1, remaining β t Y u * chance β Y u B t := by
  intro B
  have hb : MeasurableSet B :=
    (measurableSet_lt measurable_const (star_cont e).measurable).compl
  have hi := (flagSlope_cont β hc u u hb).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hj := ((remaining_cont β hc u).mul (chance_cont β hc u hb)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have he : (fun t ↦ debit β t Y u δ u e) = fun t ↦
      flagSlope β Y u u B t + remaining β t Y u * chance β Y u B t :=
    funext fun t ↦ priced β t hc u δ e
  erw [he, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ signedFlag_deriv β hc u u hb t) hi]
  rfl

theorem mask_cost (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    |signedFlag β Y u u B t| ≤ H * chance β Y u B t := by
  let P := fill u
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt Y t (P U)
  have hp : Continuous P := pin_field u
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp hp
  have he (g : Ω → ℝ) : average β t Y u (B.indicator g) =
      (∫ U in P ⁻¹' B, w U * g (P U) ∂π₀) / parent β u (tilt Y t) :=
    on_mask β t Y u hb g
  have hz := denominator_pos β t hc u
  unfold signedFlag chance
  rw [he, he, abs_div, abs_of_pos hz, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hz.le
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_cont
    ((hw.mul ((hc.comp hp).sub continuous_const)).abs))
    ((integrable_cont (hw.mul continuous_const)).const_mul _) fun U ↦ ?_
  have h₀ : 0 ≤ w U := mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg h₀, mul_one, mul_comm H]
  exact mul_le_mul_of_nonneg_left (held_center_cost β u (tilt_cont t hc)
    (fun _ ↦ Real.exp_pos _) hc ho (P U)) h₀

theorem held_pressure (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    (∫ t in (0 : ℝ)..1, remaining β t Y u) ≤ H := by
  have hi := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ mean_deriv β u hc t) hi]
  obtain ⟨U,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hp : average β 1 Y u Y ≤ Y U := by
    have hz := denominator_pos β 1 hc u
    unfold average meanAt
    rw [div_le_iff₀ hz]
    let P := fill u
    have cp : Continuous P := pin_field u
    let w := fun V ↦ wilsonBoltzmann4D χ β (P V) * tilt Y 1 (P V)
    have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul (tilt_cont 1 hc)).comp cp
    have hh : parent β u (fun V ↦ tilt Y 1 V * Y V) = ∫ V, w V * Y (P V) ∂π₀ := by
      simp only [w, P, parent, mul_assoc]
      rfl
    rw [hh]
    change _ ≤ Y U * ∫ V, w V ∂π₀
    rw [← integral_const_mul]
    refine integral_mono (integrable_cont (cw.mul (hc.comp cp)))
      ((integrable_cont cw).const_mul _) fun V ↦ ?_
    rw [mul_comm (Y U)]
    exact mul_le_mul_of_nonneg_left (hu (Set.mem_univ _))
      (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le)
  have hb := held_center_cost β u (tilt_cont 0 hc) (fun _ ↦ Real.exp_pos _) hc ho U
  exact (sub_le_sub hp le_rfl).trans ((le_abs_self _).trans hb)

/-- A constant price for the chance of a bad row throughout the path
is charged at most three times the oscillation, with no square of
that oscillation and no independence assumption on the other rows. -/
theorem one_debit (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    (δ : ℝ) (e : L) {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, chance β Y u (goodStar e δ)ᶜ t ≤ p) :
    (∫ t in (0 : ℝ)..1, debit β t Y u δ u e) ≤ 3 * H * p := by
  let B := (goodStar e δ)ᶜ
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const (star_cont e).measurable).compl
  have hn : 0 ≤ H := (abs_nonneg _).trans (ho 1 1)
  have h (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |signedFlag β Y u u B t| ≤ H * p :=
    (mask_cost β t hc u hB ho).trans (mul_le_mul_of_nonneg_left (hb t ht) hn)
  have hh := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hi := ((remaining_cont β hc u).mul (chance_cont β hc u hB)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have h₀ : (∫ t in (0 : ℝ)..1, remaining β t Y u * chance β Y u B t) ≤
      (∫ t in (0 : ℝ)..1, remaining β t Y u * p) :=
    intervalIntegral.integral_mono_on zero_le_one hi (hh.mul_const _) fun t ht ↦
      mul_le_mul_of_nonneg_left (hb t ht) (remaining_nonneg β t hc u)
  rw [intervalIntegral.integral_mul_const] at h₀
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right (held_pressure β hc u ho) hp)
  rw [debit_integral β hc u δ e]
  have h₂ := (sub_eq_add_neg (signedFlag β Y u u B 1) (signedFlag β Y u u B 0)).le
  apply le_trans (add_le_add (h₂.trans (add_le_add (abs_le.mp
    (h 1 ⟨zero_le_one, le_rfl⟩)).2 (neg_le.mpr
      (abs_le.mp (h 0 ⟨le_rfl,zero_le_one⟩)).1))) h₁)
  exact le_of_eq (by ring)

/-- One adaptive pass. Only the unobserved starting record must pay
for bad stars. Late histories need no uniform small-probability bound. -/
theorem clean_pressure (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) (δ : ℝ) (T : Finset L)
    (p : L → ℝ) (hp : ∀ e ∈ T, 0 ≤ p e)
    (hb : ∀ e ∈ T, ∀ t ∈ Set.Icc (0 : ℝ) 1, chance β Y u (goodStar e δ)ᶜ t ≤ p e)
    (a : ℝ → ℝ) (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ b, Account β t Y u δ T u (a t) b)
    (hi : IntervalIntegrable a MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, a t) ≤ 2 * H * (1 + 3 * ∑ e ∈ T, p e) := by
  let f := fun (e : L) (t : ℝ) ↦ debit β t Y u δ u e
  have hf (e) : Continuous (f e) := debit_cont β hc u δ e
  let g := fun t ↦ ∑ e ∈ T, f e t
  have hg : Continuous g := continuous_finsetSum _ fun e _ ↦ hf e
  have hr := remaining_cont β hc u
  have hh : (∫ t in (0 : ℝ)..1, a t) ≤
      (∫ t in (0 : ℝ)..1, 2 * (remaining β t Y u + g t)) :=
    intervalIntegral.integral_mono_on zero_le_one hi
      (((hr.add hg).intervalIntegrable _ _).const_mul _) fun t ht ↦
        Account.clean hc (ha t ht).choose_spec
  unfold g at hh
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hr.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := f) (fun e _ ↦ (hf e).intervalIntegrable _ _)] at hh
  have hs : (∑ e ∈ T, ∫ t in (0 : ℝ)..1, f e t) ≤ 3 * H * ∑ e ∈ T, p e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he ↦ one_debit β hc u ho δ e (hp e he) (hb e he)
  exact (hh.trans (mul_le_mul_of_nonneg_left (add_le_add (held_pressure β hc u ho) hs)
    zero_le_two)).trans_eq (by ring)

/-! ## The occupied window in a first record -/

open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink)
open Aperanton.SixStaplesAtEveryOutsideOfAFreeWilsonWindow4D
  (six_at_every_outside tenth_margin)
open Aperanton.WilsonContactHead (six)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D
  (star_formula pull fixed_staples pole_value)
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D (via)
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D (spin spin_unit)
open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D (spin_ext)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW stepSetCondExpectW_eq_div)
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)
open Aperanton.CleaningOnABallTheFieldChooses4D (stepSetIntegral_zero_eq)

/-- The flag is at the norm of the six transports. The factor of two
comes from the unnormalized defining character. -/
theorem six_eq (hM : 5 ≤ M) (z : Λ) (τ : Equiv.Perm (Fin 4)) (U : Ω) :
    star (z, τ 0) U = 2 * six z τ U := by
  let e : L := (z, τ 0)
  have h₅ : ∀ a, 5 ≤ cube4 M a := fun _ ↦ hM
  obtain ⟨r,v,hr,_,hs,he⟩ := star_value (by omega) e U
  have hv : (∑ i, spin (via (pull z τ U) 0 i)) = r • spin v⁻¹ := by
    apply spin_ext
    intro g
    have hd : ∀ l, l ≠ (z,τ 0) → Function.update U e g l = U l :=
      fun _ hl ↦ Function.update_of_ne hl _ _
    have hf := he g
    unfold stapleEnergy at hf
    unfold e at hf hd
    rw [star_formula z τ h₅, Function.update_self, pole_value] at hf
    simp only [fixed_staples z τ h₅ _ _ hd] at hf
    rw [real_inner_smul_left]
    linarith only [hf]
  rw [hs, six, hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, spin_unit, mul_one, mul_comm]

/-- The dummy links in a full-Haar pin integrate to one. -/
theorem trim_pins (h : L → Option G) (f : Ω → ℝ) (hf : Measurable f)
    (T : L → Prop) [DecidablePred T] (ht : ∀ l, T l ↔ h l = none) :
    (∫ U, f (fill h U) ∂π₀) =
    ∫ p : Subtype T → G, f (patchLinks T p (fill h 1))
      ∂(Measure.pi fun _ : Subtype T ↦ probHaar G) := by
  have hm : MeasurePreserving (fun U : Ω ↦ fun e : Subtype T ↦ U e.val) π₀
      (Measure.pi fun _ : Subtype T ↦ probHaar G) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : L ↦ probHaar G) T)
  have hp : Continuous (fun p : Subtype T → G ↦ patchLinks T p (fill h 1)) := by
    apply continuous_pi
    intro l
    by_cases he : T l
    · simp only [patchLinks, he, ↓reduceDIte]
      exact continuous_apply (⟨l,he⟩ : Subtype T)
    simp only [patchLinks, he, ↓reduceDIte]
    exact continuous_const
  erw [← hm.map_eq, integral_map hm.measurable.aemeasurable
    (hf.comp hp.measurable).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun U ↦ congrArg f ?_)
  funext l
  change fill h U l = patchLinks T (fun a ↦ U a.val) (fill h 1) l
  cases hu : h l with
  | none => simp [patchLinks, fill, (ht l).mpr hu, hu]
  | some g =>
    have hh : ¬T l := fun ht' ↦ by have hv := (ht l).mp ht'; rw [hu] at hv; contradiction
    simp [patchLinks, fill, hh, hu]

theorem full_ratio (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B)
    (T : L → Prop) [DecidablePred T] (ht : ∀ l, T l ↔ h l = none) :
    chance β Y h B t = stepSetCondExpectW G (Nf := cube4 M) (Nc := cube4 M)
      (fun _ ↦ 0) 0 (fun V ↦ wilsonBoltzmann4D χ β V * tilt Y t V) T
        (B.indicator (fun _ ↦ 1)) 1 (fill h 1) := by
  let w := fun V ↦ wilsonBoltzmann4D χ β V * tilt Y t V
  let g := B.indicator (fun _ ↦ (1 : ℝ))
  have hw : Measurable w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).measurable
  have hg : Measurable g := measurable_const.indicator hb
  have he : chance β Y h B t =
      (∫ U, w (fill h U) * g (fill h U) ∂π₀) / ∫ U, w (fill h U) ∂π₀ := by
    simp only [chance, average, meanAt, parent, w, g, mul_assoc]
    rfl
  rw [he, trim_pins h (fun V ↦ w V * g V) (hw.mul hg) T ht,
    trim_pins h w hw T ht, stepSetCondExpectW_eq_div G continuous_const,
    stepSetIntegral_zero_eq, stepSetIntegral_zero_eq]
  simp only [stapledBlockKer_zero, one_mul, w, g]

/-- Absence of raw pins is required on the whole charged window at
the *starting* record. The next observed prefix can enter it. -/
theorem window_at_start :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (M : ℕ) [NeZero M], 16 < M → 2 * d < M →
    ∀ (β : ℝ), 0 ≤ β → ∀ (z : Site4D (cube4 M)) (τ : Equiv.Perm (Fin 4))
      (h : Link4D (cube4 M) → Option G) (Y : (Link4D (cube4 M) → G) → ℝ),
    Continuous Y → (∀ l, BallLink z d l → h l = none) →
    (∀ U V, (∀ l, ¬BallLink z d l → U l = V l) → Y U = Y V) →
    ∀ t : ℝ, chance β Y h (goodStar (z, τ 0) (1 / 10))ᶜ t ≤
      C * Real.exp (-(β * (53899 / 2500))) := by
  classical
  obtain ⟨d,C,hC,h⟩ := six_at_every_outside tenth_margin.1 tenth_margin.2.1
  refine ⟨d,C,hC,?_⟩
  intro m _ hm hd β hβ z τ u Y hc hu hy t
  let T := fun l ↦ u l = none
  let B := (goodStar (z, τ 0) (1 / 10))ᶜ
  have hb : MeasurableSet B :=
    (measurableSet_lt measurable_const (star_cont (z, τ 0)).measurable).compl
  rw [full_ratio β t hc u hb T (fun _ ↦ Iff.rfl)]
  have hh := h (cube4 m) (cube4 m) z τ T (tilt Y t) (B.indicator (fun _ ↦ 1))
    β 0 1 (fill u 1) (fun _ ↦ hm) (fun _ ↦ hd) hu (tilt_cont t hc)
    (fun _ ↦ Real.exp_pos _) (measurable_const.indicator hb)
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun V ↦ by by_cases hv : V ∈ B <;> simp [hv])
    (fun V hv ↦ by
      have hx : V ∈ B := by
        by_contra hn
        simp [hn] at hv
      change ¬2 * (1 / 10 : ℝ) < star (z,τ 0) V at hx
      rw [six_eq (by omega)] at hx
      linarith only [hx]) hβ
    (fun V W he ↦ by rw [show tilt Y t V = tilt Y t W from by unfold tilt; rw [hy V W he],
      Real.exp_zero, one_mul])
  rwa [zero_sub] at hh

theorem outside_fixed (D : L → Prop) {Y : Ω → ℝ} (hy : ∀ e, D e → Misses e Y)
    (U V : Ω) (hh : ∀ l, ¬D l → U l = V l) : Y U = Y V := by
  classical
  suffices h : ∀ T : Finset L, ∀ W : Ω, (∀ l, W l ≠ V l → l ∈ T ∧ D l) →
      Y W = Y V by
    exact h Finset.univ U fun l hl ↦ ⟨Finset.mem_univ _,
      Classical.byContradiction fun hn ↦ hl (hh l hn)⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro W hw
    have h : W = V := funext fun l ↦
      Classical.byContradiction fun hn ↦ (Finset.notMem_empty l) (hw l hn).1
    rw [h]
  | @insert l T _ ih =>
    intro W hw
    by_cases h : W l = V l
    · refine ih W fun a ha ↦ ?_
      have hd : a ≠ l := fun hh ↦ ha (by rw [hh]; exact h)
      exact ⟨(Finset.mem_insert.mp (hw a ha).1).resolve_left hd, (hw a ha).2⟩
    let P := fun q ↦ pin (fun _ ↦ none) l q W
    have he : P (W l) = W := by
      ext i
      by_cases hi : i = l
      · subst i
        simp [P, pin]
      simp [P, pin, hi]
    have hf (q) : Y (P q) = Y (P 1) := fixed _ (hy _ (hw l h).2) q W
    refine (congrArg Y he.symm).trans (((hf _).trans (hf (V l)).symm).trans (ih _ ?_))
    intro a ha
    by_cases h' : a = l
    · subst a
      simp [P, pin] at ha
    have hd : W a ≠ V a := by simpa [P, pin, h'] using ha
    exact ⟨(Finset.mem_insert.mp (hw a hd).1).resolve_left h', (hw a hd).2⟩

omit [NeZero M] in
theorem face_local (U V : Ω) (p : Plaquette4D N)
    (he : ∀ l ∈ plaqBoundary p, U l = V l) :
    plaquetteHolonomy4D U p = plaquetteHolonomy4D V p := by
  simp only [plaquetteHolonomy4D]
  rw [he _ (by simp [plaqBoundary] : (p.1,p.2.1.1) ∈ plaqBoundary p),
    he _ (by simp [plaqBoundary] : (shiftSite4D p.1 p.2.1.1,p.2.1.2) ∈ plaqBoundary p),
    he _ (by simp [plaqBoundary] : (shiftSite4D p.1 p.2.1.2,p.2.1.1) ∈ plaqBoundary p),
    he _ (by simp [plaqBoundary] : (p.1,p.2.1.2) ∈ plaqBoundary p)]

def edgeTerm (u v : L → Option G) (U : Ω) (p : Plaquette4D N) :=
  χ (plaquetteHolonomy4D (fill v U) p) - χ (plaquetteHolonomy4D (fill u U) p)

theorem face_sum (β : ℝ) (S : Ω → ℝ) (u v : L → Option G) (U : Ω) :
    mixed β S u v U = S U + β * ∑ p, edgeTerm u v U p := by
  simp only [mixed, boundaryLog, Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
    Real.log_exp, Klitys.plaqSum, edgeTerm, Finset.sum_sub_distrib]
  ring

/-- C may be any cover of the faces with both a held and a free link.
Terms on fully pinned faces die in *differences*, not in the partition. -/
def wallCover (u v : L → Option G) (C : Finset (Plaquette4D N)) : Prop :=
  ∀ p, p ∉ C → (∀ l ∈ plaqBoundary p, u l = v l) ∨
    ∀ l ∈ plaqBoundary p, u l ≠ none ∧ v l ≠ none

theorem mixed_range (β : ℝ) {R : ℕ} (hR : R / 2 < M) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) {u v : L → Option G}
    {C : Finset (Plaquette4D N)} (hC : wallCover u v C) (U V : Ω) :
    let Y := mixed β (source β R c b σ x) u v
    |Y U - Y V| ≤ countPrice R c b σ + |β| * (C.card * 8) := by
  intro Y
  let D := fun p ↦ edgeTerm u v U p - edgeTerm u v V p
  have hh (p) (hp : p ∉ C) : D p = 0 := by
    unfold D edgeTerm
    rcases hC p hp with he|he
    · have hf (W : Ω) : plaquetteHolonomy4D (fill v W) p = plaquetteHolonomy4D (fill u W) p :=
        face_local _ _ _ fun l hl ↦ by rw [fill, fill, he l hl]
      rw [hf U,hf V,sub_self,sub_self,sub_self]
    have hf (w : L → Option G) (hw : ∀ l ∈ plaqBoundary p, w l ≠ none) :
        plaquetteHolonomy4D (fill w U) p = plaquetteHolonomy4D (fill w V) p := by
      refine face_local _ _ _ fun l hl ↦ ?_
      cases hk : w l with
      | none => exact False.elim (hw l hl hk)
      | some g => simp [fill, hk]
    rw [hf v (fun l hl ↦ (he l hl).2), hf u (fun l hl ↦ (he l hl).1), sub_self]
  have hs : |∑ p, D p| ≤ C.card * (8 : ℝ) := by
    have he : ∑ p ∈ C, D p = ∑ p, D p :=
      Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ hh p hp
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₂ (W : Ω) (p) : |edgeTerm u v W p| ≤ 4 :=
      (abs_sub _ _).trans ((add_le_add (su2_abs_charPlaq_le_two _)
        (su2_abs_charPlaq_le_two _)).trans (by norm_num))
    have h₈ (p) : |D p| ≤ 8 :=
      (abs_sub _ _).trans ((add_le_add (h₂ U p) (h₂ V p)).trans (by norm_num))
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := C) fun p _ ↦ h₈ p)
  unfold Y
  rw [face_sum, face_sum, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  exact (abs_add_le _ _).trans (add_le_add (oscillation β hR c b σ x U V)
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)))

def buffered (D : L → Prop) (u v : L → Option G) : Prop :=
  ∀ p : Plaquette4D N, (∃ l ∈ plaqBoundary p, D l) → ∀ k ∈ plaqBoundary p, u k = v k

theorem buffered_miss (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) {D : L → Prop} {u v : L → Option G} (hp : buffered D u v)
    (hx : ∀ l, D l → ∀ j, R / 2 + 2 < torusInfDist M (x j) l.1)
    (U V : Ω) (hd : ∀ l, ¬D l → U l = V l) :
    mixed β (source β R c b σ x) u v U = mixed β (source β R c b σ x) u v V := by
  rw [face_sum, face_sum, outside_fixed D
    (fun e he ↦ (both_miss β R c b σ x e (hx e he)).2) U V hd]
  refine congrArg (_ + ·) (congrArg (β * ·) ?_)
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  unfold edgeTerm
  by_cases h : ∃ l ∈ plaqBoundary p, D l
  · have he (W : Ω) : plaquetteHolonomy4D (fill v W) p = plaquetteHolonomy4D (fill u W) p :=
      face_local _ _ _ fun l hl ↦ by rw [fill, fill, hp p h l hl]
    rw [he U, he V, sub_self, sub_self]
  have he (w : L → Option G) :
      plaquetteHolonomy4D (fill w U) p = plaquetteHolonomy4D (fill w V) p := by
    refine face_local _ _ _ fun l hl ↦ ?_
    simp only [fill, hd l (fun hl' ↦ h ⟨l,hl,hl'⟩)]
  rw [he u, he v]

/-- Uniform over both heads and signs. Observations are at the genuine
fresh-link steps, without an extra disclosure in any core. The two
exteriors may be different. The off-wall cover counts only the faces
whose change need not cancel. The physical signed improvement over
the pressure cost is a separate question. -/
theorem buffered_pass :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), R / 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 m))
      (u v : Link4D (cube4 m) → Option G) (C : Finset (Plaquette4D (cube4 m))),
      wallCover u v C →
    ∀ (T : Finset (Link4D (cube4 m))),
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → u l = none) →
      (∀ e ∈ T, buffered (BallLink e.1 d) u v) →
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) →
    ∀ (a : ℝ → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ w, Account β t (mixed β (source β R c b σ x) u v)
        u (1 / 10) T u (a t) w) →
      IntervalIntegrable a MeasureTheory.volume 0 1 →
    (∫ t in (0 : ℝ)..1, a t) ≤
      2 * (countPrice R c b σ + |β| * (C.card * 8)) *
      (1 + 3 * (T.card * (K * Real.exp (-(β * (53899 / 2500)))))) := by
  obtain ⟨d,K,hK,h⟩ := window_at_start
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R hR n c b σ x u v C hC T hf hp hx a ha hi
  let Y := mixed β (source β R c b σ x) u v
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  let p := K * Real.exp (-(β * (53899 / 2500)))
  have hq (e : Link4D (cube4 m)) (he : e ∈ T) (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      chance β Y u (goodStar e (1 / 10))ᶜ t ≤ p := by
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 e.2
    have hτ : (e.1,τ 0) = e := by simp [τ]
    have hh := h m hm hd β hβ e.1 τ u Y hc (hf e he)
      (buffered_miss β R c b σ x (hp e he) (hx e he)) t
    rw [hτ] at hh
    exact hh
  have hr := clean_pressure β hc u (mixed_range β hR c b σ x hC) (1 / 10) T
    (fun _ ↦ p) (fun _ _ ↦ mul_nonneg hK.le (Real.exp_pos _).le) hq a ha hi
  simpa only [Finset.sum_const, nsmul_eq_mul, p] using hr

/-! ## Realizing the pass under its actual normalized kernels -/

section History

variable {Z : Type} [MeasurableSpace Z]

/-- Parameterizing arbitrary previous pins by a history space. No
topology on histories of positive probability is needed. -/
def readable (h : Z → L → Option G) :=
  Measurable (fun a : Z × Ω ↦ fill (h a.1) a.2)

theorem readable_const (u : L → Option G) : readable (fun _ : Z ↦ u) :=
  (pin_field u).measurable.comp measurable_snd

omit [NeZero M] in
theorem readable_fst {h : Z → L → Option G} (hr : readable h) :
    readable (fun a : Z × G ↦ h a.1) := by
  unfold readable at *
  exact hr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

omit [NeZero M] in
theorem readable_next {h : Z → L → Option G} (hr : readable h) (e : L) :
    readable (fun a : Z × G ↦ joinPin (h a.1) e a.2) := by
  have hh := readable_fst hr
  unfold readable at *
  apply Measurable.of_eval
  intro l
  by_cases hl : l = e
  · subst l
    simp only [fill, joinPin, Function.update_self, Option.getD_some]
    exact measurable_snd.comp measurable_fst
  simp only [fill, joinPin, Function.update_of_ne hl]
  exact (measurable_pi_apply l).comp hh

theorem mass_map (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {h : Z → L → Option G} (hr : readable h) {s : Z → ℝ} (hs : Measurable s)
    {f : Z → Ω → ℝ} (hf : Measurable (fun a : Z × Ω ↦ f a.1 a.2)) :
    Measurable (fun a ↦ parent β (h a) (fun U ↦ tilt Y (s a) U * f a U)) := by
  unfold readable at hr
  have hi : Measurable (fun U : Ω ↦ wilsonBoltzmann4D χ β U) := (continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).measurable
  have hj := (hi.comp hr).mul ((((hs.comp measurable_fst).mul
    (hc.measurable.comp hr)).exp).mul (hf.comp (measurable_fst.prodMk hr)))
  exact (hj.stronglyMeasurable.integral_prod_right' (ν := π₀)).measurable

theorem part_map (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {h : Z → L → Option G} (hr : readable h) {s : Z → ℝ} (hs : Measurable s) :
    Measurable (fun a ↦ parent β (h a) (tilt Y (s a))) := by
  simpa only [mul_one] using mass_map β hc hr hs (f := fun _ _ ↦ 1) measurable_const

theorem signed_map (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {h : Z → L → Option G} (hr : readable h) {s : Z → ℝ} (hs : Measurable s)
    {B : Set Ω} (hb : MeasurableSet B) :
    Measurable (fun a ↦ signedFlag β Y u (h a) B (s a)) := by
  have hm : Continuous (fun t ↦ average β t Y u Y) :=
    continuous_iff_continuousAt.mpr fun t ↦ (mean_deriv β u hc t).continuousAt
  let f := fun a ↦ B.indicator (fun V ↦ Y V - average β (s a) Y u Y)
  have hf : Measurable (fun a : Z × Ω ↦ f a.1 a.2) := by
    have he : (fun a : Z × Ω ↦ f a.1 a.2) = (Prod.snd ⁻¹' B).indicator
        (fun a : Z × Ω ↦ Y a.2 - average β (s a.1) Y u Y) := by
      ext a
      by_cases ha : a.2 ∈ B <;> simp [f, ha]
    rw [he]
    exact ((hc.measurable.comp measurable_snd).sub
      ((hm.measurable.comp hs).comp measurable_fst)).indicator (hb.preimage measurable_snd)
  exact (mass_map β hc hr hs (f := f) hf).div (part_map β hc hr hs)

def entry (clean : Bool) (l r : ℝ) := if clean then l^2 else r^2 + 2 * l * r

def runCost (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (δ : ℝ) (clean : Bool) :
    List L → (L → Option G) → ℝ → ℝ
  | [], _, _ => 0
  | e :: es, h, t =>
    ∫ q, predictive β t Y h e q *
      (entry clean (retainedAt β t Y u h e q δ) (omitted β t Y u h e q δ) +
        runCost β Y u δ clean es (joinPin h e q) t) ∂probHaar G

theorem readable_change (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {h : Z → L → Option G} (hr : readable h) {s : Z → ℝ} (hs : Measurable s)
    (e : L) (δ : ℝ) (clean : Bool) (es : List L)
    (hi : Measurable (fun a : Z × G ↦ runCost β Y u δ clean es
      (joinPin (h a.1) e a.2) (s a.1))) :
    Measurable (fun a : Z × G ↦ predictive β (s a.1) Y (h a.1) e a.2 *
      (entry clean (retainedAt β (s a.1) Y u (h a.1) e a.2 δ)
        (omitted β (s a.1) Y u (h a.1) e a.2 δ) +
        runCost β Y u δ clean es (joinPin (h a.1) e a.2) (s a.1))) := by
  have hb : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  have hp := (part_map β hc (readable_next hr e) (hs.comp measurable_fst)).div
    (part_map β hc (readable_fst hr) (hs.comp measurable_fst))
  have hl := (signed_map β hc u (readable_next hr e) (hs.comp measurable_fst) hb).sub
    (signed_map β hc u (readable_fst hr) (hs.comp measurable_fst) hb)
  have hd := (signed_map β hc u (readable_next hr e) (hs.comp measurable_fst) hb.compl).sub
    (signed_map β hc u (readable_fst hr) (hs.comp measurable_fst) hb.compl)
  simp only [predictive, retainedAt, mass_append]
  apply hp.mul
  apply Measurable.add _ hi
  cases clean
  · exact (hd.pow_const 2).add ((measurable_const.mul hl).mul hd)
  · exact hl.pow_const 2

theorem run_measurable (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (δ : ℝ) (clean : Bool) (es : List L)
    {h : Z → L → Option G} (hr : readable h) {s : Z → ℝ} (hs : Measurable s) :
    Measurable (fun a ↦ runCost β Y u δ clean es (h a) (s a)) := by
  induction es generalizing Z with
  | nil => exact measurable_const
  | cons e es ih =>
    have h₁ := ih (readable_next hr e) (hs.comp measurable_fst)
    have h₂ := readable_change β hc u hr hs e δ clean es h₁
    exact (h₂.stronglyMeasurable.integral_prod_right' (ν := probHaar G)).measurable

theorem fixed_second {g : G → ℝ} (hg : Measurable (fun a : G × G ↦ g a.2)) :
    Measurable g := hg.comp (measurable_id.prodMk measurable_id)

end History

theorem entry_bound (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (δ : ℝ) (clean : Bool) (e : L) (q : G) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    |entry clean (retainedAt β t Y u h e q δ) (omitted β t Y u h e q δ)| ≤ 12 * H^2 := by
  let X := fun V ↦ Y V - average β t Y u Y
  have hm (k : L → Option G) (B : Set Ω) : |average β t Y k (B.indicator X)| ≤ H := by
    apply mean_bound β k (tilt_cont t hc) (fun _ ↦ Real.exp_pos _)
    intro V
    have hv : |X V| ≤ H :=
      held_center_cost β u (tilt_cont t hc) (fun _ ↦ Real.exp_pos _) hc ho V
    by_cases hV : V ∈ B
    · simpa only [Set.indicator_of_mem hV] using hv
    rw [Set.indicator_of_notMem hV, abs_zero]
    exact (abs_nonneg _).trans hv
  have hd (B : Set Ω) :
      |average β t Y (joinPin h e q) (B.indicator X) - average β t Y h (B.indicator X)| ≤ 2 * H :=
    (abs_sub _ _).trans ((add_le_add (hm _ _) (hm _ _)).trans_eq (by ring))
  let l := retainedAt β t Y u h e q δ
  let r := omitted β t Y u h e q δ
  have hl : |l| ≤ 2 * H := by
    have hh := hd (goodStar e δ)
    rw [child_average] at hh
    exact hh
  have hr : |r| ≤ 2 * H := hd (goodStar e δ)ᶜ
  change |entry clean l r| ≤ _
  have hp : 0 ≤ 2 * H := (abs_nonneg _).trans hl
  cases clean
  · change |r^2 + 2 * l * r| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, sq]
    refine (add_le_add (mul_self_le_mul_self (abs_nonneg r) hr)
      (mul_le_mul (mul_le_mul_of_nonneg_left hl zero_le_two) hr (abs_nonneg r)
        (mul_nonneg zero_le_two hp))).trans_eq ?_
    ring
  · change |l^2| ≤ _
    rw [abs_pow, sq]
    exact (mul_self_le_mul_self (abs_nonneg l) hl).trans (by nlinarith [sq_nonneg H])

def admissibleOrder (es : List L) (h : L → Option G) (T : Finset L) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, h e = none ∧ e ∈ T

omit [NeZero M] in
theorem admissibleOrder.next {es : List L} {e : L} {h : L → Option G} {T : Finset L}
    (hv :
    admissibleOrder (e :: es) h T) (q : G) : admissibleOrder es (joinPin h e q) (T.erase e) := by
  obtain ⟨hn,hm⟩ := List.nodup_cons.mp hv.1
  refine ⟨hm, fun l hl ↦ ?_⟩
  have he : l ≠ e := by rintro rfl; exact hn hl
  rw [joinPin, Function.update_of_ne he]
  have hk := hv.2 l (List.mem_cons_of_mem _ hl)
  exact ⟨hk.1,Finset.mem_erase.mpr ⟨he,hk.2⟩⟩

/-- One common link law for all recursive steps, including all prior
raw responses. Integrability here uses a finite-cutoff majorant only. -/
theorem real_run (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (δ : ℝ) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) {es : List L}
    {T : Finset L} {h : L → Option G} (hv : admissibleOrder es h T) :
    Account β t Y u δ T h (runCost β Y u δ true es h t) (runCost β Y u δ false es h t) ∧
    ∀ z, |runCost β Y u δ z es h t| ≤ es.length * (12 * H^2) := by
  induction es generalizing T h with
  | nil => exact ⟨.stop _ _, fun _ ↦ by simp [runCost]⟩
  | cons e es ih =>
    obtain ⟨he,ht⟩ := hv.2 e List.mem_cons_self
    let p := predictive β t Y h e
    let F := fun z q ↦ p q * (entry z (retainedAt β t Y u h e q δ)
      (omitted β t Y u h e q δ) + runCost β Y u δ z es (joinPin h e q) t)
    let A := ((e :: es).length : ℝ) * (12 * H^2)
    have hm (z) : Measurable (F z) := by
      let s := fun _ : G ↦ t
      have hx := readable_change β hc u (readable_const (Z := G) h)
        (show Measurable s from measurable_const) e δ z es
        (run_measurable β hc u δ z es (readable_next (readable_const h) e) measurable_const)
      exact fixed_second (g := F z) hx
    obtain ⟨cp,hp,ip⟩ := forecast β t hc h e he
    have hb (z q) : |F z q| ≤ p q * A := by
      unfold F
      rw [abs_mul, abs_of_pos (hp q)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        ((add_le_add (entry_bound β t hc u h δ z e q ho) ((ih (hv.next q)).2 z)).trans_eq ?_))
          (hp q).le
      unfold A
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    have hI : Integrable (fun q ↦ p q * A) (probHaar G) := (integrable_cont cp).mul_const _
    have hi (z) : Integrable (F z) (probHaar G) :=
      hI.mono' (hm z).aestronglyMeasurable (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact hb z q)
    refine ⟨.visit e he ht (fun q ↦ runCost β Y u δ true es (joinPin h e q) t)
      (fun q ↦ runCost β Y u δ false es (joinPin h e q) t)
      (fun q ↦ (ih (hv.next q)).1) (hi true) (hi false), ?_⟩
    intro z
    change |∫ q, F z q ∂probHaar G| ≤ A
    refine (abs_integral_le_integral_abs.trans (integral_mono (hi z).abs hI (hb z))).trans_eq ?_
    rw [integral_mul_const, show (∫ q, p q ∂probHaar G) = 1 from ip, one_mul]

theorem time_integrable (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (δ : ℝ) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {es : List L} {T : Finset L} {h : L → Option G} (hv : admissibleOrder es h T) (z : Bool) :
    IntervalIntegrable (runCost β Y u δ z es h) MeasureTheory.volume 0 1 := by
  have hm : Measurable (runCost β Y u δ z es h) :=
    run_measurable β hc u δ z es (readable_const h) measurable_id
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (measure_Ioc_lt_top.ne) (C := (es.length : ℝ) * (12 * H^2))).mono'
    hm.aestronglyMeasurable (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact (real_run β t hc u δ ho hv).2 z)

/-- The actual deterministic order with the original density. Reversing
the sign of both contributions leaves the two squares and their signed
cross term unchanged. No input bound on conditional probabilities,
integrability or the cost of switching masks is used. -/
theorem original_order :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), R / 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 m))
      (u v : Link4D (cube4 m) → Option G) (C : Finset (Plaquette4D (cube4 m))),
      wallCover u v C →
    ∀ (T : Finset (Link4D (cube4 m))),
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → u l = none) →
      (∀ e ∈ T, buffered (BallLink e.1 d) u v) →
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) →
    ∀ (es : List (Link4D (cube4 m))), admissibleOrder es u T →
    let Y := mixed β (source β R c b σ x) u v
    (∫ t in (0 : ℝ)..1, runCost β Y u (1 / 10) true es u (1-t)) ≤
      2 * (countPrice R c b σ + |β| * (C.card * 8)) *
      (1 + 3 * (T.card * (K * Real.exp (-(β * (53899 / 2500)))))) := by
  obtain ⟨d,K,hK,h⟩ := buffered_pass
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R hR n c b σ x u v C hC T hf hp hx es he Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := mixed_range β hR c b σ x hC
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  exact h m hm hd β hβ R hR n c b σ x u v C hC T hf hp hx _
    (fun t _ ↦ ⟨_, (real_run β t hc u (1 / 10) ho he).1⟩)
    (time_integrable β hc u (1 / 10) ho he true)

/-- A row is decided at h only if every filling of those raw pins
makes the same decision. The reference filling here is merely a
representative of that decision. -/
def decided (h : L → Option G) (e : L) (δ : ℝ) :=
  ∀ U, fill h U ∈ goodStar e δ ↔ fill h 1 ∈ goodStar e δ

def surrounded (h : L → Option G) (e : L) :=
  ∀ p : Plaquette4D N, e ∈ plaqBoundary p →
    ∀ l ∈ plaqBoundary p, l ≠ e → h l ≠ none

theorem surrounded.decided {h : L → Option G} {e : L} (hh : surrounded h e)
    (δ : ℝ) : decided h e δ := by
  intro U
  have he : stapleEnergy χ (fill h U) e = stapleEnergy χ (fill h 1) e := by
    funext q
    unfold stapleEnergy
    refine Finset.sum_congr rfl fun p hp ↦ congrArg χ (face_local _ _ p ?_)
    intro l hl
    by_cases hle : l = e
    · subst l
      simp
    rw [Function.update_of_ne hle, Function.update_of_ne hle]
    cases hx : h l with
    | none => exact False.elim (hh p (Finset.mem_filter.mp hp).2 l hl hle hx)
    | some z => simp [fill,hx]
  simp only [goodStar, Set.mem_ofPred_eq, star, he]

theorem known_mean (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (k : L → Option G) (s : ℝ) (B : Set Ω)
    (d : Prop) [Decidable d] (hd : ∀ U, fill k U ∈ B ↔ d) :
    average β t Y k (B.indicator (fun V ↦ Y V - s)) =
      if d then average β t Y k Y - s else 0 := by
  let w := fun U ↦ wilsonBoltzmann4D χ β (fill k U) * tilt Y t (fill k U)
  have cp : Continuous (fill k) := pin_field k
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp cp
  have hz : 0 < ∫ U, w U ∂π₀ := denominator_pos β t hc k
  have he (f : Ω → ℝ) : average β t Y k f =
      (∫ U, w U * f (fill k U) ∂π₀) / ∫ U, w U ∂π₀ := by
    simp only [average, meanAt, parent, w,  mul_assoc]
    rfl
  rw [he, he]
  by_cases hx : d
  · simp only [ite_eq_left hx, Set.indicator_of_mem ((hd _).mpr hx), mul_sub]
    erw [integral_sub (integrable_cont (cw.mul (hc.comp cp))) ((integrable_cont cw).mul_const _),
      integral_mul_const, sub_div, mul_div_cancel_left₀ _ hz.ne']
    rfl
  simp only [ite_eq_right hx, Set.indicator_of_notMem (mt (hd _).mp hx), mul_zero,
    integral_zero, zero_div]

open scoped Classical in
theorem outside_product (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (he : h e = none) (q : G) (δ : ℝ) (hd : decided h e δ) :
    retainedAt β t Y u h e q δ =
      if fill h 1 ∈ goodStar e δ
      then average β t Y (joinPin h e q) Y - average β t Y h Y else 0 := by
  let j := joinPin h e q
  let m := average β t Y u Y
  let B := goodStar e δ
  have hh (U : Ω) : fill j U = fill h (Function.update U e q) := by
    funext l
    by_cases hl : l = e
    · subst l
      simp [j,joinPin,fill,he]
    simp [j,joinPin,fill,hl]
  have hj (U) : fill j U ∈ B ↔ fill h 1 ∈ B := by rw [hh]; exact hd _
  have ha : retainedAt β t Y u h e q δ =
      average β t Y j (B.indicator (fun V ↦ Y V - m)) -
      average β t Y h (B.indicator (fun V ↦ Y V - m)) := by
    unfold j
    rw [child_average]
    rfl
  rw [ha, known_mean β t hc j m B _ hj, known_mean β t hc h m B _ hd]
  by_cases hB : fill h 1 ∈ B
  · change fill h 1 ∈ goodStar e δ at hB
    simp only [B,j,ite_eq_left hB, sub_sub_sub_cancel_right]
  change fill h 1 ∉ goodStar e δ at hB
  simp only [B,ite_eq_right hB,sub_zero]

/-- The clean term at a decided visit is payable by the unflagged
increment alone. Nothing here moves an unresolved flag through a mean. -/
theorem decided_charge (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (he : h e = none) (q : G) (δ : ℝ) (hd : decided h e δ) :
    predictive β t Y h e q * (retainedAt β t Y u h e q δ)^2 ≤
    predictive β t Y h e q * (average β t Y (joinPin h e q) Y - average β t Y h Y)^2 := by
  rw [outside_product β t hc u h e he q δ hd]
  apply mul_le_mul_of_nonneg_left _ ((forecast β t hc h e he).2.1 q).le
  split
  · exact le_rfl
  simpa using sq_nonneg (average β t Y (joinPin h e q) Y - average β t Y h Y)

omit [NeZero M] in
/-- Whole-face pinning is unavailable even for a tangential link
at a flat part of the separating wall. It is the test by complete
pinning that fails. The flag could still be constant for other reasons. -/
theorem off_wall_neighbor (z : Λ) {r : ℕ} (hr : 2 * (r + 1) < M)
    (w : Fin 3 → Fin r) (h : L → Option G)
    (free : ∀ l : L, torusInfDist M z l.1 = r + 1 → h l = none) :
    let x := slab z r (fun j ↦ (w j).val)
    torusInfDist M z x = r ∧ ¬surrounded h (x,1) := by
  intro x
  have hx : torusInfDist M z x = r := slab_dist z (by omega) w
  refine ⟨hx,?_⟩
  intro hs
  let y := shiftSite4D x 0
  have he : y = slab z (r + 1) (fun j ↦ (w j).val) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      unfold y shiftSite4D
      rw [Function.update_self]
      change (show ZMod M from z 0) + (r : ZMod M) + 1 =
        (show ZMod M from z 0) + ((r + 1 : ℕ) : ZMod M)
      rw [Nat.cast_add,Nat.cast_one,add_assoc]
    | succ i =>
      rw [show y i.succ = x i.succ from Function.update_of_ne (Fin.succ_ne_zero i) _ _]; rfl
  have hy : torusInfDist M z y = r + 1 := by
    rw [he]
    exact slab_dist z hr (fun j ↦ (w j).castSucc)
  let p : Plaquette4D N := (x, ⟨(0,1),by decide⟩)
  have hn : (y, (1 : Fin 4)) ≠ (x,1) := by
    intro hh
    have hh' : y = x := congrArg Prod.fst hh
    rw [hh',hx] at hy
    omega
  exact hs p (by simp [p, plaqBoundary]) (y,1)
    (by simp [y,p,plaqBoundary]) hn (free _ hy)

/-! ## A predictable coefficient and the actual cost of an inside flag -/

theorem mask_tangent (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (hf : Continuous f) (h : L → Option G) {B : Set Ω} (hb : MeasurableSet B)
    (k r : ℝ) :
    2 * r * k * average β t Y h (B.indicator f) ≤
      k^2 * average β t Y h (B.indicator (fun U ↦ f U ^ 2)) +
      r^2 * chance β Y h B t := by
  let P := fill h
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt Y t (P U)
  have hp : Continuous P := pin_field h
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp hp
  have hg := hf.comp hp
  have hz := denominator_pos β t hc h
  unfold chance
  simp only [on_mask β t Y h hb, ← mul_div_assoc, ← add_div, mul_one]
  apply div_le_div_of_nonneg_right _ hz.le
  erw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_cont (hw.mul (hg.pow 2))).const_mul _)
      ((integrable_cont hw).const_mul _)]
  refine integral_mono ((integrable_cont (hw.mul hg)).const_mul _)
    (((integrable_cont (hw.mul (hg.pow 2))).const_mul _).add
      ((integrable_cont hw).const_mul _)) fun U ↦ ?_
  have hw₀ : 0 ≤ w U := mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le
  change 2 * r * k * (w U * f (P U)) ≤ k^2 * (w U * f (P U)^2) + r^2 * w U
  linarith only [mul_nonneg hw₀ (sq_nonneg (k * f (P U) - r))]

theorem chance_partition (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (h : L → Option G) {B : Set Ω} (hb : MeasurableSet B) :
    chance β Y h B t + chance β Y h Bᶜ t = 1 := by
  let w := fun U ↦ wilsonBoltzmann4D χ β (fill h U) * tilt Y t (fill h U)
  have hp : Continuous (fill h) := pin_field h
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp hp
  unfold chance
  rw [on_mask β t Y h hb, on_mask β t Y h hb.compl, Set.preimage_compl, ← add_div]
  simp only [mul_one]
  rw [integral_add_compl (hb.preimage hp.measurable) (integrable_cont hw)]
  exact div_self (denominator_pos β t hc h).ne'

def remainder (β t : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (B : Set Ω) (p : ℝ) :=
  (1-p) * signedFlag β Y u h B t - p * signedFlag β Y u h Bᶜ t

def switchPrice (β t : ℝ) (Y : Ω → ℝ) (u h : L → Option G) (B : Set Ω) (p : ℝ) :=
  let sqX := fun V ↦ (Y V - average β t Y u Y)^2
  (1-p)^2 * average β t Y h (B.indicator sqX) +
    p^2 * average β t Y h (Bᶜ.indicator sqX)

theorem remainder_bound (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) (p : ℝ) :
    remainder β t Y u h B p ^ 2 ≤ switchPrice β t Y u h B p := by
  let X := fun V ↦ Y V - average β t Y u Y
  let r := remainder β t Y u h B p
  have cx : Continuous X := hc.sub continuous_const
  have h₁ := mask_tangent β t hc cx h hb (1-p) r
  have h₂ := mask_tangent β t hc cx h hb.compl (-p) r
  have h₃ := congrArg (fun a : ℝ ↦ a * r^2) (chance_partition β t hc h hb)
  unfold r remainder signedFlag at h₁ h₂ h₃
  unfold remainder signedFlag switchPrice
  unfold X at h₁ h₂
  linarith only [h₁,h₂,h₃]

theorem price_uncertainty (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H) :
    let p := chance β Y h B t
    switchPrice β t Y u h B p ≤ H^2 * p * (1-p) := by
  intro p
  let X := fun V ↦ Y V - average β t Y u Y
  have cp : Continuous (fill h) := pin_field h
  let w := fun U ↦ wilsonBoltzmann4D χ β (fill h U) * tilt Y t (fill h U)
  have hw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp cp
  have cx : Continuous X := hc.sub continuous_const
  have hi {A : Set Ω} (ha : MeasurableSet A) :
      average β t Y h (A.indicator (fun V ↦ X V ^ 2)) ≤ H^2 * chance β Y h A t := by
    unfold chance
    rw [on_mask β t Y h ha, on_mask β t Y h ha, ← mul_div_assoc, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ (denominator_pos β t hc h).le
    simp only [mul_one]
    refine integral_mono (integrable_cont (hw.mul ((cx.comp cp).pow 2)))
      ((integrable_cont hw).const_mul _) fun U ↦ ?_
    rw [mul_comm (H^2)]
    have hu : |X (fill h U)| ≤ H :=
      held_center_cost β u (tilt_cont t hc) (fun _ ↦ Real.exp_pos _) hc ho _
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hu.trans (le_abs_self _)))
      (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hi hb) (sq_nonneg (1-p)))
    (mul_le_mul_of_nonneg_left (hi hb.compl) (sq_nonneg p))).trans_eq ?_
  have h₁ : chance β Y h Bᶜ t = 1 - p := by
    unfold p
    linarith only [chance_partition β t hc h hb]
  rw [h₁]
  unfold p
  ring

theorem switch_split (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (q : G) (δ p : ℝ) :
    let B := goodStar e δ
    let j := joinPin h e q
    retainedAt β t Y u h e q δ =
      p * (average β t Y j Y - average β t Y h Y) +
        (remainder β t Y u j B p - remainder β t Y u h B p) := by
  intro B j
  have h₁ : retainedAt β t Y u h e q δ =
      signedFlag β Y u j B t - signedFlag β Y u h B t := by
    unfold j signedFlag
    rw [child_average]
    rfl
  have h₂ : omitted β t Y u h e q δ =
      signedFlag β Y u j Bᶜ t - signedFlag β Y u h Bᶜ t := rfl
  have h₃ : retainedAt β t Y u h e q δ + omitted β t Y u h e q δ =
      average β t Y j Y - average β t Y h Y := together β t hc u h e q δ
  rw [← h₃,h₁,h₂]
  unfold remainder
  ring

/-- Transfer an estimate uniform under positive changes of weight to
a nonnegative continuous test, including a test with zero integral.
The changed numerator and denominator are both evaluated before
letting the extra constant go to zero. -/
theorem weighted_mask (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (hf : Continuous f) (hn : ∀ U, 0 ≤ f U) (h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ a : ℝ, 0 < a →
      chance β (fun V ↦ t * Y V + Real.log (f V + a)) h B 1 ≤ p) :
    average β t Y h (B.indicator f) ≤ p * average β t Y h f := by
  let P := fill h
  let w := fun U ↦ wilsonBoltzmann4D χ β (P U) * tilt Y t (P U)
  have cp : Continuous P := pin_field h
  have cw : Continuous w := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).comp cp
  have hw (U) : 0 ≤ w U := mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le
  let Z := ∫ U, w U ∂π₀
  let D := P ⁻¹' B
  let x := ∫ U in D, w U * f (P U) ∂π₀
  let y := ∫ U, w U * f (P U) ∂π₀
  have hz : 0 < Z := denominator_pos β t hc h
  have hxy : x ≤ p * y := by
    by_contra! hgt
    let a := (x-p * y) / (p * Z + 1)
    have hd : 0 < p * Z + 1 := by positivity
    have ha : 0 < a := div_pos (sub_pos.mpr hgt) hd
    let Y' := fun V ↦ t * Y V + Real.log (f V + a)
    have hv (V) : 0 < f V + a := add_pos_of_nonneg_of_pos (hn V) ha
    have cy : Continuous Y' := (continuous_const.mul hc).add
      ((hf.add continuous_const).log fun V ↦ (hv V).ne')
    have ht (V) : tilt Y' 1 V = tilt Y t V * (f V + a) := by
      unfold tilt Y'
      rw [one_mul, Real.exp_add, Real.exp_log (hv V)]
    have hi (A : Set Ω) :
        (∫ U in A, wilsonBoltzmann4D χ β (P U) * tilt Y' 1 (P U) ∂π₀) =
        (∫ U in A, w U * f (P U) ∂π₀) + (∫ U in A, w U ∂π₀) * a := by
      have he (U) : wilsonBoltzmann4D χ β (P U) * tilt Y' 1 (P U) =
          w U * f (P U) + w U * a := by
        rw [ht]
        unfold w
        ring
      simp_rw [he]
      erw [integral_add (integrable_cont (cw.mul (hf.comp cp)))
        ((integrable_cont cw).mul_const _), integral_mul_const]
      rfl
    have h₁ : average β 1 Y' h (B.indicator (fun _ ↦ 1)) ≤ p := hs a ha
    rw [on_mask β 1 Y' h hb, div_le_iff₀ (denominator_pos β 1 cy h)] at h₁
    simp only [mul_one] at h₁
    have h₂ := hi Set.univ
    simp only [Measure.restrict_univ] at h₂
    change parent β h (tilt Y' 1) = y + Z * a at h₂
    rw [h₂, hi D] at h₁
    change x + (∫ U in D, w U ∂π₀) * a ≤ p * (y + Z * a) at h₁
    have h₃ : a * (p * Z + 1) = x-p * y := div_mul_cancel₀ _ hd.ne'
    have h₄ : 0 ≤ (∫ U in D, w U ∂π₀) * a := mul_nonneg (integral_nonneg hw) ha.le
    linarith only [h₁,h₃,h₄,ha]
  have he : average β t Y h f = y / Z := by
    simp only [y,Z,average,meanAt,parent,w,P,mul_assoc]
    rfl
  rw [on_mask β t Y h hb, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hxy hz.le

/-- Every exterior of the window gets its own normalized law.
The extra weight may depend on the entire outside, including the
score and the first center. Only free-window oscillation matters. -/
theorem weighted_window :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (e : Link4D (cube4 m))
      (h : Link4D (cube4 m) → Option G)
      (Y f : (Link4D (cube4 m) → G) → ℝ),
    Continuous Y → Continuous f → (∀ U, 0 ≤ f U) →
    (∀ l, BallLink e.1 d l → h l = none) →
    (∀ U V, (∀ l, ¬BallLink e.1 d l → U l = V l) → Y U = Y V ∧ f U = f V) →
    ∀ t : ℝ, average β t Y h ((goodStar e (1 / 10))ᶜ.indicator f) ≤
      C * Real.exp (-(β * (53899 / 2500))) * average β t Y h f := by
  obtain ⟨d,C,hC,hh⟩ := window_at_start
  refine ⟨d,C,hC,?_⟩
  intro m _ hm hd β hβ e h Y f hc hf hn hu hy t
  have hb : MeasurableSet (goodStar e (1 / 10))ᶜ :=
    (measurableSet_lt measurable_const (star_cont e).measurable).compl
  apply weighted_mask β t hc hf hn h hb (mul_nonneg hC.le (Real.exp_pos _).le)
  intro a ha
  let Y' := fun V ↦ t * Y V + Real.log (f V + a)
  have cy : Continuous Y' := (continuous_const.mul hc).add
    ((hf.add continuous_const).log fun V ↦ (add_pos_of_nonneg_of_pos (hn V) ha).ne')
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 e.2
  have hτ : (e.1, τ 0) = e := by simp [τ]
  have hi := hh m hm hd β hβ e.1 τ h Y' cy hu (fun U V hw ↦ by
    obtain ⟨h₁,h₂⟩ := hy U V hw
    unfold Y'
    rw [h₁,h₂]) 1
  rw [hτ] at hi
  exact hi

/-- If both the probability and the squared-score weighted price
are at most ε times their respective totals, the uncertainty bill
is at most ε times the *actual* second moment. -/
theorem rare_switch (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    {B : Set Ω} (hb : MeasurableSet B) {ε : ℝ}
    (hq : chance β Y h Bᶜ t ≤ ε)
    (hd : average β t Y h (Bᶜ.indicator fun V ↦ (Y V - average β t Y u Y) ^ 2) ≤
      ε * average β t Y h (fun V ↦ (Y V - average β t Y u Y) ^ 2)) :
    switchPrice β t Y u h B (chance β Y h B t) ≤
      ε * average β t Y h (fun V ↦ (Y V - average β t Y u Y)^2) := by
  let f := fun V ↦ (Y V - average β t Y u Y)^2
  have cf : Continuous f := (hc.sub continuous_const).pow _
  let p := chance β Y h B t
  let q := chance β Y h Bᶜ t
  let a := average β t Y h (B.indicator f)
  let b := average β t Y h (Bᶜ.indicator f)
  have h₁ : a + b = average β t Y h f := by
    have hp : Continuous (fill h) := pin_field h
    have hw := (((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul (tilt_cont t hc)).mul cf).comp hp
    unfold a b
    erw [on_mask β t Y h hb, on_mask β t Y h hb.compl, Set.preimage_compl, ← add_div,
      integral_add_compl (hb.preimage hp.measurable) (integrable_cont hw)]
    simp only [average, meanAt, parent, mul_assoc]
    rfl
  have hn (A : Set Ω) (hm : MeasurableSet A) (g : Ω → ℝ) (hg : ∀ V, 0 ≤ g V) :
      0 ≤ average β t Y h (A.indicator g) := by
    rw [on_mask β t Y h hm]
    exact div_nonneg (integral_nonneg fun _ ↦ mul_nonneg
      (mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le (Real.exp_pos _).le) (hg _))
      (denominator_pos β t hc h).le
  have hp : 0 ≤ p := hn B hb _ (fun _ ↦ zero_le_one)
  have hq₀ : 0 ≤ q := hn _ hb.compl _ (fun _ ↦ zero_le_one)
  have ha : 0 ≤ a := hn B hb f (fun _ ↦ sq_nonneg _)
  have hb' : 0 ≤ b := hn _ hb.compl f (fun _ ↦ sq_nonneg _)
  have hpq : p + q = 1 := chance_partition β t hc h hb
  change b ≤ ε * average β t Y h f at hd
  rw [← h₁] at hd
  change (1-p)^2 * a + p^2 * b ≤ ε * average β t Y h f
  rw [← h₁, show 1-p = q by linarith only [hpq]]
  have hq₁ : q * (a + b) ≤ ε * (a + b) := mul_le_mul_of_nonneg_right hq (add_nonneg ha hb')
  calc
    _ ≤ q * (q * (a + b)) + p * b := by
      have he : p * p + p * q = p := by rw [← mul_add, hpq, mul_one]
      linarith only [congrArg (fun v : ℝ ↦ v * b) he,
        mul_nonneg (sq_nonneg q) hb', mul_nonneg (mul_nonneg hp hq₀) hb']
    _ ≤ q * (ε*(a + b)) + p * (ε*(a + b)) :=
      add_le_add (mul_le_mul_of_nonneg_left hq₁ hq₀) (mul_le_mul_of_nonneg_left hd hp)
    _ = _ := by rw [← add_mul, add_comm q p, hpq, one_mul]

theorem source_debit :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v h : Link4D (cube4 m) → Option G)
      (e : Link4D (cube4 m)),
      (∀ l, BallLink e.1 d l → h l = none) →
      buffered (BallLink e.1 d) u v →
      (∀ l, BallLink e.1 d l → ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) →
    ∀ t : ℝ,
      let Y := mixed β (source β R c b σ x) u v
      let B := goodStar e (1 / 10)
      let ε := K * Real.exp (-(β * (53899 / 2500)))
      let cost := ε * average β t Y h (fun V ↦ (Y V - average β t Y u Y)^2)
      debit β t Y u (1 / 10) h e ≤ cost ∧
      switchPrice β t Y u h B (chance β Y h B t) ≤ cost := by
  obtain ⟨d,K,hK,h⟩ := weighted_window
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R n c b σ x u v k e hf hp hx t Y B ε cost
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hy := buffered_miss β R c b σ x hp hx
  have hb : MeasurableSet B := measurableSet_lt measurable_const (star_cont e).measurable
  have hw := h m hm hd β hβ e k Y _ hc ((hc.sub (continuous_const
    (y := average β t Y u Y))).pow 2) (fun _ ↦ sq_nonneg _) hf
      (fun U V hh ↦ ⟨hy U V hh, congrArg (fun z ↦ (z - average β t Y u Y)^2) (hy U V hh)⟩) t
  have h₁ := h m hm hd β hβ e k Y (fun _ ↦ 1) hc continuous_const
    (fun _ ↦ zero_le_one) hf (fun U V hh ↦ ⟨hy U V hh, rfl⟩) t
  have he : average β t Y k (fun _ ↦ 1) = 1 := by
    unfold average meanAt
    simp only [mul_one]
    exact div_self (denominator_pos β t hc k).ne'
  rw [he, mul_one] at h₁
  exact ⟨hw, rare_switch β t hc u k hb h₁ hw⟩

/-- An arbitrary real coefficient fixed before the draw is permitted.
The subtracted square is at the actual parent. -/
theorem switch_step (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (he : h e = none) (q₀ : ℝ) (δ : ℝ) :
    let B := goodStar e δ
    let D := fun q ↦ average β t Y (joinPin h e q) Y - average β t Y h Y
    let r := fun q ↦ retainedAt β t Y u h e q δ - q₀ * D q
    let p := predictive β t Y h e
    Integrable (fun q ↦ p q * r q ^ 2) (probHaar G) ∧
      (∫ q, p q * r q ^ 2 ∂probHaar G) + (remainder β t Y u h B q₀)^2 ≤
        switchPrice β t Y u h B q₀ := by
  intro B D r p
  let j := joinPin h e
  let m := remainder β t Y u h B q₀
  let X := fun V ↦ Y V - average β t Y u Y
  have cx : Continuous X := hc.sub continuous_const
  have hb : MeasurableSet B := measurableSet_lt measurable_const (star_cont e).measurable
  let P := fun q ↦ p q * switchPrice β t Y u (j q) B q₀
  let A := fun q ↦ p q * remainder β t Y u (j q) B q₀
  obtain ⟨cp,hp,ep⟩ := forecast β t hc h e he
  have hi : Integrable p (probHaar G) := integrable_cont cp
  have h₁ : Integrable A (probHaar G) ∧ (∫ q, A q ∂probHaar G) = m := by
    obtain ⟨ha,ea⟩ := mask_step β t hc h e he cx hb
    obtain ⟨hd,ed⟩ := mask_step β t hc h e he cx hb.compl
    have eq : A = fun q ↦ (1-q₀) * (p q * signedFlag β Y u (j q) B t) -
        q₀ * (p q * signedFlag β Y u (j q) Bᶜ t) := by
      funext q
      unfold A remainder
      ring
    rw [eq]
    refine ⟨(ha.const_mul _).sub (hd.const_mul _), ?_⟩
    erw [integral_sub (ha.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul]
    rw [ea,ed]
    rfl
  have h₂ : Integrable P (probHaar G) ∧
      (∫ q, P q ∂probHaar G) = switchPrice β t Y u h B q₀ := by
    obtain ⟨ha,ea⟩ := mask_step β t hc h e he (cx.pow 2) hb
    obtain ⟨hd,ed⟩ := mask_step β t hc h e he (cx.pow 2) hb.compl
    let f := fun V ↦ X V ^ 2
    have eq : P = fun q ↦ (1-q₀)^2 * (p q * average β t Y (j q) (B.indicator f)) +
        q₀^2 * (p q * average β t Y (j q) (Bᶜ.indicator f)) := by
      funext q
      unfold P switchPrice f X
      ring
    rw [eq]
    refine ⟨(ha.const_mul _).add (hd.const_mul _), ?_⟩
    erw [integral_add (ha.const_mul _) (hd.const_mul _), integral_const_mul, integral_const_mul]
    rw [ea, ed]
    rfl
  let V := fun q ↦ P q - (2 * m) * A q + m^2 * p q
  have h₃ : Integrable V (probHaar G) :=
    (h₂.1.sub (h₁.1.const_mul _)).add (hi.const_mul _)
  have h₄ (q) : p q * (r q)^2 ≤ V q := by
    have hh : r q = remainder β t Y u (j q) B q₀ - m :=
      sub_eq_of_eq_add' (switch_split β t hc u h e q δ q₀)
    rw [hh]
    have hj : 0 < p q := hp q
    unfold V P A
    linarith only [mul_le_mul_of_nonneg_left (remainder_bound β t hc u (j q) hb q₀) hj.le]
  have h₅ : Integrable (fun q ↦ p q * (r q)^2) (probHaar G) := by
    have hg : Measurable (fun q ↦ p q * (r q)^2) := by
      have hr : readable (fun q : G ↦ j q) := by
        unfold readable
        have eq : (fun a : G × Ω ↦ fill (j a.1) a.2) = fun a ↦ pin h e a.1 a.2 :=
          funext fun a ↦ pin_append h e a.1 a.2
        rw [eq]
        exact (pin_joint h e).measurable
      have ha := signed_map β hc u hr (show Measurable (fun _ : G ↦ t) from measurable_const) hb
      have hd := signed_map β hc u hr
        (show Measurable (fun _ : G ↦ t) from measurable_const) hb.compl
      have hh : r = fun q ↦ remainder β t Y u (j q) B q₀ - m := funext fun q ↦
        sub_eq_of_eq_add' (switch_split β t hc u h e q δ q₀)
      rw [hh]
      exact cp.measurable.mul ((((measurable_const.mul ha).sub
        (measurable_const.mul hd)).sub measurable_const).pow_const 2)
    refine h₃.mono' hg.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp q).le (sq_nonneg _))]
    exact h₄ q
  refine ⟨h₅, (add_le_add (integral_mono h₅ h₃ h₄) le_rfl).trans_eq ?_⟩
  unfold V
  erw [integral_add (h₂.1.sub (h₁.1.const_mul _)) (hi.const_mul _),
    integral_sub h₂.1 (h₁.1.const_mul _), integral_const_mul, integral_const_mul, h₁.2, h₂.2,
    show (∫ q, p q ∂probHaar G) = 1 from ep]
  unfold m
  ring

/-- The fixed-time price relative to the starting variance.
Only the starting record needs free windows. -/
theorem original_charge :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), R / 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 m))
      (u v : Link4D (cube4 m) → Option G) (C : Finset (Plaquette4D (cube4 m))),
      wallCover u v C →
    ∀ (T : Finset (Link4D (cube4 m))),
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → u l = none) →
      (∀ e ∈ T, buffered (BallLink e.1 d) u v) →
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) →
    ∀ (es : List (Link4D (cube4 m))), admissibleOrder es u T →
    ∀ t : ℝ,
    let Y := mixed β (source β R c b σ x) u v
    let κ := (1 + Real.sqrt (((T.card : ℝ) + 1) * (K * Real.exp (-(β * (53899 / 2500))))))^2
    runCost β Y u (1 / 10) true es u (1-t) ≤ κ * remaining β (1-t) Y u ∧
    (∫ s in (0 : ℝ)..1, runCost β Y u (1 / 10) true es u (1-s)) ≤
      κ * (countPrice R c b σ + |β| * (C.card * 8)) := by
  obtain ⟨d,K,hK,h⟩ := source_debit
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R hR n c b σ x u v C hC T hf hp hx es he t Y κ
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := mixed_range β hR c b σ x hC
  let ε := K * Real.exp (-(β * (53899 / 2500)))
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hs (s : ℝ) : runCost β Y u (1 / 10) true es u s ≤ κ * remaining β s Y u := by
    have hz : average β s Y u (fun V ↦ (Y V - average β s Y u Y)^2) =
        remaining β s Y u := by
      rw [residual_square β s hc, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hh (e) (h₁ : e ∈ T) :
        debit β s Y u (1 / 10) u e ≤ ε * remaining β s Y u := by
      rw [← hz]
      exact (h m hm hd β hβ R n c b σ x u v u e (hf e h₁) (hp e h₁) (hx e h₁) s).1
    have hε : 0 < ε := mul_pos hK (Real.exp_pos _)
    let r := Real.sqrt (((T.card : ℝ) + 1) * ε)
    have hr : 0 < r := by unfold r; positivity
    apply Account.relative hc (real_run β s hc u (1 / 10) ho he).1 hr
    refine (Finset.sum_le_sum hh).trans ?_
    unfold r
    rw [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le)
      (remaining_nonneg β s hc u)
  refine ⟨hs _, ?_⟩
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hi := time_integrable β hc u (1 / 10) ho he true
  have hj := (remaining_cont β hc u).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  refine (intervalIntegral.integral_mono_on zero_le_one hi (hj.const_mul κ)
    (fun s _ ↦ hs s)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (held_pressure β hc u ho) hκ

/-! ## Exact price of the uniform row comparison -/

open Aperanton.Su2OneLinkSharpRow4D (haar_integral_comp)
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_negOne_mul charPlaq_one)
open Aperanton.SchurOneLinkRow4D (card_filter_plaqBoundary)

def realStar (β : ℝ) (U : Ω) (e : L) (q : G) :=
  Real.exp (β * stapleEnergy χ U e q) /
    ∫ g, Real.exp (β * stapleEnergy χ U e g) ∂probHaar G

def peakZ (a : ℝ) := ∫ g : G, Real.exp (a * χ g) ∂probHaar G

theorem peak_cont (a : ℝ) : Continuous (fun g : G ↦ Real.exp (a * χ g)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G su2FundRep))

theorem peak_pos (a : ℝ) : 0 < peakZ a :=
  integral_pos_cont (peak_cont a) (fun _ ↦ Real.exp_pos _)

theorem realStar_pin (β : ℝ) (H : Ω → ℝ) (h : L → Option G) (e : L)
    (hx : Misses e H) (U : Ω) (q : G) :
    child β H h e q U / (∫ g, child β H h e g U ∂probHaar G) =
      realStar β (pin h e 1 U) e q := by
  let V := pin h e 1 U
  let k := β * (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∉ plaqBoundary p),
      χ (plaquetteHolonomy4D V p)) + H V
  have ha (g) : child β H h e g U =
      Real.exp k * Real.exp (β * stapleEnergy χ V e g) := by
    unfold child logWeight
    rw [fixed h hx g U,pin_one h e g U,plaqSum_update_eq,← Real.exp_add]
    congr 1
    unfold k V
    ring
  rw [ha, show (fun g ↦ child β H h e g U) = _ from funext ha, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos k).ne']
  rfl

theorem star_density (β : ℝ) {U : Ω} {e : L} {r : ℝ} {v : G}
    (he : ∀ g, stapleEnergy χ U e g = r * χ (v * g)) (q : G) :
    realStar β U e q = Real.exp (β*r * χ (v * q)) / peakZ (β*r) := by
  have hi : (∫ g, Real.exp (β * stapleEnergy χ U e g) ∂probHaar G) = peakZ (β*r) := by
    simp only [he, ← mul_assoc]
    exact haar_integral_comp (φ := fun g : G ↦ v * g) (continuous_const_mul v)
      (probHaar_mul_left G v) (peak_cont (β*r))
  rw [realStar,hi,he,← mul_assoc]

/-- Compare both normalizers by moving each side's own extreme
value into its integral. No independent partition loss is paid. -/
theorem row_bounds (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (U : Ω) (e : L) (q : G) :
    Real.exp (-12*β) / peakZ (6*β) ≤ realStar β U e q ∧
    realStar β U e q ≤ Real.exp (12*β) / peakZ (6*β) := by
  obtain ⟨r,v,hr,h₆,_,he⟩ := star_value hM e U
  rw [star_density β he]
  have ha : 0 ≤ β*r := mul_nonneg hb hr
  have hh : β*r ≤ 6*β := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h₆ hb
  have hx := abs_le.mp (su2_abs_charPlaq_le_two (v * q))
  constructor
  · rw [div_le_div_iff₀ (peak_pos _) (peak_pos _)]
    unfold peakZ
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((integrable_cont (peak_cont _)).const_mul _)
      ((integrable_cont (peak_cont _)).const_mul _) fun g ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hx.1 ha, mul_nonneg (sub_nonneg.mpr hh)
      (sub_nonneg.mpr (abs_le.mp (su2_abs_charPlaq_le_two g)).1)]
  rw [div_le_div_iff₀ (peak_pos _) (peak_pos _)]
  unfold peakZ
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_cont (peak_cont _)).const_mul _)
    ((integrable_cont (peak_cont _)).const_mul _) fun g ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hx.2 ha, mul_nonneg (sub_nonneg.mpr hh)
    (sub_nonneg.mpr (abs_le.mp (su2_abs_charPlaq_le_two g)).2)]

theorem realStar_ratio (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (U V : Ω) (e : L) (q z : G) :
    realStar β U e q ≤ Real.exp (24*β) * realStar β V e z := by
  refine (row_bounds hM hb U e q).2.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (row_bounds hM hb V e z).1 (Real.exp_pos _).le))
  rw [← mul_div_assoc, ← Real.exp_add, show 24*β + -12*β = 12*β by ring]

theorem star_covariant (β : ℝ) (U : Ω) (e : L) (q : G) (g : Λ → G)
    (hg : g (shiftSite4D e.1 e.2) = 1) :
    realStar β (gaugeTransform4D g U) e (g e.1 * q) = realStar β U e q := by
  have hk (v) : stapleEnergy χ (gaugeTransform4D g U) e (g e.1 * v) =
      stapleEnergy χ U e v := by
    rw [show g e.1 * v = acts g e v by simp [acts,hg]]
    unfold stapleEnergy
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [transport,plaquetteHolonomy4D_gaugeTransform,charPlaq_conj]
  let F := fun z ↦ Real.exp (β * stapleEnergy χ (gaugeTransform4D g U) e z)
  have hf : Continuous F := by
    unfold F stapleEnergy
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ (continuous_charPlaq G su2FundRep).comp
        ((continuous_plaquetteHolonomy4D G p).comp (by
          exact (continuous_const (y := gaugeTransform4D g U)).update e continuous_id))))
  have hid := haar_integral_comp (φ := fun z : G ↦ g e.1 * z)
    (continuous_const_mul _) (probHaar_mul_left G _) hf
  simp only [F,hk] at hid
  rw [realStar, realStar,hk,hid]

/-- Even at one fixed proposed q, moving the latent environment over
the two indicated flat fields attains the full ratio. The gauge here
is on unrestricted fields. No later raw pin is moved. -/
theorem sharp_ratio (hM : 2 ≤ M) (β : ℝ) (e : L) (q : G) :
    ∃ U V : Ω, realStar β U e q = Real.exp (24*β) * realStar β V e q ∧
      0 < realStar β V e q := by
  obtain ⟨r,v,hr,h₆,_,he⟩ := star_value hM e 1
  have hf : stapleEnergy χ (1 : Ω) e 1 = 12 := by
    have hj : Function.update (1 : Ω) e (1 : G) = 1 := by
      funext l
      by_cases hl : l = e <;> simp [hl]
    rw [stapleEnergy, hj]
    simp only [plaquetteHolonomy4D,Pi.one_apply,inv_one,mul_one,charPlaq_one,
      Finset.sum_const,card_filter_plaqBoundary (fun a ↦ show 2 ≤ cube4 M a from hM),
      nsmul_eq_mul]
    norm_num
  have hr' : r = 6 := by
    rw [he] at hf
    linarith only [hf,h₆,mul_le_mul_of_nonneg_left
      (abs_le.mp (su2_abs_charPlaq_le_two (v * 1))).2 hr]
  subst r
  let g := fun z : G ↦ fun x : Λ ↦ if x = e.1 then q * z⁻¹ else 1
  let W := fun z ↦ gaugeTransform4D (g z) (1 : Ω)
  have hm (z) : realStar β (W z) e q =
      Real.exp (β*6 * χ (v * z)) / peakZ (β*6) := by
    have hne := Psychrotes.shiftSite4D_ne_self e.1 e.2 hM
    have hh := star_covariant β (1 : Ω) e z (g z) (by simp [g,hne])
    rw [show g z e.1 * z = q by simp [g],star_density β he] at hh
    exact hh
  refine ⟨W v⁻¹,W (v⁻¹ * su2NegOne),?_,?_⟩
  · have hn := charPlaq_negOne_mul 1
    rw [mul_one,charPlaq_one] at hn
    rw [hm,hm,mul_inv_cancel,mul_inv_cancel_left,charPlaq_one,hn,← mul_div_assoc,
      ← Real.exp_add,show 24*β + β*6 * (-2) = β*6 * 2 by ring]
  rw [hm]
  exact div_pos (Real.exp_pos _) (peak_pos _)

theorem price_growth {β : ℝ} (hb : 0 ≤ β) :
    1 ≤ Real.exp (24*β) * Real.exp (-(β*(53899 / 2500))) := by
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith

/-! ## The full centered force cannot be a strip divergence -/

open Aperanton.ClayCompleteJaffeWittenTarget4D (orientedPlaqHolonomy4D)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear)
open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_eq_su2DiagI_sq)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (torusInfDist_le_of_mem_coreBoxAt)

def pulse (b : Bool) (x : Λ) : Ω :=
  fun l ↦ if l.1 = x ∧ (l.2 = 1 ∨ (b = true ∧ l.2 = 2)) then LatticeGaugeModel4D.su2DiagI else 1

omit [NeZero M] in
theorem pulse_time (b : Bool) (x y : Λ) : pulse b x (y,0) = 1 := by
  simp [pulse]

omit [NeZero M] in
theorem pulse_far (b : Bool) {x y : Λ} (hy : y 0 ≠ x 0) (k l : Fin 4)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    orientedPlaqHolonomy4D (pulse b x) y k l = 1 := by
  have hh : y ≠ x := fun h ↦ hy (congrFun h 0)
  have hne (i : Fin 4) (hi : i ≠ 0) : shiftSite4D y i ≠ x := by
    intro h
    apply hy
    simpa only [shiftSite4D, Function.update_of_ne (Ne.symm hi)] using congrFun h 0
  simp [orientedPlaqHolonomy4D, pulse, hh, hne k hk, hne l hl]

omit [NeZero M] in
theorem magnetic_pulse (hM : 2 ≤ M) (b : Bool) (x : Λ) :
    orientedPlaqHolonomy4D (pulse b x) x (if b then 2 else 1) (if b then 3 else 2) =
      LatticeGaugeModel4D.su2DiagI := by
  have hn (j) := Psychrotes.shiftSite4D_ne_self x j hM
  cases b <;> simp [orientedPlaqHolonomy4D,pulse,hn]

omit [NeZero M] in
theorem pulse_read (hM : 2 ≤ M) (b : Bool) (x y : Λ) :
    electricMagnetic b y (pulse b x) =
      if y = x ∨ shiftSite4D y 0 = x then 8 else 0 := by
  let k : Fin 4 := if b then 2 else 1
  let l : Fin 4 := if b then 3 else 2
  have hk : k ≠ 0 := by cases b <;> decide
  have hl : l ≠ 0 := by cases b <;> decide
  have hn (z : Λ) : shiftSite4D z 0 ≠ z := Psychrotes.shiftSite4D_ne_self z 0 hM
  have ht (z : Λ) : shiftSite4D z 0 0 ≠ z 0 := by
    intro h
    refine hn z ?_
    funext i
    by_cases hi : i = 0
    · subst i; exact h
    simp [shiftSite4D,hi]
  have h₂ : χ (LatticeGaugeModel4D.su2DiagI * LatticeGaugeModel4D.su2DiagI) = -2 := by
    have hg := charPlaq_negOne_mul 1
    rw [mul_one,charPlaq_one,su2NegOne_eq_su2DiagI_sq,sq] at hg
    exact hg
  have h₀ (A : G) : curvBilinear χ A 1 = 0 := by
    rw [curvBilinear,mul_one,mul_one,charPlaq_inv,sub_self]
  have h₁ (A : G) : curvBilinear χ 1 A = 0 := by simp [curvBilinear]
  have h₃ (z : Λ) : pulse b x (z,1) = if z = x then LatticeGaugeModel4D.su2DiagI else 1 := by
    simp [pulse]
  change WilsonContactHead.raw k l y (pulse b x) = _
  rw [WilsonContactHead.raw_eq]
  simp only [icnrParTransSpatialPlaq, pulse_time, one_mul, inv_one, mul_one]
  have he : orientedPlaqHolonomy4D (pulse b x) y 0 1 =
      (if shiftSite4D y 0 = x then LatticeGaugeModel4D.su2DiagI else 1)
        * (if y = x then LatticeGaugeModel4D.su2DiagI else 1)⁻¹ := by
    simp [orientedPlaqHolonomy4D,pulse_time,h₃]
  rw [he]
  unfold SU2StapledNormalizer4D.chi
  by_cases ha : y = x
  · subst y
    have hw : orientedPlaqHolonomy4D (pulse b x) x k l = LatticeGaugeModel4D.su2DiagI :=
      magnetic_pulse hM b x
    rw [hw,pulse_far b (ht x) k l hk hl]
    simp only [ite_eq_right (hn x), ite_true, one_mul, h₀, true_or]
    rw [curvBilinear, inv_inv, inv_mul_cancel, h₂, charPlaq_one]
    norm_num
  by_cases hb : shiftSite4D y 0 = x
  · have hy : y 0 ≠ x 0 := by rw [← hb]; exact (ht y).symm
    have hw : orientedPlaqHolonomy4D (pulse b x) x k l = LatticeGaugeModel4D.su2DiagI :=
      magnetic_pulse hM b x
    rw [pulse_far b hy k l hk hl]
    simp only [ite_true, ite_eq_right ha, inv_one, mul_one, hb, hw, h₀, or_true]
    rw [curvBilinear, inv_mul_cancel, h₂, charPlaq_one]
    norm_num
  simp [ha,hb,h₁]

omit [NeZero M] in
theorem idle_read (b : Bool) (y : Λ) : electricMagnetic b y 1 = 0 := by
  change WilsonContactHead.raw _ _ y 1 = _
  rw [WilsonContactHead.raw_eq]
  simp [orientedPlaqHolonomy4D,icnrParTransSpatialPlaq]

omit [NeZero M] in
theorem core_origin (R : ℕ) (x : Λ) : x ∈ coreBoxAt M R x := by
  refine Finset.mem_map.mpr ⟨0,Finset.mem_image.mpr ⟨fun _ ↦ 0,Finset.mem_univ _,?_⟩,?_⟩
  · funext i
    simp
  change (0 : Λ) + x = x
  exact zero_add _

theorem pulse_response (hM : 2 ≤ M) (β : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (i : Fin n)
    (hx : ∀ j, j ≠ i → R / 2 + 2 < torusInfDist M (x j) (x i)) :
    let U := pulse (b i) (x i)
    ∃ a : ℝ, 8 ≤ a ∧ source β R c b σ x U - source β R c b σ x 1 =
      amplitude R c b σ i * a := by
  intro U
  let F := fun (j : Fin n) (y : Λ) ↦ centeredHead β (b j) y U - centeredHead β (b j) y 1
  let D := fun j ↦ ∑ y ∈ coreBoxAt M R (x j), F j y
  have hf (y : Λ) : F i y = if y = x i ∨ shiftSite4D y 0 = x i then 8 else 0 := by
    unfold F U centeredHead
    rw [sub_sub_sub_cancel_right,pulse_read hM,idle_read,sub_zero]
  have hs : 8 ≤ D i := by
    have hh : ∀ y ∈ coreBoxAt M R (x i), 0 ≤ F i y := by
      intro y _
      rw [hf]
      split <;> norm_num
    have he := Finset.single_le_sum hh (core_origin R (x i))
    rw [hf,ite_eq_left (Or.inl rfl)] at he
    exact he
  refine ⟨D i,hs,?_⟩
  have hd (j) (hj : j ≠ i) : D j = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ sub_eq_zero.mpr ?_
    apply outside_fixed (fun e ↦ e.1 = x i)
    · intro e he
      apply head_misses
      rw [he]
      have ht := torusInfDist_triangle (x j) y (x i)
      have hm := torusInfDist_le_of_mem_coreBoxAt hy
      have hg := hx j hj
      omega
    intro e he
    simp [U,pulse,he]
  calc
    _ = ∑ j, amplitude R c b σ j * D j := by
      unfold source
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · intro j _ hj
        rw [hd j hj,mul_zero]
      simp

theorem filled_read (β : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (h : L → Option G)
    (hh : ∀ l, h l ≠ none → ∀ j, R / 2 + 2 < torusInfDist M (x j) l.1) (U : Ω) :
    source β R c b σ x (fill h U) = source β R c b σ x U := by
  apply outside_fixed (fun l ↦ h l ≠ none)
  · exact fun e he ↦ (both_miss β R c b σ x e (hh e he)).2
  intro e he
  have hn : h e = none := Classical.byContradiction he
  simp [fill,hn]

theorem mixed_pulse (hM : 2 ≤ M) (β : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (i : Fin n)
    (hx : ∀ j, j ≠ i → R / 2 + 2 < torusInfDist M (x j) (x i))
    {u v h : L → Option G} (hp : buffered (fun l ↦ l.1 = x i) u v)
    (hh : ∀ l, h l ≠ none → ∀ j, R / 2 + 2 < torusInfDist M (x j) l.1) :
    let Y := mixed β (source β R c b σ x) u v
    let U := pulse (b i) (x i)
    ∃ a : ℝ, 8 ≤ a ∧ Y (fill h U) - Y (fill h 1) = amplitude R c b σ i * a := by
  intro Y U
  obtain ⟨a,ha,h₀⟩ := pulse_response hM β R c b σ x i hx
  refine ⟨a,ha,?_⟩
  have he : ∀ p, edgeTerm u v (fill h U) p = edgeTerm u v (fill h 1) p := by
    intro p
    unfold edgeTerm
    by_cases hg : ∃ e ∈ plaqBoundary p, e.1 = x i
    · have he (W : Ω) : plaquetteHolonomy4D (fill v W) p = plaquetteHolonomy4D (fill u W) p :=
        face_local _ _ _ fun l hl ↦ by simp only [fill, hp p hg l hl]
      rw [he,he,sub_self,sub_self]
    have he (w : L → Option G) :
        plaquetteHolonomy4D (fill w (fill h U)) p = plaquetteHolonomy4D (fill w (fill h 1)) p := by
      refine face_local _ _ _ fun l hl ↦ ?_
      have hn : l.1 ≠ x i := fun h₁ ↦ hg ⟨l,hl,h₁⟩
      simp [fill,U,pulse,hn]
    rw [he u,he v]
  unfold Y
  rw [face_sum, face_sum, filled_read β R c b σ x h hh, filled_read β R c b σ x h hh,
    Finset.sum_congr rfl (fun p _ ↦ he p), add_sub_add_right_eq_sub]
  exact h₀

/-- Hard pins are allowed anywhere that still leaves the two fields
distinguishable on the same filling domain. No pointwise Hessian or
probability approximation is used. -/
theorem strict_moment (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (h : L → Option G) (m : ℝ) {U V : Ω} (hd : Y (fill h U) ≠ Y (fill h V)) :
    0 < average β t Y h (fun W ↦ (Y W - m)^2) := by
  have hex : ∃ W, Y (fill h W) ≠ m := by
    by_cases he : Y (fill h U) = m
    · exact ⟨V, fun hv ↦ hd (he.trans hv.symm)⟩
    exact ⟨U,he⟩
  obtain ⟨W,hW⟩ := hex
  have hp : Continuous (fill h) := pin_field h
  let f := fun Q ↦ wilsonBoltzmann4D χ β (fill h Q) *
    (tilt Y t (fill h Q) * (Y (fill h Q) - m)^2)
  have hf : Continuous f := ((continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) β).mul
      ((tilt_cont t hc).mul ((hc.sub continuous_const).pow 2))).comp hp
  have hn : 0 ≤ f := fun _ ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hw : 0 < f W := mul_pos (wilsonBoltzmann4D_pos _ _ _)
    (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hW)))
  have : (π₀).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  exact div_pos (integral_pos_of_integrable_nonneg_nonzero hf (integrable_cont hf) hn hw.ne')
    (denominator_pos β t hc h)

/-- Necessary weak identity for a current differentiating only links
in D. Every continuous test constant in those links must pair to zero.
It already suffices to test the lossless full force itself.
This obstruction does not apply to the projected force or to currents
with other components. -/
def zeroAgainstOutside (β t : ℝ) (Y : Ω → ℝ) (h : L → Option G)
    (D : L → Prop) (s : ℝ) : Prop :=
  ∀ f : Ω → ℝ, Continuous f →
    (∀ U V, (∀ l, ¬D l → U l = V l) → f U = f V) →
    average β t Y h (fun U ↦ (Y U - s) * f U) = 0

theorem no_strip_only (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Fin n → Bool) (x : Fin n → Λ) (i : Fin n)
    (ha : amplitude R c b σ i ≠ 0)
    (hx : ∀ j, j ≠ i → R / 2 + 2 < torusInfDist M (x j) (x i))
    {u v h : L → Option G} (hp : buffered (fun l ↦ l.1 = x i) u v)
    (hh : ∀ l, h l ≠ none → ∀ j, R / 2 + 2 < torusInfDist M (x j) l.1)
    {D : L → Prop} (hd : buffered D u v)
    (hs : ∀ l, D l → ∀ j, R / 2 + 2 < torusInfDist M (x j) l.1)
    (s : ℝ) :
    let Y := mixed β (source β R c b σ x) u v
    0 < remaining β t Y h ∧ ¬zeroAgainstOutside β t Y h D s := by
  intro Y
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  obtain ⟨a,h₈,he⟩ := mixed_pulse hM β R c b σ x i hx (h := h) hp hh
  have hv : Y (fill h (pulse (b i) (x i))) ≠ Y (fill h 1) :=
    sub_ne_zero.mp (he.trans_ne (mul_ne_zero ha (by linarith only [h₈])))
  have hi (m : ℝ) := strict_moment β t hc h m hv
  constructor
  · have hl := hi (average β t Y h Y)
    rw [residual_square β t hc,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hl
    exact hl
  intro hz
  have hf : Continuous (fun U ↦ Y U - s) := hc.sub continuous_const
  have hq := hz _ hf (fun U V h₁ ↦ congrArg (fun a ↦ a - s)
    (buffered_miss β R c b σ x hd hs U V h₁))
  exact (hi s).ne' (by simpa only [sq] using hq)

/-! ## Exact resampling between a contact layer and a separating record

At fixed tilt, keep the links in A and resample the rest, retaining
all prescribed exterior links. The trial flag need only be measurable
in A. Every child and the parent use the same signed input. -/

def fasten (A : Finset L) (u : L → Option G) (U : Ω) (l : L) : Option G :=
  if l ∈ A then some (U l) else u l

def redraw (β t : ℝ) (Y : Ω → ℝ) (A : Finset L) (u : L → Option G)
    (f : Ω → ℝ) (U : Ω) := average β t Y (fasten A u U) f

theorem redraw_cont (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (hf : Continuous f)
    (A : Finset L) (u : L → Option G) : Continuous (redraw β t Y A u f) := by
  have hj : Continuous (fun p : Ω × Ω ↦ fill (fasten A u p.1) p.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ A
    · simp only [fill, fasten, ite_eq_left hl, Option.getD_some]
      exact (continuous_apply l).comp continuous_fst
    simp only [fill, fasten, ite_eq_right hl]
    exact (continuous_apply l).comp ((pin_field u).comp continuous_snd)
  have ha (w : Ω → ℝ) (hw : Continuous w) :
      Continuous (fun U ↦ parent β (fasten A u U) w) :=
    continuous_integral_compact π₀ _ (((continuous_wilsonBoltzmann4D G
      (continuous_charPlaq G su2FundRep) β).mul hw).comp hj)
  exact (ha _ ((tilt_cont t hc).mul hf)).div (ha _ (tilt_cont t hc))
    (fun U ↦ (denominator_pos β t hc (fasten A u U)).ne')

omit [NeZero M] in
theorem off_record {A : Finset L} {u h : L → Option G}
    (hh : ∀ l ∉ A, h l = u l) {e : L} (he : e ∈ A) (q : G) :
    ∀ l ∉ A, joinPin h e q l = u l := by
  intro l hl
  rw [joinPin, Function.update_of_ne (show l ≠ e by rintro rfl; contradiction), hh l hl]

/-- The exact resampling identity, including a hard indicator.
The fresh coordinates of A can be revealed in any order. -/
theorem redraw_mask (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (hf : Continuous f)
    (A : Finset L) (u h : L → Option G) (hh : ∀ l ∉ A, h l = u l)
    {B : Set Ω} (hb : MeasurableSet B)
    (hd : ∀ U V : Ω, (∀ l ∈ A, U l = V l) → (U ∈ B ↔ V ∈ B)) :
    average β t Y h (B.indicator f) =
      average β t Y h (B.indicator (redraw β t Y A u f)) := by
  classical
  have ck := redraw_cont β t hc hf A u
  suffices ∀ (J : Finset L) (k : L → Option G), (∀ l ∉ A, k l = u l) →
      (∀ l ∈ A, k l = none → l ∈ J) →
      average β t Y k (B.indicator f) =
        average β t Y k (B.indicator (redraw β t Y A u f)) from
    this A h hh (fun _ h₁ _ ↦ h₁)
  intro J
  induction J using Finset.strongInductionOn
  · rename_i J ih
    intro k hk hj
    by_cases hx : ∃ l ∈ A, k l = none
    · obtain ⟨e,he,he'⟩ := hx
      rw [← (mask_step β t hc k e he' hf hb).2, ← (mask_step β t hc k e he' ck hb).2]
      refine integral_congr_ae (.of_forall fun q ↦ congrArg (fun r ↦ predictive β t Y k e q * r)
        (ih (J.erase e) (Finset.erase_ssubset (hj e he he')) _ (off_record hk he q) ?_))
      intro l hl h₁
      have hn : l ≠ e := by
        rintro rfl
        simp [joinPin] at h₁
      rw [joinPin, Function.update_of_ne hn] at h₁
      exact Finset.mem_erase.mpr ⟨hn,hj l hl h₁⟩
    have hfix (U : Ω) : fasten A u (fill k U) = k := by
      funext l
      by_cases hl : l ∈ A
      · cases he : k l with
        | none => exact False.elim (hx ⟨l,hl,he⟩)
        | some a => simp [fasten,fill,hl,he]
      simp [fasten,hl,hk l hl]
    have hm (U : Ω) : fill k U ∈ B ↔ fill k 1 ∈ B := by
      apply hd
      intro l hl
      cases he : k l with
      | none => exact False.elim (hx ⟨l,hl,he⟩)
      | some a => simp [fill,he]
    by_cases hm₀ : fill k 1 ∈ B
    · have hx' (U) := (hm U).mpr hm₀
      let m := average β t Y k f
      have hz : 0 < parent β k (tilt Y t) := denominator_pos β t hc k
      have he : average β t Y k (B.indicator f) = m := by
        unfold m average meanAt
        congr 1
        refine integral_congr_ae (.of_forall fun U ↦ ?_)
        simp only [← show fill k U = (fun l ↦ (k l).getD (U l)) from rfl,
          Set.indicator_of_mem (hx' U)]
      rw [he]
      have hp : parent β k (fun V ↦ tilt Y t V * B.indicator (redraw β t Y A u f) V) =
          parent β k (tilt Y t) * m := by
        unfold parent
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun U ↦ ?_)
        simp only [← show fill k U = (fun l ↦ (k l).getD (U l)) from rfl,
          Set.indicator_of_mem (hx' U), redraw, hfix, m, mul_assoc]
      rw [average, meanAt, hp, mul_div_cancel_left₀ _ hz.ne']
    unfold average meanAt
    congr 1
    refine integral_congr_ae (.of_forall fun U ↦ ?_)
    simp only [← show fill k U = (fun l ↦ (k l).getD (U l)) from rfl,
      Set.indicator_of_notMem (mt (hm U).mp hm₀), mul_zero]

/-- J is the unobserved open strip inside A, including the tried
links. No face incident to J has a link outside A. -/
def screened (J A : Finset L) : Prop :=
  J ⊆ A ∧ ∀ p : Plaquette4D N, (∃ l ∈ plaqBoundary p, l ∈ J) →
    ∀ k ∈ plaqBoundary p, k ∈ A

theorem screened.flag {J A : Finset L} (ha : screened J A)
    {e : L} (he : e ∈ J) (δ : ℝ) (U V : Ω) (h : ∀ l ∈ A, U l = V l) :
    U ∈ (goodStar e δ)ᶜ ↔ V ∈ (goodStar e δ)ᶜ := by
  have h₁ : stapleEnergy χ U e = stapleEnergy χ V e := by
    funext q
    unfold stapleEnergy
    refine Finset.sum_congr rfl fun p hp ↦ congrArg χ (face_local _ _ p ?_)
    intro l hl
    by_cases hle : l = e
    · subst l; simp
    rw [Function.update_of_ne hle, Function.update_of_ne hle,
      h l (ha.2 p ⟨e,(Finset.mem_filter.mp hp).2,he⟩ l hl)]
  simp only [goodStar, Set.mem_compl_iff, Set.mem_ofPred_eq, star, h₁]

/-- All density factors that can see a changed interior coordinate
are common to every filling. They cancel by division at that field. -/
theorem redraw_wall (β t : ℝ) {Y f : Ω → ℝ}
    {J A : Finset L} (ha : screened J A) (u : L → Option G)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V ∧ f U = f V)
    (U V : Ω) (h : ∀ l ∈ A, l ∉ J → U l = V l) :
    redraw β t Y A u f U = redraw β t Y A u f V := by
  let P := fun W : Ω ↦ fill (fasten A u W)
  have hoff (Z : Ω) := hy (P U Z) (P V Z) (fun l hl ↦ by
    by_cases hl' : l ∈ A
    · simp only [P, fill, fasten, ite_eq_left hl', h l hl' hl]
    simp only [P, fill, fasten, ite_eq_right hl'])
  let d := fun (Z : Ω) (p : Plaquette4D N) ↦
    χ (plaquetteHolonomy4D (P U Z) p) - χ (plaquetteHolonomy4D (P V Z) p)
  have he (Z : Ω) (p) : d Z p = d 1 p := by
    unfold d
    by_cases hx : ∃ l ∈ plaqBoundary p, l ∈ J
    · have hw (W : Ω) : plaquetteHolonomy4D (P W Z) p = plaquetteHolonomy4D (P W 1) p :=
        face_local _ _ _ fun l hl ↦ by simp [P,fill,fasten,ha.2 p hx l hl]
      rw [hw,hw]
    have hw (W : Ω) : plaquetteHolonomy4D (P U W) p = plaquetteHolonomy4D (P V W) p := by
      apply face_local
      intro l hl
      by_cases hl' : l ∈ A
      · simp only [P,fill,fasten,ite_eq_left hl',h l hl' (fun hj ↦ hx ⟨l,hl,hj⟩)]
      simp only [P,fill,fasten,ite_eq_right hl']
    rw [hw,hw,sub_self,sub_self]
  let w := Real.exp (β * ∑ p, d 1 p)
  have hw (Z : Ω) : wilsonBoltzmann4D χ β (P U Z) = w * wilsonBoltzmann4D χ β (P V Z) := by
    have hs : (∑ p, d Z p) = ∑ p, d 1 p := Finset.sum_congr rfl (fun p _ ↦ he Z p)
    unfold w
    rw [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
      ← Real.exp_add, ← hs]
    simp only [d,Klitys.plaqSum,Finset.sum_sub_distrib]
    congr 1
    ring
  have hp (g : Ω → ℝ) (hg : ∀ Z, g (P U Z) = g (P V Z)) :
      parent β (fasten A u U) g = w * parent β (fasten A u V) g := by
    unfold parent
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun Z ↦ ?_)
    change wilsonBoltzmann4D χ β (P U Z) * g (P U Z) =
      w * (wilsonBoltzmann4D χ β (P V Z) * g (P V Z))
    rw [hw, hg, mul_assoc]
  have ht (Z) : tilt Y t (P U Z) = tilt Y t (P V Z) := by
    simp only [tilt, (hoff Z).1]
  unfold redraw average meanAt
  rw [hp _ (fun Z ↦ by rw [ht, (hoff Z).2]), hp _ ht,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

def projectedDebit (β t : ℝ) (S : Ω → ℝ) (Z : Ω → ℝ) (δ : ℝ) (h : L → Option G) (e : L) :=
  average β t S h ((goodStar e δ)ᶜ.indicator fun U ↦ (Z U)^2)

theorem projected_pos (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) (Z : Ω → ℝ)
    (δ : ℝ) (h : L → Option G) (e : L) : 0 ≤ projectedDebit β t S Z δ h e := by
  unfold projectedDebit average meanAt
  refine div_nonneg (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le ?_)) (denominator_pos β t hc h).le
  exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

theorem projected_step (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S)
  {Z : Ω → ℝ} (hz : Continuous Z) (δ : ℝ)
    (h : L → Option G) (e : L) (he : h e = none) (T : Finset L) :
    let y := fun q ↦ predictive β t S h e q * ∑ l ∈ T, projectedDebit β t S Z δ (joinPin h e q) l
    Integrable y (probHaar G) ∧ (∫ q, y q ∂probHaar G) = ∑ l ∈ T, projectedDebit β t S Z δ h l := by
  intro y
  have hl (l : L) := mask_step β t hc h e he
    (hz.pow 2)
    (B := (goodStar l δ)ᶜ) (measurableSet_lt measurable_const (star_cont l).measurable).compl
  simp only [y, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hl i).1, ?_⟩
  erw [integral_finsetSum _ fun i _ ↦ (hl i).1]
  exact Finset.sum_congr rfl fun i _ ↦ (hl i).2

set_option maxHeartbeats 500000 in
-- The projected debit uses three simultaneous integral identities.
theorem projected_omission (β t : ℝ) {S : Ω → ℝ} (hc : Continuous S) {Z : Ω → ℝ} (hz : Continuous Z)
    (h : L → Option G) (e : L) (he : h e = none) (δ : ℝ) :
    ∃ y : G → ℝ, Integrable y (probHaar G) ∧
      (∀ q, predictive β t S h e q * (average β t S (joinPin h e q) ((goodStar e δ)ᶜ.indicator Z) -
        average β t S h ((goodStar e δ)ᶜ.indicator Z))^2 ≤ y q) ∧
      (∫ q, y q ∂probHaar G) ≤ projectedDebit β t S Z δ h e := by
  let f := Z
  let B := (goodStar e δ)ᶜ
  have hb : MeasurableSet B := (measurableSet_lt measurable_const (star_cont e).measurable).compl
  have hf : Continuous f := hz
  let g := B.indicator f
  let m := average β t S h g
  let p := predictive β t S h e
  let d := fun q ↦ p q * projectedDebit β t S Z δ (joinPin h e q) e
  let a := fun q ↦ p q * average β t S (joinPin h e q) g
  have h₁ : Integrable d (probHaar G) ∧ (∫ q, d q ∂probHaar G) = projectedDebit β t S Z δ h e :=
    mask_step β t hc h e he (f := fun U ↦ (f U)^2) (hf.pow 2) hb
  have h₂ : Integrable a (probHaar G) ∧ (∫ q, a q ∂probHaar G) = m :=
    mask_step β t hc h e he hf hb
  have h₃ : Integrable p (probHaar G) ∧ (∫ q, p q ∂probHaar G) = 1 :=
    ⟨integrable_cont (forecast β t hc h e he).1, (forecast β t hc h e he).2.2⟩
  have hi : Integrable (fun q ↦ d q - 2 * m * a q + m^2 * p q) (probHaar G) :=
    (h₁.1.sub (h₂.1.const_mul (2 * m))).add (h₃.1.const_mul (m^2))
  refine ⟨_, hi, ?_, ?_⟩
  · intro q
    have hp : 0 < p q := (forecast β t hc h e he).2.1 q
    have hu : p q * (average β t S (joinPin h e q) g)^2 ≤ d q :=
      mul_le_mul_of_nonneg_left (mask_jensen β t hc (joinPin h e q) hf hb) hp.le
    change p q * (average β t S (joinPin h e q) g - m)^2 ≤
      d q - 2 * m * (p q * average β t S (joinPin h e q) g) + m^2 * p q
    linarith only [hu]
  · erw [integral_add (h₁.1.sub (h₂.1.const_mul _)) (h₃.1.const_mul _),
      integral_sub h₁.1 (h₂.1.const_mul _), integral_const_mul, integral_const_mul,
      h₁.2, h₂.2, h₃.2]
    linarith only [sq_nonneg m]

def wallSignal (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (A : Finset L) :=
  redraw β t Y A u (fun U ↦ Y U - average β t Y u Y)

theorem wallSignal_cont (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) :
    Continuous (wallSignal β t Y u A) := redraw_cont β t hc (hc.sub continuous_const) A u

/-- Equality of the two omitted increments, pointwise for every
actual parent and child. Neither record has to contain A. -/
theorem wall_omission (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {J A : Finset L} (ha : screened J A) (u h : L → Option G)
    (hh : ∀ l ∉ A, h l = u l) {e : L} (he : e ∈ J) (q : G) (δ : ℝ) :
    omitted β t Y u h e q δ =
      average β t Y (joinPin h e q) ((goodStar e δ)ᶜ.indicator (wallSignal β t Y u A)) -
      average β t Y h ((goodStar e δ)ᶜ.indicator (wallSignal β t Y u A)) := by
  have h₁ := hc.sub (continuous_const (y := average β t Y u Y))
  have hb : MeasurableSet (goodStar e δ)ᶜ :=
    (measurableSet_lt measurable_const (star_cont e).measurable).compl
  exact congrArg₂ (· - ·)
    (redraw_mask β t hc h₁ A u _ (off_record hh (ha.1 he) q) hb (ha.flag he δ))
    (redraw_mask β t hc h₁ A u h hh hb (ha.flag he δ))

/-- A signed two-sided comparison on the actual stopped tree.
The second output b is full energy minus clean energy, including
the signed mixed term. No replacement of the predictive density. -/
theorem Account.screen {β t δ : ℝ} {Y : Ω → ℝ} (hc : Continuous Y)
    {T J A : Finset L} {u h : L → Option G} {a b : ℝ}
    (act : Account β t Y u δ T h a b)
    (ha : screened J A) (hs : T ⊆ J) (hh : ∀ l ∉ A, h l = u l)
    {r : ℝ} (hr : 0 < r) {d : ℝ} (hd : d ^ 2 = 1) :
    d * b ≤ r * a + (1 + 1 / r) * ∑ l ∈ T, projectedDebit β t Y (wallSignal β t Y u A) δ h l := by
  let Z := wallSignal β t Y u A
  have hz : Continuous Z := wallSignal_cont β t hc u A
  let c := 1 + 1 / r
  have hc' : 0 ≤ c := by unfold c; positivity
  have hq (x y : ℝ) : d * (y^2 + 2 * x * y) ≤ r * x^2 + c * y^2 := by
    have he := sq_nonneg (r * x-d * y)
    have he' : d ≤ 1 := by nlinarith [sq_nonneg (1-d)]
    unfold c
    field_simp
    linarith only [he,show d^2 * y^2 = y^2 by rw [hd,one_mul],
      mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr he')) (sq_nonneg y)]
  induction act with
  | stop T h =>
    rw [mul_zero,mul_zero,zero_add]
    exact mul_nonneg hc' (Finset.sum_nonneg fun l _ ↦ projected_pos β t hc Z δ h l)
  | @visit T h e he ht a b _ ia ib ih =>
    have hj := hs ht
    obtain ⟨y,hy,hq',hm⟩ := projected_omission β t hc hz h e he δ
    let p := predictive β t Y h e
    let W := fun q ↦ p q * ∑ l ∈ T.erase e, projectedDebit β t Y Z δ (joinPin h e q) l
    have hw : Integrable W (probHaar G) ∧ (∫ q, W q ∂probHaar G) =
        ∑ l ∈ T.erase e, projectedDebit β t Y Z δ h l := projected_step β t hc hz δ h e he _
    let f := fun q ↦ p q * (retainedAt β t Y u h e q δ ^ 2 + a q)
    let g := fun q ↦ p q * (omitted β t Y u h e q δ ^ 2 +
      2 * retainedAt β t Y u h e q δ * omitted β t Y u h e q δ + b q)
    have hi : Integrable f (probHaar G) := ia
    have hi' : Integrable g (probHaar G) := ib
    have hx (q) : d * g q ≤ r * f q + c * (W q + y q) := by
      have hp : 0 < p q := (forecast β t hc h e he).2.1 q
      have hu := ih q (Finset.Subset.trans (Finset.erase_subset e T) hs)
        (off_record hh (ha.1 hj) q)
      have hb : p q * (omitted β t Y u h e q δ)^2 ≤ y q := by
        rw [wall_omission β t hc ha u h hh hj]
        exact hq' q
      have hv := hq (retainedAt β t Y u h e q δ) (omitted β t Y u h e q δ)
      unfold f g W
      change d * b q ≤ r * a q + c * ∑ l ∈ T.erase e,
        projectedDebit β t Y Z δ (joinPin h e q) l at hu
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hv hu) hp.le,
        mul_le_mul_of_nonneg_left hb hc']
    have hineq := integral_mono (hi'.const_mul d) ((hi.const_mul r).add
      ((hw.1.add hy).const_mul c)) hx
    erw [integral_const_mul, integral_add (hi.const_mul r) ((hw.1.add hy).const_mul c),
      integral_const_mul, integral_const_mul, integral_add hw.1 hy, hw.2] at hineq
    refine hineq.trans ?_
    rw [← Finset.sum_erase_add _ _ ht]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) hc')

/-- The two errors are compared with the square of the signed
wall signal. A fixed-size free patch is used at the initial
record, never at all the subsequent histories. -/
theorem signed_wall_charge :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ R n (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v : Link4D (cube4 m) → Option G)
      (T J A : Finset (Link4D (cube4 m))),
      screened J A → T ⊆ J → buffered (· ∈ J) u v →
      (∀ l ∈ J, ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) →
      (∀ e ∈ T, ∀ l, BallLink e.1 d l → l ∈ J ∧ u l = none) →
    ∀ (s a b' r : ℝ), 0 < r →
    let t := 1-s
    let Y := mixed β (source β R c b σ x) u v
    let Z := wallSignal β t Y u A
    Account β t Y u (1 / 10) T u a b' →
    (∀ U V, (∀ l ∈ A, l ∉ J → U l = V l) → Z U = Z V) ∧
    |b'| ≤ r * a + (1 + 1 / r) * (T.card * (K * Real.exp (-(β * (53899 / 2500))))) *
      average β t Y u (fun U ↦ (Z U)^2) := by
  obtain ⟨d,K,hK,hw⟩ := weighted_window
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R n c b σ x u v T J A ha hs hp hx hh s a b' r hr t Y Z act
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hz : Continuous Z := wallSignal_cont β t hc u A
  have hy (U V) (h : ∀ l ∉ J, U l = V l) : Y U = Y V :=
    buffered_miss β R c b σ x hp hx U V h
  have he (U V) (h : ∀ l ∈ A, l ∉ J → U l = V l) : Z U = Z V :=
    redraw_wall β t (Y := Y) (f := fun W ↦ Y W - average β t Y u Y) ha u
      (fun X W hx' ↦ ⟨hy X W hx', congrArg (· - average β t Y u Y) (hy X W hx')⟩) U V h
  refine ⟨he,?_⟩
  let ε := K * Real.exp (-(β * (53899 / 2500)))
  have hq (e) (ht : e ∈ T) : projectedDebit β t Y Z (1 / 10) u e ≤
      ε * average β t Y u (fun U ↦ (Z U)^2) := by
    refine hw m hm hd β hβ e u Y (fun U ↦ (Z U)^2) hc (hz.pow 2) (fun _ ↦ sq_nonneg _)
      (fun l hl ↦ (hh e ht l hl).2) ?_ t
    intro U V h
    have hoff (l) (hl : l ∉ J) := h l (fun hw' ↦ hl (hh e ht l hw').1)
    exact ⟨hy U V hoff,congrArg (· ^ 2) (he U V (fun l _ hl ↦ hoff l hl))⟩
  have hq' := Finset.sum_le_sum hq
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hq'
  have hb (z : ℝ) (hd' : z^2 = 1) := Account.screen hc act ha hs (fun _ _ ↦ rfl) hr hd'
  have hu : |b'| ≤ r * a + (1 + 1 / r)* ∑ l ∈ T, projectedDebit β t Y Z (1 / 10) u l := by
    apply abs_le.mpr
    constructor
    · have hh := hb (-1) (by norm_num)
      rw [neg_one_mul] at hh
      exact neg_le.mp hh
    · simpa only [one_mul] using hb 1 (by norm_num)
  exact hu.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hq'
    (show 0 ≤ 1 + 1 / r by positivity))).trans_eq (by unfold ε; ring))

/-! ## Iteration with the actual next pair of walls -/

theorem mean_on_fiber (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (h : L → Option G) (f : Ω → ℝ) (z : ℝ) (hz : ∀ V, f (fill h V) = z) :
    average β t Y h f = z := by
  have he : parent β h (fun V ↦ tilt Y t V * f V) = parent β h (tilt Y t) * z := by
    unfold parent
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine .of_forall fun V ↦ ?_
    change wilsonBoltzmann4D χ β (fill h V) * (tilt Y t (fill h V) * f (fill h V)) =
      wilsonBoltzmann4D χ β (fill h V) * tilt Y t (fill h V) * z
    rw [hz,mul_assoc]
  rw [average, meanAt, he, mul_div_cancel_left₀ _ (denominator_pos β t hc h).ne']

theorem wall_thin (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y) (hf : Continuous f)
    {J A : Finset L} (ha : screened J A) (u : L → Option G)
    (hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V ∧ f U = f V) :
    redraw β t Y (A \ J) u f = redraw β t Y A u f := by
  funext U
  let k := fasten (A \ J) u U
  have hk (l) (hl : l ∉ A) : k l = u l := by simp [k,fasten,hl]
  have hw := redraw_mask β t hc hf A u k hk MeasurableSet.univ
    (fun U V _ ↦ iff_of_true (Set.mem_univ U) (Set.mem_univ V))
  rw [Set.indicator_univ, Set.indicator_univ] at hw
  refine hw.trans (mean_on_fiber β t hc k _ _ ?_)
  intro V
  apply redraw_wall β t ha u hy
  intro l hl hn
  simp [k,fill,fasten,hl,hn]

def wallEnergy (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  average β t Y u (fun U ↦ wallSignal β t Y u T U ^ 2)

theorem wall_nonneg (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) : 0 ≤ wallEnergy β t Y u T := by
  unfold wallEnergy average meanAt
  exact div_nonneg (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ _).le
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) (denominator_pos β t hc u).le

set_option maxHeartbeats 500000 in
-- The induction compares both costs with two conditional second moments.
/-- The sign and the complete center are fixed by u before the first read.
At every prefix the energy left to reveal equals the projected second
moment less the squared current conditional mean. -/
theorem completion (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (δ : ℝ) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    (T : Finset L) {es : List L} {h : L → Option G} (hv : admissibleOrder es h T)
    (hh : ∀ l ∉ T, h l = u l) (ht : ∀ l ∈ T, h l = none → l ∈ es) :
    let Z := wallSignal β t Y u T
    let X := fun V ↦ Y V - average β t Y u Y
    runCost β Y u δ true es h t + runCost β Y u δ false es h t +
      average β t Y h (fun V ↦ X V ^ 2) =
      remaining β t Y h + average β t Y h (fun V ↦ Z V ^ 2) := by
  intro Z X
  have cz : Continuous Z := wallSignal_cont β t hc u T
  have cx : Continuous X := hc.sub continuous_const
  induction es generalizing h with
  | nil =>
    have hf (V : Ω) : fasten T u (fill h V) = h := by
      funext l
      by_cases hl : l ∈ T
      · cases h' : h l with
        | none => exact False.elim (List.not_mem_nil (ht l hl h'))
        | some z => simp [fasten, hl, fill, h']
      simp [fasten,hl,hh _ hl]
    have hz : average β t Y h X = average β t Y h Y - average β t Y u Y := by
      have hw := split_average β t hc h (average β t Y u Y) MeasurableSet.univ
      rw [Set.indicator_univ,Set.compl_univ] at hw
      have h₀ : average β t Y h ((∅ : Set Ω).indicator X) = 0 :=
        mean_on_fiber β t hc _ _ _ (by simp)
      exact (add_zero _).symm.trans (by rw [← h₀]; exact hw)
    have hk : average β t Y h (fun V ↦ Z V ^ 2) =
        (average β t Y h Y - average β t Y u Y)^2 := by
      apply mean_on_fiber β t hc
      intro V
      change (average β t Y (fasten T u (fill h V)) X)^2 = _
      rw [hf,hz]
    rw [runCost, runCost, zero_add, zero_add, hk]
    exact residual_square β t hc h (average β t Y u Y)
  | cons e es ih =>
    obtain ⟨he,heT⟩ := hv.2 e List.mem_cons_self
    let p := predictive β t Y h e
    let F := fun z q ↦ p q * (entry z (retainedAt β t Y u h e q δ)
      (omitted β t Y u h e q δ) + runCost β Y u δ z es (joinPin h e q) t)
    let A := ((e :: es).length : ℝ) * (12 * H^2)
    have hm (z) : Measurable (F z) := by
      let s := fun _ : G ↦ t
      have hx := readable_change β hc u (readable_const (Z := G) h)
        (show Measurable s from measurable_const) e δ z es
        (run_measurable β hc u δ z es (readable_next (readable_const h) e) measurable_const)
      exact fixed_second (g := F z) hx
    obtain ⟨cp,hp,_⟩ := forecast β t hc h e he
    have hb (z q) : |F z q| ≤ p q * A := by
      unfold F
      rw [abs_mul, abs_of_pos (hp q)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        ((add_le_add (entry_bound β t hc u h δ z e q ho)
          ((real_run β t hc u δ ho (hv.next q)).2 z)).trans_eq ?_))
          (hp q).le
      unfold A
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    have hI : Integrable (fun q ↦ p q * A) (probHaar G) := (integrable_cont cp).mul_const _
    have hi (z) : Integrable (F z) (probHaar G) :=
      hI.mono' (hm z).aestronglyMeasurable (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact hb z q)
    have hu (q) := ih (h := joinPin h e q)
      ⟨(hv.next q).1, fun l hl ↦ ⟨((hv.next q).2 l hl).1,
        Finset.mem_of_mem_erase ((hv.next q).2 l hl).2⟩⟩
      (off_record hh heT q) (fun l hl hm' ↦ by
        have hn : l ≠ e := by rintro rfl; simp [joinPin] at hm'
        rw [joinPin,Function.update_of_ne hn] at hm'
        exact (List.mem_cons.mp (ht l hl hm')).resolve_left hn)
    obtain ⟨ax,bx⟩ := average_step β t hc h e he (f := fun U ↦ X U ^ 2) (cx.pow 2)
    obtain ⟨az,bz⟩ := average_step β t hc h e he (f := fun U ↦ Z U ^ 2) (cz.pow 2)
    obtain ⟨av,bv⟩ := variance_step β t hc h e he
    have hb₀ : (∫ q, F true q ∂probHaar G) + (∫ q, F false q ∂probHaar G) +
        average β t Y h (fun V ↦ X V ^ 2) =
        ((∫ q, F true q ∂probHaar G) + (∫ q, F false q ∂probHaar G)) +
          (∫ q, predictive β t Y h e q *
            average β t Y (joinPin h e q) (fun V ↦ X V ^ 2) ∂probHaar G) :=
      congrArg (_ + ·) bx.symm
    refine hb₀.trans (Eq.trans ?_ (congrArg₂ (· + ·) bv bz))
    rw [← integral_add (hi true) (hi false)]
    erw [← integral_add ((hi true).add (hi false)) (integrable_cont ax),
      ← integral_add (integrable_cont av) (integrable_cont az)]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    simp only [Pi.add_apply, F,entry,p, Bool.false_eq_true, ite_false,ite_true,
      ← together β t hc u h e q δ]
    linarith only [congrArg (fun z ↦ predictive β t Y h e q * z) (hu q)]

theorem pass_energy (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (δ : ℝ) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {T : Finset L} {es : List L} (hv : admissibleOrder es u T) (ht : ∀ l ∈ T, l ∈ es) :
    runCost β Y u δ true es u t + runCost β Y u δ false es u t =
      wallEnergy β t Y u T := by
  have he := completion β t hc u δ ho T hv (fun _ _ ↦ rfl) (fun l hl _ ↦ ht l hl)
  dsimp only at he
  rw [residual_square β t hc, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  unfold wallEnergy
  linarith only [he]

theorem wall_le (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (δ : ℝ) {H : ℝ} (ho : ∀ U V, |Y U - Y V| ≤ H)
    {T : Finset L} {es : List L} (hv : admissibleOrder es u T) (ht : ∀ l ∈ T, l ∈ es) :
    wallEnergy β t Y u T ≤ remaining β t Y u := by
  rw [← pass_energy β t hc u δ ho hv ht]
  exact Account.bound hc (real_run β t hc u δ ho hv).1

/-- Each new layer is a new pass, starting at u. Inside that
pass the pins are nested. There is no nesting assumption across
layers. The second inequality uses the pressure integral for the
unobserved end only. -/
theorem iterated_wall :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * d < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), R / 2 < m →
    ∀ (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v : Link4D (cube4 m) → Option G)
      (C : Finset (Plaquette4D (cube4 m))), wallCover u v C →
    ∀ (k : ℕ) (E : ℕ → List (Link4D (cube4 m))) (T J A : ℕ → Finset (Link4D (cube4 m)))
      (r q : ℝ), 0 < r → 0 ≤ q →
      (∀ i ≤ k, admissibleOrder (E i) u (T i) ∧ ∀ l ∈ T i, l ∈ E i) →
      (∀ i < k, screened (J i) (A i) ∧ T i ⊆ J i ∧ T (i + 1) = A i \ J i ∧
        buffered (· ∈ J i) u v ∧
        (∀ l ∈ J i, ∀ j, R / 2 + 2 < torusInfDist m (x j) l.1) ∧
        (∀ e ∈ T i, ∀ l, BallLink e.1 d l → l ∈ J i ∧ u l = none) ∧
        (1 + 1 / r) * ((T i).card * (K * Real.exp (-(β * (53899 / 2500))))) ≤ q) →
    let Y := mixed β (source β R c b σ x) u v
    let D := fun i s ↦ runCost β Y u (1 / 10) true (E i) u (1-s)
    let W := fun i s ↦ wallEnergy β (1-s) Y u (T i)
    (∀ s, W 0 s ≤ (∑ i ∈ Finset.range k, q^i * ((1 + r) * D i s)) +
      q^k * remaining β (1-s) Y u) ∧
    (∫ s in (0:ℝ)..1, W 0 s) ≤
      (∑ i ∈ Finset.range k, q^i * ((1 + r) * (∫ s in (0:ℝ)..1, D i s))) +
        q^k * (countPrice R c b σ + |β| * (C.card * 8)) := by
  obtain ⟨d,K,hK,hw⟩ := signed_wall_charge
  refine ⟨d,K,hK,?_⟩
  intro m _ hm hd β hβ R hR n c b σ x u v C hC k E T J A r q hr hq hv hx Y D W
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have ho := mixed_range β hR c b σ x hC
  have exactPass (i) (hi : i ≤ k) (s) :
      D i s + runCost β Y u (1 / 10) false (E i) u (1-s) = W i s :=
    pass_energy β (1-s) hc u _ ho (hv i hi).1 (hv i hi).2
  have hop (i) (hi : i < k) (s) : W i s ≤ (1 + r) * D i s + q * W (i + 1) s := by
    obtain ⟨ha,hs,ht,hp,hl,he,hcost⟩ := hx i hi
    let t := 1-s
    have hy (U V) (h : ∀ l ∉ J i, U l = V l) : Y U = Y V :=
      buffered_miss β R c b σ x hp hl U V h
    have hthin : wallSignal β t Y u (T (i + 1)) = wallSignal β t Y u (A i) := by
      rw [ht]
      exact wall_thin β t hc (hc.sub continuous_const) ha u (fun X V h ↦
        ⟨hy X V h,congrArg (· - average β t Y u Y) (hy X V h)⟩)
    have act := (real_run β t hc u (1 / 10) ho (hv i hi.le).1).1
    have hh := (hw m hm hd β hβ R n c b σ x u v (T i) (J i) (A i)
      ha hs hp hl he s _ _ r hr act).2
    have hh' : runCost β Y u (1 / 10) false (E i) u t ≤ r * D i s +
        (1 + 1 / r) * ((T i).card * (K * Real.exp (-(β * (53899 / 2500))))) * W (i + 1) s := by
      change _ ≤ _ + _ * wallEnergy β t Y u (T (i + 1))
      unfold wallEnergy
      rw [hthin]
      exact (le_abs_self _).trans hh
    have hk := hh'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcost
      (wall_nonneg β t hc u (T (i + 1)))))
    rw [← exactPass i hi.le s]
    change D i s + runCost β Y u (1 / 10) false (E i) u t ≤ _
    linarith only [hk]
  have hsum (s) : W 0 s ≤ (∑ i ∈ Finset.range k, q^i * ((1 + r) * D i s)) +
      q^k * remaining β (1-s) Y u := by
    have hpre (j : ℕ) (hj : j ≤ k) :
        W 0 s ≤ (∑ i ∈ Finset.range j, q^i * ((1 + r) * D i s)) + q^j * W j s := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ,pow_succ]
        exact (ih (by omega)).trans (by
          linarith only [mul_le_mul_of_nonneg_left (hop j hj s) (pow_nonneg hq j)])
    exact (hpre k le_rfl).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (wall_le β (1-s) hc u (1 / 10) ho (hv k le_rfl).1 (hv k le_rfl).2) (pow_nonneg hq k)))
  refine ⟨hsum,?_⟩
  have hs (i) (hi : i ≤ k) (z) : IntervalIntegrable
      (fun s ↦ runCost β Y u (1 / 10) z (E i) u (1-s)) MeasureTheory.volume 0 1 :=
    by simpa only [sub_self,sub_zero] using
      ((time_integrable β hc u (1 / 10) ho (hv i hi).1 z).comp_sub_left 1).symm
  have hW : IntervalIntegrable (W 0) MeasureTheory.volume 0 1 := by
    have he := funext (exactPass 0 (Nat.zero_le _) )
    rw [← he]
    exact (hs 0 (Nat.zero_le _) true).add (hs 0 (Nat.zero_le _) false)
  have hm' (i) (hi : i ∈ Finset.range k) : IntervalIntegrable
      (fun s ↦ q^i * ((1 + r) * D i s)) MeasureTheory.volume 0 1 :=
    ((hs i (Finset.mem_range.mp hi).le true).const_mul _).const_mul _
  have hu : IntervalIntegrable (fun s ↦ remaining β (1-s) Y u) MeasureTheory.volume 0 1 :=
    ((remaining_cont β hc u).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have ht : IntervalIntegrable (fun s ↦ ∑ i ∈ Finset.range k, q^i * ((1 + r) * D i s))
      MeasureTheory.volume 0 1 := by
    rw [show (fun s ↦ ∑ i ∈ Finset.range k, q^i * ((1 + r) * D i s)) =
        ∑ i ∈ Finset.range k, (fun s ↦ q^i * ((1 + r) * D i s)) by ext; simp]
    exact IntervalIntegrable.sum (Finset.range k) hm'
  refine (intervalIntegral.integral_mono_on zero_le_one hW (ht.add (hu.const_mul _))
    (fun s _ ↦ hsum s)).trans ?_
  rw [intervalIntegral.integral_add ht (hu.const_mul _),
    intervalIntegral.integral_finsetSum (f := fun i s ↦ q^i * ((1 + r) * D i s)) hm',
    intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (f := fun w ↦ remaining β w Y u),
    sub_self,sub_zero]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (held_pressure β hc u ho) (pow_nonneg hq k))
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul])

open Aperanton.ClayCompleteJaffeWittenTarget4D
  (oneLoopBetaSlope4D oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2)
open Aperanton.TwoLoopRescaledSchedule4D
  (twoLoopBetaSchedule twoLoopBetaSchedule_pos_and_tendsto_atTop dyadicConfBase)

/-- No asymptotic upper approximation of the two-loop coupling is
substituted. The onset precedes all the masks, placements and tilts. -/
theorem physical_price {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
      ∀ J : ℝ, 0 ≤ J → J ≤ C * (R:ℝ)^3 →
        J * Real.exp (-(β * (53899 / 2500))) * R ≤ ε := by
  let c := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  let a : ℝ := 53899 / 2500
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
    exact tenth_margin.2.2.trans_le (mul_le_mul_of_nonneg_left hl ha.le)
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

/-- At five transfers the integrated terminal cost is as small as
desired per insertion, provided the pressure bill is at most B n R^5.
The retained terms do not enter this estimate. -/
theorem fifth_power {q R B ε n H : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hn : 0 ≤ n) (he : q * R ≤ ε)
    (h : H ≤ B * n * R ^ 5) : q^5 * H ≤ ε^5 * B * n := by
  calc
    _ ≤ q^5 * (B * n * R^5) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (q * R)^5 * (B * n) := by ring
    _ ≤ ε^5 * (B * n) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he 5) (by positivity)
    _ = _ := by ring

/-! ## Physical pairs on the periodic lattice -/

open Aperanton.UVCompositeOperatorLocalization4D
  (siteNear4D_imp_torusInfDist_le torusInfDist_shiftSite4D_le_one)
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D (plaqMinSiteDist plaqDistShell)
open Aperanton.CollarSurfaceDQDZZeroBlowup4D (plaqDistShell_surface_card_le_cubic)

/-- The Cartesian lift built into the actual free-patch theorem. -/
theorem ball_distance {z : Λ} {d : ℕ} {e : L} (he : BallLink z d e) :
    torusInfDist M z e.1 ≤ d := by
  obtain ⟨y,hy,he⟩ := he
  rw [← he]
  apply siteNear4D_imp_torusInfDist_le
  refine ⟨y,fun i ↦ abs_le.mpr ?_,fun i ↦ rfl⟩
  by_cases hi : i = e.2
  · subst i; exact ⟨hy.1,hy.2.1.le⟩
  exact ⟨(hy.2.2 i hi).1.le,(hy.2.2 i hi).2.le⟩
omit [NeZero M] in
theorem face_coord (p : Plaquette4D N) {l : L} (hl : l ∈ plaqBoundary p) (i : Fin 4) :
    l.1 i = p.1 i ∨ l.1 i = p.1 i + 1 := by
  have hs (j : Fin 4) :
      shiftSite4D p.1 j i = p.1 i ∨ shiftSite4D p.1 j i = p.1 i + 1 := by
    by_cases hi : i = j
    · subst i; simp [shiftSite4D]
    simp [shiftSite4D,hi]
  simp only [plaqBoundary,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with h|h|h|h <;> subst l <;> first | exact .inl rfl | exact hs _

omit [NeZero M] in
/-- All four positive bases, including a join across a period. -/
theorem face_dist (p : Plaquette4D N) {l k : L} (hl : l ∈ plaqBoundary p)
    (hk : k ∈ plaqBoundary p) : torusInfDist M l.1 k.1 ≤ 1 := by
  have h1 (a : ZMod M) : torusCoordDist M a (a + 1) ≤ 1 := by
    unfold torusCoordDist
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left]
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le 1 M
  unfold torusInfDist
  refine Finset.sup_le fun i _ ↦ ?_
  rcases face_coord p hl i with h|h <;> rcases face_coord p hk i with g|g <;> rw [h,g]
  · exact (show ∀ x : ZMod M, torusCoordDist M x x ≤ 1 by
      intro x; simp [torusCoordDist]) _
  · exact h1 _
  · exact (show ∀ x : ZMod M, torusCoordDist M (x + 1) x ≤ 1 by
      intro x; simpa only [torusCoordDist,min_comm] using h1 x) (p.1 i)
  · exact (show ∀ x : ZMod M, torusCoordDist M x x ≤ 1 by
      intro x; simp [torusCoordDist]) _

def radius (z : Λ) (R : ℕ) (l : L) :=
  Nat.dist (torusInfDist M z l.1) (3 * R / 5)

theorem radius_le (z : Λ) (R : ℕ) (l k : L) :
    radius z R l ≤ radius z R k + torusInfDist M k.1 l.1 := by
  have h₁ := torusInfDist_triangle z k.1 l.1
  have h₂ := torusInfDist_triangle z l.1 k.1
  rw [torusInfDist_symm M l.1 k.1] at h₂
  unfold radius Nat.dist
  omega

def nearPair (z : Λ) (R D i : ℕ) := Finset.univ.filter (fun l : L ↦ radius z R l = i * D)
def insidePair (z : Λ) (R D i : ℕ) := Finset.univ.filter (fun l : L ↦ radius z R l < (i + 1) * D)
def throughPair (z : Λ) (R D i : ℕ) := Finset.univ.filter (fun l : L ↦ radius z R l ≤ (i + 1) * D)

theorem pair_screen (z : Λ) (R D i : ℕ) :
    screened (insidePair z R D i) (throughPair z R D i) ∧
    nearPair z R D (i + 1) = throughPair z R D i \ insidePair z R D i := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2.le⟩
  · rintro p ⟨l,hl,hl'⟩ k hk
    have ha := (Finset.mem_filter.mp hl').2
    have hb := face_dist p hl hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := radius_le z R k l
      omega⟩
  ext l
  simp only [nearPair,throughPair,insidePair,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_univ,true_and]
  omega

theorem patch_in_pair {d D R i : ℕ} (hd : d < D) (z : Λ) {e l : L}
    (he : e ∈ nearPair z R D i) (hl : BallLink e.1 d l) : l ∈ insidePair z R D i := by
  have h₁ := (Finset.mem_filter.mp he).2
  have h₂ := ball_distance hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [Nat.succ_mul]
  have := radius_le z R l e
  omega

def skin (z : Λ) (r : ℕ) :=
  plaqDistShell M (fun _ : Fin 1 ↦ z) r

theorem skin_mem (z : Λ) (r : ℕ) (p : Plaquette4D N) :
    p ∈ skin z r ↔ torusInfDist M z p.1 = r := by
  simp [skin,plaqDistShell,plaqMinSiteDist]

theorem pair_count (z : Λ) (R D i : ℕ) (hi : i * D ≤ R / 32) :
    (nearPair z R D i).card ≤ 384 * (2 * R + 1)^3 := by
  let a := 3 * R / 5
  let P := skin z (a - i * D) ∪ skin z (a + i * D)
  let f := fun l : L ↦ (((l.1, ⟨(0,1),by decide⟩) : Plaquette4D N), l.2)
  have hi' : (nearPair z R D i).card ≤ (P ×ˢ (Finset.univ : Finset (Fin 4))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro l h
      have he := (Finset.mem_filter.mp h).2
      unfold radius Nat.dist at he
      simp only [P,f,Finset.mem_coe, Finset.mem_product,Finset.mem_univ,and_true,
        Finset.mem_union,skin_mem]
      unfold a
      omega
    intro l _ k _ he
    exact Prod.ext (congrArg (fun p ↦ p.1.1) he) (congrArg (fun p ↦ p.2) he)
  have h (r : ℕ) (hr : r ≤ R) : (skin z r).card ≤ 48 * (2 * R + 1)^3 := by
    refine (plaqDistShell_surface_card_le_cubic.2.1 (fun _ : Fin 1 ↦ z) r).trans ?_
    rw [mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hi'
  have hg := (Finset.card_union_le (skin z (a-i * D)) (skin z (a + i * D))).trans
    (Nat.add_le_add (h _ (by unfold a; omega)) (h _ (by unfold a; omega)))
  unfold P at hi'
  omega

/-- Arbitrary assignments to the exterior, identical set of free links. -/
def throughRadius (z : Λ) (r : ℕ) (u : L → Option G) : Prop :=
  ∀ l, u l = none ↔ torusInfDist M z l.1 ≤ r

theorem pair_buffer {z : Λ} {R D i : ℕ} (hR : 128 ≤ R) (hi : (i + 1) * D ≤ R / 32)
    {u v : L → Option G} (hu : throughRadius z (4 * R / 5) u) (hv : throughRadius z (4 * R / 5) v) :
    buffered (· ∈ insidePair z R D i) u v ∧
    (∀ l ∈ insidePair z R D i, u l = none ∧
      ∀ y, y = z ∨ 4 * R < torusInfDist M y z → R / 2 + 2 < torusInfDist M y l.1) := by
  constructor
  · rintro p ⟨l,hl,h⟩ k hk
    have hr := (Finset.mem_filter.mp h).2
    unfold radius Nat.dist at hr
    have hm := face_dist p hl hk
    have h₁ := torusInfDist_triangle z l.1 k.1
    have h₂ : torusInfDist M z k.1 ≤ 4 * R / 5 := by omega
    rw [(hu k).mpr h₂, (hv k).mpr h₂]
  intro l h
  have hr := (Finset.mem_filter.mp h).2
  unfold radius Nat.dist at hr
  refine ⟨(hu l).mpr (by omega), ?_⟩
  rintro y (rfl | hy)
  · omega
  have := torusInfDist_triangle y l.1 z
  rw [torusInfDist_symm M l.1 z] at this
  omega

theorem outer_cover {z : Λ} {r : ℕ} {u v : L → Option G}
    (hu : throughRadius z r u) (hv : throughRadius z r v) :
    wallCover u v (skin z r ∪ skin z (r + 1)) := by
  intro p hp
  have hs : torusInfDist M z p.1 ≠ r ∧ torusInfDist M z p.1 ≠ r + 1 := by
    simpa only [Finset.mem_union,skin_mem,not_or] using hp
  have h₀ : (p.1,p.2.1.1) ∈ plaqBoundary p := by simp [plaqBoundary]
  by_cases hm : torusInfDist M z p.1 ≤ r
  · left
    intro l hl
    have hx : torusInfDist M p.1 l.1 ≤ 1 := face_dist p h₀ hl
    have hy := torusInfDist_triangle z p.1 l.1
    have hw : torusInfDist M z l.1 ≤ r := by omega
    rw [(hu l).mpr hw,(hv l).mpr hw]
  right
  intro l hl
  have hx : torusInfDist M l.1 p.1 ≤ 1 := face_dist p hl h₀
  have hy := torusInfDist_triangle z l.1 p.1
  have hw : ¬torusInfDist M z l.1 ≤ r := by omega
  exact ⟨mt (hu l).mp hw, mt (hv l).mp hw⟩

theorem physical_pairs :
    ∃ (D : ℕ) (K : ℝ), 0 < D ∧ 0 < K ∧
    ∀ (m : ℕ) [NeZero m], 16 < m → 2 * D < m →
    ∀ (β : ℝ), 0 ≤ β → ∀ (R : ℕ), 128 ≤ R → R / 2 < m →
    ∀ (z : Site4D (cube4 m)) (n : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
      (x : Fin n → Site4D (cube4 m)) (u v : Link4D (cube4 m) → Option G),
    throughRadius z (4 * R / 5) u → throughRadius z (4 * R / 5) v →
    (∀ j, x j = z ∨ 4 * R < torusInfDist m (x j) z) →
    ∀ (k : ℕ), k * D ≤ R / 32 →
    ∀ (E : ℕ → List (Link4D (cube4 m))),
    (∀ i ≤ k, (E i).Nodup ∧ ∀ l, l ∈ E i ↔ l ∈ nearPair z R D i) →
    let Y := mixed β (source β R c b σ x) u v
    let q := K * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let P := skin z (4 * R / 5) ∪ skin z (4 * R / 5 + 1)
    (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (nearPair z R D 0)) ≤
      (∑ i ∈ Finset.range k, q^i * (2 *
        (∫ s in (0:ℝ)..1, runCost β Y u (1 / 10) true (E i) u (1-s)))) +
        q^k * (countPrice R c b σ + |β| * (P.card * 8)) := by
  obtain ⟨d,K,hK,ht⟩ := iterated_wall
  let D := d + 1
  refine ⟨D, 20736 * K, Nat.succ_pos _, by positivity,?_⟩
  intro m _ hm hd β hβ R hr hR z n c b σ x u v hu hv hx k hk E he Y q P
  have hmul (i) (hi : i ≤ k) := (Nat.mul_le_mul_right D hi).trans hk
  have hf (i) (hi : i ≤ k) :
      admissibleOrder (E i) u (nearPair z R D i) ∧
      ∀ l ∈ nearPair z R D i, l ∈ E i := by
    obtain ⟨hn,h⟩ := he i hi
    refine ⟨⟨hn,?_⟩, fun l ↦ (h l).mpr⟩
    intro l hl
    have he' := (h l).mp hl
    have hm' := (Finset.mem_filter.mp he').2
    unfold radius Nat.dist at hm'
    have := hmul i hi
    exact ⟨(hu l).mpr (by omega), he'⟩
  have hq : 0 ≤ q := by unfold q; positivity
  have hb := ht m hm (by unfold D at hd; omega) β hβ R hR n c b σ x u v P
    (outer_cover hu hv) k E (nearPair z R D) (insidePair z R D) (throughPair z R D)
    1 q zero_lt_one hq hf
  have hs (i) (hi : i < k) : (nearPair z R D i).card ≤ 10368 * R^3 := by
    refine (pair_count z R D i (hmul i hi.le)).trans ?_
    calc
      _ ≤ 384 * (3 * R)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have hj := fun i (hi : i < k) ↦ pair_buffer hr (hmul (i + 1) hi) hu hv
  have hi (i) (hi : i < k) : nearPair z R D i ⊆ insidePair z R D i := by
    intro e he'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [(Finset.mem_filter.mp he').2,Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hh (i) (hi : i < k) (e) (he' : e ∈ nearPair z R D i) (l)
      (hl : BallLink e.1 d l) : l ∈ insidePair z R D i ∧ u l = none := by
    have hm' := patch_in_pair (show d < D from Nat.lt_succ_self _) z he' hl
    exact ⟨hm',((hj i hi).2 l hm').1⟩
  have hprice (i) (hi : i < k) :
      (1 + 1 / (1:ℝ))* ((nearPair z R D i).card * (K * Real.exp (-(β * (53899 / 2500))))) ≤ q := by
    have hcast : ((nearPair z R D i).card : ℝ) ≤ 10368 * (R:ℝ)^3 := by exact_mod_cast hs i hi
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ K * Real.exp (-(β * (53899 / 2500)))))
      (by norm_num : 0 ≤ 1 + 1 / (1:ℝ))).trans_eq ?_
    unfold q
    ring
  have hf' := (hb fun i h ↦ ⟨(pair_screen z R D i).1, hi i h, (pair_screen z R D i).2,
    (hj i h).1, fun l hl j ↦ ((hj i h).2 l hl).2 _ (hx j), hh i h, hprice i h⟩).2
  simpa only [one_add_one_eq_two] using hf'

/-- A direct bound for the terminal cost with no upper bound on the
coupling correction. Large beta is absorbed by part of the last step. -/
theorem surface_price {K β R : ℝ} (hK : 0 < K) (hb : 0 ≤ β) (hR : 1 ≤ R)
    (hq : K * R ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1) :
    let q := K * R^3 * Real.exp (-(β * (53899 / 2500)))
    q^5 * (β*R^3) ≤ (1 + K) * (q * R) := by
  intro q
  have hr : 0 < R := by linarith
  have hh : 0 ≤ q := by unfold q; positivity
  have hp (j : ℕ) : (q * R)^j ≤ 1 := pow_le_one₀ (by positivity) hq
  by_cases h : β ≤ R^2
  · calc
      _ ≤ q^5 * (R^2 * R^3) := by gcongr
      _ = (q * R)^4 * (q * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hp 4).trans (by linarith)) (by positivity)
  have hw : β^3 ≤ Real.exp (β * (53899 / 2500)) := by
    calc
      _ ≤ (Real.exp β)^3 := pow_le_pow_left₀ hb (by linarith [Real.add_one_le_exp β]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; norm_num; linarith
  have he : q*β*R ≤ K := by
    have hm : R^4 ≤ β^2 := by
      rw [show R^4 = (R^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (not_le.mp h).le _
    have hm' : R^4*β ≤ Real.exp (β * (53899 / 2500)) :=
      (mul_le_mul_of_nonneg_right hm hb).trans (by rw [← pow_succ]; exact hw)
    unfold q
    rw [Real.exp_neg]
    field_simp
    simpa only [mul_div_assoc] using hm'
  calc
    _ ≤ q^5 * (β*R^5) := by gcongr; norm_num
    _ = (q * R)^3 * (q*β*R) * (q * R) := by ring
    _ ≤ 1 * K * (q * R) := by gcongr; exact hp 3
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem tuple_price {R : ℕ} (hR : 1 ≤ R) (c : Bool → ℝ) (b σ : Fin n → Bool) :
    countPrice R c b σ ≤
      (1024 * (|(c false)⁻¹| + |(c true)⁻¹|)) * n * (R:ℝ)^5 := by
  let L₀ := |(c false)⁻¹| + |(c true)⁻¹|
  have h (j : Fin n) : |amplitude R c b σ j| ≤ 32 * R * L₀ := by
    have hl : |(c (b j))⁻¹| ≤ L₀ := by
      unfold L₀
      cases b j
      · exact le_add_of_nonneg_right (abs_nonneg _)
      exact le_add_of_nonneg_left (abs_nonneg _)
    unfold amplitude
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul]
    have hsg : |if σ j then (1:ℝ) else -1| = 1 := by split <;> norm_num
    rw [hsg,one_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 32),Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hr : (((R / 2 + 1)^4 : ℕ) : ℝ) ≤ (R:ℝ)^4 := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : R / 2 + 1 ≤ R) 4)
  have hs (j : Fin n) : |amplitude R c b σ j| * (((R / 2 + 1)^4 : ℕ) : ℝ) * 32 ≤
      (32 * R * L₀) * (R:ℝ)^4 * 32 := by gcongr; exact h j
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hs j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold L₀
  ring

def endFactor (c : Bool → ℝ) (K : ℝ) :=
  1024 * (|(c false)⁻¹| + |(c true)⁻¹|) + 20736 * (1 + K)

/-- The fifth power times the actual pressure bound, including the
faces with two different prescribed exteriors. -/
theorem terminal_price {R : ℕ} (hR : 128 ≤ R) {K β : ℝ} (hK : 0 < K) (hb : 0 ≤ β)
    (z : Λ) (hn : 1 ≤ n) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (hq : K * (R : ℝ) ^ 3 * Real.exp (-(β * (53899 / 2500))) * R ≤ 1) :
    let q := K * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let P := skin z (4 * R / 5) ∪ skin z (4 * R / 5 + 1)
    q^5 * (countPrice R c b σ + |β| * (P.card * 8)) ≤ endFactor c K * (q * R) * n := by
  intro q P
  have hh : 0 ≤ q := by unfold q; positivity
  let C := 1024 * (|(c false)⁻¹| + |(c true)⁻¹|)
  have hs : q^5 * countPrice R c b σ ≤ C * (q * R) * n := by
    calc
      _ ≤ q^5 * (C * n * (R:ℝ)^5) := mul_le_mul_of_nonneg_left
        (tuple_price (by omega : 1 ≤ R) c b σ) (by positivity)
      _ = (q * R)^4 * (C * (q * R) * n) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold C; positivity)
        (pow_le_one₀ (by positivity) hq)
  have hp : (P.card:ℝ) ≤ 2592 * (R:ℝ)^3 := by
    have h (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ R) : (skin z r).card ≤ 1296 * R^3 := by
      refine (plaqDistShell_surface_card_le_cubic.2.2.1 (fun _ : Fin 1 ↦ z) hl).trans ?_
      rw [mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    have h₁ : P.card ≤ 2592 * R^3 := by
      refine (Finset.card_union_le _ _).trans ?_
      have := h (4 * R / 5) (by omega) (by omega)
      have := h (4 * R / 5 + 1) (by omega) (by omega)
      omega
    exact_mod_cast h₁
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : q^5 * (|β| * (P.card * 8)) ≤ 20736 * (1 + K) * (q * R) * n := by
    rw [abs_of_nonneg hb]
    calc
      _ ≤ q^5 * (β*((2592 * (R:ℝ)^3) * 8)) := by gcongr
      _ = 20736 * (q^5 * (β*(R:ℝ)^3)) := by ring
      _ ≤ 20736 * ((1 + K) * (q * R)) := mul_le_mul_of_nonneg_left
        (surface_price hK hb (show (1:ℝ) ≤ R by exact_mod_cast (by omega : 1 ≤ R)) hq) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hn'
  rw [mul_add]
  exact (add_le_add hs hz).trans_eq (by unfold endFactor C; ring)

/-- The terminal term is at most ε times the tuple length, uniformly
in both signs, both insertions, all held fields, all orders and
all later cutoffs. The five integrated clean energies are retained. -/
theorem five_pairs {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ (j : Fin n) (u v : Link4D (cube4 M₂) → Option G),
      throughRadius (x j) (4 * R / 5) u → throughRadius (x j) (4 * R / 5) v →
    ∀ (E : ℕ → List (Link4D (cube4 M₂))),
      (∀ i ≤ 5, (E i).Nodup ∧ ∀ l, l ∈ E i ↔ l ∈ nearPair (x j) R D i) →
    let Y := mixed β (source β R c b σ x) u v
    (∫ s in (0:ℝ)..1, wallEnergy β (1-s) Y u (nearPair (x j) R D 0)) ≤
      (∑ i ∈ Finset.range 5, q^i * (2 *
        (∫ s in (0:ℝ)..1, runCost β Y u (1 / 10) true (E i) u (1-s)))) + ε * n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_pairs
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  have hp : 0 < endFactor c P := by unfold endFactor; positivity
  have hmin : 0 < min 1 (ε/endFactor c P) := lt_min zero_lt_one (div_pos hε hp)
  filter_upwards [physical_price (M₁ := M₁) hℓ hδ hb hd hP hmin,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hz hl
  intro R β M₂ q
  obtain ⟨_,hr,hR,hx⟩ := hz
  change m + R / 2 ≤ R + 2 at hr
  change R / 2 < M₂ at hR
  have hq : q * R ≤ min 1 (ε/endFactor c P) := hm _ (by positivity) le_rfl
  have hq₁ := hq.trans (min_le_left _ _)
  refine ⟨hq₁,?_⟩
  intro n b σ x hsep j u v hu hv E he Y
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hh (i) : x i = x j ∨ 4 * R < torusInfDist M₂ (x i) (x j) := by
    by_cases hi : i = j
    · exact .inl (congrArg x hi)
    exact .inr (hx _ _ (hsep i j hi))
  have hs : 128 ≤ R := by omega
  refine (h M₂ (by omega) (by omega) β hβ R hs hR (x j) n c b σ x u v hu hv hh
    5 (by omega) E he).trans (add_le_add le_rfl ?_)
  refine (terminal_price hs hP hβ (x j) (by have := j.isLt; omega : 1 ≤ n)
    c b σ hq₁).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (le_div_iff₀' hp).mp (hq.trans (min_le_right _ _))

/-- The strict guard for every base in a paired layer. The numerical
condition includes the inward offset. Necessity is witnessed on a
single periodic axis when the central radius is below half a period. -/
theorem pivot_iff (z : Λ) {R D i : ℕ} (hi : i * D ≤ R / 32) (hm : 2 * (3 * R / 5) < M) :
    (∀ e ∈ nearPair z R D i, ∀ y, y = z ∨ 4 * R < torusInfDist M y z →
        R / 2 + 2 < torusInfDist M y e.1) ↔ R / 2 + 2 + i * D < 3 * R / 5 := by
  constructor
  · intro he
    let a := 3 * R / 5-i * D
    let v : Λ := Function.update z 0 ((show ZMod M from z 0) + (a : ZMod M))
    have ha : 2 * a < M := by unfold a; omega
    have hx : torusInfDist M z v = a := by
      unfold torusInfDist
      apply le_antisymm
      · refine Finset.sup_le fun j _ ↦ ?_
        by_cases hj : j = 0
        · subst j
          rw [show v 0 = (show ZMod M from z 0) + (a : ZMod M) from Function.update_self _ _ _]
          exact (coord_add (M := M) (z 0) ha).le
        rw [show v j = z j from Function.update_of_ne hj _ _]
        exact (show ∀ x : ZMod M, torusCoordDist M x x ≤ a by
          intro x; simp [torusCoordDist]) (z j)
      have hw := Finset.le_sup (f := fun j ↦ torusCoordDist M (z j) (v j))
        (Finset.mem_univ (0 : Fin 4))
      rw [show v 0 = (show ZMod M from z 0) + (a : ZMod M) from Function.update_self _ _ _] at hw
      exact (coord_add (M := M) (z 0) ha).ge.trans hw
    have hv : (v,0) ∈ nearPair z R D i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change Nat.dist (torusInfDist M z v) (3 * R / 5) = i * D
      rw [hx, Nat.dist]
      unfold a
      omega
    have h : R / 2 + 2 < torusInfDist M z v := he _ hv z (.inl rfl)
    rw [hx] at h
    unfold a at h
    omega
  intro hg e he y hy
  have hr := (Finset.mem_filter.mp he).2
  unfold radius Nat.dist at hr
  rcases hy with rfl|hy
  · omega
  have hh := torusInfDist_triangle y e.1 z
  rw [torusInfDist_symm M e.1 z] at hh
  omega

theorem pivot_threshold {R : ℕ} (hr : 39 ≤ R) :
    R / 2 + 2 + R / 32 < 3 * R / 5 := by
  by_cases h : R < 64
  · interval_cases R <;> decide
  omega

theorem pivot_failure (z : Λ) (hm : 44 < M) :
    ∃ e ∈ nearPair z 38 1 1, ¬(38 / 2 + 2 < torusInfDist M z e.1) := by
  by_contra! h
  have hf := (pivot_iff z (R := 38) (D := 1) (i := 1) (by decide) hm).mp
    (fun e he y hy ↦ by
      rcases hy with rfl | hy
      · exact h e he
      have hx := (Finset.mem_filter.mp he).2
      unfold radius Nat.dist at hx
      have hh := torusInfDist_triangle y e.1 z
      rw [torusInfDist_symm M e.1 z] at hh
      omega)
  norm_num at hf

theorem pivot_misses (β : ℝ) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) (z : Λ) {R D i : ℕ} (hr : 39 ≤ R) (hi : i * D ≤ R / 32)
    (hm : 2 * (3 * R / 5) < M) (hx : ∀ j, x j = z ∨ 4 * R < torusInfDist M (x j) z)
    {e : L} (he : e ∈ nearPair z R D i) :
    Misses e (site β R c b σ x) ∧ Misses e (source β R c b σ x) :=
  both_miss β R c b σ x e (fun j ↦ (pivot_iff z hi hm).mpr
    (by have := pivot_threshold hr; omega) e he (x j) (hx j))

/-- Six units of slack in the actual stencil guard, including
the last separating record at offset 5D. No period lift is used. -/
theorem six_spare (z y : Λ) {R D i : ℕ} (hr : 128 ≤ R) (hD : 5 * D ≤ R / 32)
    (hi : i ≤ 5) (hy : y = z ∨ 4 * R < torusInfDist M y z)
    {e : L} (he : e ∈ nearPair z R D i) :
    R / 2 + 2 + 6 ≤ torusInfDist M y e.1 := by
  have hb := (Nat.mul_le_mul_right D hi).trans hD
  have ha := (Finset.mem_filter.mp he).2
  unfold radius Nat.dist at ha
  have hf : R / 2 + 2 + 6 + i * D ≤ 3 * R / 5 := by omega
  rcases hy with rfl | hy
  · omega
  have hh := torusInfDist_triangle y e.1 z
  rw [torusInfDist_symm M e.1 z] at hh
  omega

/-! ## Revealing all other incident links first

These are the last visits in a separate experiment, not a
permutation identity for the earlier clean readings. -/

theorem isolated_ratio (β : ℝ) {h : L → Option G} {e : L} (hh : surrounded h e)
    (q v : G) (f : Ω → ℝ) (hf : ∀ U, f (pin h e q U) = f (pin h e v U)) :
    mass β h e f q = Real.exp (β * (stapleEnergy χ (pin h e 1 1) e q -
      stapleEnergy χ (pin h e 1 1) e v)) * mass β h e f v := by
  have he (U : Ω) (z : G) :
      stapleEnergy χ (pin h e 1 U) e z = stapleEnergy χ (pin h e 1 1) e z := by
    unfold stapleEnergy
    refine Finset.sum_congr rfl fun p hp ↦ congrArg χ (face_local _ _ p ?_)
    intro l hl
    by_cases hle : l = e
    · subst l; simp
    cases hx : h l with
    | none => exact False.elim (hh p (Finset.mem_filter.mp hp).2 l hl hle hx)
    | some a => simp [pin,hle,hx]
  have hw (U : Ω) :
      wilsonBoltzmann4D χ β (pin h e q U) =
      Real.exp (β * (stapleEnergy χ (pin h e 1 1) e q -
      stapleEnergy χ (pin h e 1 1) e v)) * wilsonBoltzmann4D χ β (pin h e v U) := by
    rw [Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, Klitys.wilsonBoltzmann4D_eq_exp_plaqSum,
      ← Real.exp_add, pin_one h e q U, pin_one h e v U, plaqSum_update_eq, plaqSum_update_eq,
      he U q, he U v]
    congr 1
    ring
  unfold mass
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  dsimp only
  rw [hw,hf,mul_assoc]

/-- At a surrounded row there is no signed energy left in this
read, even when the input is not measurable at the parent. -/
theorem last_color (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u h : L → Option G)
    (e : L) (he : h e = none) (hh : surrounded h e)
    (hy : ∀ U V : Ω, (∀ l, l ≠ e → U l = V l) → Y U = Y V) (q : G) (δ : ℝ) :
    average β t Y (joinPin h e q) Y = average β t Y h Y ∧
    retainedAt β t Y u h e q δ = 0 ∧ omitted β t Y u h e q δ = 0 := by
  have same (v) : average β t Y (joinPin h e v) Y = average β t Y (joinPin h e q) Y := by
    have hy' (U) : Y (pin h e v U) = Y (pin h e q U) :=
      hy _ _ (fun l hl ↦ by simp [pin,hl])
    have ht (U) : tilt Y t (pin h e v U) = tilt Y t (pin h e q U) := by
      rw [tilt,tilt,hy']
    rw [child_average,child_average,
      isolated_ratio β hh v q (fun U ↦ tilt Y t U * Y U)
        (fun U ↦ congrArg₂ (· * ·) (ht U) (hy' U)),
      isolated_ratio β hh v q (tilt Y t) ht, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have ha := (average_step β t hc h e he hc).2
  have ha' : (∫ v, predictive β t Y h e v * average β t Y (joinPin h e q) Y ∂probHaar G) =
      average β t Y h Y := by
    refine Eq.trans ?_ ha
    exact integral_congr_ae (.of_forall fun v ↦ congrArg (fun a ↦ predictive β t Y h e v * a)
      (same v).symm)
  rw [integral_mul_const,(forecast β t hc h e he).2.2,one_mul] at ha'
  have hb : retainedAt β t Y u h e q δ = 0 := by
    rw [outside_product β t hc u h e he q δ (hh.decided δ),ha',sub_self,ite_self]
  have hs := together β t hc u h e q δ
  rw [hb,zero_add,ha',sub_self] at hs
  exact ⟨ha',hb,hs⟩

theorem last_color_mixed (β t : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) (u v h : L → Option G) {e : L}
    (he : h e = none) (hh : surrounded h e)
    (hb : buffered (· = e) u v)
    (hx : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1) (q : G) (δ : ℝ) :
    let Y := mixed β (source β R c b σ x) u v
    retainedAt β t Y u h e q δ = 0 ∧ omitted β t Y u h e q δ = 0 := by
  intro Y
  exact (last_color β t (Y := Y) (mixed_cont β (source_cont _ _ _ _ _ _) u v) u h e he hh
    (buffered_miss β R c b σ x hb (fun l hl ↦ by subst l; exact hx)) q δ).2

/-- A last color changes neither the unflagged first moment nor
the second at this visit. All information must be paid for earlier. -/
theorem still_hidden (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (h : L → Option G)
    (e : L) (he : h e = none) (hh : surrounded h e)
    (hy : ∀ U V : Ω, (∀ l, l ≠ e → U l = V l) → Y U = Y V) (q : G) :
    remaining β t Y (joinPin h e q) = remaining β t Y h := by
  have same (v) : average β t Y (joinPin h e v) (fun U ↦ Y U ^ 2) =
      average β t Y (joinPin h e q) (fun U ↦ Y U ^ 2) := by
    have hy' (U) : Y (pin h e v U) = Y (pin h e q U) :=
      hy _ _ (fun l hl ↦ by simp [pin,hl])
    have ht (U) : tilt Y t (pin h e v U) = tilt Y t (pin h e q U) := by
      rw [tilt,tilt,hy']
    rw [child_average,child_average,
      isolated_ratio β hh v q (fun U ↦ tilt Y t U * Y U ^ 2)
        (fun U ↦ congrArg₂ (· * ·) (ht U) (congrArg (· ^ 2) (hy' U))),
      isolated_ratio β hh v q (tilt Y t) ht, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have ha : (∫ v, predictive β t Y h e v *
      average β t Y (joinPin h e q) (fun U ↦ Y U ^ 2) ∂probHaar G) =
      average β t Y h (fun U ↦ Y U ^ 2) := by
    refine Eq.trans ?_ (average_step β t hc h e he (hc.pow 2)).2
    exact integral_congr_ae (.of_forall fun v ↦ congrArg
      (fun a ↦ predictive β t Y h e v * a) (same v).symm)
  rw [integral_mul_const,(forecast β t hc h e he).2.2,one_mul] at ha
  rw [remaining,remaining,ha,(last_color β t hc h h e he hh hy q 0).1]

/-- The exact price of moving the first center from u to h.
This identity does not commute the flag with conditioning. -/
theorem parent_correction (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u h : L → Option G) (e : L) (q : G) (δ : ℝ) :
    retainedAt β t Y u h e q δ = retainedAt β t Y h h e q δ +
      (average β t Y h Y - average β t Y u Y) *
      (chance β Y (joinPin h e q) (goodStar e δ) t - chance β Y h (goodStar e δ) t) := by
  have hb : MeasurableSet (goodStar e δ) :=
    measurableSet_lt measurable_const (star_cont e).measurable
  have ha (w) : retainedAt β t Y w h e q δ =
      signedFlag β Y w (joinPin h e q) (goodStar e δ) t -
        signedFlag β Y w h (goodStar e δ) t := by
    unfold signedFlag
    rw [child_average]
    rfl
  rw [ha u,ha h]
  simp only [signedFlag,chance,center_mask β t hc _ _ hb]
  ring

/-- For equal exterior assignments and a repeated input, the exact
scaling also changes time. At zero tilt the law is independent of n.
The physical separation premise of five_pairs excludes this diagonal. -/
theorem diagonal_price (hM : 2 ≤ M) (β t : ℝ) (R : ℕ) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) (u : L → Option G)
    (hu : ∀ l, u l ≠ none → R / 2 + 2 < torusInfDist M x l.1)
    (ha : (if σ then (1 : ℝ) else -1) * 32 * R / c b ≠ 0) (k : ℕ) :
    let Y (j : ℕ) := mixed β
      (source β R c (fun _ : Fin j ↦ b) (fun _ ↦ σ) (fun _ ↦ x)) u u
    0 < remaining β t (Y 1) u ∧
      remaining β t (Y k) u = (k:ℝ)^2 * remaining β (t * k) (Y 1) u := by
  intro Y
  have hy : Y k = fun U ↦ (k:ℝ) * Y 1 U := by
    ext U
    simp only [Y,mixed,add_sub_cancel_right,same_input,Nat.cast_one,one_mul]
  have ht : tilt (Y k) t = tilt (Y 1) (t * k) := by
    ext U
    rw [hy,tilt,tilt,mul_assoc]
  constructor
  · exact (no_strip_only hM β t R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x)
      0 ha (fun j h ↦ False.elim (h (Subsingleton.elim _ _)))
      (u := u) (v := u) (h := u) (fun _ _ _ _ ↦ rfl) (fun l hl _ ↦ hu l hl)
      (D := fun _ ↦ False) (fun _ _ _ _ ↦ rfl) (fun _ h ↦ h.elim) 0).1
  have hm (f : Ω → ℝ) (d : ℝ) :
      average β t (Y k) u (fun V ↦ d * f V) =
        d * average β (t * k) (Y 1) u f := by
    unfold average meanAt
    rw [ht, show (fun V ↦ tilt (Y 1) (t * k) V * (d * f V)) =
      (fun V ↦ d * (tilt (Y 1) (t * k) V * f V)) by ext; ring]
    unfold parent
    simp only [mul_left_comm _ d, integral_const_mul, mul_div_assoc]
  have hk : (fun U ↦ Y k U ^ 2) = fun U ↦ (k:ℝ)^2 * (Y 1 U ^ 2) := by
    ext U
    rw [hy, mul_pow]
  rw [remaining, hk, hm (fun U ↦ Y 1 U ^ 2), show average β t (Y k) u (Y k) =
    k * average β (t * k) (Y 1) u (Y 1) by
      exact (congrArg (average β t (Y k) u) hy).trans (hm (Y 1) k),remaining]
  ring

/-- On an eligible trial the single-link redraw fixes the entire
source pointwise after all other links are held. Thus all of the
observed signal is on the remaining side of the influence split. -/
theorem fixed_redraw (β t : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Fin n → Bool)
    (x : Fin n → Λ) {u v h : L → Option G} {e : L} (he : h e = none)
    (hb : buffered (· = e) u v)
    (hx : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1) :
    let Y := mixed β (source β R c b σ x) u v
    (∀ U, fasten (Finset.univ.erase e) h U e = none) ∧
      redraw β t Y (Finset.univ.erase e) h Y = Y := by
  intro Y
  refine ⟨fun U ↦ by simp [fasten,he], ?_⟩
  funext U
  let k := fasten (Finset.univ.erase e) h U
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) u v
  have hf (V) : Y (fill k V) = Y U := by
    apply buffered_miss β R c b σ x hb (fun l hl ↦ by subst l; exact hx)
    intro l hl
    simp [fill,k,fasten,hl]
  have hp : parent β k (fun V ↦ tilt Y t V * Y V) = parent β k (tilt Y t) * Y U := by
    unfold parent
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun V ↦ ?_)
    change wilsonBoltzmann4D χ β (fill k V) * (tilt Y t (fill k V) * Y (fill k V)) = _
    rw [hf,← mul_assoc]
    rfl
  change average β t Y k Y = _
  rw [average,meanAt,hp,mul_div_cancel_left₀ _ (denominator_pos β t hc k).ne']

end
end Aperanton.PinnedHeadTest4D
