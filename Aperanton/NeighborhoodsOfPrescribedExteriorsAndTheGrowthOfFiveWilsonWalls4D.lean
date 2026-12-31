import Aperanton.TheFirstWilsonWallWithArbitrarilyColdTwoLoopRemainders4D

/-!
# The exterior measure and the five wall costs

Keep both outside fields free to vary. The full Wilson densities are
normalized at each trial time. Positivity on an open set at a fixed cutoff
does not control its mass along a sequence of growing boxes.
-/

namespace Aperanton.WilsonWallNeighborhood4D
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
local notation "Pair" => (Ω × Ω)
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

def exterior (x : Λ) (R : ℕ) (V : Ω) (l : L) : Option G :=
  if torusInfDist M x l.1 ≤ 4 * R / 5 then none else some (V l)

omit [NeZero M] in
theorem cover (x : Λ) (R : ℕ) (V : Ω) : throughRadius x (4 * R / 5) (exterior x R V) := by
  intro l
  simp [exterior]

omit [NeZero M] in
theorem realize (x : Λ) (R : ℕ) {u : L → Option G} (h : throughRadius x (4 * R / 5) u) :
    exterior x R (fill u 1) = u := by
  funext l
  by_cases he : torusInfDist M x l.1 ≤ 4 * R / 5
  · simp [exterior,he,(h l).mpr he]
  have hv : u l ≠ none := mt (h l).mp he
  cases hl : u l with
  | none => contradiction
  | some z => simp [exterior,he,fill,hl]

omit [NeZero M] in
theorem fill_ct {P : Type} [TopologicalSpace P] (x : Λ) (R : ℕ)
    {V W : P → Ω} (hv : Continuous V) (hw : Continuous W) :
    Continuous (fun p ↦ fill (exterior x R (V p)) (W p)) := by
  apply continuous_pi
  intro l
  by_cases hl : torusInfDist M x l.1 ≤ 4 * R / 5
  · simp only [fill,exterior,ite_eq_left hl,Option.getD_none]
    exact (continuous_apply l).comp hw
  simp only [fill,exterior,ite_eq_right hl,Option.getD_some]
  exact (continuous_apply l).comp hv

def scoreAt (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) (z : Pair) :=
  origin β R c b σ x (exterior x R z.1) (exterior x R z.2)

theorem score_ct (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) :
    Continuous (fun p : Pair × Ω ↦ scoreAt β R c b σ x p.1 p.2) := by
  have h (Z : Pair → Ω) (hz : Continuous Z) :
      Continuous (fun p : Pair × Ω ↦ boundaryLog β (exterior x R (Z p.1)) p.2) :=
    ((continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp
      (fill_ct x R (hz.comp continuous_fst) continuous_snd)).log fun _ ↦
        (wilsonBoltzmann4D_pos _ _ _).ne'
  exact (((WilsonInnerRecord4D.head_cont β R c b σ x).comp continuous_snd).add
    (h Prod.snd continuous_snd)).sub (h Prod.fst continuous_fst)

theorem moving_mean {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    (β : ℝ) {Y : P → Ω → ℝ} (hy : Continuous (fun z : P × Ω ↦ Y z.1 z.2))
    {t : P → ℝ} (ht : Continuous t)
    {h : P → L → Option G} (hh : Continuous (fun z : P × Ω ↦ fill (h z.1) z.2))
    {f : P → Ω → ℝ} (hf : Continuous (fun z : P × Ω ↦ f z.1 z.2)) :
    Continuous (fun p ↦ average β (t p) (Y p) (h p) (f p)) := by
  have hk : Continuous (fun z : P × Ω ↦
      wilsonBoltzmann4D χ β (fill (h z.1) z.2)) :=
    (continuous_wilsonBoltzmann4D G (continuous_charPlaq G su2FundRep) β).comp hh
  have ha : Continuous (fun z : P × Ω ↦
      PinnedHeadTest4D.tilt (Y z.1) (t z.1) (fill (h z.1) z.2)) :=
    ((ht.comp continuous_fst).mul (hy.comp (continuous_fst.prodMk hh))).rexp
  have hb : Continuous (fun z : P × Ω ↦ f z.1 (fill (h z.1) z.2)) :=
    hf.comp (f := fun z : P × Ω ↦ (z.1,fill (h z.1) z.2)) (continuous_fst.prodMk hh)
  unfold average meanAt parent
  exact (continuous_integral_compact π₀ _ (hk.mul (ha.mul hb))).div
    (continuous_integral_compact π₀ _ (hk.mul ha)) fun p ↦
      (denominator_pos β (t p) (show Continuous (Y p) from
        hy.comp (continuous_const.prodMk continuous_id')) (h p)).ne'

theorem moving_prediction {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) {Y : P → Ω → ℝ}
    (hy : Continuous (fun z : P × Ω ↦ Y z.1 z.2)) {t : P → ℝ} (ht : Continuous t)
    {u : P → L → Option G} (hu : Continuous (fun z : P × Ω ↦ fill (u z.1) z.2))
    (T : Finset L) {V : P → Ω} (hv : Continuous V) :
    Continuous (fun p ↦ wallSignal β (t p) (Y p) (u p) T (V p)) := by
  have hpin : Continuous (fun z : P × Ω ↦ fill (fasten T (u z.1) (V z.1)) z.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ T
    · simp only [fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (hv.comp continuous_fst)
    simp only [fill,fasten,ite_eq_right hl]
    exact (continuous_apply l).comp hu
  have h₁ := moving_mean β (Y := Y) hy ht (h := fun p ↦ fasten T (u p) (V p)) hpin
    (f := Y) hy
  have h₂ := moving_mean β (Y := Y) hy ht (h := u) hu (f := Y) hy
  have hc (p) : Continuous (Y p) := hy.comp (continuous_const.prodMk continuous_id')
  simp_rw [CornerResponseWilson4D.center_redraw β _ (hc _)]
  exact h₁.sub h₂

theorem moving_energy {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) {Y : P → Ω → ℝ}
    (hy : Continuous (fun z : P × Ω ↦ Y z.1 z.2)) {t : P → ℝ} (ht : Continuous t)
    {u : P → L → Option G} (hu : Continuous (fun z : P × Ω ↦ fill (u z.1) z.2))
    (T : Finset L) :
    Continuous (fun p ↦ wallEnergy β (t p) (Y p) (u p) T) := by
  refine moving_mean β (Y := Y) hy ht (h := u) hu
    (f := fun p V ↦ wallSignal β (t p) (Y p) (u p) T V ^ 2) ?_
  exact (moving_prediction β (Y := fun z : P × Ω ↦ Y z.1)
    (hy.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (ht.comp continuous_fst) (u := fun z : P × Ω ↦ u z.1)
    (hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) T continuous_snd).pow 2

def first (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) (z : Pair) :=
  twoEnds β (scoreAt β R c b σ x z) (exterior x R z.1) (rim x R 0)

theorem moving_time {P : Type} [TopologicalSpace P] [CompactSpace P] [FirstCountableTopology P]
    {g : P → ℝ → ℝ} (hg : Continuous (fun z : P × I₁ ↦ g z.1 z.2)) :
    Continuous (fun z ↦ ∫ t in (0:ℝ)..1, ((1-t)^2 + t^2) * g z t) := by
  let _ := unit_finite
  have ht : Continuous (fun z : P × I₁ ↦ (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  have eq (z : P) := unit_time (fun t ↦ ((1-t)^2 + t^2) * g z t) 1
  simp_rw [eq,one_mul]
  exact continuous_integral_compact MeasureTheory.volume
    (fun z (r : I₁) ↦ ((1-(r:ℝ))^2 + (r:ℝ)^2) * g z r)
    ((((continuous_const.sub ht).pow 2).add (ht.pow 2)).mul hg)

set_option maxHeartbeats 600000 in
-- Specializing continuity to nested normalized wall integrals requires extra reduction.
theorem first_ct (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) :
    Continuous (first β R c b σ x) := by
  let Y := scoreAt β R c b σ x
  let u := fun z : Pair ↦ exterior x R z.1
  have hc (z) : Continuous (Y z) := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have eq : first β R c b σ x = fun z ↦
      ∫ t in (0:ℝ)..1, ((1-t)^2 + t^2) * wallEnergy β t (Y z) (u z) (rim x R 0) := by
    funext z
    exact ends_eq β (hc z) (u z) (rim x R 0)
  rw [eq]
  refine moving_time (g := fun z t ↦ wallEnergy β t (Y z) (u z) (rim x R 0)) ?_
  refine moving_energy (P := Pair × I₁) β (Y := fun z ↦ Y z.1)
    ?_ (t := fun z ↦ (z.2:ℝ)) (continuous_subtype_val.comp continuous_snd)
    (u := fun z ↦ u z.1) ?_ (rim x R 0)
  · exact (score_ct β R c b σ x).comp (f := fun z : (Pair × I₁) × Ω ↦ (z.1.1,z.2))
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact fill_ct x R (V := fun z : (Pair × I₁) × Ω ↦ z.1.1.1) (W := Prod.snd)
    ((continuous_fst.comp continuous_fst).comp continuous_fst) continuous_snd

def margin (β : ℝ) (R : ℕ) (c : Bool → ℝ) (x : Λ) (a : ℝ) (z : Pair) :=
  max 0 (min 1 (min
    (min (first β R c false false x z) (first β R c false true x z))
    (min (first β R c true false x z) (first β R c true true x z)) - a))

theorem margin_ct (β : ℝ) (R : ℕ) (c : Bool → ℝ) (x : Λ) (a : ℝ) :
    Continuous (margin β R c x a) := by
  unfold margin
  exact continuous_const.max (continuous_const.min
    ((((first_ct _ _ _ _ _ _).min (first_ct _ _ _ _ _ _)).min
      ((first_ct _ _ _ _ _ _).min (first_ct _ _ _ _ _ _))).sub continuous_const))

theorem margin_positive (β : ℝ) (R : ℕ) (c : Bool → ℝ) (x : Λ) (a : ℝ) (z : Pair) :
    0 < margin β R c x a z ↔ ∀ b σ, a < first β R c b σ x z := by
  simp only [margin,lt_max_iff,lt_self_iff_false,false_or,lt_min_iff,zero_lt_one,
    true_and,sub_pos,Bool.forall_bool]

theorem lower (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) (D : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (z : Pair) :
    first β R c b σ x z ≤ allEnds β q (scoreAt β R c b σ x z)
      (exterior x R z.1) (nearPair x R D) := by
  have hc : Continuous (scoreAt β R c b σ x z) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have he : nearPair x R D 0 = rim x R 0 := by ext; simp [nearPair,rim]
  have h := first_le β hq hc (exterior x R z.1) (nearPair x R D)
  rw [he] at h
  exact h

theorem initial_exact (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) (z : Pair) :
    allEnds β 0 (scoreAt β R c b σ x z) (exterior x R z.1) (nearPair x R 1) =
      first β R c b σ x z := by
  simp [allEnds,SignedOrderWilson4D.total,Finset.sum_range_succ,first,rim,nearPair]

def pairMass (A B : Ω → ℝ) (F : Pair → ℝ) (t : ℝ) (f : Pair → ℝ) :=
  (∫ z : Pair, Real.exp (A z.1 + B z.2 + t * F z) * f z ∂((π₀).prod π₀)) /
  ∫ z : Pair, Real.exp (A z.1 + B z.2 + t * F z) ∂((π₀).prod π₀)

theorem mass_floor {A B : Ω → ℝ} {F : Pair → ℝ} (ha : Continuous A) (hb : Continuous B)
    (hf : Continuous F)
    {f : Pair → ℝ} (hc : Continuous f) (hn : ∀ z, 0 ≤ f z) {z : Pair} (hz : 0 < f z) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ pairMass A B F t f := by
  let ν := (π₀).prod π₀
  have hp : (π₀).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hv : ν.IsOpenPosMeasure := by unfold ν; infer_instance
  let w := fun t (z : Pair) ↦ Real.exp (A z.1 + B z.2 + t * F z)
  have hw : Continuous (fun u : I₁ × Pair ↦ w (u.1:ℝ) u.2) :=
    (((ha.comp (continuous_fst.comp continuous_snd)).add
      (hb.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (hf.comp continuous_snd))).rexp
  have ht (t : I₁) : Continuous (w (t:ℝ)) := hw.comp (continuous_const.prodMk continuous_id')
  have hd (t : I₁) : 0 < ∫ y, w (t:ℝ) y ∂ν := integral_pos_cont (ht t) (fun _ ↦ Real.exp_pos _)
  have hm (t : I₁) : 0 < pairMass A B F t f := by
    refine div_pos ?_ (hd t)
    exact integral_pos_of_integrable_nonneg_nonzero ((ht t).mul hc)
      (integrable_cont ((ht t).mul hc)) (fun y ↦ mul_nonneg (Real.exp_pos _).le (hn y))
      (mul_pos (Real.exp_pos _) hz).ne'
  have ct : Continuous (fun t : I₁ ↦ pairMass A B F t f) :=
    (continuous_integral_compact ν _ (hw.mul (hc.comp continuous_snd))).div
      (continuous_integral_compact ν _ hw) (fun t ↦ (hd t).ne')
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ct.continuousOn
  exact ⟨_,hm s,fun t h ↦ hs (Set.mem_univ (⟨t,h⟩ : I₁))⟩

/-- Common pins in a single open set in the space of two outside fields.
The probability lower bound can depend on m and the tilting function. -/
theorem mass_schedule (c : Bool → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) :
    ∃ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) ∧ Tendsto db atTop atTop ∧
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
      let β := sched b₀ db m
      let M₂ := twoLoopTorusSide 1 K m
      let x := mid M₂ R
      ∃ f : ((Link4D (cube4 M₂) → G) × (Link4D (cube4 M₂) → G)) → ℝ,
        Continuous f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
        (∀ z, 0 < f z → ∀ (b σ : Bool) (D : ℕ) (q : ℝ), 0 ≤ q →
          (m:ℝ) < allEnds β q (scoreAt β R c b σ x z) (exterior x R z.1) (nearPair x R D)) ∧
        ∀ F, Continuous F → ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
          a ≤ pairMass (fun U ↦ β * heat U) (fun V ↦ β * heat V) F t f := by
  obtain ⟨db,hd,ht,h⟩ := diagonal_schedule c hK hb
  refine ⟨db,hd,ht,?_⟩
  filter_upwards [h] with m hm
  intro R β M₂ x
  obtain ⟨u,v,hu,hv,hf⟩ := hm
  let f := margin β R c x m
  have hc : Continuous f := margin_ct _ _ _ _ _
  have hn (z) : 0 ≤ f z ∧ f z ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨f,hc,hn,?_,?_⟩
  · intro z hz b σ D q hq
    exact ((margin_positive β R c x m z).mp hz b σ).trans_le (lower β R c b σ x D hq z)
  intro F hF
  refine mass_floor (continuous_const.mul heat_cont) (continuous_const.mul heat_cont)
    hF hc (fun z ↦ (hn z).1) (z := (fill u 1,fill v 1)) ?_
  apply (margin_positive β R c x m _).mpr
  intro b σ
  rw [← initial_exact]
  simp only [scoreAt,realize x R hu,realize x R hv]
  simpa only [zero_mul] using hf b σ 1 0 le_rfl

/-- A weighted obstruction contributes the weighted mass times its
height. The supremum over prescribed boundaries cannot replace that mass. -/
theorem integrated_lower (β : ℝ) (R : ℕ) (c : Bool → ℝ) (x : Λ) (a : ℝ)
    {F : Pair → ℝ} (hf : Continuous F) (t : ℝ) (b σ : Bool) :
    let H := fun U : Ω ↦ β * heat U
    let f := margin β R c x a
    a * pairMass H H F t f ≤
      pairMass H H F t (fun z ↦ f z * first β R c b σ x z) := by
  intro H f
  let w := fun z : Pair ↦ Real.exp (H z.1 + H z.2 + t * F z)
  have hh : Continuous H := continuous_const.mul heat_cont
  have hw : Continuous w :=
    (((hh.comp continuous_fst).add (hh.comp continuous_snd)).add (continuous_const.mul hf)).rexp
  have hd : 0 < ∫ z, w z ∂((π₀).prod π₀) := integral_pos_cont hw (fun _ ↦ Real.exp_pos _)
  have hc : Continuous f := margin_ct _ _ _ _ _
  unfold pairMass
  rw [← mul_div_assoc,← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ hd.le
  refine integral_mono (integrable_cont (continuous_const.mul (hw.mul hc)))
    (integrable_cont (hw.mul (hc.mul (first_ct _ _ _ _ _ _)))) ?_
  intro z
  by_cases hp : 0 < f z
  · have he := (margin_positive β R c x a z).mp hp b σ
    change a * (w z * f z) ≤ w z * (f z * first β R c b σ x z)
    rw [mul_comm a,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.le hp.le) (Real.exp_pos _).le
  have he : f z = 0 := le_antisymm (le_of_not_gt hp) (le_max_left _ _)
  simp [he]

/-- Here `P m d C` is a finite - cutoff test at the single remainder d,
monotone in the allowed budget C. The onset on the left can depend on
the entire remainder. -/
theorem local_band (P : ℕ → ℝ → ℝ → Prop)
    (mono : ∀ m d A B, A ≤ B → P m d A → P m d B) :
    (∀ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) → Tendsto db atTop (𝓝 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, P m (db m) C) ↔
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ᶠ m : ℕ in atTop,
      ∀ d : ℝ, -slopeC ≤ d → |d| < η → P m d C := by
  classical
  constructor
  · intro h
    by_contra hneg
    have hn (C η : ℝ) (hc : 0 ≤ C) (hη : 0 < η) : ¬ (∀ᶠ m : ℕ in atTop,
        ∀ d : ℝ, -slopeC ≤ d → |d| < η → P m d C) := fun h ↦ hneg ⟨C,η,hc,hη,h⟩
    have bad (k : ℕ) : ∃ m : ℕ, k ≤ m ∧ ∃ d : ℝ, -slopeC ≤ d ∧
        |d| < 1 / ((k:ℝ) + 1) ∧ ¬ P m d k := by
      by_contra! he
      apply hn k (1 / ((k:ℝ) + 1)) (by positivity) (by positivity)
      filter_upwards [eventually_ge_atTop k] with m hm using he m hm
    choose n hn' v hv hd hf using bad
    obtain ⟨φ,hφ,hs⟩ := strictMono_subseq_of_id_le hn'
    let u := n ∘ φ
    let db := fun j ↦ if e : ∃ i, u i = j then v (φ e.choose) else 0
    have he (i : ℕ) : db (u i) = v (φ i) := by
      have e : ∃ j, u j = u i := ⟨i,rfl⟩
      unfold db
      rw [dite_eq_left e,show e.choose = i from hs.injective e.choose_spec]
    have hl (j) : -slopeC ≤ db j := by
      unfold db
      split
      · exact hv _
      · exact neg_nonpos.mpr
          (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1.le
    have ht : Tendsto db atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := eventually_atTop.1
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
      filter_upwards [eventually_ge_atTop (u k)] with j hj
      rw [Real.dist_eq,sub_zero]
      by_cases hp : ∃ i, u i = j
      · obtain ⟨i,rfl⟩ := hp
        rw [he]
        exact (hd _).trans (hk (φ i) ((hs.le_iff_le.mp hj).trans (hφ.id_le i)))
      · simp [db,hp,hε]
    obtain ⟨C,_,hc⟩ := h db hl ht
    obtain ⟨i,hi,hi'⟩ := ((hs.tendsto_atTop.eventually hc).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).eventually
        (eventually_ge_atTop C))).exists
    change P (u i) (db (u i)) C at hi
    rw [he] at hi
    exact hf (φ i) (mono _ _ C _ hi' hi)
  rintro ⟨C,η,hc,hη,h⟩ db hd ht
  refine ⟨C,hc,?_⟩
  filter_upwards [h,ht.eventually (Metric.ball_mem_nhds _ hη)] with m hm he
  apply hm _ (hd m)
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using he

/-- Fixed D,P and normalization. The constants in the physical bound
are allowed to depend on the entire convergent sequence. -/
def checkAt (ℓ δ : ℝ) (M₁ : ℕ) [NeZero M₁] (b₀ : ℝ) (K : ℕ → ℕ) (D : ℕ) (P : ℝ)
    (c : Bool → ℝ) (m : ℕ) (d C : ℝ) : Prop :=
  let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
  let β := sched b₀ (fun _ ↦ d) m
  let M₂ := twoLoopTorusSide M₁ K m
  let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
  ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
    (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
  ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
    (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
    (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    (∑ j, allEnds β q (origin β R c (b j) (σ j) (x j) (u j) (v j))
      (u j) (nearPair (x j) R D)) ≤ C * n

theorem band_test (ℓ δ : ℝ) (M₁ : ℕ) [NeZero M₁] (b₀ : ℝ) (K : ℕ → ℕ) (D : ℕ) (P : ℝ)
    (c : Bool → ℝ) :
    let test := checkAt ℓ δ M₁ b₀ K D P c
    (∀ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) → Tendsto db atTop (𝓝 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, test m (db m) C) ↔
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ᶠ m : ℕ in atTop,
      ∀ d : ℝ, -slopeC ≤ d → |d| < η → test m d C := by
  intro test
  refine local_band test ?_
  intro m d A B hle h
  unfold test checkAt at h ⊢
  dsimp only at h ⊢
  intro n b σ x sep u v hu hv
  exact (h n b σ x sep u v hu hv).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))

open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)

theorem slope_match {d : ℕ} (F : FaithfulGaugeCarrier G d) (hf : F.c_R = 4) :
    faithfulOneLoopSlope F = slopeC ∧
      ∀ b₀ db, faithfulTwoLoopBetaSchedule F b₀ db = sched b₀ db := by
  have h : faithfulOneLoopSlope F = slopeC := by
    rw [faithfulOneLoopSlope,hf,oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2]
    ring
  refine ⟨h,fun b₀ db ↦ ?_⟩
  funext m
  unfold faithfulTwoLoopBetaSchedule twoLoopBetaSchedule
  rw [h]

def costSlope (b₀ : ℝ) := 2 * (b₀ + 3 * (slopeC * Real.log 2)) + 1

theorem beta_band {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) {db : ℕ → ℝ}
    (hd : ∀ m, -slopeC ≤ db m) {m R : ℕ} (hm : m ≤ R + 2) (hr : 1 ≤ R)
    (hup : db m ≤ 1) :
    |sched b₀ db m| ≤ costSlope b₀ * R := by
  have hs := (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h₁,h₂,_⟩ := twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd
  rw [abs_of_pos (h₂ m)]
  have ha := h₁ m
  have ht := Real.log_le_sub_one_of_pos (show 0 < b₀ / slopeC + m * Real.log 2 by linarith)
  have hz : slopeC * Real.log (b₀ / slopeC + m * Real.log 2) ≤ b₀ + m * (slopeC * Real.log 2) := by
    have h := mul_le_mul_of_nonneg_left ht hs.le
    rw [mul_sub,mul_add,mul_div_cancel₀ _ hs.ne'] at h
    linarith only [h,hs]
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hm' : (m:ℝ) ≤ 3 * R := by
    have : (m:ℝ) ≤ R + 2 := by exact_mod_cast hm
    linarith
  have hc : 0 < b₀ := by linarith
  unfold twoLoopBetaSchedule costSlope
  dsimp only
  linarith only [hz,hr',hup,hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (mul_pos hs hl).le,
    mul_le_mul_of_nonneg_right hm' (mul_pos hs hl).le,
    mul_le_mul_of_nonneg_left hr' hc.le]

/-- Depth varies with the number k of steps still to come. The factor
at the last step is deliberately nonzero, so every charged return is late. -/
def weight6 (k : ℕ) : ℝ :=
  ((k:ℝ) + 12) * ((k:ℝ) + 13) * ((k:ℝ) + 14) * ((k:ℝ) + 15) * ((k:ℝ) + 16) * ((k:ℝ) + 17)

def slice5 (k : ℕ) : ℝ :=
  6 * ((k:ℝ) + 13) * ((k:ℝ) + 14) * ((k:ℝ) + 15) * ((k:ℝ) + 16) * ((k:ℝ) + 17)

def horizon (k : ℕ) := k / 12 + 1

theorem weight_step (k : ℕ) :
    weight6 (k + 1) = weight6 k + slice5 k ∧
    slice5 k * (2 * (horizon k : ℝ)) ≤ weight6 k := by
  have h : 12 * (horizon k:ℝ) ≤ k + 12 := by
    exact_mod_cast (show 12 * horizon k ≤ k + 12 by unfold horizon; omega)
  unfold weight6 slice5
  constructor
  · push_cast; ring
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤
    ((k:ℝ) + 13) * ((k:ℝ) + 14) * ((k:ℝ) + 15) * ((k:ℝ) + 16) * ((k:ℝ) + 17) by positivity)
  linarith only [hm]

theorem terminal_share {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ} (hb : 2 * slopeC ≤ b₀)
    (hd : ∀ m, -slopeC ≤ db m) (ht : Tendsto db atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (D : ℕ) (c : Bool → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      let J := R / 32 - 4 * D
      weight6 0 * scalePrice (sched b₀ db m) R c ≤ ε * weight6 J := by
  let A := 1024 * (|(c false)⁻¹| + |(c true)⁻¹|)
  let B := |costSlope b₀|
  obtain ⟨k,hk⟩ := exists_nat_gt (weight6 0 * (A + 20736 * B) * 64^6 / ε)
  filter_upwards [eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (256 * D + k + 256)]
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
  have hb'' : weight6 0 * (A + 20736 * B) * 64^6 ≤ (R:ℝ) * ε :=
    (div_le_iff₀ hε).mp (hk.le.trans (by exact_mod_cast (show k ≤ R by omega)))
  have hw : (J:ℝ)^6 ≤ weight6 J := by
    unfold weight6
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hlast : (R:ℝ)^6 ≤ 64^6 * weight6 J := by
    exact (pow_le_pow_left₀ (by positivity) he 6).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hw (by norm_num))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 64^6)
  linarith only [mul_le_mul_of_nonneg_left ht'
    (show 0 ≤ 64^6 * weight6 0 by unfold weight6; positivity),
    mul_le_mul_of_nonneg_right hb'' (by positivity : 0 ≤ (R:ℝ)^5),
    mul_le_mul_of_nonneg_left hlast hε.le]

/-- The exact reciprocal price. A flat step at positive energy cannot occur
for the finite Wilson walls used below. -/
def price (I : ℕ → ℝ) (i : ℕ) := I i * I (i + 1) / (I (i + 1) - I i)

theorem step_charge {I : ℕ → ℝ} {i : ℕ} (ha : 0 ≤ I i) (hb : I i ≤ I (i + 1))
    (hz : I i = I (i + 1) → I (i + 1) = 0) :
    0 ≤ price I i ∧ (0 < I i → price I i * ((I i)⁻¹ - (I (i + 1))⁻¹) = 1) := by
  have hc := ha.trans hb
  refine ⟨div_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr hb),?_⟩
  intro hi
  have hj := hi.trans_le hb
  have he : 0 < I (i + 1) - I i := sub_pos.mpr (hb.lt_of_ne fun e ↦ hj.ne' (hz e))
  unfold price
  field_simp

theorem reciprocal {J : ℕ} (I : ℕ → ℝ)
    (h : ∀ i < J, 0 ≤ I i ∧ I i ≤ I (i + 1) ∧ (I i = I (i + 1) → I (i + 1) = 0)) :
    I 0 * (J:ℝ)^2 ≤ ∑ i ∈ Finset.range J, price I i := by
  have hn (i : ℕ) (hi : i ∈ Finset.range J) : 0 ≤ price I i := by
    obtain ⟨a,b,c⟩ := h i (Finset.mem_range.mp hi)
    exact (step_charge a b c).1
  by_cases hp : I 0 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)).trans (Finset.sum_nonneg hn)
  have h₀ := lt_of_not_ge hp
  have hi (i : ℕ) (he : i ≤ J) : 0 < I i := by
    induction i with
    | zero => exact h₀
    | succ i ih => exact (ih (by omega)).trans_le (h i he).2.1
  let g := fun i ↦ (I i)⁻¹ - (I (i + 1))⁻¹
  have hs : (∑ _i ∈ Finset.range J, (1:ℝ))^2 ≤
      (∑ i ∈ Finset.range J, price I i) * ∑ i ∈ Finset.range J, g i := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hn ?_ ?_
    · intro i he
      have hl := Finset.mem_range.mp he
      apply sub_nonneg.mpr
      simpa only [one_div] using one_div_le_one_div_of_le (hi i hl.le) (h i hl).2.1
    intro i he
    have hl := Finset.mem_range.mp he
    obtain ⟨a,b,c⟩ := h i hl
    rw [one_pow]
    exact ((step_charge a b c).2 (hi _ hl.le)).ge
  have he : (∑ i ∈ Finset.range J, g i) ≤ (I 0)⁻¹ := by
    have hd : g = fun i ↦ -(I (i + 1))⁻¹ - (-(I i)⁻¹) := by funext i; unfold g; ring
    rw [hd,Finset.sum_range_sub (fun i ↦ -(I i)⁻¹)]
    linarith only [inv_nonneg.mpr (hi J le_rfl).le]
  have hl := hs.trans (mul_le_mul_of_nonneg_left he (Finset.sum_nonneg hn))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,← div_eq_mul_inv,
    le_div_iff₀ h₀,mul_comm] at hl
  exact hl

theorem stepped (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i j : ℕ} (hl : i < j) (hj : j ≤ R / 32) :
    let Y := origin β R c b σ x u v
    let I := E β Y u x R
    0 ≤ I i ∧ I i ≤ I j ∧ (I i = I j → I j = 0) := by
  intro Y I
  have hc : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hn (k) : 0 ≤ I k := intervalIntegral.integral_nonneg zero_le_one
    fun t _ ↦ wall_nonneg β t hc u _
  let a := transmissionLoss β x R i j
  have ha : 0 < a := (guaranteed_bounds β (inclusion x R hl)).1
  have hd : I i ≤ (1 - a) * I j := by
    unfold I E
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (energy_time β hc u _)
      ((energy_time β hc u _).const_mul _) (fun t _ ↦ one_ring β t hr c b σ x hu hv hl hj)
  refine ⟨hn i,hd.trans (mul_le_of_le_one_left (hn j) (sub_le_self _ ha.le)),?_⟩
  intro eq
  exact le_antisymm (le_of_mul_le_mul_left (by linarith only [hd,eq] : a * I j ≤ a * 0) ha) (hn j)

theorem five_from_one (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {R D : ℕ} (hr : 128 ≤ R) (hd : 4 * D ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    allEnds β q Y u (nearPair x R D) ≤ 2 * E β Y u x R (4 * D) := by
  intro Y
  have hc : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have hz : 0 ≤ E β Y u x R (4 * D) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hc u _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (five_weights hq hq') hz)
  rw [Finset.sum_mul]
  unfold allEnds SignedOrderWilson4D.total
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)
  have he : nearPair x R D i = rim x R (i * D) := by
    ext l
    simp only [rim_mem,nearPair,Finset.mem_filter,Finset.mem_univ,true_and]
  change twoEnds β Y u (nearPair x R D i) ≤ _
  rw [he]
  have h := (two_sides β hc u (rim x R (i * D))).1
  rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y u (rim x R (i * D))),
    sub_self,sub_zero] at h
  have hle : i * D ≤ 4 * D := Nat.mul_le_mul_right D (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  refine h.trans ?_
  change E β Y u x R (i * D) ≤ E β Y u x R (4 * D)
  rcases hle.eq_or_lt with e|e
  · rw [e]
  exact (stepped β hr c b σ x hu hv e hd).2.1

def wallSeries (β : ℝ) (R D : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ) (u v : L → Option G) :=
  fun i ↦ E β (origin β R c b σ x u v) u x R (4 * D + i)

theorem all_five (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {R D J : ℕ} (hr : 128 ≤ R) (hd : 4 * D + J ≤ R / 32)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v) :
    let Y := origin β R c b σ x u v
    let I := wallSeries β R D c b σ x u v
    allEnds β q Y u (nearPair x R D) * (J:ℝ)^2 ≤
      2 * ∑ i ∈ Finset.range J, price I i := by
  intro Y I
  have hrec := reciprocal (J := J) I fun i hi ↦
    stepped β hr c b σ x hu hv (i := 4 * D + i) (j := 4 * D + (i + 1)) (by omega) (by omega)
  have hf : allEnds β q Y u (nearPair x R D) ≤ 2 * I 0 :=
    five_from_one β hq hq' hr (by omega) c b σ x hu hv
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (J:ℝ)),hrec]

/-- One conditional variance, under exactly the density of the parent. -/
def residual (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (A : Finset L) (f : Ω → ℝ) :=
  average β t Y u (fun V ↦ scatter β t Y (fasten A u V) f)

theorem residual_le (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U V, g (fill (fasten A u U) V) = g U) :
    residual β t Y u A f ≤ average β t Y u (fun V ↦ (f V - g V)^2) := by
  rw [← move_through β t (f := fun V ↦ (f V - g V)^2) hc ((hf.sub hg).pow 2) u A]
  have h₁ : Continuous (fun V ↦ scatter β t Y (fasten A u V) f) :=
    (redraw_cont β t hc (hf.pow 2) A u).sub ((redraw_cont β t hc hf A u).pow 2)
  refine ordered_mean β t hc u h₁ (redraw_cont β t hc (f := fun V ↦ (f V - g V)^2)
    ((hf.sub hg).pow 2) A u) ?_
  intro U
  let k := fasten A u U
  have he : average β t Y k (fun V ↦ (f V - g V)^2) =
      average β t Y k (fun V ↦ (f V - g U)^2) := by
    unfold average meanAt parent
    congr 1
    apply integral_congr_ae
    refine .of_forall fun V ↦ ?_
    let W := fill k V
    change wilsonBoltzmann4D χ β W * (PinnedHeadTest4D.tilt Y t W * (f W - g W)^2) =
      wilsonBoltzmann4D χ β W * (PinnedHeadTest4D.tilt Y t W * (f W - g U)^2)
    rw [show g W = g U from h U V]
  change scatter β t Y k f ≤ average β t Y k (fun V ↦ (f V - g V)^2)
  rw [he,shifted_square β t hc k hf]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem screened_next (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i j : ℕ} (hl : i < j) (hj : j ≤ R / 32) :
    let Y := origin β R c b σ x u v
    let F := wallSignal β t Y u (rim x R i)
    let Z := wallSignal β t Y u (rim x R j)
    average β t Y u (fun V ↦ F V * Z V) = wallEnergy β t Y u (rim x R i) := by
  intro Y F Z
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hi : (0 + 1) * j ≤ R / 32 := by simpa using hj
  obtain ⟨h₁,h₂⟩ := pair_buffer hr hi hu hv
  obtain ⟨h₃,h₄⟩ := pair_screen x R j 0
  have hy (U V : Ω) (h : ∀ l ∉ insidePair x R j 0, U l = V l) : Y U = Y V :=
    buffered_miss β R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) (fun _ ↦ x) h₁
      (fun l hh _ ↦ (h₂ l hh).2 x (Or.inl rfl)) U V h
  have hz : Z = wallSignal β t Y u (throughPair x R j 0) := by
    unfold Z rim
    rw [h₄]
    exact wall_thin β t hc (f := fun V ↦ Y V - average β t Y u Y) (hc.sub continuous_const)
      h₃ u (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
  have ht : rim x R i ⊆ throughPair x R j 0 := (inclusion x R hl).trans h₃.1
  have hf : Continuous F := wallSignal_cont β t hc u _
  rw [hz]
  have h := (wall_test β t hc hf u _ (signal_fixed β t Y u ht u)).symm.trans
    (wall_test β t hc hf u _ (signal_fixed β t Y u (Finset.Subset.refl _) u))
  simpa only [wallEnergy,sq,F] using h

/-- No product law or color reordering is needed. Keep any record A
containing the next paired wall, including the complement of an
arbitrary subset of the current wall. -/
theorem scaled_comparison (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i j : ℕ} (hl : i < j) (hj : j ≤ R / 32)
    {A : Finset L} (ha : rim x R j ⊆ A) (a : ℝ) :
    let Y := origin β R c b σ x u v
    let F := wallSignal β t Y u (rim x R i)
    residual β t Y u A F ≤ (1 - 2 * a) * wallEnergy β t Y u (rim x R i) +
      a^2 * wallEnergy β t Y u (rim x R j) := by
  intro Y F
  let Z := wallSignal β t Y u (rim x R j)
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  have hf : Continuous F := wallSignal_cont β t hc u _
  have hz : Continuous Z := wallSignal_cont β t hc u _
  have he (U V) : a * Z (fill (fasten A u U) V) = a * Z U :=
    congrArg (a * ·) (signal_fixed β t Y u ha u U V)
  refine (residual_le β t hc u A hf (g := fun V ↦ a * Z V) (continuous_const.mul hz) he).trans ?_
  have h : (fun V ↦ (F V - a * Z V)^2) =
      fun V ↦ F V^2 + ((-2 * a) * (F V * Z V) + a^2 * Z V^2) := by
    funext V; ring
  have hk : average β t Y u (fun V ↦ F V * Z V) = wallEnergy β t Y u (rim x R i) :=
    screened_next β t hr c b σ x hu hv hl hj
  rw [h,expectation_add β t hc u (f := fun V ↦ F V^2)
    (g := fun V ↦ (-2 * a) * (F V * Z V) + a^2 * Z V^2) (hf.pow 2)
    ((continuous_const.mul (hf.mul hz)).add (continuous_const.mul (hz.pow 2))),
    mean_linear β t hc u (f := fun V ↦ F V * Z V) (g := fun V ↦ Z V^2)
      (hf.mul hz) (hz.pow 2) (-2 * a) (a^2),hk]
  unfold wallEnergy
  unfold F Z
  exact le_of_eq (by ring)

theorem continuous_scatter {P : Type} [TopologicalSpace P] [CompactSpace P]
    [FirstCountableTopology P] (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {t : P → ℝ} (ht : Continuous t) {h : P → L → Option G}
    (hh : Continuous (fun z : P × Ω ↦ fill (h z.1) z.2))
    {f : P → Ω → ℝ} (hf : Continuous (fun z : P × Ω ↦ f z.1 z.2)) :
    Continuous (fun p ↦ scatter β (t p) Y (h p) (f p)) :=
  (integrate_parameter β hc ht (h := h) hh (f := fun p V ↦ f p V^2) (hf.pow 2)).sub
    ((integrate_parameter β hc ht (h := h) hh (f := f) hf).pow 2)

theorem residual_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T A : Finset L) :
    IntervalIntegrable (fun t ↦ residual β t Y u A (wallSignal β t Y u T))
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  have hh : Continuous (fun z : (I₁ × Ω) × Ω ↦ fill (fasten A u z.1.2) z.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ A
    · simp only [fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (continuous_snd.comp continuous_fst)
    simp only [fill,fasten,ite_eq_right hl]
    exact ((continuous_apply l).comp (pin_field u)).comp continuous_snd
  refine fixed_parameter β hc (t := fun t : I₁ ↦ (t:ℝ)) continuous_subtype_val u
    (f := fun t V ↦ scatter β t Y (fasten A u V) (wallSignal β t Y u T)) ?_
  exact continuous_scatter (P := I₁ × Ω) β hc
    (t := fun z ↦ (z.1:ℝ)) (continuous_subtype_val.comp continuous_fst)
    (h := fun z ↦ fasten A u z.2) hh (f := fun z ↦ wallSignal β z.1 Y u T)
    (signal_ct β hc u T ((continuous_subtype_val.comp continuous_fst).comp continuous_fst)
      continuous_snd)

def erased (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (blocks : Fin 19 → Finset L) :=
  (∑ d, ∫ t in (0:ℝ)..1, residual β t Y u (Finset.univ \ blocks d)
    (wallSignal β t Y u T)) / 19

theorem erase_bound (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i j : ℕ} (hl : i < j) (hj : j ≤ R / 32)
    {blocks : Fin 19 → Finset L} (hs : ∀ d, blocks d ⊆ rim x R i) (a : ℝ) :
    let Y := origin β R c b σ x u v
    let I := E β Y u x R
    erased β Y u (rim x R i) blocks ≤ (1 - 2 * a) * I i + a^2 * I j := by
  intro Y I
  have hc : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have he (d) : rim x R j ⊆ Finset.univ \ blocks d := by
    intro l h
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh ↦ hl.ne ?_⟩
    exact ((rim_mem _ _ _ _).mp (hs d hh)).symm.trans ((rim_mem _ _ _ _).mp h)
  have hb (d) : (∫ t in (0:ℝ)..1, residual β t Y u (Finset.univ \ blocks d)
      (wallSignal β t Y u (rim x R i))) ≤ (1 - 2 * a) * I i + a^2 * I j := by
    have h₁ := (energy_time β hc u (rim x R i)).const_mul (1 - 2 * a)
    have h₂ := (energy_time β hc u (rim x R j)).const_mul (a^2)
    unfold I E
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h₁ h₂]
    exact intervalIntegral.integral_mono_on zero_le_one (residual_time β hc u _ _)
      (h₁.add h₂) (fun t _ ↦ scaled_comparison β t hr c b σ x hu hv hl hj (he d) a)
  unfold erased
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 19)]
  refine (Finset.sum_le_sum fun d _ ↦ hb d).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

/-- A bound valid for all time dependent tests must in particular pay
this price on the true wall predictor. No upper bound on the supremum
is inferred from evaluating that one test. -/
theorem necessary_price (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i : ℕ} (hj : i + 1 ≤ R / 32)
    {blocks : Fin 19 → Finset L} (hs : ∀ d, blocks d ⊆ rim x R i)
    {N : ℝ} (hn : 0 ≤ N) :
    let Y := origin β R c b σ x u v
    let T := rim x R i
    let F := fun t ↦ wallSignal β t Y u T
    let I := E β Y u x R
    (∀ t, average β t Y u (F t) = 0) ∧
    ((∫ t in (0:ℝ)..1, covPath β Y u Set.univ (F t) t)^2 ≤ N * erased β Y u T blocks →
       price I i ≤ N) := by
  intro Y T F I
  have hc : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  refine ⟨fun t ↦ signal_zero β t hc u T,?_⟩
  have eq : (fun t ↦ covPath β Y u Set.univ (F t) t) =
      fun t ↦ wallEnergy β t Y u T := by
    funext t
    rw [wall_test β t hc (wallSignal_cont β t hc u T) u T
      (signal_fixed β t Y u (Finset.Subset.refl T) u)]
    simp only [wallEnergy,sq]
  rw [eq]
  intro h
  change I i ^ 2 ≤ _ at h
  have he : 0 ≤ I i ∧ I i ≤ I (i + 1) ∧ (I i = I (i + 1) → I (i + 1) = 0) :=
    stepped β hr c b σ x hu hv (Nat.lt_succ_self i) hj
  rcases he.1.eq_or_lt with hz|hp
  · simpa [price,← hz] using hn
  have hp' := hp.trans_le he.2.1
  have hg := he.2.1.lt_of_ne (fun h' ↦ hp'.ne' (he.2.2 h'))
  have hb : I i ^ 2 ≤ N * ((1 - 2 * (I i / I (i + 1))) * I i + (I i / I (i + 1))^2 * I (i + 1)) :=
    h.trans (mul_le_mul_of_nonneg_left
      (erase_bound β hr c b σ x hu hv (Nat.lt_succ_self i) hj hs _) hn)
  field_simp at hb
  unfold price
  rw [div_le_iff₀ (sub_pos.mpr hg)]
  linarith only [hb]

theorem physical_reciprocal {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Y := fun j ↦ mixed β (source β R c b σ x) (u j) (v j)
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let A := ∑ j, allEnds β q (Z j) (u j) (nearPair (x j) R D)
    let C := ∑ j, cleanPrice β q (Y j) (u j) 5 (E j)
    let U := ∑ j, ∑ i ∈ Finset.range J, price
      (wallSeries β R D c (b j) (σ j) (x j) (u j) (v j)) i
    A * (J:ℝ)^2 ≤ 2 * U ∧
    C * (J:ℝ)^2 ≤ ε / 4 * n * (J:ℝ)^2 + 6 * U := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hx hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  refine ⟨hqR,by unfold J; omega,?_⟩
  intro n b σ x sep u v hu hv E he Y Z A C U
  have hc : C ≤ 3 * A + ε * n / 4 := (hm.2 n b σ x sep u v hu hv E he).1
  have ha : A * (J:ℝ)^2 ≤ 2 * U := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      all_five β hq hq' hr (D := D) (J := J) (by unfold J; omega) c (b j) (σ j)
        (x j) (hu j) (hv j)
    rw [← Finset.sum_mul,← Finset.mul_sum] at hsum
    exact hsum
  exact ⟨ha,by linarith only [ha,mul_le_mul_of_nonneg_right hc (sq_nonneg (J:ℝ))]⟩

/-- The shell prices cannot have a bound uniform in the larger class
with a one - sided constraint on the schedule error. One row already
forces growth, for every allowed number of steps. -/
theorem broad_failure (c : Bool → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) :
    ∃ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) ∧ Tendsto db atTop atTop ∧
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
      let β := sched b₀ db m
      let M₂ := twoLoopTorusSide 1 K m
      let x := mid M₂ R
      ∃ u v : Link4D (cube4 M₂) → Option G, throughRadius x (4 * R / 5) u ∧
        throughRadius x (4 * R / 5) v ∧
        ∀ (b σ : Bool) (D J : ℕ), 0 < J → 4 * D + J ≤ R / 32 →
          (m:ℝ) * (J:ℝ)^2 <
            2 * ∑ i ∈ Finset.range J, price (wallSeries β R D c b σ x u v) i := by
  obtain ⟨db,hd,ht,h⟩ := diagonal_schedule c hK hb
  refine ⟨db,hd,ht,?_⟩
  filter_upwards [h,eventually_ge_atTop 7] with m hm he
  intro R β M₂ x
  have hr : 128 ≤ R := by
    unfold R
    rw [dyadic_radius]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨u,v,hu,hv,hf⟩ := hm
  refine ⟨u,v,hu,hv,?_⟩
  intro b σ D J hj hD
  have ha : (m:ℝ) < allEnds β 0 (origin β R c b σ x u v) u (nearPair x R D) := by
    simpa only [zero_mul] using hf b σ D 0 le_rfl
  exact (mul_lt_mul_of_pos_right ha (by positivity : 0 < (J:ℝ)^2)).trans_le
    (all_five β le_rfl (by norm_num) hr hD c b σ x hu hv)


/-- Eliminate the arbitrary test. Only autocorrelations of the actual
centered predictor will be needed, to finite depth. -/
def pairing (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (f g : Ω → ℝ) :=
  average β t Y u (fun V ↦ f V * g V)

theorem flip (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (f g : Ω → ℝ) :
    pairing β t Y u f g = pairing β t Y u g f := by
  unfold pairing
  simp_rw [mul_comm (f _) (g _)]

theorem pull (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U V, f (fill (fasten A u U) V) = f U) :
    pairing β t Y u f (redraw β t Y A u g) = pairing β t Y u f g := by
  unfold pairing
  rw [← move_through β t (f := fun V ↦ f V * g V) hc (hf.mul hg) u A]
  congr 1
  funext U
  simp only [redraw]
  rw [← expectation_scale β t hc _ hg (f U)]
  unfold average meanAt parent
  congr 1
  apply integral_congr_ae
  refine .of_forall fun V ↦ ?_
  let W := fill (fasten A u U) V
  change wilsonBoltzmann4D χ β W * (PinnedHeadTest4D.tilt Y t W * (f U * g W)) =
    wilsonBoltzmann4D χ β W * (PinnedHeadTest4D.tilt Y t W * (f W * g W))
  rw [show f W = f U from h U V]

theorem fixed_read (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (A : Finset L) (g : Ω → ℝ) (U V : Ω) :
    redraw β t Y A u g (fill (fasten A u U) V) = redraw β t Y A u g U := by
  have he : fasten A u (fill (fasten A u U) V) = fasten A u U := by
    funext l
    by_cases hl : l ∈ A <;> simp [fasten,hl,fill]
  simp only [redraw,he]

theorem paired_redraw (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (A : Finset L) (hf : Continuous f) (hg : Continuous g) :
    pairing β t Y u f (redraw β t Y A u g) =
      pairing β t Y u (redraw β t Y A u f) (redraw β t Y A u g) := by
  rw [flip β t Y u f,← pull β t hc u A (redraw_cont β t hc hg A u) hf
    (fixed_read β t Y u A g),flip]

theorem draw_sum (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    {g : Fin 19 → Ω → ℝ} (hg : ∀ i, Continuous (g i)) (s : Finset (Fin 19)) :
    average β t Y u (fun V ↦ ∑ i ∈ s, g i V) = ∑ i ∈ s, average β t Y u (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mean_on_fiber β t hc u _ _ (fun _ ↦ rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (expectation_add β t hc u (hg i) (continuous_finsetSum _ (fun j _ ↦ hg j))).trans
      (congrArg (_ + ·) ih)

def shellOp (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (B : Fin 19 → Finset L) (f : Ω → ℝ) :=
  redraw β t Y T u (fun V ↦ (1 / 19:ℝ) *
    ∑ d, redraw β t Y (Finset.univ \ B d) u f V)

theorem op_ct (β t : ℝ) {Y f : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (hf : Continuous f) :
    Continuous (shellOp β t Y u T B f) :=
  redraw_cont β t hc (continuous_const.mul
    (continuous_finsetSum _ (fun _ _ ↦ redraw_cont β t hc hf _ _))) _ _

theorem op_pair (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U V, f (fill (fasten T u U) V) = f U) :
    pairing β t Y u f (shellOp β t Y u T B g) = (1 / 19:ℝ) *
      ∑ d, pairing β t Y u f (redraw β t Y (Finset.univ \ B d) u g) := by
  let A := fun d ↦ Finset.univ \ B d
  let r := fun d ↦ redraw β t Y (A d) u g
  have hr (d) : Continuous (r d) := redraw_cont β t hc hg _ _
  change pairing β t Y u f (redraw β t Y T u (fun V ↦ (1 / 19:ℝ) * ∑ d, r d V)) =
    (1 / 19:ℝ) * ∑ d, pairing β t Y u f (r d)
  rw [pull β t (g := fun V ↦ (1 / 19:ℝ) * ∑ d, r d V) hc u T hf
     (continuous_const.mul (continuous_finsetSum _ (fun d _ ↦ hr d))) h]
  unfold pairing
  rw [show (fun V ↦ f V * ((1 / 19:ℝ) * ∑ d, r d V)) =
      fun V ↦ (1 / 19:ℝ) * ∑ d, f V * r d V by
    funext V; rw [mul_left_comm,← Finset.mul_sum]]
  rw [expectation_scale β t hc u (f := fun V ↦ ∑ d, f V * r d V)
    (continuous_finsetSum _ (fun d _ ↦ hf.mul (hr d))) (1 / 19:ℝ)]
  exact congrArg ((1 / 19:ℝ) * ·) (draw_sum β t hc u
    (g := fun d V ↦ f V * r d V) (fun d ↦ hf.mul (hr d)) _)

theorem op_symm (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U V, f (fill (fasten T u U) V) = f U)
    (k : ∀ U V, g (fill (fasten T u U) V) = g U) :
    pairing β t Y u f (shellOp β t Y u T B g) =
      pairing β t Y u g (shellOp β t Y u T B f) := by
  rw [op_pair β t hc u T B hf hg h,op_pair β t hc u T B hg hf k]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [paired_redraw β t hc u _ hf hg,paired_redraw β t hc u _ hg hf,flip]

theorem square_minorant (β t : ℝ) {Y f g : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (hf : Continuous f) (hg : Continuous g) (a : ℝ) :
    2 * a * pairing β t Y u f g - a^2 * pairing β t Y u f f ≤ pairing β t Y u g g := by
  have h := ordered_mean β t hc u
    (f := fun V ↦ (2 * a) * (f V * g V) + (-a^2) * (f V * f V))
    (g := fun V ↦ g V * g V)
    ((continuous_const.mul (hf.mul hg)).add (continuous_const.mul (hf.mul hf)))
    (hg.mul hg) (fun V ↦ by linarith only [sq_nonneg (g V - a * f V)])
  rw [mean_linear β t hc u (f := fun V ↦ f V * g V) (g := fun V ↦ f V * f V)
      (hf.mul hg) (hf.mul hf) (2 * a) (-a^2)] at h
  unfold pairing
  linarith only [h]

def Bridges (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T Z : Finset L) :=
  (∀ l ∈ Z, l ∉ T) ∧ ∀ t, pairing β t Y u (wallSignal β t Y u T)
    (wallSignal β t Y u Z) = wallEnergy β t Y u T

def amount (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L) :=
  ∫ t in (0:ℝ)..1, wallEnergy β t Y u T

theorem amount_order (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z) :
    amount β Y u T ≤ amount β Y u Z := by
  apply intervalIntegral.integral_mono_on zero_le_one (energy_time β hc u _) (energy_time β hc u _)
  intro t _
  have e := square_minorant β t hc u (wallSignal_cont β t hc u T)
    (wallSignal_cont β t hc u Z) 1
  rw [hh.2 t] at e
  have hs (A : Finset L) : pairing β t Y u (wallSignal β t Y u A) (wallSignal β t Y u A) =
      wallEnergy β t Y u A := by simp only [pairing,wallEnergy,sq]
  rw [hs,hs] at e
  linarith only [e]

theorem held_bridge (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {i j : ℕ} (hl : i < j) (hj : j ≤ R / 32) :
    Bridges β (origin β R c b σ x u v) u (rim x R i) (rim x R j) := by
  refine ⟨fun l h h' ↦ hl.ne ?_,fun t ↦ screened_next β t hr c b σ x hu hv hl hj⟩
  exact ((rim_mem _ _ _ _).mp h').symm.trans ((rim_mem _ _ _ _).mp h)

theorem op_lower (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z₁ : Finset L} (hh : Bridges β Y u T Z₁)
    {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) (a : ℝ) :
    let F := wallSignal β t Y u T
    2 * a * wallEnergy β t Y u T - a^2 * wallEnergy β t Y u Z₁ ≤
      pairing β t Y u F (shellOp β t Y u T B F) := by
  intro F
  let Z := wallSignal β t Y u Z₁
  have hf : Continuous F := wallSignal_cont β t hc u T
  have hz : Continuous Z := wallSignal_cont β t hc u _
  rw [op_pair β t hc u T B hf hf (signal_fixed β t Y u (Finset.Subset.refl T) u)]
  let w := 2 * a * wallEnergy β t Y u T - a^2 * wallEnergy β t Y u Z₁
  have hp (d) : w ≤ pairing β t Y u F (redraw β t Y (Finset.univ \ B d) u F) := by
    let A := Finset.univ \ B d
    have ha : Z₁ ⊆ A := fun l h ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun e ↦ hh.1 l h (hs d e)⟩
    have he : pairing β t Y u F Z = wallEnergy β t Y u T :=
      hh.2 t
    have h := square_minorant β t hc u hz (redraw_cont β t hc hf A u) a
    rw [pull β t hc u A hz hf (signal_fixed β t Y u ha u),flip β t Y u Z F,he] at h
    rw [paired_redraw β t hc u _ hf hf]
    have hzz : pairing β t Y u Z Z = wallEnergy β t Y u Z₁ := by
      simp only [pairing,Z,wallEnergy,sq]
    rw [hzz] at h
    exact h
  refine le_trans (b := (1 / 19:ℝ)*∑ _d : Fin 19, w) ?_
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hp d) (by norm_num))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change w ≤ _
  norm_num
  linarith

def chain (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (B : Fin 19 → Finset L) : ℕ → Ω → ℝ
  | 0 => wallSignal β t Y u T
  | n + 1 => shellOp β t Y u T B (chain β t Y u T B n)

theorem chain_fixed (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (B : Fin 19 → Finset L) (n : ℕ) (U V : Ω) :
    chain β t Y u T B n (fill (fasten T u U) V) = chain β t Y u T B n U := by
  cases n with
  | zero => exact signal_fixed β t Y u (Finset.Subset.refl T) u U V
  | succ n => exact fixed_read β t Y u T _ U V

theorem chain_ct (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) :
    Continuous (chain β t Y u T B n) := by
  induction n with
  | zero => exact wallSignal_cont β t hc u T
  | succ n ih => exact op_ct β t hc u T B ih

def traceAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (B : Fin 19 → Finset L) (n : ℕ) :=
  pairing β t Y u (chain β t Y u T B n) (chain β t Y u T B n)

theorem two_steps (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) (r : ℝ) :
    let H := traceAt β t Y u T B
    r * H (n + 1) - r * (r * H n) ≤ H (n + 2) - r * H (n + 1) := by
  intro H
  have h := square_minorant β t hc u (chain_ct β t hc u T B n)
    (chain_ct β t hc u T B (n + 2)) r
  have he : pairing β t Y u (chain β t Y u T B n) (chain β t Y u T B (n + 2)) = H (n + 1) :=
    op_symm β t hc u T B (chain_ct β t hc u T B n) (chain_ct β t hc u T B (n + 1))
      (chain_fixed _ _ _ _ _ _ _) (chain_fixed _ _ _ _ _ _ _)
  rw [he] at h
  change 2 * r * H (n + 1) - r^2 * H n ≤ H (n + 2) at h
  linarith only [h]

def regular (f : ℝ → Ω → ℝ) := Continuous (fun z : I₁ × Ω ↦ f z.1 z.2)

theorem regular_read (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (A : Finset L) {f : ℝ → Ω → ℝ} (hf : regular f) :
    regular (fun t ↦ redraw β t Y A u (f t)) := by
  have hh : Continuous (fun z : (I₁ × Ω) × Ω ↦ fill (fasten A u z.1.2) z.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l ∈ A
    · simp only [fill,fasten,ite_eq_left hl,Option.getD_some]
      exact (continuous_apply l).comp (continuous_snd.comp continuous_fst)
    simp only [fill,fasten,ite_eq_right hl]
    exact ((continuous_apply l).comp (pin_field u)).comp continuous_snd
  unfold regular at hf
  exact integrate_parameter β hc (P := I₁ × Ω)
    (t := fun z ↦ (z.1:ℝ)) (continuous_subtype_val.comp continuous_fst)
    (h := fun z ↦ fasten A u z.2) hh (f := fun z ↦ f z.1)
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

theorem trace_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) :
    IntervalIntegrable (fun t ↦ traceAt β t Y u T B n) MeasureTheory.volume 0 1 := by
  have h : regular (fun t ↦ chain β t Y u T B n) := by
    induction n with
    | zero =>
      exact signal_ct β hc u T (t := fun z : I₁ × Ω ↦ (z.1:ℝ))
        (continuous_subtype_val.comp continuous_fst) continuous_snd
    | succ n ih =>
      refine regular_read β hc u T
        (f := fun t V ↦ (1 / 19:ℝ)*∑ d, redraw β t Y (Finset.univ \ B d) u
          (chain β t Y u T B n) V) ?_
      unfold regular
      exact continuous_const.mul (continuous_finsetSum _ (fun d _ ↦
        regular_read β hc u (Finset.univ \ B d) ih))
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  unfold regular at h
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
    (f := fun t V ↦ chain β t Y u T B n V * chain β t Y u T B n V) (h.mul h)

def returns (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (B : Fin 19 → Finset L) (n : ℕ) :=
  ∫ t in (0:ℝ)..1, traceAt β t Y u T B n

theorem trace_step (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) (r : ℝ) :
    let H := returns β Y u T B
    r * H (n + 1) - r * (r * H n) ≤ H (n + 2) - r * H (n + 1) := by
  intro H
  have ht := trace_time β hc u T B
  have h := intervalIntegral.integral_mono_on zero_le_one
    (((ht (n + 1)).const_mul r).sub (((ht n).const_mul r).const_mul r))
    ((ht (n + 2)).sub ((ht (n + 1)).const_mul r))
    (fun t _ ↦ two_steps β t hc u T B n r)
  rw [intervalIntegral.integral_sub ((ht (n + 1)).const_mul r) (((ht n).const_mul r).const_mul r),
    intervalIntegral.integral_sub (ht (n + 2)) ((ht (n + 1)).const_mul r)] at h
  simp only [intervalIntegral.integral_const_mul] at h
  exact h

theorem first_step (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z₁ : Finset L} (hh : Bridges β Y u T Z₁)
    {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) (a : ℝ) (ha : 0 ≤ a) :
    let I := amount β Y u
    let H := returns β Y u T B
    H 0 = I T ∧ 2 * a * (2 * a * I T - a^2 * I Z₁) - a^2 * I T ≤ H 1 := by
  intro I H
  have e (t) : traceAt β t Y u T B 0 = wallEnergy β t Y u T := by
    simp only [traceAt,pairing,chain,wallEnergy,sq]
  refine ⟨intervalIntegral.integral_congr (fun t _ ↦ e t),?_⟩
  have h₁ := energy_time β hc u T
  have h₂ := energy_time β hc u Z₁
  have h₃ := (h₁.const_mul (2 * a)).sub (h₂.const_mul (a^2))
  have h₄ := h₁.const_mul (a^2)
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((h₃.const_mul (2 * a)).sub h₄) (trace_time β hc u T B 1) (fun t _ ↦ by
      let F := wallSignal β t Y u T
      have hf : Continuous F := wallSignal_cont β t hc u T
      have hd := square_minorant β t hc u hf (op_ct β t hc u T B hf) a
      have he : pairing β t Y u F F = wallEnergy β t Y u T := e t
      rw [he] at hd
      exact (sub_le_sub (mul_le_mul_of_nonneg_left
        (op_lower β t hc hh hs a) (by positivity : 0 ≤ 2 * a)) le_rfl).trans hd)
  rw [intervalIntegral.integral_sub (h₃.const_mul (2 * a)) h₄,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (h₁.const_mul (2 * a)) (h₂.const_mul (a^2))] at h
  simp only [intervalIntegral.integral_const_mul] at h
  exact h

/-- Finite cost, including step zero. Every summand is a squared
norm at the same tilt and has its own full predictive denominator. -/
def cost (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : Finset L)
    (B : Fin 19 → Finset L) (J : ℕ) :=
  ∑ n ∈ Finset.range J, returns β Y u T B n

theorem cost_nonneg (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : Finset L) (B : Fin 19 → Finset L) (J : ℕ) :
    0 ≤ cost β Y u T B J := by
  refine Finset.sum_nonneg fun n _ ↦ intervalIntegral.integral_nonneg zero_le_one ?_
  intro t _
  let f := chain β t Y u T B n
  have h : Continuous f := chain_ct β t hc u T B n
  rw [← mean_on_fiber β t hc u (fun _ ↦ 0) 0 (fun _ ↦ rfl)]
  exact ordered_mean β t hc u continuous_const (h.mul h) (fun V ↦ mul_self_nonneg _)

theorem finite_depth (H : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1)
    (h₀ : 0 ≤ H 0) (h₁ : r * H 0 ≤ H 1)
    (hs : ∀ n, r * H (n + 1) - r * (r * H n) ≤ H (n + 2) - r * H (n + 1))
    {J : ℕ} (hj : 0 < J) :
    H 0 ≤ (1 - r + 1 / (J : ℝ)) * ∑ n ∈ Finset.range J, H n := by
  have hi (i : ℕ) : r * H i ≤ H (i + 1) := by
    induction i with
    | zero => exact h₁
    | succ i ih => exact sub_nonneg.mp ((sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left ih hr)).trans (hs i))
  have hn (i : ℕ) : 0 ≤ H i := by
    induction i with
    | zero => exact h₀
    | succ i ih => exact (mul_nonneg hr ih).trans (hi i)
  let A := ∑ n ∈ Finset.range J, H n
  have hlow : ∃ i ∈ Finset.range J, H i ≤ 1 / (J : ℝ) * A := by
    by_contra! h
    have hc := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hj.ne') h
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
      mul_one_div_cancel (by positivity : (J : ℝ) ≠ 0),one_mul] at hc
    exact lt_irrefl _ hc
  obtain ⟨i,hj',hl⟩ := hlow
  have hd : H 0 - H i ≤ (1 - r) * A := by
    have h := Finset.sum_le_sum (s := Finset.range i) (f := fun j ↦ -H (j + 1) - (-H j))
      (g := fun j ↦ (1 - r) * H j) (fun j _ ↦ by linarith only [hi j])
    rw [Finset.sum_range_sub (fun j ↦ -H j),← Finset.mul_sum] at h
    have hw : (∑ j ∈ Finset.range i, H j) ≤ A := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Finset.mem_range.mp hj').le) (fun j _ _ ↦ hn j)
    exact le_trans (by linarith only [h] : H 0 - H i ≤ (1 - r)*∑ j ∈ Finset.range i, H j)
      (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht))
  change H 0 ≤ _ * A
  linarith only [hd,hl]

theorem single_return (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z₁ : Finset L} (hh : Bridges β Y u T Z₁)
    {J : ℕ} (hJ : 0 < J) {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) :
    let I := amount β Y u
    0 < I T → 1 ≤ cost β Y u T B J *
      (2 * ((I T)⁻¹ - (I Z₁)⁻¹) + 1 / (J : ℝ) * (I T)⁻¹) := by
  intro I hi
  have hp : I T ≤ I Z₁ := amount_order β hc hh
  have ht := hi.trans_le hp
  let a := I T / I Z₁
  have ha : 0 ≤ a := div_nonneg hi.le ht.le
  have he : a ≤ 1 := (div_le_one ht).mpr hp
  let H := returns β Y u T B
  have hi₁ : H 0 = I T ∧ 2 * a * (2 * a * I T - a^2 * I Z₁) - a^2 * I T ≤ H 1 :=
    first_step β hc hh hs a ha
  have h1 : a^2 * H 0 ≤ H 1 := by
    rw [hi₁.1]
    refine le_trans (le_of_eq ?_) hi₁.2
    unfold a
    field_simp
    ring
  have h := finite_depth H (sq_nonneg a)
    (by nlinarith only [he,ha,mul_nonneg ha (sub_nonneg.mpr he)]) (hi.le.trans hi₁.1.ge)
    h1 (fun n ↦ trace_step β hc u T B n (a^2)) hJ
  rw [hi₁.1] at h
  have hm : I T ≤ (2 * (1 - a) + 1 / (J : ℝ)) * cost β Y u T B J :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (1 - a)])
      (cost_nonneg β hc u T B J))
  have eq : 2 * ((I T)⁻¹ - (I Z₁)⁻¹) + 1 / (J : ℝ) * (I T)⁻¹ =
      (2 * (1 - a) + 1 / (J : ℝ)) * (I T)⁻¹ := by
    unfold a; field_simp
  rw [eq,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hi,one_mul,mul_comm]
  exact hm

theorem finite_chain {J : ℕ} (hJ : 0 < J) (I A : ℕ → ℝ)
    (h : ∀ i < J, I i ≤ I (i + 1) ∧ 0 ≤ A i ∧
      (0 < I i → 1 ≤ A i * (2 * ((I i)⁻¹ - (I (i + 1))⁻¹) + 1 / (J : ℝ) * (I i)⁻¹))) :
    I 0 * (J : ℝ)^2 ≤ 3 * ∑ i ∈ Finset.range J, A i := by
  have hn (i : ℕ) (hi : i ∈ Finset.range J) : 0 ≤ A i := (h i (Finset.mem_range.mp hi)).2.1
  by_cases hp : I 0 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)).trans
      (mul_nonneg (by norm_num) (Finset.sum_nonneg hn))
  have h₀ := lt_of_not_ge hp
  have hi (i : ℕ) (he : i ≤ J) : I 0 ≤ I i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (h i he).1
  let g := fun i ↦ (I i)⁻¹ - (I (i + 1))⁻¹
  let r := fun i ↦ 2 * g i + 1 / (J : ℝ) * (I i)⁻¹
  have hs : (∑ _i ∈ Finset.range J, (1:ℝ))^2 ≤
      (∑ i ∈ Finset.range J, A i) * ∑ i ∈ Finset.range J, r i := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hn ?_ ?_
    · intro i he
      have hl := Finset.mem_range.mp he
      have ht := h₀.trans_le (hi i hl.le)
      have hg : 0 ≤ g i := sub_nonneg.mpr (by
        simpa only [one_div] using one_div_le_one_div_of_le ht (h i hl).1)
      unfold r
      positivity
    intro i he
    have hl := Finset.mem_range.mp he
    rw [one_pow]
    exact (h i hl).2.2 (h₀.trans_le (hi i hl.le))
  have he : (∑ i ∈ Finset.range J, g i) ≤ (I 0)⁻¹ := by
    have hd : g = fun i ↦ -(I (i + 1))⁻¹ - (-(I i)⁻¹) := by funext i; unfold g; ring
    rw [hd,Finset.sum_range_sub (fun i ↦ -(I i)⁻¹)]
    linarith only [inv_nonneg.mpr (h₀.le.trans (hi J le_rfl))]
  have hu : (∑ i ∈ Finset.range J, 1 / (J : ℝ) * (I i)⁻¹) ≤ (I 0)⁻¹ := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 1 / (J : ℝ) * (I 0)⁻¹)
      (fun i e ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq ?_
    · simpa only [one_div] using one_div_le_one_div_of_le h₀ (hi i (Finset.mem_range.mp e).le)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
      mul_one_div_cancel (by positivity : (J : ℝ) ≠ 0),one_mul]
  have hv : (∑ i ∈ Finset.range J, r i) ≤ 3 * (I 0)⁻¹ := by
    unfold r
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [he,hu]
  have hl := hs.trans (mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg hn))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,← mul_assoc,
    ← div_eq_mul_inv,le_div_iff₀ h₀,mul_comm] at hl
  exact hl.trans_eq (mul_comm _ _)

def returnSum (β : ℝ) (R D J : ℕ) (c : Bool → ℝ) (b σ : Bool) (x : Λ)
    (u v : L → Option G) (B : ℕ → Fin 19 → Finset L) :=
  ∑ i ∈ Finset.range J, cost β (origin β R c b σ x u v) u (rim x R (4 * D + i)) (B i) J

/-- Only J finite powers are charged. No mixing or limiting argument. -/
theorem five_finite (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {R D J : ℕ} (hr : 128 ≤ R) (hd : 4 * D + J ≤ R / 32) (hJ : 0 < J)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {B : ℕ → Fin 19 → Finset L} (hs : ∀ i < J, ∀ d, B i d ⊆ rim x R (4 * D + i)) :
    let Y := origin β R c b σ x u v
    allEnds β q Y u (nearPair x R D) * (J : ℝ)^2 ≤
      6 * returnSum β R D J c b σ x u v B := by
  intro Y
  let I := wallSeries β R D c b σ x u v
  have hc : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have ht : I 0 * (J : ℝ)^2 ≤ 3 * returnSum β R D J c b σ x u v B := by
    refine finite_chain hJ I (fun i ↦ cost β Y u (rim x R (4 * D + i)) (B i) J) ?_
    intro i hi
    have h₁ : 4 * D + i < 4 * D + (i + 1) := by omega
    have h₂ : 4 * D + (i + 1) ≤ R / 32 := by omega
    exact ⟨(stepped β hr c b σ x hu hv h₁ h₂).2.1,cost_nonneg β hc u _ _ _,
      single_return β hc (held_bridge β hr c b σ x hu hv h₁ h₂) hJ (hs i hi)⟩
  have hf : allEnds β q Y u (nearPair x R D) ≤ 2 * I 0 :=
    five_from_one β hq hq' hr (by omega) c b σ x hu hv
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (J : ℝ)),ht]

theorem physical_returns {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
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
    let U := ∑ j, returnSum β R D J c (b j) (σ j) (x j) (u j) (v j) (B j)
    A * (J : ℝ)^2 ≤ 6 * U ∧
    C * (J : ℝ)^2 ≤ ε / 4 * n * (J : ℝ)^2 + 18 * U := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hx hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  refine ⟨hqR,by unfold J; omega,?_⟩
  intro n b σ x sep u v hu hv E he B hB Y Z A C U
  have hc : C ≤ 3 * A + ε * n / 4 := (hm.2 n b σ x sep u v hu hv E he).1
  have ha : A * (J : ℝ)^2 ≤ 6 * U := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      five_finite β hq hq' hr (D := D) (J := J) (by unfold J; omega) (by unfold J; omega)
        c (b j) (σ j) (x j) (hu j) (hv j) (hB j)
    rw [← Finset.sum_mul,← Finset.mul_sum] at hsum
    exact hsum
  exact ⟨ha,by linarith only [ha,mul_le_mul_of_nonneg_right hc (sq_nonneg (J : ℝ))]⟩

/-- The finite autocorrelation sums cannot have a bound uniform in the larger class
with a one - sided constraint on the schedule error. One row already
forces growth, for every allowed number of steps. -/
theorem returns_failure (c : Bool → ℝ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {b₀ : ℝ} (hb : 2 * slopeC ≤ b₀) :
    ∃ db : ℕ → ℝ, (∀ m, -slopeC ≤ db m) ∧ Tendsto db atTop atTop ∧
    ∀ᶠ m : ℕ in atTop,
      let R := uvAnnulusRadius 16 (twoLoopSpacing 1 1 m)
      let β := sched b₀ db m
      let M₂ := twoLoopTorusSide 1 K m
      let x := mid M₂ R
      ∃ u v : Link4D (cube4 M₂) → Option G, throughRadius x (4 * R / 5) u ∧
        throughRadius x (4 * R / 5) v ∧
        ∀ (b σ : Bool) (D J : ℕ), 0 < J → 4 * D + J ≤ R / 32 →
          ∀ (B : ℕ → Fin 19 → Finset (Link4D (cube4 M₂))),
          (∀ i < J, ∀ d, B i d ⊆ rim x R (4 * D + i)) →
          (m:ℝ) * (J : ℝ)^2 <
            6 * returnSum β R D J c b σ x u v B := by
  obtain ⟨db,hd,ht,h⟩ := diagonal_schedule c hK hb
  refine ⟨db,hd,ht,?_⟩
  filter_upwards [h,eventually_ge_atTop 7] with m hm he
  intro R β M₂ x
  have hr : 128 ≤ R := by
    unfold R
    rw [dyadic_radius]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) he
  obtain ⟨u,v,hu,hv,hf⟩ := hm
  refine ⟨u,v,hu,hv,?_⟩
  intro b σ D J hj hD B hB
  have ha : (m:ℝ) < allEnds β 0 (origin β R c b σ x u v) u (nearPair x R D) := by
    simpa only [zero_mul] using hf b σ D 0 le_rfl
  exact (mul_lt_mul_of_pos_right ha (by positivity : 0 < (J : ℝ)^2)).trans_le
    (five_finite β le_rfl (by norm_num) hr hD hj c b σ x hu hv hB)

open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)

def joined {n : ℕ} (x : Fin n → Λ) (R i : ℕ) :=
  Finset.univ.biUnion fun j ↦ rim (x j) R i

def blank : L → Option G := fun _ ↦ none

/-- A simultaneous observation on the torus. The buffer consists of all
links with base strictly between the two radii of each pair. -/
theorem joint_bridge (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    {i j : ℕ} (hl : i < j) (hj : j ≤ R / 32) :
    Bridges β (source β R c b σ x) blank (joined x R i) (joined x R j) := by
  let Y := source β R c b σ x
  let J := Finset.univ.biUnion fun k ↦ insidePair (x k) R j 0
  let A := Finset.univ.biUnion fun k ↦ throughPair (x k) R j 0
  have hc : Continuous Y := source_cont _ _ _ _ _ _
  have hs : screened J A := by
    constructor
    · intro l h
      obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨k,hk,(pair_screen (x k) R j 0).1.1 he⟩
    rintro p ⟨l,he,h⟩ w hw
    obtain ⟨k,hk,hd⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨k,hk,(pair_screen (x k) R j 0).1.2 p ⟨l,he,hd⟩ w hw⟩
  have hi : joined x R i ⊆ J := by
    intro l h
    obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨k,hk,inclusion (x k) R hl he⟩
  have h₁ (l) (h : l ∈ joined x R j) : l ∉ J := by
    intro hw
    obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hw
    have he' := (rim_mem _ _ _ _).mp he
    have ha' := (Finset.mem_filter.mp ha).2
    by_cases hr' : a = k
    · subst a
      omega
    have h' := torusInfDist_triangle (x a) l.1 (x k)
    rw [torusInfDist_symm M l.1 (x k)] at h'
    have hx := sep a k hr'
    unfold radius Nat.dist at he' ha'
    omega
  have h₂ : joined x R j = A \ J := by
    ext l
    constructor
    · intro h
      refine Finset.mem_sdiff.mpr ⟨?_,h₁ l h⟩
      obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simp only [(rim_mem _ _ _ _).mp he];omega⟩⟩
    intro h
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_biUnion.mpr ⟨k,hk,?_⟩
    unfold rim
    rw [(pair_screen (x k) R j 0).2]
    exact Finset.mem_sdiff.mpr ⟨he,fun h ↦ hn (Finset.mem_biUnion.mpr ⟨k,hk,h⟩)⟩
  have hy : ∀ U V : Ω, (∀ l ∉ J, U l = V l) → Y U = Y V := by
    apply outside_fixed (· ∈ J)
    intro l h
    obtain ⟨k,_,he⟩ := Finset.mem_biUnion.mp h
    refine (both_miss β R c b σ x l ?_).2
    have hh := (pair_buffer hr (i := 0) (D := j) (by simpa using hj)
      (cover (x k) R 1) (cover (x k) R 1)).2 l he
    intro a
    by_cases eq : a = k
    · exact hh.2 (x a) (.inl (congrArg x eq))
    exact hh.2 (x a) (.inr (sep a k eq))
  refine ⟨fun l h h' ↦ h₁ l h (hi h'),?_⟩
  intro t
  let F := wallSignal β t Y blank (joined x R i)
  have hz : wallSignal β t Y blank (joined x R j) = wallSignal β t Y blank A := by
    rw [h₂]
    exact wall_thin β t hc (f := fun V ↦ Y V - average β t Y blank Y)
      (hc.sub continuous_const) hs blank (fun _ _ h ↦ ⟨hy _ _ h,by rw [hy _ _ h]⟩)
  have hf : Continuous F := wallSignal_cont β t hc blank _
  change pairing β t Y blank F (wallSignal β t Y blank (joined x R j)) = _
  rw [hz]
  have eq₁ := wall_test β t hc hf blank A (signal_fixed β t Y blank (hi.trans hs.1) blank)
  have e := eq₁.symm.trans (wall_test β t hc hf blank (joined x R i)
    (signal_fixed β t Y blank (Finset.Subset.refl _) blank))
  simpa only [pairing,wallEnergy,sq,F] using e

/-- One clock, one joint signed score. No split into one law for each
center. The record is the union of the actual full layers. -/
theorem torus_five (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {R D J : ℕ} (hr : 128 ≤ R) (hd : 4 * D + J ≤ R / 32) (hJ : 0 < J)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    {B : ℕ → Fin 19 → Finset L} (hs : ∀ i < J, ∀ d, B i d ⊆ joined x R (4 * D + i)) :
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    allEnds β q Y blank T * (J : ℝ)^2 ≤
      6 * ∑ i ∈ Finset.range J, cost β Y blank (joined x R (4 * D + i)) (B i) J := by
  intro Y T
  have hc : Continuous Y := source_cont _ _ _ _ _ _
  let I := fun i ↦ amount β Y blank (joined x R (4 * D + i))
  let A := fun i ↦ cost β Y blank (joined x R (4 * D + i)) (B i) J
  have ht : I 0 * (J : ℝ)^2 ≤ 3 * ∑ i ∈ Finset.range J, A i := by
    refine finite_chain hJ I A ?_
    intro i hi
    have h₁ : 4 * D + i < 4 * D + (i + 1) := by omega
    have h₂ : 4 * D + (i + 1) ≤ R / 32 := by omega
    have hb := joint_bridge β hr c b σ x sep h₁ h₂
    exact ⟨amount_order β hc hb,cost_nonneg β hc blank _ _ _,
      single_return β hc hb hJ (hs i hi)⟩
  have hf : allEnds β q Y blank T ≤ 2 * I 0 := by
    have hz : 0 ≤ I 0 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ ↦ wall_nonneg β t hc blank _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (five_weights hq hq') hz)
    rw [Finset.sum_mul]
    unfold allEnds SignedOrderWilson4D.total
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)
    have h := (two_sides β hc blank (T i)).1
    rw [intervalIntegral.integral_comp_sub_left (f := fun t ↦ wallEnergy β t Y blank (T i)),
      sub_self,sub_zero] at h
    have hle : i * D ≤ 4 * D := Nat.mul_le_mul_right D (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    refine h.trans ?_
    change amount β Y blank (joined x R (i * D)) ≤ amount β Y blank (joined x R (4 * D))
    rcases hle.eq_or_lt with e|e
    · rw [e]
    exact amount_order β hc (joint_bridge β hr c b σ x sep e (by omega))
  change _ ≤ 6 * ∑ i ∈ Finset.range J, A i
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (J : ℝ)),ht]

theorem torus_returns {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
    ∀ B : ℕ → Fin 19 → Finset (Link4D (cube4 M₂)),
    (∀ i < J, ∀ d, B i d ⊆ joined x R (4 * D + i)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i * D)
    allEnds β q Y blank T * (J : ℝ)^2 ≤
      6 * ∑ i ∈ Finset.range J, cost β Y blank (joined x R (4 * D + i)) (B i) J := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    eventually_ge_atTop (256 + 160 * D)] with m hm hx hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  refine ⟨hqR,by unfold J; omega,?_⟩
  intro n b σ x sep B hB
  exact torus_five β hq hq' hr (D := D) (J := J) (by unfold J; omega) (by unfold J; omega)
    c b σ x (fun i j e ↦ hx.2.2.2 _ _ (sep i j e)) hB

/-- An even return is a signed pairing against the original score.
This equality does not require any invariance of the predictor. -/
theorem trace_signed (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) :
    traceAt β t Y u T B n = covPath β Y u Set.univ (chain β t Y u T B (2 * n)) t := by
  let F := chain β t Y u T B
  have hl (i j : ℕ) : pairing β t Y u (F i) (F j) = pairing β t Y u (F (i + j)) (F 0) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      have h : pairing β t Y u (F i) (F (j + 1)) = pairing β t Y u (F j) (F (i + 1)) :=
        op_symm β t hc u T B (chain_ct β t hc u T B i) (chain_ct β t hc u T B j)
          (chain_fixed _ _ _ _ _ _ _) (chain_fixed _ _ _ _ _ _ _)
      rw [h,flip,ih,show i + 1 + j = i + (j + 1) by omega]
  rw [wall_test β t hc (chain_ct β t hc u T B (2 * n)) u T (chain_fixed β t Y u T B (2 * n)),
    two_mul]
  exact hl n n

theorem trace_zero (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (n : ℕ) :
    average β t Y u (chain β t Y u T B n) = 0 := by
  induction n with
  | zero => exact signal_zero β t hc u T
  | succ n ih =>
    let F := chain β t Y u T B n
    let r := fun d ↦ redraw β t Y (Finset.univ \ B d) u F
    have hf : Continuous F := chain_ct β t hc u T B n
    have hr (d) : Continuous (r d) := redraw_cont β t hc hf _ _
    have hs : Continuous (fun V ↦ ∑ d, r d V) := continuous_finsetSum _ fun d _ ↦ hr d
    change average β t Y u (redraw β t Y T u (fun V ↦ (1 / 19:ℝ)*∑ d, r d V)) = 0
    rw [move_through β t (f := fun V ↦ (1 / 19:ℝ)*∑ d, r d V) hc (continuous_const.mul hs),
      expectation_scale β t hc u hs,draw_sum β t hc u hr]
    have h (d) : average β t Y u (r d) = 0 := (move_through β t hc hf u _).trans ih
    simp only [h,Finset.sum_const_zero,mul_zero]

theorem signed_cost (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : Finset L) (B : Fin 19 → Finset L) (J : ℕ) :
    cost β Y u T B J = ∑ n ∈ Finset.range J,
      ∫ t in (0:ℝ)..1, covPath β Y u Set.univ (chain β t Y u T B (2 * n)) t := by
  unfold cost returns
  simp_rw [trace_signed β _ hc]

theorem held_top (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (c : Bool → ℝ) (b σ : Bool) (x : Λ) {u v : L → Option G}
    (hu : throughRadius x (4 * R / 5) u) (hv : throughRadius x (4 * R / 5) v)
    {k : ℕ} (hk : k ≤ R / 32) :
    amount β (origin β R c b σ x u v) u (rim x R k) ≤ scalePrice β R c := by
  let Y := origin β R c b σ x u v
  have hy : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  have ho := one_range β hr hm c b σ x hu hv
  refine le_trans ?_ (held_pressure β hy u ho)
  exact intervalIntegral.integral_mono_on zero_le_one (energy_time β hy u _)
    ((remaining_cont β hy u).intervalIntegrable _ _) fun t _ ↦ wall_le β t hy u 0 ho
      (rim_order hr x hu hk) (fun _ he ↦ Finset.mem_toList.mpr he)

theorem torus_top (β : ℝ) {R : ℕ} (hr : 128 ≤ R) (hm : R / 2 < M)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ) (T : Finset L) :
    amount β (source β R c b σ x) blank T ≤ scalePrice β R c * n := by
  have hy := source_cont β R c b σ x
  have ho := PinnedHeadTest4D.oscillation β hm c b σ x
  have hv : admissibleOrder T.toList blank T :=
    ⟨Finset.nodup_toList _,fun e he ↦ ⟨rfl,Finset.mem_toList.mp he⟩⟩
  refine le_trans ?_ ((held_pressure β hy blank ho).trans ?_)
  · exact intervalIntegral.integral_mono_on zero_le_one (energy_time β hy blank _)
      ((remaining_cont β hy blank).intervalIntegrable _ _) fun t _ ↦ wall_le β t hy blank 0 ho
        hv (fun _ he ↦ Finset.mem_toList.mpr he)
  refine (tuple_price (by omega : 1 ≤ R) c b σ).trans ?_
  unfold scalePrice
  linarith only [show 0 ≤ 20736 * |β| * (R:ℝ)^3 * (n:ℝ) by positivity]

theorem late (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    {u : L → Option G} {T Z : Finset L} (hh : Bridges β Y u T Z)
    {B : Fin 19 → Finset L} (hs : ∀ d, B d ⊆ T) (k : ℕ) :
    weight6 (k + 1) * amount β Y u T ≤ weight6 k * amount β Y u Z +
      slice5 k * returns β Y u T B (horizon k) := by
  let H := returns β Y u T B
  let A := amount β Y u T
  let C := amount β Y u Z
  have hz : A ≤ C := amount_order β hc hh
  obtain ⟨he,h₁⟩ := first_step β hc hh hs 1 zero_le_one
  change H 0 = A at he
  change 2 * 1 * (2 * 1 * A - 1^2 * C) - 1^2 * A ≤ H 1 at h₁
  have hd (j : ℕ) : 2 * (A - C) ≤ H (j + 1) - H j := by
    induction j with
    | zero => linarith only [he,h₁]
    | succ j ih =>
      have ht := trace_step β hc u T B j 1
      change 1 * H (j + 1) - 1 * (1 * H j) ≤ H (j + 2) - 1 * H (j + 1) at ht
      linarith only [ht,ih]
  have hb := Finset.sum_le_sum (s := Finset.range (horizon k)) (fun j _ ↦ hd j)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub,he] at hb
  change weight6 (k + 1) * A ≤ weight6 k * C + slice5 k * H (horizon k)
  rw [(weight_step k).1]
  linarith only [mul_le_mul_of_nonneg_left hb (by unfold slice5; positivity : 0 ≤ slice5 k),
    mul_le_mul_of_nonneg_right (weight_step k).2 (sub_nonneg.mpr hz)]

def delayed (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (B : ℕ → Fin 19 → Finset L) (J : ℕ) :=
  ∑ i ∈ Finset.range J, slice5 (J - (i + 1)) * returns β Y u (T i) (B i) (horizon (J - (i + 1)))

theorem delayed_bound (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y)
    (u : L → Option G) (T : ℕ → Finset L) (B : ℕ → Fin 19 → Finset L) (J : ℕ)
    (hh : ∀ i < J, Bridges β Y u (T i) (T (i + 1)))
    (hs : ∀ i < J, ∀ d, B i d ⊆ T i) :
    weight6 J * amount β Y u (T 0) ≤ weight6 0 * amount β Y u (T J) +
      delayed β Y u T B J := by
  let F := fun i ↦ -(weight6 (J - i) * amount β Y u (T i))
  have hi (i : ℕ) (e : i ∈ Finset.range J) :
      F (i + 1) - F i ≤ slice5 (J - (i + 1)) *
        returns β Y u (T i) (B i) (horizon (J - (i + 1))) := by
    have he := Finset.mem_range.mp e
    have h := late β hc (hh i he) (hs i he) (J - (i + 1))
    rw [show J - (i + 1) + 1 = J - i by omega] at h
    unfold F
    linarith only [h]
  have h := Finset.sum_le_sum hi
  rw [Finset.sum_range_sub F] at h
  unfold F at h
  rw [Nat.sub_self,Nat.sub_zero] at h
  unfold delayed
  linarith only [h]

theorem five_late (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G) (T : ℕ → Finset L)
    {R D J : ℕ} (hd : 4 * D + J ≤ R / 32)
    (hh : ∀ i j, i < j → j ≤ R / 32 → Bridges β Y u (T i) (T j))
    {B : ℕ → Fin 19 → Finset L} (hs : ∀ i < J, ∀ d, B i d ⊆ T (4 * D + i)) :
    let T' := fun i ↦ T (4 * D + i)
    weight6 J * allEnds β q Y u (fun i ↦ T (i * D)) ≤
      2 * (weight6 0 * amount β Y u (T' J) + delayed β Y u T' B J) := by
  intro T'
  have ht := delayed_bound β hc u T' B J
    (fun i hi ↦ hh (4 * D + i) (4 * D + (i + 1)) (by omega) (by omega)) hs
  have hf : allEnds β q Y u (fun i ↦ T (i * D)) ≤ 2 * amount β Y u (T' 0) := by
    have hz : 0 ≤ amount β Y u (T' 0) :=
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
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ weight6 J by
    unfold weight6; positivity),ht]

theorem physical_delayed {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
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
      weight6 J * allEnds β q Z blank (fun i ↦ T (i * D)) ≤ ε / 4 * n * weight6 J +
        2 * delayed β Z blank (fun i ↦ T (4 * D + i)) B J) ∧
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
    let U := ∑ j, delayed β (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i)) (B j) J
    weight6 J * A ≤ ε / 4 * n * weight6 J + 2 * U ∧
    weight6 J * C ≤ ε * n * weight6 J + 6 * U) := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_ends (M₁ := M₁) hℓ hδ hb hd hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c ε hε
  filter_upwards [h c ε hε,eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK,
    terminal_share (M₁ := M₁) hℓ hδ hb hd ht hK D c (show 0 < ε / 8 by positivity),
    eventually_ge_atTop (256 + 160 * D)] with m hm hx he hm₀
  intro R β M₂ q J
  have h₀ : m + R / 2 ≤ R + 2 := hx.2.1
  have hr : 128 ≤ R := by omega
  have hq : 0 ≤ q := by unfold q; positivity
  have hqR : q * R ≤ 1 := hm.1
  have hq' : q ≤ 1 / 2 := by
    have ha : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
    linarith only [hqR,mul_le_mul_of_nonneg_left ha hq]
  refine ⟨hqR,by unfold J; omega,?_⟩
  have he' : weight6 0 * scalePrice β R c ≤ ε / 8 * weight6 J := he
  have hw : 0 ≤ weight6 0 := by unfold weight6; positivity
  have hw' : 0 ≤ weight6 J := by unfold weight6; positivity
  have hj : 4 * D + J ≤ R / 32 := by unfold J; omega
  have hM : R / 2 < M₂ := hx.2.2.1
  intro n b σ x sep
  constructor
  · intro B hB Z T
    have hp : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
      fun i j e ↦ hx.2.2.2 _ _ (sep i j e)
    have hw₁ := five_late β hq hq' (source_cont β R c b σ x) blank T hj
      (fun _ _ hl hu ↦ joint_bridge β hr c b σ x hp hl hu) hB
    have hm₁ := torus_top β hr hM c b σ x (T (4 * D + J))
    refine hw₁.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hm₁ hw,
      mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) n)]
  intro u v hu hv E hE B hB Y Z A C U
  have hc : C ≤ 3 * A + ε * n / 4 := (hm.2 n b σ x sep u v hu hv E hE).1
  have hs (j) :
      weight6 J * allEnds β q (Z j) (u j) (nearPair (x j) R D) ≤
      ε / 4 * weight6 J + 2 * delayed β (Z j) (u j) (fun i ↦ rim (x j) R (4 * D + i)) (B j) J := by
    have hz : Continuous (Z j) := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
    have h₁ := five_late β hq hq' hz (u j) (rim (x j) R) hj
      (fun _ _ hl he ↦ held_bridge β hr c (b j) (σ j) (x j) (hu j) (hv j) hl he) (hB j)
    have h₂ : nearPair (x j) R D = fun i ↦ rim (x j) R (i * D) := by
      funext i
      ext l
      simp [nearPair,rim]
    rw [h₂]
    refine h₁.trans ?_
    have h₃ := held_top β hr hM c (b j) (σ j) (x j) (hu j) (hv j) hj
    change amount β (Z j) (u j) (rim (x j) R (4 * D + J)) ≤ scalePrice β R c at h₃
    linarith only [mul_le_mul_of_nonneg_left h₃ hw,he']
  have ha : weight6 J * A ≤ ε / 4 * n * weight6 J + 2 * U := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hs j
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hsum
    exact hsum.trans_eq (by unfold U;ring)
  exact ⟨ha,by linarith only [ha,mul_le_mul_of_nonneg_left hc hw']⟩

end
end Aperanton.WilsonWallNeighborhood4D
