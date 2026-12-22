import Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D

/-!
# Conditional projections of a boundary signal

Apply every middle-layer conditional expectation once. Each projection
preserves the mean and the correlation with any function of the future
slice. Charge its squared movement to the error of predicting the
future. Away from an incident interaction a projection still respects
independence of a coordinate. A finite-degree estimate thus controls
the sum of single-link errors in the middle and neighborhood errors in
both outer slices. Each such neighborhood includes a full star.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D
  (center Reads Fits center_fits denom_pos patch patch_cont patch_right mass err err_nn)
open Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D

namespace Aperanton.LocalConditionalProjectionsOfABoundedWilsonSignal4D

section Sweep

variable {Y I Z : Type*} [Fintype I] [Fintype Z]

/-- The hypotheses concern one projection at a time. The error is
measured in squared units. -/
structure Rules (d : Y → Y → ℝ) (target : Y) (step : Z → Y → Y)
    (keep : Y → Prop) (free : I → Y → Prop) (sets : Z → I → Prop)
    (touch : Z → Finset I) : Prop where
  nn : ∀ f g, 0 ≤ d f g
  self : ∀ f, d f f = 0
  triangle : ∀ (m : ℕ) (b : ℝ) (f g h : Y), d g h ≤ (m + 1 : ℝ) * b →
    d f h ≤ (m + 1 + 1 : ℝ) * (b + d g f)
  reduce : ∀ j f, d f target = d f (step j f) + d (step j f) target
  contract : ∀ j f g, d (step j f) (step j g) ≤ d f g
  preserve : ∀ j f, keep f → keep (step j f)
  fresh : ∀ j i f, sets j i → free i (step j f)
  distant : ∀ j i f, i ∉ touch j → free i f → free i (step j f)

variable {d : Y → Y → ℝ} {target : Y} {step : Z → Y → Y}
    {keep : Y → Prop} {free : I → Y → Prop} {sets : Z → I → Prop}
    {touch : Z → Finset I}

open scoped Classical in
def countAt (touch : Z → Finset I) (s : Finset Z) (i : I) : ℕ :=
  (s.filter (fun j ↦ i ∈ touch j)).card

omit [Fintype Z] in
theorem sweep_aux (h : Rules d target step keep free sets touch)
    {K : ℕ} (hr : ∀ j, (touch j).card ≤ K)
    {start : Y} (hk : keep start)
    (hinit : ∀ i, (∀ j, ¬sets j i) → free i start) (s : Finset Z) :
    ∃ (f : Y) (r : I → Y) (b : I → ℝ),
      keep f ∧ d f target ≤ d start target ∧
      (∀ i, (∀ j, sets j i → j ∈ s) → free i (r i)) ∧
      (∀ i, 0 ≤ b i) ∧
      (∀ i, d f (r i) ≤ ((countAt touch s i : ℝ) + 1) * b i) ∧
      ∑ i, b i ≤ K * (d start target - d f target) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨start, fun _ ↦ start, fun _ ↦ 0, hk, le_rfl, fun i hh ↦ hinit i ?_,
      fun _ ↦ le_rfl, fun _ ↦ ?_, ?_⟩
    · exact fun j hj ↦ Finset.notMem_empty _ (hh j hj)
    · simp [h.self]
    · simp
  | @insert j s hj ih =>
    obtain ⟨f, r, b, hf, hf', hf₁, hb, hd, hs⟩ := ih
    let u := step j f
    let a := d f u
    let v (i : I) := if sets j i then u else if i ∈ touch j then r i else step j (r i)
    let w (i : I) := b i + (if i ∈ touch j then a else 0)
    have ha : 0 ≤ a := h.nn _ _
    have he : d f target = a + d u target := h.reduce j f
    have hw (i : I) : 0 ≤ w i :=
      add_nonneg (hb i) (by split <;> first | exact ha | exact le_rfl)
    refine ⟨u, v, w, h.preserve j f hf, le_trans (by linarith only [he, ha]) hf',
      ?_, hw, ?_, ?_⟩
    · intro i done'
      unfold v
      split
      · exact h.fresh _ _ _ ‹_›
      next hn =>
        have hfree : free i (r i) := hf₁ i fun k he' ↦
          (Finset.mem_insert.mp (done' k he')).resolve_left (by rintro rfl; contradiction)
        split
        · exact hfree
        · exact h.distant _ _ _ ‹_› hfree
    · intro i
      by_cases hji : sets j i
      · rw [show v i = u from ite_eq_left hji, h.self]
        exact mul_nonneg (by positivity) (hw i)
      by_cases ht : i ∈ touch j
      · have hc : countAt touch (insert j s) i = countAt touch s i + 1 := by
          unfold countAt
          simp [Finset.filter_insert, ht, hj]
        rw [hc, Nat.cast_add, Nat.cast_one]
        simp only [v, ite_eq_right hji, ite_eq_left ht, w]
        exact h.triangle _ _ _ _ _ (hd i)
      · have hc : countAt touch (insert j s) i = countAt touch s i := by
          unfold countAt
          simp [Finset.filter_insert, ht]
        simp only [v, ite_eq_right hji, ite_eq_right ht, w, add_zero, hc]
        exact (h.contract _ _ _).trans (hd i)
    · have hw' : ∑ i, w i = ∑ i, b i + (touch j).card * a := by
        unfold w
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp
      rw [hw']
      have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr j) : _ ≤ (K : ℝ)) ha
      rw [he] at hs
      linarith only [hs, hc]

omit [Fintype I] in
theorem countAt_le (touch : Z → Finset I) (i : I) {s : Finset Z}
    (h : ∀ j, i ∈ touch j → j ∈ s) : countAt touch univ i ≤ s.card := by
  classical
  exact Finset.card_le_card fun j hj ↦ h j (Finset.mem_filter.mp hj).2

theorem sweep (h : Rules d target step keep free sets touch)
    {K M : ℕ} (hr : ∀ j, (touch j).card ≤ K)
    (hc : ∀ i, countAt touch univ i ≤ M)
    {start : Y} (hk : keep start)
    (hinit : ∀ i, (∀ j, ¬sets j i) → free i start) :
    ∃ (f : Y) (r : I → Y), keep f ∧ d f target ≤ d start target ∧
      (∀ i, free i (r i)) ∧
      ∑ i, d f (r i) ≤ (M + 1 : ℝ) * K * (d start target - d f target) := by
  obtain ⟨f, r, b, hf, hf', hfree, hb, hd, hs⟩ := sweep_aux h hr hk hinit univ
  refine ⟨f, r, hf, hf', fun i ↦ hfree i fun _ _ ↦ mem_univ _, ?_⟩
  calc
    _ ≤ ∑ i, (M + 1 : ℝ) * b i := Finset.sum_le_sum fun i _ ↦
      (hd i).trans (mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr (hc i)) _) (hb i))
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (by positivity)

end Sweep

private lemma cInt {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "Z" => Link3D S
local notation "μS" => sliceHaar3D G S

abbrev Triple (S : Fin 3 → ℕ) := (Config S × Config S) × Config S
abbrev Obs (S : Fin 3 → ℕ) := C(Triple S, ℝ)

local notation "Ω" => Triple S
local notation "Y" => Obs S

def haar (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] : Measure (Triple S) :=
  ((sliceHaar3D G S).prod (sliceHaar3D G S)).prod (sliceHaar3D G S)

instance : IsFiniteMeasure (haar S) := by unfold haar; infer_instance

def loss (w f g : Y) := ∫ r, w r * (f r - g r) ^ 2 ∂haar S

def test (w f g : Y) := ∫ r, w r * f r * g r ∂haar S

def Outer (g : Y) : Prop := ∀ a y, g (a, y) = g (a, 1)

def Keeps (w start f : Y) : Prop :=
  (∀ r, |f r| ≤ 1) ∧ ∀ g, Outer g → test w f g = test w start g

def release (j : Z) (r : Ω) (x : X) : Ω :=
  (r.1, patch (univ.erase j) r.2 x)

theorem release_cont (j : Z) : Continuous (Function.uncurry (release j)) :=
  (continuous_fst.comp continuous_fst).prodMk
    ((patch_cont _).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

omit [∀ i, NeZero (S i)] in
theorem slice_cont (f : Y) (a : X × X) : Continuous (fun y ↦ f (a,y)) :=
  f.continuous.comp (continuous_const.prodMk continuous_id)

theorem loss_nn {w : Y} (hp : ∀ r, 0 < w r) (f g : Y) : 0 ≤ loss w f g :=
  integral_nonneg fun _ ↦ mul_nonneg (hp _).le (sq_nonneg _)

theorem loss_self (w f : Y) : loss w f f = 0 := by simp [loss]

theorem loss_triangle {w : Y} (hp : ∀ r, 0 < w r) (m : ℕ) (b : ℝ) (f g h : Y)
    (hh : loss w g h ≤ (m + 1 : ℝ) * b) :
    loss w f h ≤ (m + 1 + 1 : ℝ) * (b + loss w g f) := by
  let c : ℝ := m + 1
  have hc : 0 < c := by unfold c; positivity
  have he (r : Ω) :
      c * (w r * (f r - h r) ^ 2) ≤ (c + 1) * (w r * (g r - h r) ^ 2) +
        (c + 1) * c * (w r * (g r - f r) ^ 2) := by
    linear_combination mul_nonneg (hp r).le (sq_nonneg (g r - h r + c * (g r - f r)))
  have hi (x y : Y) (u : ℝ) : Integrable (fun r ↦ u * (w r * (x r - y r) ^ 2)) (haar S) :=
    cInt (continuous_const.mul (w.continuous.mul ((x.continuous.sub y.continuous).pow 2)))
  have hl := integral_mono (hi f h c) ((hi g h (c + 1)).add (hi g f ((c + 1) * c))) he
  simp only [Pi.add_apply] at hl
  rw [integral_add (hi g h _) (hi g f _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hl
  change c * loss w f h ≤ (c + 1) * loss w g h + (c + 1) * c * loss w g f at hl
  change loss w g h ≤ c * b at hh
  change loss w f h ≤ (c + 1) * _
  apply le_of_mul_le_mul_left _ hc
  linarith only [hl, mul_le_mul_of_nonneg_left hh (show 0 ≤ c + 1 by positivity)]

variable {w : Obs S} (hp : ∀ r, 0 < w r)

def project {w : Y} (hp : ∀ r, 0 < w r) (j : Z) (f : Y) : Y where
  toFun r := center (univ.erase j) (fun y ↦ w (r.1,y)) (fun y ↦ f (r.1,y)) r.2
  continuous_toFun := by
    have hw := w.continuous.comp (release_cont j)
    have hf := f.continuous.comp (release_cont j)
    refine (continuous_integral_compact μS (fun (r : Ω) x ↦
      w (release j r x) * f (release j r x)) (hw.mul hf)).div
      (continuous_integral_compact μS (fun (r : Ω) x ↦ w (release j r x)) hw) ?_
    exact fun r ↦ (denom_pos _ (slice_cont w r.1) (fun _ ↦ hp _) r.2).ne'

theorem project_fits (j : Z) (f : Y) (a : X × X) :
    Fits (univ.erase j) (fun y ↦ w (a,y)) (fun y ↦ f (a,y))
      (fun y ↦ project hp j f (a,y)) :=
  center_fits _ (slice_cont w a) (fun _ ↦ hp _) (slice_cont f a)

theorem project_bound (j : Z) {f : Y} (hf : ∀ r, |f r| ≤ 1) (r : Ω) :
    |project hp j f r| ≤ 1 := by
  have hc : Continuous (release j r) :=
    (release_cont j).comp (continuous_const.prodMk continuous_id)
  have hd : 0 < ∫ x, w (release j r x) ∂μS :=
    denom_pos _ (slice_cont w r.1) (fun _ ↦ hp _) _
  change |(∫ x, w (release j r x) * f (release j r x) ∂μS) / (∫ x, w (release j r x) ∂μS)| ≤ 1
  rw [abs_div, abs_of_pos hd, div_le_one hd]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (cInt (((w.continuous.comp hc).mul (f.continuous.comp hc)).abs))
    (cInt (w.continuous.comp hc)) fun x ↦ ?_
  rw [abs_mul, abs_of_pos (hp _)]
  exact mul_le_of_le_one_right (hp _).le (hf _)

theorem project_test (j : Z) (f g : Y) (hg : Outer g) :
    test w (project hp j f) g = test w f g := by
  let u := project hp j f
  have hi (v : Y) : Integrable (fun r ↦ w r * v r * g r) (haar S) :=
    cInt ((w.continuous.mul v.continuous).mul g.continuous)
  have hz (a : X × X) : ∫ y, w (a,y) * (f (a,y) - u (a,y)) * g (a,y) ∂μS = 0 :=
    (project_fits hp j f a).zero _ (slice_cont g a) fun y _ ↦
      (hg a _).trans (hg a y).symm
  apply sub_eq_zero.mp
  unfold test
  rw [← integral_sub (hi u) (hi f)]
  have he (r : Ω) : w r * u r * g r - w r * f r * g r =
      -(w r * (f r - u r) * g r) := by ring
  change ∫ r, w r * u r * g r - w r * f r * g r ∂haar S = 0
  simp_rw [he]
  rw [integral_neg, haar, integral_prod _ (cInt (f := fun r ↦ w r * (f r - u r) * g r)
    ((w.continuous.mul (f.continuous.sub u.continuous)).mul g.continuous))]
  simp_rw [hz, integral_zero, neg_zero]

theorem project_keeps (j : Z) {start f : Y} (hf : Keeps w start f) :
    Keeps w start (project hp j f) :=
  ⟨project_bound hp j hf.1, fun g hg ↦ (project_test hp j f g hg).trans (hf.2 g hg)⟩

theorem project_reduce (j : Z) (f : Y) {g : Y} (hg : Outer g) :
    loss w f g = loss w f (project hp j f) + loss w (project hp j f) g := by
  let u := project hp j f
  have hi (v z : Y) : Integrable (fun r ↦ w r * (v r - z r) ^ 2) (haar S) :=
    cInt (w.continuous.mul ((v.continuous.sub z.continuous).pow 2))
  unfold loss
  rw [← integral_add (hi f u) (hi u g), haar, integral_prod _ (hi f g)]
  erw [integral_prod _ ((hi f u).add (hi u g))]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp only [Pi.add_apply]
  have hc (v z : Y) : Integrable (fun y ↦ w (a,y) * (v (a,y) - z (a,y)) ^ 2) μS :=
    cInt ((slice_cont w a).mul (((slice_cont v a).sub (slice_cont z a)).pow 2))
  rw [integral_add (hc f u) (hc u g)]
  exact (project_fits hp j f a).pythagoras (slice_cont w a) (slice_cont f a)
    (slice_cont g a) fun y _ ↦ (hg a _).trans (hg a y).symm

theorem project_sub (j : Z) (f g : Y) :
    project hp j (f - g) = project hp j f - project hp j g := by
  ext r
  have hc : Continuous (release j r) :=
    (release_cont j).comp (continuous_const.prodMk continuous_id)
  have hi (v : Y) : Integrable (fun x ↦ w (release j r x) * v (release j r x)) μS :=
    cInt ((w.continuous.comp hc).mul (v.continuous.comp hc))
  change ((∫ x, w (release j r x) * (f (release j r x) - g (release j r x)) ∂μS) /
    (∫ x, w (release j r x) ∂μS)) = _
  simp_rw [mul_sub]
  rw [integral_sub (hi f) (hi g), sub_div]
  rfl

theorem project_contract (j : Z) (f g : Y) :
    loss w (project hp j f) (project hp j g) ≤ loss w f g := by
  have hl := project_reduce hp j (f - g) (g := 0) (fun _ _ ↦ rfl)
  have hn := loss_nn hp (f - g) (project hp j (f - g))
  have he := (le_add_of_nonneg_left hn).trans hl.ge
  rw [project_sub] at he
  simpa only [loss, ContinuousMap.sub_apply, ContinuousMap.zero_apply, sub_zero] using he

/-- Left, right and middle slice indices. -/
abbrev Slot (S : Fin 3 → ℕ) := Sum (Link3D S) (Bool × Link3D S)

local notation "I" => Slot S

def offset (S : Fin 3 → ℕ) (a : Option (Fin 3)) : Site3D S :=
  fun i ↦ if some i = a then 1 else 0

def near (j : Z) : Finset Z :=
  (univ : Finset (Option (Fin 3) × Option (Fin 3) × Fin 3)).image fun u ↦
    (j.1 - offset S u.1 + offset S u.2.1, u.2.2)

/-- On an outer slice erase a full neighborhood. This includes
all incoming and outgoing links of its base site. -/
def outside (e : Z) := (univ : Finset Z) \ near e

def changeAt (i : I) (r : Ω) (x : X) : Ω :=
  match i with
  | .inl e => release e r x
  | .inr (false,e) => ((patch (outside e) r.1.1 x, r.1.2), r.2)
  | .inr (true,e) => ((r.1.1, patch (outside e) r.1.2 x), r.2)

def Free (i : I) (f : Y) := ∀ (r : Ω) (x : X), f (changeAt i r x) = f r

theorem project_free (j : Z) (f : Y) : Free (.inl j) (project hp j f) :=
  fun r x ↦ (project_fits hp j f r.1).reads r.2 x

theorem release_change {j : Z} {i : I} (hi : i ≠ .inl j) (r : Ω) (x y : X) :
    release j (changeAt i r x) y = changeAt i (release j r y) x := by
  rcases i with e | ⟨_|_, e⟩
  · have hne : e ≠ j := by rintro rfl; contradiction
    change (r.1, patch (univ.erase j) (patch (univ.erase e) r.2 x) y) =
      (r.1, patch (univ.erase e) (patch (univ.erase j) r.2 y) x)
    congr 1
    funext z
    by_cases he : z = e
    · subst z; simp [patch, hne]
    · simp [patch, he]
  · rfl
  · rfl

def Separate (w : Y) (j : Z) (i : I) :=
  ∀ (r : Ω) (x y : X), w (release j (changeAt i r x) y) * w r =
    w (release j r y) * w (changeAt i r x)

theorem project_distant (j : Z) (i : I) (hi : i ≠ .inl j) (hw : Separate w j i)
    (f : Y) (hf : Free i f) : Free i (project hp j f) := by
  intro r x
  let q := changeAt i r x
  let c := w q / w r
  have hc : 0 < c := div_pos (hp _) (hp _)
  have he (y) : w (release j q y) = w (release j r y) * c := by
    unfold c
    rw [← mul_div_assoc]
    exact (eq_div_iff (hp r).ne').mpr (hw r x y)
  have hg (y) : f (release j q y) = f (release j r y) := by
    unfold q
    rw [release_change hi, hf]
  change (∫ y, w (release j q y) * f (release j q y) ∂μS) / (∫ y, w (release j q y) ∂μS) =
    (∫ y, w (release j r y) * f (release j r y) ∂μS) / (∫ y, w (release j r y) ∂μS)
  simp_rw [he, hg, mul_right_comm (w (release j r _) : ℝ) c]
  rw [integral_mul_const, integral_mul_const, mul_div_mul_right _ _ hc.ne']

def Middle (f : Y) : Prop := ∀ a y, f (a,y) = f ((1,1),y)

theorem middle_free {f : Y} (hf : Middle f) (i : I) (hi : ∀ j, ¬i = .inl j) :
    Free i f := by
  rcases i with e | ⟨_|_, e⟩
  · exact False.elim (hi e rfl)
  · exact fun r x ↦ (hf _ _).trans (hf _ _).symm
  · exact fun r x ↦ (hf _ _).trans (hf _ _).symm

include hp in
theorem local_projection {touch : Z → Finset I}
    (ht : ∀ j, Sum.inl j ∈ touch j)
    (hw : ∀ j i, i ∉ touch j → Separate w j i)
    {K M : ℕ} (hr : ∀ j, (touch j).card ≤ K)
    (hc : ∀ i, countAt touch univ i ≤ M)
    {start g : Y} (hk : ∀ r, |start r| ≤ 1) (hm : Middle start) (hg : Outer g) :
    ∃ (f : Y) (r : I → Y), Keeps w start f ∧ loss w f g ≤ loss w start g ∧
      (∀ i, Free i (r i)) ∧
      ∑ i, loss w f (r i) ≤ (M + 1 : ℝ) * K * (loss w start g - loss w f g) := by
  have rules : Rules (loss w) g (project hp) (Keeps w start) Free
      (fun j i ↦ i = .inl j) touch :=
    ⟨loss_nn hp, loss_self w, loss_triangle hp, fun j f ↦ project_reduce hp j f hg,
      project_contract hp, fun j _ h ↦ project_keeps hp j h,
      fun j i f h ↦ h.symm ▸ project_free hp j f, fun j i f h ↦
        project_distant hp j i (by rintro rfl; exact h (ht _)) (hw j i h) f⟩
  exact sweep rules hr hc ⟨hk, fun _ _ ↦ rfl⟩ (middle_free hm)

section Neighbors

open Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D
  (Incident face side log_law)

def touch (j : Z) : Finset I :=
  ((near j).image Sum.inl ∪ (near j).image (fun e ↦ Sum.inr (false,e))) ∪
    (near j).image (fun e ↦ Sum.inr (true,e))

omit [∀ i, NeZero (S i)] in
theorem near_size (j : Z) : (near j).card ≤ 48 := by
  apply Finset.card_image_le.trans
  simp

omit [∀ i, NeZero (S i)] in
theorem touch_size (j : Z) : (touch j).card ≤ 144 := by
  have h (f : Z → I) : ((near j).image f).card ≤ 48 := card_image_le.trans (near_size _)
  unfold touch
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (h _) (h _))) (h _))

omit [∀ i, NeZero (S i)] in
theorem near_symm {i j : Z} (h : i ∈ near j) : j ∈ near i := by
  obtain ⟨⟨a,b,c⟩, _, rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨(b,a,j.2), mem_univ _, ?_⟩
  ext1
  · dsimp; abel
  · rfl

omit [∀ i, NeZero (S i)] in
theorem self_touch (j : Z) : Sum.inl j ∈ touch j := by
  have hj : j ∈ near j := by
    refine Finset.mem_image.mpr ⟨(none,none,j.2), mem_univ _, ?_⟩
    simp
  simp [touch, hj]

theorem touch_count (i : I) : countAt touch univ i ≤ 48 := by
  rcases i with e | ⟨q,e⟩
  · refine (countAt_le _ _ (s := near e) ?_).trans (near_size e)
    intro j hj
    apply near_symm
    simpa [touch] using hj
  · refine (countAt_le _ _ (s := near e) ?_).trans (near_size e)
    intro j hj
    apply near_symm
    cases q <;> simpa [touch] using hj

theorem stars {e j : Z} (h : j.1 = e.1 ∨ shiftSite3D j.1 j.2 = e.1) :
    j ∉ outside e := by
  have he : j ∈ near e := by
    rcases h with h | h
    · refine Finset.mem_image.mpr ⟨(none,none,j.2), mem_univ _, ?_⟩
      ext1
      · dsimp; rw [sub_add_cancel, h]
      · rfl
    · refine Finset.mem_image.mpr ⟨(some j.2,none,j.2), mem_univ _, ?_⟩
      have hz : offset S none = 0 := by ext; simp [offset]
      ext1
      · dsimp
        rw [← h, hz, add_zero]
        funext a
        by_cases ha : a = j.2
        · subst a; simp [shiftSite3D, offset]
        · simp [shiftSite3D, offset, ha]
      · rfl
  simp [outside, he]

omit [∀ i, NeZero (S i)] in
theorem shift_offset (x : Site3D S) (a : Fin 3) :
    shiftSite3D x a = x + offset S (some a) := by
  funext i
  by_cases hi : i = a
  · subst i; simp [offset, shiftSite3D]
  · simp [offset, shiftSite3D, hi]

omit [∀ i, NeZero (S i)] in
theorem address {p : Plaquette3D S} {j : Z} (hj : Incident p j) :
    ∃ a, j.1 = p.1 + offset S a := by
  have hz : offset S none = 0 := by ext; simp [offset]
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨none, by simp [hz]⟩
  · exact ⟨some _, shift_offset _ _⟩
  · exact ⟨some _, shift_offset _ _⟩
  · exact ⟨none, by simp [hz]⟩

omit [∀ i, NeZero (S i)] in
theorem shared {p : Plaquette3D S} {i j : Z} (hi : Incident p i) (hj : Incident p j) :
    Sum.inl i ∈ touch j := by
  obtain ⟨a, ha⟩ := address hj
  obtain ⟨b, hb⟩ := address hi
  have he : i ∈ near j := by
    refine Finset.mem_image.mpr ⟨(a,b,i.2), mem_univ _, ?_⟩
    ext1
    · dsimp; rw [ha, hb, add_sub_cancel_right]
    · rfl
  simp [touch, he]

theorem no_face {p : Plaquette3D S} {j : Z} (hj : ¬ Incident p j)
    (k : ℕ) (t : ℝ) (y x : X) :
    face k t p (patch (univ.erase j) y x) = face k t p y := by
  unfold Incident at hj
  push Not at hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  simp [face, plaquetteHolonomy3D, patch, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄]

def Mixed (j : Z) (i : I) (f : Ω → ℝ) : Prop :=
  ∀ (r : Ω) (x y : X), f (release j (changeAt i r x) y) + f r =
    f (release j r y) + f (changeAt i r x)

variable {j : Link3D S} {i : Slot S} {u v : Triple S → ℝ}

theorem Mixed.add (hu : Mixed j i u) (hv : Mixed j i v) :
    Mixed j i (fun r ↦ u r + v r) := by
  intro r x y
  linear_combination hu r x y + hv r x y

theorem Mixed.sum {A : Type*} [Fintype A] {f : A → Ω → ℝ}
    (h : ∀ a, Mixed j i (f a)) : Mixed j i (fun r ↦ ∑ a, f a r) := by
  intro r x y
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ h a r x y

theorem Mixed.left (hu : ∀ r y, u (release j r y) = u r) : Mixed j i u := by
  intro r x y
  rw [hu, hu, add_comm]

theorem Mixed.right (hi : i ≠ Sum.inl j)
    (hu : ∀ r x, u (changeAt i r x) = u r) : Mixed j i u := by
  intro r x y
  rw [release_change hi, hu, hu]

theorem mixed_face (hi : i ∉ touch j) (k : ℕ) (t : ℝ) (p : Plaquette3D S) :
    Mixed j i (fun r ↦ face k t p r.2) := by
  by_cases hj : Incident p j
  · apply Mixed.right (by rintro rfl; exact hi (self_touch _))
    intro r x
    rcases i with e | ⟨_|_, e⟩
    · exact no_face (fun he ↦ hi (shared he hj)) _ _ _ _
    · rfl
    · rfl
  · exact Mixed.left fun r y ↦ no_face hj _ _ _ _

def fromSide (q : Bool) (r : Ω) : X := if q then r.1.2 else r.1.1

theorem mixed_side (hi : i ∉ touch j) (k : ℕ) (t : ℝ) (q : Bool) (e : Z) :
    Mixed j i (fun r ↦ side k t (fromSide q r) e r.2) := by
  by_cases he : e = j
  · subst e
    have hn : i ≠ Sum.inl j := by rintro rfl; exact hi (self_touch _)
    apply Mixed.right hn
    intro r x
    rcases i with e | ⟨_|_, e⟩
    · have hne : j ≠ e := by rintro rfl; contradiction
      simp [side, fromSide, changeAt, release, patch, hne]
    · have hne : j ∈ outside e := by
        have he : e ∉ near j := by intro h; exact hi (by simp [touch, h])
        exact mem_sdiff.mpr ⟨mem_univ _, fun h ↦ he (near_symm h)⟩
      cases q <;> simp [side, fromSide, changeAt, patch, hne]
    · have hne : j ∈ outside e := by
        have he : e ∉ near j := by intro h; exact hi (by simp [touch, h])
        exact mem_sdiff.mpr ⟨mem_univ _, fun h ↦ he (near_symm h)⟩
      cases q <;> simp [side, fromSide, changeAt, patch, hne]
  · apply Mixed.left
    intro r y
    simp [side, release, patch, he, fromSide]

local notation "law₃" =>
  Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D.law

theorem law_separate {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {c : X × X → ℝ} (hc : ∀ a, 0 < c a)
    (hw : ∀ r, w r = c r.1 * law₃ k t r.1.1 r.1.2 r.2)
    (hi : i ∉ touch j) : Separate w j i := by
  have hpos (r : Ω) :=
    Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D.law_pos k ht r.1.1 r.1.2 r.2
  have hw' (r : Ω) : 0 < w r := by rw [hw]; exact mul_pos (hc _) (hpos r)
  let H : X → ℝ := halfSpat3D G R t k
  have hl : Mixed j i (fun r ↦ Real.log (w r)) := by
    have he (r : Ω) : Real.log (w r) =
        (Real.log (c r.1) + (Real.log (H r.1.1) + Real.log (H r.1.2))) +
        ∑ p, face k t p r.2 + (∑ e, side k t (fromSide false r) e r.2) +
          ∑ e, side k t (fromSide true r) e r.2 := by
      rw [hw, Real.log_mul (hc _).ne' (hpos r).ne', log_law k ht]
      simp only [fromSide, Bool.false_eq_true, ite_false, ite_true, H, add_assoc]
    simp_rw [he]
    exact (((Mixed.left (fun _ _ ↦ rfl)).add
      (Mixed.sum (f := fun p r ↦ face k t p r.2) (mixed_face hi k t))).add
      (Mixed.sum (f := fun e r ↦ side k t (fromSide false r) e r.2)
        (mixed_side hi k t false))).add
      (Mixed.sum (f := fun e r ↦ side k t (fromSide true r) e r.2) (mixed_side hi k t true))
  intro r x y
  have he := congrArg Real.exp (hl r x y)
  simpa only [Real.exp_add, Real.exp_log (hw' _)] using he

theorem law_projection {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {c : X × X → ℝ} (hc : ∀ a, 0 < c a)
    (hw : ∀ r, w r = c r.1 * law₃ k t r.1.1 r.1.2 r.2)
    {start g : Y} (hk : ∀ r, |start r| ≤ 1) (hm : Middle start) (hg : Outer g) :
    ∃ (f : Y) (r : I → Y), Keeps w start f ∧ loss w f g ≤ loss w start g ∧
      (∀ i, Free i (r i)) ∧
      ∑ i, loss w f (r i) ≤ 7056 * (loss w start g - loss w f g) := by
  have hw' (r : Ω) : 0 < w r := by
    rw [hw]
    exact mul_pos (hc _)
      (Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D.law_pos
        k ht _ _ _)
  simpa only [Nat.cast_ofNat, show ((48 : ℝ) + 1) * 144 = 7056 by norm_num] using
    local_projection hw' self_touch (fun _ _ h ↦ law_separate ht hc hw h)
      touch_size touch_count hk hm hg

end Neighbors

section Signal

variable {t : ℝ} {k : ℕ} {b : Modes S k}

local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "V" => vacuum S t k b

variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)
    (x : Config S) (N n : ℕ)

local notation "W" => law ht hb x N
local notation "J" => link ht hb x N
local notation "U" => signal ht hb x N

def density (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) : Y where
  toFun r := link ht hb x N n r.1.1 r.2 * link ht hb x N (n + 1) r.2 r.1.2 /
    law ht hb x N (n + 1) r.2
  continuous_toFun :=
    (((link_cont ht hb x N n).comp ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd)).mul ((link_cont ht hb x N (n + 1)).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).div
          ((law_cont ht hb x N (n + 1)).comp continuous_snd)
          (fun _ ↦ (law_pos ht hb x N _ _).ne')

def current (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) : Y :=
  ⟨fun r ↦ signal ht hb x N (n + 1) r.2, (signal_cont ht hb x N (n + 1)).comp continuous_snd⟩

def nextScore (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) : Y :=
  ⟨fun r ↦ signal ht hb x N (n + 1 + 1) r.1.2,
    (signal_cont ht hb x N (n + 1 + 1)).comp (continuous_snd.comp continuous_fst)⟩

local notation "ρ" => density ht hb x N n
local notation "A" => current ht hb x N n
local notation "B" => nextScore ht hb x N n

theorem density_pos (r : Ω) : 0 < ρ r :=
  div_pos (mul_pos (link_pos ht hb x N _ _ _) (link_pos ht hb x N _ _ _))
    (law_pos ht hb x N _ _)

def ends (ht : 0 ≤ t) (hb : E b = Λ) (x : X) (N n : ℕ) (a : X × X) :=
  vacuum S t k b a.1 * vacuum S t k b a.2 * forward ht hb x N n a.1 *
    backward ht hb x N (n + 1 + 1) a.2 / gramTopEig G S R t k ^ 2

theorem ends_pos (a : X × X) : 0 < ends ht hb x N n a :=
  div_pos (mul_pos (mul_pos (mul_pos (vacuum_pos S t k ht hb _)
    (vacuum_pos S t k ht hb _)) (forward_pos ht hb x N n _))
    (backward_pos ht hb x N _ _)) (sq_pos_of_pos (gramTopEig_pos G R ht S k))

theorem density_eq (r : Ω) :
    ρ r = ends ht hb x N n r.1 *
      Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D.law k t
        r.1.1 r.1.2 r.2 := by
  have h₁ := (vacuum_pos S t k ht hb r.2).ne'
  have h₂ := (forward_pos ht hb x N (n + 1) r.2).ne'
  have h₃ := (backward_pos ht hb x N (n + 1) r.2).ne'
  have h₄ := (gramTopEig_pos G R ht S k).ne'
  change J n r.1.1 r.2 * J (n + 1) r.2 r.1.2 / W (n + 1) r.2 = _
  unfold link law ends Aperanton.SimultaneousLocalRotationResponsesOfTheWilsonTransition4D.law
  rw [pair_symm r.2 r.1.2]
  unfold Aperanton.HybridWilsonSlicesWithSmallTotalSingleLinkVariance4D.pair
  field_simp

theorem marginal (y z : X) : ∫ u, ρ ((u,z),y) ∂μS = J (n + 1) y z := by
  change (∫ u, J n u y * J (n + 1) y z / W (n + 1) y ∂μS) = _
  rw [integral_div, integral_mul_const, second ht hb x N n y,
    mul_div_cancel_left₀ _ (law_pos ht hb x N _ _).ne']

theorem on_pair {f : X → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ r, ρ r * f r.2 r.1.2 ∂haar S = ∫ y, ∫ z, J (n + 1) y z * f y z ∂μS ∂μS := by
  have hc : Continuous (fun r ↦ ρ r * f r.2 r.1.2) :=
    (ρ).continuous.mul (hf.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  rw [haar, integral_prod_symm _ (cInt hc)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hi : Continuous (fun a : X × X ↦ ρ (a,y) * f y a.2) :=
    hc.comp (continuous_id.prodMk continuous_const)
  change (∫ a : X × X, ρ (a,y) * f y a.2 ∂(μS).prod μS) =
    ∫ z, J (n + 1) y z * f y z ∂μS
  rw [integral_prod_symm _ (cInt hi)]
  simp_rw [integral_mul_const, marginal ht hb x N n]

theorem middle_loss : loss ρ A B = dissipation ht hb x N (n + 1) :=
  on_pair ht hb x N n (f := fun y z ↦ (U (n + 1) y - U (n + 1 + 1) z) ^ 2)
    ((((signal_cont ht hb x N _).comp continuous_fst).sub
      ((signal_cont ht hb x N _).comp continuous_snd)).pow 2)

theorem density_mass (hn : n + 1 < N) : ∫ r, ρ r ∂haar S = Λ := by
  simpa only [mul_one, first ht hb x N hn, law_mass ht hb x N hn.le] using
    on_pair ht hb x N n (f := fun _ _ ↦ 1) continuous_const

theorem current_mean (hn : n + 1 < N) : test ρ A 1 = 0 := by
  have he := on_pair ht hb x N n (f := fun y _ ↦ U (n + 1) y)
    ((signal_cont ht hb x N _).comp continuous_fst)
  rw [link_first ht hb x N hn, law_centered ht hb x N hn.le] at he
  simp only [test, ContinuousMap.one_apply, mul_one]
  exact he

theorem current_test : test ρ A B = variance ht hb x N (n + 1 + 1) := by
  have he := on_pair ht hb x N n (f := fun y z ↦ U (n + 1) y * U (n + 1 + 1) z)
    (((signal_cont ht hb x N _).comp continuous_fst).mul
      ((signal_cont ht hb x N _).comp continuous_snd))
  simp only [← mul_assoc] at he
  rw [link_test ht hb x N (n + 1) (signal_cont ht hb x N (n + 1 + 1))] at he
  exact he.trans (by simp only [variance, sq, mul_assoc])

theorem next_test : test ρ B B = variance ht hb x N (n + 1 + 1) := by
  have he := on_pair ht hb x N n (f := fun _ z ↦ U (n + 1 + 1) z ^ 2)
    (((signal_cont ht hb x N _).comp continuous_snd).pow 2)
  rw [link_second ht hb x N (n + 1) (f := fun z ↦ U (n + 1 + 1) z ^ 2)
    ((signal_cont ht hb x N _).pow 2)] at he
  unfold test
  simp only [sq, ← mul_assoc] at he
  simp only [variance, sq, ← mul_assoc]
  exact he

theorem loss_test (w f g : Y) :
    loss w f g = test w f f + test w g g - 2 * test w f g := by
  have hi (u v : Y) : Integrable (fun r ↦ w r * u r * v r) (haar S) :=
    cInt ((w.continuous.mul u.continuous).mul v.continuous)
  have he (r : Ω) : w r * (f r - g r) ^ 2 =
      w r * f r * f r + w r * g r * g r - 2 * (w r * f r * g r) := by ring
  unfold loss test
  simp_rw [he]
  rw [integral_sub, integral_add (hi f f) (hi g g), integral_const_mul]
  · exact (hi f f).add (hi g g)
  · exact (hi f g).const_mul _

theorem projected_signal (hn : n + 1 < N) :
    ∃ (f : Y) (v : I → Y), Keeps ρ A f ∧ test ρ f 1 = 0 ∧
      test ρ f B = variance ht hb x N (n + 1 + 1) ∧
      variance ht hb x N (n + 1 + 1) ≤ test ρ f f ∧
      test ρ f f ≤ variance ht hb x N (n + 1) ∧
      (∀ i, Free i (v i)) ∧
      ∑ i, loss ρ f (v i) ≤ 7056 * (variance ht hb x N (n + 1) - test ρ f f) := by
  have hb' : Outer B := fun _ _ ↦ rfl
  obtain ⟨f, v, hf, hd, hfree, hv⟩ := law_projection ht (ends_pos ht hb x N n)
    (density_eq ht hb x N n) (start := A) (fun r ↦ signal_abs ht hb x N _ _)
    (fun _ _ ↦ rfl) hb'
  have hmean := (hf.2 1 (fun _ _ ↦ rfl)).trans (current_mean ht hb x N n hn)
  have hvar := (hf.2 B hb').trans (current_test ht hb x N n)
  have he := middle_loss ht hb x N n
  rw [dissipation_eq ht hb x N hn] at he
  have hpos := loss_nn (density_pos ht hb x N n) f B
  have hx := loss_test ρ f B
  rw [next_test, hvar] at hx
  refine ⟨f, v, hf, hmean, hvar, by linarith only [hpos, hx], by
    linarith only [hd, he, hx], hfree, ?_⟩
  linarith only [hv, he, hx]

/-- One pin with excess mass gives simultaneous local erasure estimates
on a triple of slices with a bounded, centered, nonconstant observable. -/
theorem hot_triple {L : ℕ} (hl : 4 ∣ L) (hL : 8 ≤ L)
    (h : 1 + 1 / 94 < ∑ i, (E i / Λ) ^ L) :
    let m := L / 2 - 1
    ∃ (u : X) (a : ℕ) (f : Y) (v : I → Y),
      let p := density ht hb u m a
      L ≤ 4 * (a + 2) ∧ a + 1 < m ∧ (∫ r, p r ∂haar S) = Λ ∧
      (∀ r, |f r| ≤ 1) ∧ test p f 1 = 0 ∧ Λ / 300000 ≤ test p f f ∧
      test p f f ≤ Λ ∧ (∀ i, Free i (v i)) ∧
      L * ∑ i, loss p f (v i) ≤ 28224 * Λ := by
  intro m
  obtain ⟨u, _, hs, a, ha, hx, hy, he⟩ :=
    Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D.strip ht hb hl hL h
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨f, v, hf, hm, _, hlow, hupp, hv, htot⟩ :=
      projected_signal ht hb u m a hy
    refine ⟨u, a, f, v, hx, hy, density_mass ht hb u m a hy, hf.1, hm,
      ((hs _ hy).2.2.2.1).trans hlow, hupp.trans (hs _ hy.le).2.2.2.2, hv, ?_⟩
    rw [dissipation_eq ht hb u m hy] at he
    have h₁ := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg (α := ℝ) L)
    have h₂ := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) L)
    linarith only [he, h₁, h₂]

end Signal

end Aperanton.LocalConditionalProjectionsOfABoundedWilsonSignal4D
