import Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D
import Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D

/-!
# Additivity of the Wilson effective action across separated regions

At a regular retained field compute the action cost of each individual
replacement. A single sum of these costs controls the change in the
effective action for all simultaneous replacements and all exterior
fields agreeing through the collars. The interiors can then be freed
as well by subtracting the two comparisons at the same collars.

All fields in the action are evaluated with the full normalized staple
kernel. Only the reference field needs to be regular. The exceptional
probability refers to the original retained Wilson law. At each good
collar the normalized law of the remaining links is compared with
the product of its marginals. Integrating against continuous tests
of the collar recovers the original retained law.
-/

noncomputable section

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
  (Relative likelihood likelihood_pos likelihood_continuous likelihood_mass retained_positive)
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (retainedWeight pickup)
open Aperanton.StabilityUnderSimultaneousInteriorAndExteriorWilsonReplacements4D
  (local_predictor inside_likelihood replaceOn replace_empty unchanged)
open Aperanton.NormalizationOfTwoPositiveDensitiesOnACommonSet4D (neg_two_mul_le_log_one_sub)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D (spatial)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
  (upper lower twice cell appropriate dispersed every_band)
open Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D
  (cost cost_eq graft prior prior_discard prior_pos prior_cont Z_pos)
open Aperanton.SeparatingConditionalWilsonInformationFromRetainedFieldCovariance4D (fixed_total)
open Aperanton.TheRegularRetainedWilsonLawOnEveryLateCutSlab4D (strength)
open Aperanton.InformationOfSeparatedPatchesAgainstTheOppositeWilsonCut4D (decay)
open Aperanton.TheConditionalTwoLinkWilsonContrastAsALocalCovariance4D (card_space)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.AdditivityOfTheWilsonEffectiveActionAcrossSeparatedRegions4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

private theorem hχ : Continuous chi := continuous_charPlaq G su2FundRep

theorem log_loss {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d) (hs : d ≤ 1 / 2)
    (h : |x - y| ≤ d * y) : |Real.log x - Real.log y| ≤ 2 * d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [← Real.log_div hx.ne' hy.ne',abs_le]
  refine ⟨(neg_two_mul_le_log_one_sub hd hs).trans
    (Real.log_le_log (by linarith) ((le_div_iff₀ hy).mpr (by linarith))),?_⟩
  have he : x / y ≤ 1 + d := (div_le_iff₀ hy).mpr (by linarith)
  linarith only [Real.log_le_sub_one_of_pos (div_pos hx hy),he,hd]

section Local

variable {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
  {a β : ℝ} {V W : Link4D M → G} {z : Site4D M} {I R J : ℕ}

def action (a β : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (V : Link4D M → G) :=
  -Real.log (retainedWeight a β N V)

def fill (z : Site4D M) (r : ℕ) (T W : Link4D M → G) (e : Link4D M) :=
  if siteInfDist z e.1 ≤ r then T e else W e

local notation "Y" => Link4D M → SU2Group

omit [∀ i, NeZero (N i)] in
theorem likelihood_same (a β : ℝ) (hgap : I + 5 ≤ R)
    (hw : ∀ e, siteInfDist z e.1 ≤ R + 1 → W e = V e) (T : Y) :
    likelihood (Nf := N) chi (a * β) W (fill z (I + 2) T W) =
      likelihood (Nf := N) chi (a * β) V (fill z (I + 2) T V) := by
  funext U
  unfold likelihood stapledBlockKer
  rw [← prod_div_distrib,← prod_div_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases he : siteInfDist z e.1 ≤ I + 2
  · simp only [fill,he,↓reduceIte,hw e (by omega)]
  simp only [fill,he,↓reduceIte,div_self (stapledLinkKer_pos G hχ _ _ _ _).ne']

variable (h : ∀ i, N i = 2 * M i)

theorem individual (hgap : I + 5 ≤ R) (hr : Relative L₂ a β h z I R J V)
    (hs : 8 * (1 / 2 : ℝ) ^ J ≤ 1 / 2)
    (hw : ∀ e, siteInfDist z e.1 ≤ R + 1 → W e = V e) (T : Y) :
    |(action a β N (fill z (I + 2) T W) - action a β N W) -
      (action a β N (fill z (I + 2) T V) - action a β N V)| ≤
        2 * (8 * (1 / 2 : ℝ) ^ J) := by
  let U := fill z (I + 2) T V
  have hU (e : Link4D M) (he : I + 2 < siteInfDist z e.1) : U e = V e := by
    simp [U,fill,he.not_ge]
  have h₁ := local_predictor h hgap hr hw (likelihood_continuous hχ (a * β) V U)
    (fun x ↦ (likelihood_pos hχ _ V U x).le) (inside_likelihood h a β hU)
  have he : likelihood (Nf := N) chi (a * β) V U =
      likelihood (Nf := N) chi (a * β) W (fill z (I + 2) T W) :=
    (likelihood_same a β hgap hw T).symm
  rw [likelihood_mass,he,likelihood_mass] at h₁
  have h₂ := log_loss (div_pos (retained_positive _ _ _) (retained_positive _ _ _))
    (div_pos (retained_positive _ _ _) (retained_positive _ _ _)) (by positivity) hs h₁
  rw [Real.log_div (retained_positive _ _ _).ne' (retained_positive _ _ _).ne',
    Real.log_div (retained_positive _ _ _).ne' (retained_positive _ _ _).ne'] at h₂
  unfold action
  dsimp only [U] at h₂
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₂).1,(abs_le.mp h₂).2]

variable {D : Type} (centres : D → Site4D M)

omit [∀ i, NeZero (M i)] in
theorem next_fill [DecidableEq D] (r : ℕ) (s : Finset D) (i : D) (W T : Y) :
    replaceOn centres r (insert i s) W T =
      fill (centres i) r T (replaceOn centres r s W T) := by
  classical
  funext e
  by_cases he : siteInfDist (centres i) e.1 ≤ r <;> simp [replaceOn,fill,he]

theorem additivity (hgap : I + 5 ≤ R) (hs : 8 * (1 / 2 : ℝ) ^ J ≤ 1 / 2)
    (s : Finset D)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * R < siteInfDist (centres x) (centres y))
    (hr : ∀ i ∈ s, Relative L₂ a β h (centres i) I R J V)
    (hw : ∀ i ∈ s, ∀ e, siteInfDist (centres i) e.1 ≤ R + 1 → W e = V e)
    (T : Y) :
    |action a β N (replaceOn centres (I + 2) s W T) - action a β N W -
      ∑ i ∈ s, (action a β N (fill (centres i) (I + 2) T V) - action a β N V)| ≤
        s.card * (2 * (8 * (1 / 2 : ℝ) ^ J)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [replace_empty]
  | @insert i s hi ih =>
    have hm := subset_insert i s
    have hp := ih (fun x hx y hy ↦ hd x (hm hx) y (hm hy))
      (fun x hx ↦ hr x (hm hx)) (fun x hx ↦ hw x (hm hx))
    have he (e) (hh : siteInfDist (centres i) e.1 ≤ R + 1) :
        replaceOn centres (I + 2) s W T e = V e :=
      (unchanged centres hi hgap hd W T e hh).trans (hw i (mem_insert_self _ _) e hh)
    have hx := individual h hgap (hr i (mem_insert_self _ _)) hs he T
    rw [next_fill,sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> linarith only
      [(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

end Local

section Rectangle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [SecondCountableTopology X] in
private theorem cInt {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def left (w : X → X → ℝ) (x : X) := ∫ y, w x y ∂μ
def right (w : X → X → ℝ) (y : X) := ∫ x, w x y ∂μ
def mass (w : X → X → ℝ) := ∫ x, left μ w x ∂μ

variable {w : X → X → ℝ}

theorem left_cont (hc : Continuous (Function.uncurry w)) : Continuous (left μ w) :=
  continuous_integral_compact μ w hc

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem at_left (hc : Continuous (Function.uncurry w)) (x : X) :
    Continuous (w x) := hc.comp (continuous_const.prodMk continuous_id)

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem at_right (hc : Continuous (Function.uncurry w)) (y : X) :
    Continuous (fun x ↦ w x y) := hc.comp (continuous_id.prodMk continuous_const)

omit [SecondCountableTopology X] in
private theorem positive_int [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  have hs : (Set.univ : Set X).Nonempty :=
    nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn hs hf.continuousOn
  have he := integral_mono (μ := μ) (integrable_const (f x)) (cInt μ hf)
    (show ∀ y, f x ≤ f y from fun y ↦ hx (Set.mem_univ y))
  simp only [integral_const,probReal_univ,one_smul] at he
  exact (hp x).trans_le he

theorem mass_pos [IsProbabilityMeasure μ] (hc : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) : 0 < mass μ w :=
  positive_int μ (left_cont μ hc) fun x ↦ positive_int μ (at_left hc x) (hp x)

theorem marginal_comparison (hc : Continuous (Function.uncurry w)) {a b : ℝ}
    (h : ∀ x y u v, a * (w x v * w u y) ≤ w x y * w u v ∧
      w x y * w u v ≤ b * (w x v * w u y)) (x y : X) :
    a * (left μ w x * right μ w y) ≤ w x y * mass μ w ∧
      w x y * mass μ w ≤ b * (left μ w x * right μ w y) := by
  have hr (u) : a * (left μ w x * w u y) ≤ w x y * left μ w u ∧
      w x y * left μ w u ≤ b * (left μ w x * w u y) := by
    have h₁ : Integrable (fun v ↦ w x v * w u y) μ := (cInt μ (at_left hc x)).mul_const _
    have h₂ : Integrable (fun v ↦ w x y * w u v) μ := (cInt μ (at_left hc u)).const_mul _
    have hl := integral_mono (h₁.const_mul a) h₂ (fun v ↦ (h x y u v).1)
    have hu := integral_mono h₂ (h₁.const_mul b) (fun v ↦ (h x y u v).2)
    simpa only [left,integral_const_mul,integral_mul_const] using And.intro hl hu
  have h₁ : Integrable (fun u ↦ left μ w x * w u y) μ := (cInt μ (at_right hc y)).const_mul _
  have h₂ : Integrable (fun u ↦ w x y * left μ w u) μ :=
    (cInt μ (left_cont μ hc)).const_mul _
  have hl := integral_mono (h₁.const_mul a) h₂ (fun u ↦ (hr u).1)
  have hu := integral_mono h₂ (h₁.const_mul b) (fun u ↦ (hr u).2)
  simpa only [right,mass,integral_const_mul] using And.intro hl hu

theorem normalized_comparison [IsProbabilityMeasure μ] (hc : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) {a b : ℝ}
    (h : ∀ x y u v, a * (w x v * w u y) ≤ w x y * w u v ∧
      w x y * w u v ≤ b * (w x v * w u y)) (x y : X) :
    a * (left μ w x / mass μ w * (right μ w y / mass μ w)) ≤ w x y / mass μ w ∧
      w x y / mass μ w ≤ b * (left μ w x / mass μ w * (right μ w y / mass μ w)) := by
  have hm := mass_pos μ hc hp
  have ht := marginal_comparison μ hc h x y
  rw [div_mul_div_comm,← mul_div_assoc,← mul_div_assoc]
  have he : w x y / mass μ w = (w x y * mass μ w) / (mass μ w * mass μ w) :=
    (mul_div_mul_right _ _ hm.ne').symm
  rw [he]
  exact ⟨div_le_div_of_nonneg_right ht.1 (mul_pos hm hm).le,
    div_le_div_of_nonneg_right ht.2 (mul_pos hm hm).le⟩

end Rectangle

section Torus

variable (m : ℕ)
local notation "Z" => Link3D (spatial m)
local notation "E" => Finset (Link3D (spatial m))
local notation "Y" => (Link4D (upper m) → SU2Group)
local notation "ν" => linkHaar4D G (upper m)

def inner (j : ℕ) := 3 * j ^ 4 / 4 + 2

def fieldCost (β : ℝ) (V : Y) := action strength β (lower m) V

def sumCost (j : ℕ) (β : ℝ) (q : E) (V T : Y) :=
  ∑ i ∈ q, (fieldCost m β (fill (cell m i) (inner j) T V) - fieldCost m β V)

def agreesThrough (j : ℕ) (q : E) (V W : Y) :=
  ∀ i ∈ q, ∀ e : Link4D (upper m), siteInfDist (cell m i) e.1 ≤ j ^ 4 + 1 → W e = V e

def sameCollars (j : ℕ) (q : E) (V W : Y) :=
  ∀ e : Link4D (upper m), (∀ i ∈ q, inner j < siteInfDist (cell m i) e.1) →
    (∃ i ∈ q, siteInfDist (cell m i) e.1 ≤ j ^ 4 + 1) → W e = V e

variable {j : ℕ} {β : ℝ} {q : Finset (Link3D (spatial m))}
  {V W : Link4D (upper m) → SU2Group}

theorem anchored (hj : 3 ≤ j) (hv : appropriate m j β V) (hd : dispersed m j q)
    (hw : agreesThrough m j q V W) (T : Y) :
    |fieldCost m β (graft m j q T W) - fieldCost m β W - sumCost m j β q V T| ≤
      q.card * (2 * cost j) := by
  have hn : 81 ≤ j ^ 4 := Nat.pow_le_pow_left hj 4
  have hs := Aperanton.NormalizedPinLawsUnderGraftingOfIndependentWilsonFields4D.cost_le
    (show 2 ≤ j by omega)
  rw [← cost_eq] at hs ⊢
  exact additivity (twice m) (cell m) (by omega : 3 * j ^ 4 / 4 + 5 ≤ j ^ 4)
    hs q hd (fun i _ ↦ hv _ _ _ le_rfl (by omega)) hw T

theorem reset (hw : sameCollars m j q V W) :
    agreesThrough m j q V (graft m j q V W) := by
  classical
  intro i hi e he
  by_cases h : ∃ k ∈ q, siteInfDist (cell m k) e.1 ≤ inner j
  · exact ite_eq_left h
  have ho (k) (hk : k ∈ q) : inner j < siteInfDist (cell m k) e.1 :=
    lt_of_not_ge fun hn ↦ h ⟨k,hk,hn⟩
  exact (show graft m j q V W e = W e from ite_eq_right h).trans (hw e ho ⟨i,hi,he⟩)

theorem graft_twice (j : ℕ) (q : E) (V W T : Y) :
    graft m j q T (graft m j q V W) = graft m j q T W := by
  funext e
  simp only [graft,replaceOn]
  split_ifs <;> rfl

theorem graft_back (j : ℕ) (q : E) (V W : Y) : graft m j q W (graft m j q V W) = W := by
  rw [graft_twice]
  funext e
  simp [graft,replaceOn]

theorem cost_at_collar (hj : 3 ≤ j) (hv : appropriate m j β V) (hd : dispersed m j q)
    (hw : sameCollars m j q V W) (T : Y) :
    |(fieldCost m β (graft m j q T W) - fieldCost m β W) -
      (sumCost m j β q V T - sumCost m j β q V W)| ≤ q.card * (4 * cost j) := by
  have h₁ := anchored m hj hv hd (reset m hw) T
  have h₂ := anchored m hj hv hd (reset m hw) W
  rw [graft_twice] at h₁
  rw [graft_back] at h₂
  rw [abs_le]
  constructor <;> linarith only
    [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

def exchange (j : ℕ) (β : ℝ) (q : E) (U W : Y) :=
  fieldCost m β (graft m j q U W) + fieldCost m β (graft m j q W U) -
    (fieldCost m β U + fieldCost m β W)

theorem exchange_bound (hj : 3 ≤ j) (hv : appropriate m j β V) (hd : dispersed m j q)
    {U : Y} (hu : sameCollars m j q V U) (hw : sameCollars m j q V W) :
    |exchange m j β q U W| ≤ q.card * (8 * cost j) := by
  have h₁ := cost_at_collar m hj hv hd hu W
  have h₂ := cost_at_collar m hj hv hd hw U
  rw [exchange,abs_le]
  constructor <;> linarith only
    [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem cross_ratio (hj : 3 ≤ j) (hv : appropriate m j β V) (hd : dispersed m j q)
    {U : Y} (hu : sameCollars m j q V U) (hw : sameCollars m j q V W) :
    let r := prior m β
    let f := graft m j q
    let d := q.card * (8 * cost j)
    Real.exp (-d) * (r U * r W) ≤ r (f U W) * r (f W U) ∧
      r (f U W) * r (f W U) ≤ Real.exp d * (r U * r W) := by
  intro r f d
  have hp (T : Y) : 0 < r T := prior_pos m β T
  have hZ := Z_pos m β
  have he (T : Y) : Real.log (r T) = -fieldCost m β T -
      Real.log (wilsonPartition4D G chi β (lower m)) := by
    unfold r prior fieldCost action
    rw [fixed_total,Real.log_div (retained_positive _ _ _).ne' hZ.ne',neg_neg]
  let t := r (f U W) * r (f W U) / (r U * r W)
  have ht : 0 < t := div_pos (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))
  have hx : Real.log t = -exchange m j β q U W := by
    unfold t
    rw [Real.log_div (mul_pos (hp _) (hp _)).ne' (mul_pos (hp _) (hp _)).ne',
      Real.log_mul (hp _).ne' (hp _).ne',Real.log_mul (hp _).ne' (hp _).ne',
      he,he,he,he]
    unfold f exchange
    ring
  have ha := exchange_bound m hj hv hd hu hw
  rw [← le_div_iff₀ (mul_pos (hp U) (hp W)),← div_le_iff₀ (mul_pos (hp U) (hp W))]
  rw [← Real.le_log_iff_exp_le ht,← Real.log_le_iff_le_exp ht,hx]
  exact abs_le.mp (by rw [abs_neg]; exact ha)

/-- Fill the interior from X, the collar from V and the exterior from Y'. -/
def assemble (j : ℕ) (q : E) (V X Y' : Y) :=
  graft m j q X (replaceOn (cell m) (j ^ 4 + 1) q Y' V)

theorem assemble_collars (j : ℕ) (q : E) (V X Y' : Y) :
    sameCollars m j q V (assemble m j q V X Y') := by
  classical
  intro e h₁ h₂
  have ho : ¬ ∃ i ∈ q, siteInfDist (cell m i) e.1 ≤ inner j := by
    rintro ⟨i,hi,h⟩
    exact (h₁ i hi).not_ge h
  unfold assemble graft replaceOn
  unfold inner at ho
  rw [ite_eq_right ho,ite_eq_left h₂]

theorem exchange_assembled (j : ℕ) (q : E) (V X Y' U W : Y) :
    graft m j q (assemble m j q V X Y') (assemble m j q V U W) = assemble m j q V X W := by
  funext e
  simp only [assemble,graft,replaceOn]
  split_ifs <;> rfl

def pinned (j : ℕ) (β : ℝ) (q : E) (V X Y' : Y) :=
  prior m β (assemble m j q V X Y')

theorem assemble_cont (j : ℕ) (q : E) (V : Y) :
    Continuous (fun p : Y × Y ↦ assemble m j q V p.1 p.2) := by
  classical
  refine continuous_pi fun e ↦ ?_
  simp only [assemble,graft,replaceOn]
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_snd

theorem diagonal (j : ℕ) (q : E) (V X Y' : Y) :
    assemble m j q V (V * X) (V * Y') = V * assemble m j q 1 X Y' := by
  funext e
  simp only [assemble,graft,replaceOn,Pi.mul_apply,Pi.one_apply]
  split_ifs <;> simp

theorem haar_reassembly (j : ℕ) (q : E) {f : Y → ℝ} (hf : Continuous f) :
    (∫ V, ∫ X, ∫ Y', f (assemble m j q V X Y') ∂ν ∂ν ∂ν) = ∫ V, f V ∂ν := by
  let _ : (ν).IsMulLeftInvariant := by unfold linkHaar4D; infer_instance
  let _ : (ν).IsMulRightInvariant := by unfold linkHaar4D; infer_instance
  let _ : (Measure.prod ν ν).IsMulLeftInvariant := inferInstance
  let t := fun p : Y × Y ↦ assemble m j q 1 p.1 p.2
  have ht : Continuous t := assemble_cont m j q 1
  have he (V : Y) : (∫ X, ∫ Y', f (assemble m j q V X Y') ∂ν ∂ν) =
      ∫ p, f (V * t p) ∂(Measure.prod ν ν) := by
    have hi : Integrable (fun p : Y × Y ↦ f (assemble m j q V p.1 p.2)) (Measure.prod ν ν) :=
      cInt _ (hf.comp (assemble_cont m j q V))
    rw [← integral_prod _ hi,
      ← integral_mul_left_eq_self (fun p : Y × Y ↦ f (assemble m j q V p.1 p.2)) (V,V)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    exact congrArg f (diagonal m j q V p.1 p.2)
  simp_rw [he]
  rw [integral_integral_swap]
  · simp_rw [integral_mul_right_eq_self f,integral_const,probReal_univ,one_smul]
  exact cInt _ (hf.comp (continuous_fst.mul (ht.comp continuous_snd)))

/-- The pinned integrals disintegrate the actual prior against every continuous
test depending only on the collar. Multiplying the conditional density by
its mass recovers the original Wilson integral. -/
theorem integrate_on_collars (j : ℕ) (β : ℝ) (q : E) {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ V X Y', g (assemble m j q V X Y') = g V) :
    (∫ V, mass ν (fun X Y' ↦ pinned m j β q V X Y' * f (assemble m j q V X Y')) * g V ∂ν) =
      ∫ V, prior m β V * f V * g V ∂ν := by
  have ht := haar_reassembly m j q (f := fun U ↦ prior m β U * f U * g U)
    (((prior_cont m β).mul hf).mul hg)
  simp only [h,integral_mul_const] at ht
  exact ht

theorem integrate_mass (j : ℕ) (β : ℝ) (q : E) {g : Y → ℝ} (hg : Continuous g)
    (h : ∀ V X Y', g (assemble m j q V X Y') = g V) :
    (∫ V, mass ν (pinned m j β q V) * g V ∂ν) = ∫ V, prior m β V * g V ∂ν := by
  simpa only [mul_one] using integrate_on_collars m j β q
    (f := fun _ ↦ 1) continuous_const hg h

theorem pinned_cont (j : ℕ) (β : ℝ) (q : E) (V : Y) :
    Continuous (Function.uncurry (pinned m j β q V)) :=
  (prior_cont m β).comp (assemble_cont m j q V)

theorem pinned_mass_pos (j : ℕ) (β : ℝ) (q : E) (V : Y) :
    0 < mass ν (pinned m j β q V) :=
  mass_pos ν (pinned_cont m j β q V) fun _ _ ↦ prior_pos m β _

def relative (j : ℕ) (β : ℝ) (q : E) (V : Y) (d : ℝ) :=
  let w := pinned m j β q V
  let z := mass ν w
  ∀ X Y', Real.exp (-d) * (left ν w X / z * (right ν w Y' / z)) ≤ w X Y' / z ∧
    w X Y' / z ≤ Real.exp d * (left ν w X / z * (right ν w Y' / z))

theorem conditioning (hj : 3 ≤ j) (hv : appropriate m j β V) (hd : dispersed m j q)
    {d : ℝ} (hδ : q.card * (8 * cost j) ≤ d) :
    relative m j β q V d := by
  intro X Y'
  apply normalized_comparison ν (pinned_cont m j β q V) (fun _ _ ↦ prior_pos m β _)
  intro x y u v
  have h := cross_ratio m hj hv hd (assemble_collars m j q V x v) (assemble_collars m j q V u y)
  dsimp only at h
  rw [exchange_assembled,exchange_assembled] at h
  have hh := mul_pos (prior_pos m β (assemble m j q V x v))
    (prior_pos m β (assemble m j q V u y))
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hδ)) hh.le).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hδ) hh.le)⟩

def uniform (j : ℕ) (β : ℝ) (V : Y) :=
  ∀ (q : E), dispersed m j q →
    (∀ W T, agreesThrough m j q V W →
      |fieldCost m β (graft m j q T W) - fieldCost m β W - sumCost m j β q V T| ≤
        (1 / 2 : ℝ) ^ (j ^ 2) / 2) ∧
    relative m j β q V (2 * (1 / 2 : ℝ) ^ (j ^ 2)) ∧
    (∀ U W, sameCollars m j q V U → sameCollars m j q V W →
      |exchange m j β q U W| ≤ 2 * (1 / 2 : ℝ) ^ (j ^ 2))

theorem estimate (hj : 3 ≤ j) (hv : appropriate m j β V)
    (hc : (Fintype.card Z : ℝ) * (4 * cost j) ≤ (1 / 2 : ℝ) ^ (j ^ 2)) :
    uniform m j β V := by
  intro q hd
  have h₀ : (q.card : ℝ) * (4 * cost j) ≤ (1 / 2 : ℝ) ^ (j ^ 2) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ q))
      (by unfold cost; positivity)).trans hc
  constructor
  · intro W T hw
    exact (anchored m hj hv hd hw T).trans (by linarith only [h₀])
  refine ⟨conditioning m hj hv hd (by linarith only [h₀]),?_⟩
  intro U W hu hw
  exact (exchange_bound m hj hv hd hu hw).trans (by linarith only [h₀])

def holds (j : ℕ) (β : ℝ) :=
  ∃ D, IsClosed D ∧ (∫ V in D, prior m β V ∂ν) ≤ Real.exp (- (j : ℝ) ^ 2) ∧
    ∀ V ∉ D, uniform m j β V

end Torus

theorem every_interval (M : ℕ) [NeZero M] :
    ∀ᶠ j in atTop, ∀ β ∈ band j, ∀ m, 2 * (m + 1) = 2 ^ j * M → holds m j β := by
  filter_upwards [eventually_ge_atTop 3,every_band M,decay M] with j hj hw hc β hβ m hm
  obtain ⟨D,hD,he,hv⟩ := prior_discard m (hw β hβ m hm)
  rw [card_space,← hm,← card_space (2 * (m + 1))] at hc
  exact ⟨D,hD,he,fun V hV ↦ estimate m hj (hv V hV) hc⟩

end Aperanton.AdditivityOfTheWilsonEffectiveActionAcrossSeparatedRegions4D
