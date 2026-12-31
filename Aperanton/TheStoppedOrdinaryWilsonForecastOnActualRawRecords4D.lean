/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BothWilsonCurrentsFromOneOrdinaryIncomingExcess4D

/-!
# First passage of a pinned forecast in the ordinary periodic Wilson field

At a fixed auxiliary seed take a measurable, nested record of disclosed
raw links. The decision giving this record must persist if undisclosed
links change arbitrarily. A first crossing is then a union of disjoint
cylinders. Integrate on each cylinder by an independent Haar translation
of all the undisclosed coordinates. This gives the ordinary maximal
estimate with the actual pinned ratios, including incomplete histories.
-/

namespace Aperanton.TheStoppedOrdinaryWilsonForecastOnActualRawRecords4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.Peristrophe
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D (near positive_mean)
open Aperanton.OneFixedJointWallPredictionAtEveryWilsonRecord4D (clearBelt)
open Aperanton.BothWilsonCurrentsFromOneOrdinaryIncomingExcess4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

variable {M n : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N
local notation "π₀" => linkHaar4D G₂ N



def held (s : Finset L) (U : Ω) : L → Option G₂ := fun l ↦ if l ∈ s then some (U l) else none

def splice (s : Finset L) (U V : Ω) : Ω := fun l ↦ if l ∈ s then U l else V l

omit [NeZero M] in
theorem splice_cont (s : Finset L) {A : Type*} [TopologicalSpace A] {f g : A → Ω}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ splice s (f a) (g a)) := by
  refine continuous_pi fun l ↦ ?_
  by_cases hl : l ∈ s
  · simp only [splice, ite_eq_left hl]
    exact (continuous_apply l).comp hf
  simp only [splice, ite_eq_right hl]
  exact (continuous_apply l).comp hg

theorem pinned (s : Finset L) (β : ℝ)
    (U : Ω) (f : Ω → ℝ) :
    parent β (held s U) f = ∫ V, wilsonBoltzmann4D χ β (splice s U V) * f (splice s U V) ∂π₀ := by
  have he (V : Ω) : (fun l ↦ (held s U l).getD (V l)) = splice s U V := by
    funext l
    by_cases hl : l ∈ s <;> simp [held, splice, hl]
  simp only [parent, he]

theorem forecast_cont (s : Finset L) (β : ℝ)
    {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (fun U ↦ parent β (held s U) f) := by
  simp_rw [pinned]
  have cw := continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β («N» := N)
  exact continuous_integral_compact π₀ _
    ((cw.mul hf).comp (splice_cont s continuous_fst continuous_snd))

theorem divisor_pos (s : Finset L) (β : ℝ)
    (U : Ω) : 0 < parent β (held s U) (fun _ ↦ 1) := by
  rw [pinned]
  simp only [mul_one]
  have cw := continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β («N» := N)
  exact positive_mean (cw.comp (splice_cont s continuous_const continuous_id))
    (fun _ ↦ wilsonBoltzmann4D_pos χ β _)

theorem cylinder (s : Finset L) (β : ℝ)
    {S : Set Ω} (hs : MeasurableSet S)
    (ha : ∀ U V : Ω, (∀ l ∈ s, U l = V l) → U ∈ S → V ∈ S)
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U in S, parent β (held s U) f ∂π₀) =
      ∫ U in S, wilsonBoltzmann4D χ β U * f U ∂π₀ := by
  let _ : (π₀).IsMulLeftInvariant := by unfold linkHaar4D; infer_instance
  let _ : (π₀).IsMulRightInvariant := by unfold linkHaar4D; infer_instance
  let g := fun U : Ω ↦ wilsonBoltzmann4D χ β U * f U
  let t := fun V : Ω ↦ splice s 1 V
  have ct : Continuous t := splice_cont s continuous_const continuous_id
  have cg : Continuous g :=
    (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β).mul hf
  have hp (U : Ω) :
      parent β (held s U) f = ∫ V, g (U * t V) ∂π₀ := by
    rw [pinned, ← integral_mul_left_eq_self (fun V ↦ g (splice s U V)) U]
    refine integral_congr_ae (ae_of_all _ fun V ↦ congrArg g ?_)
    funext l
    by_cases hl : l ∈ s <;> simp [splice, t, hl]
  have hq (V : Ω) :
      (∫ U in S, g (U * t V) ∂π₀) = ∫ U in S, g U ∂π₀ := by
    rw [← integral_indicator hs, ← integral_indicator hs,
      ← integral_mul_right_eq_self (S.indicator g) (t V)]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    have hv : ∀ l ∈ s, U l = (U * t V) l := fun l hl ↦ by simp [t, splice, hl]
    have he : U ∈ S ↔ U * t V ∈ S := ⟨ha _ _ hv, ha _ _ (fun l hl ↦ (hv l hl).symm)⟩
    change S.indicator (fun x ↦ g (x * t V)) U = S.indicator g (U * t V)
    by_cases h : U ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h)]
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt he.mpr h)]
  simp_rw [hp]
  rw [integral_integral_swap]
  · simp_rw [hq, integral_const, probReal_univ, one_smul]
    rfl
  exact (cg.comp (continuous_fst.mul (ct.comp continuous_snd))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



/- No hypothesis about any conditional expectation. The record rule is
a deterministic function of the disclosed coordinates at this seed. -/
set_option maxHeartbeats 1200000 in
-- Elaboration combines the cylinder substitutions and the disjoint integral sum.
theorem first_passage (β : ℝ) (record : ℕ → Ω → Finset L)
    (hm : ∀ i a, MeasurableSet {U | record i U = a})
    (hn : ∀ U, Monotone (fun i ↦ record i U))
    (hc : ∀ i U V, (∀ l ∈ record i U, U l = V l) → record i V = record i U)
    (k : ℕ) {Z : Ω → ℝ} (cz : Continuous Z) (pz : ∀ U, 0 ≤ Z U)
    {b : ℝ} (hb : 0 < b) :
    ∃ E : Set Ω, MeasurableSet E ∧
    ymExpect4D G₂ χ β N (E.indicator (fun _ ↦ 1)) ≤ ymExpect4D G₂ χ β N Z / b ∧
    ∀ U ∉ E, ∀ i < k, let h := held (record i U) U;
      parent β h Z / parent β h (fun _ ↦ 1) ≤ b := by
  classical
  let W := wilsonBoltzmann4D («N» := N) χ β
  have cw : Continuous W := continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β
  let val := fun (i : ℕ) U (f : Ω → ℝ) ↦ parent β (held (record i U) U) f
  let A (i : ℕ) := {U | b * val i U (fun _ ↦ 1) ≤ val i U Z}
  have ma (i : ℕ) : MeasurableSet (A i) := by
    have he : A i = ⋃ a : Finset L, {U | record i U = a} ∩
        {U | b * parent β (held a U) (fun _ ↦ 1) ≤ parent β (held a U) Z} := by
      ext U
      simp only [A, val, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left']
    rw [he]
    exact MeasurableSet.iUnion fun a ↦ (hm i a).inter (measurableSet_le
      (continuous_const.mul (forecast_cont a β continuous_const)).measurable
      (forecast_cont a β cz).measurable)
  let I := (Finset.range k) ×ˢ (Finset.univ : Finset (Finset L))
  let S (w : ℕ × Finset L) := (A w.1 \ ⋃ j ∈ Finset.range w.1, A j) ∩
    {U | record w.1 U = w.2}
  have ms (w) : MeasurableSet (S w) :=
    ((ma w.1).diff ((Finset.range w.1).measurableSet_biUnion (fun j _ ↦ ma j))).inter (hm _ _)
  have cs (w : ℕ × Finset L) : ∀ U V : Ω, (∀ l ∈ w.2, U l = V l) → U ∈ S w → V ∈ S w := by
    intro U V he hu
    have eq (i) (hi : i ≤ w.1) : ∀ l ∈ record i U, U l = V l := by
      intro l hl
      have hwe : record w.1 U = w.2 := hu.2
      exact he l (hwe ▸ hn U hi hl)
    have ha (i) (hi : i ≤ w.1) : V ∈ A i ↔ U ∈ A i := by
      have hl : held (record i V) V = held (record i U) U := by
        rw [hc i U V (eq i hi)]
        funext l
        by_cases h : l ∈ record i U
        · simp [held, h, eq i hi l h]
        simp [held, h]
      simp only [A, Set.mem_ofPred_eq, val, hl]
    refine ⟨⟨(ha _ le_rfl).mpr hu.1.1, ?_⟩, (hc _ U V (eq _ le_rfl)).trans hu.2⟩
    intro h
    obtain ⟨j,hj,hv⟩ := Set.mem_iUnion₂.mp h
    exact hu.1.2 (Set.mem_iUnion₂.mpr ⟨j,hj,(ha j (Finset.mem_range.mp hj).le).mp hv⟩)
  have ds : Set.PairwiseDisjoint (↑I) S := by
    intro v _ w _ hne
    refine Set.disjoint_left.mpr ?_
    intro U hv hw
    rcases lt_trichotomy v.1 w.1 with h|h|h
    · exact hw.1.2 (Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr h, hv.1.1⟩)
    · have he : record v.1 U = v.2 := hv.2
      exact hne (Prod.ext h (he.symm.trans ((congrArg (fun i ↦ record i U) h).trans hw.2)))
    exact hv.1.2 (Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr h, hw.1.1⟩)
  let E := ⋃ w ∈ I, S w
  have me : MeasurableSet E := I.measurableSet_biUnion (fun w _ ↦ ms w)
  refine ⟨E, me, ?_, ?_⟩
  · have splitInt (g : Ω → ℝ) (hg : Continuous g) :
        (∫ U in E, g U ∂π₀) = ∑ w ∈ I, ∫ U in S w, g U ∂π₀ :=
      integral_biUnion_finset _ (fun w _ ↦ ms w) ds (fun _ _ ↦ (intC hg).integrableOn)
    have hle : b * (∫ U in E, W U ∂π₀) ≤ ∫ U, W U * Z U ∂π₀ := by
      refine le_trans ?_ (setIntegral_le_integral (s := E) (intC (cw.mul cz))
        (ae_of_all _ fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos χ β U).le (pz U)))
      rw [splitInt W cw, splitInt (fun U ↦ W U * Z U) (cw.mul cz), Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have h₁ := cylinder w.2 β (ms w) (cs w) (continuous_const (y := (1:ℝ)))
      simp only [mul_one] at h₁
      unfold W
      rw [← h₁, ← cylinder w.2 β (ms w) (cs w) cz, ← integral_const_mul]
      refine setIntegral_mono_on (intC
        (continuous_const.mul (forecast_cont _ β continuous_const))).integrableOn
        (intC (forecast_cont _ β cz)).integrableOn (ms w) ?_
      intro U hU
      have he : record w.1 U = w.2 := hU.2
      rw [← he]
      exact hU.1.1
    have hind : (fun U ↦ W U * E.indicator (fun _ ↦ (1:ℝ)) U) = E.indicator W := by
      funext U
      by_cases h : U ∈ E <;> simp [h]
    unfold ymExpect4D
    unfold W at hind
    rw [hind, integral_indicator me, le_div_iff₀ hb, div_mul_eq_mul_div, mul_comm _ b]
    exact div_le_div_of_nonneg_right hle (wilsonPartition4D_pos G₂
      (continuous_charPlaq G₂ su2FundRep) β N).le
  intro U hu i hi
  refine (div_le_iff₀ (divisor_pos _ β _)).mpr (le_of_not_gt ?_)
  intro hx
  have he : ∃ j, j < k ∧ U ∈ A j := ⟨i, hi, hx.le⟩
  let j := Nat.find he
  obtain ⟨hj,hz⟩ := Nat.find_spec he
  refine hu (Set.mem_iUnion₂.mpr ⟨(j, record j U),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_univ _⟩, ⟨hz, ?_⟩, rfl⟩)
  intro h
  obtain ⟨l,hl,hy⟩ := Set.mem_iUnion₂.mp h
  have hlt : l < j := Finset.mem_range.mp hl
  exact Nat.find_min he hlt ⟨lt_trans hlt hj,hy⟩

local notation "P₀" => ymExpect4D G₂ χ

set_option maxHeartbeats 1200000 in
-- Specialize the stopped integral to the full joint belt at all pinning records.
theorem all_trials (β : ℝ) (record : ℕ → Ω → Finset L)
    (hm : ∀ i a, MeasurableSet {U | record i U = a})
    (hn : ∀ U, Monotone (fun i ↦ record i U))
    (hc : ∀ i U V, (∀ l ∈ record i U, U l = V l) → record i V = record i U)
    (k : ℕ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ) (b : Fin n → Bool) (τ : ℝ)
    (hM : 2 ≤ M) (hb : 0 ≤ β) (hr : R / 2 + 2 ≤ r) (ht : 0 < τ) (hs : τ ≤ 1 / 32) :
    let Z := terminal β x r R c b τ
    ∃ E : Set Ω, MeasurableSet E ∧
    P₀ β N (E.indicator (fun _ ↦ 1)) ≤ Real.exp (24*β) * P₀ β N Z / τ^2 ∧
    ∀ U ∉ E, ∀ i < k, let h' := held (record i U) U;
      ∀ e' : L, h' e' = none → clearBelt x r h' → ¬near x (r+2) e'.1 →
      ∀ (ε : Fin n → Bool) (z' : G₂),
      let X := site β R c b ε x
      let T := fun U ↦ Real.exp (source β R c b ε x U)
      let u := mass β h' e' (fun _ ↦ 1) z'
      let v := mass β h' e' T z'
      let g := mass β h' e' X z'
      let du := flux β h' e' (fun _ ↦ 1) z'
      let dv := flux β h' e' T z'
      let dg := flux β h' e' X z'
      (∑ j, (likeCurrent u v (du j) (dv j) / (u^2*v))^2) ≤ 3*(96*β*τ)^2 ∧
      (∑ j, (signedCurrent u v g (du j) (dv j) (dg j) / (u^2*v))^2) ≤ 3*(96*β*τ)^2 := by
  intro Z
  have tp : 0 < τ^2 / Real.exp (24*β) := by positivity
  obtain ⟨E,me,he,hu⟩ := first_passage β record hm hn hc k
    (terminal_cont β x r R c b τ) (terminal_nonneg β x r R c b τ) tp
  refine ⟨E,me,he.trans_eq ?_,?_⟩
  · field_simp
    rfl
  intro U hU i hi h' e' hf hclear he' ε z'
  have ct := Real.continuous_exp.comp (source_cont β R c b ε x)
  exact incoming β h' e' z' hM hb hf x r R hr hclear he' c b ε
    (m := P₀ β N (site β R c b ε x)) ht hs (ordinary_pos β ct (fun _ ↦ Real.exp_pos _))
    (terminal_cont β x r R c b τ) (terminal_nonneg β x r R c b τ)
    (terminal_belt β x r R c b τ) (dominates β x r R c b τ ε) (hu U hU i hi)


open Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D
  (square gram mixed outer_gram localized pointwise weighted)

def price (β τ r : ℝ) := 2 * (3*(96*β*τ)^2) + 2 * (1/r^16)^2

theorem square_bound (β : ℝ) {H φ : G₂ → ℝ} {J V : G₂ → Fin 3 → ℝ} {τ r : ℝ}
    (hh : ∀ z, 0 < H z) (ch : Continuous H) (cf : Continuous φ)
    (cj : ∀ i, Continuous fun z ↦ J z i)
    (hv : ∀ z, (∑ j, V z j ^ 2) ≤ 3 * (96 * β * τ) ^ 2)
    (he : ∀ z, (∑ j, (J z j / H z - V z j) ^ 2) ≤ (1 / r ^ 16) ^ 2) :
    gram φ J ≤ price β τ r * ∫ z, square φ H z ∂probHaar G₂ := by
  have ht := localized (κ := 1) (B := fun _ ↦ 3*(96*β*τ)^2) one_pos hh cf ch
    continuous_const cj hv he (pointwise cf ch continuous_const (fun _ ↦ le_rfl))
  norm_num [price] at ht ⊢
  exact ht

set_option maxHeartbeats 1400000 in
-- The two Gram comparisons expand six actual field integrals at one argument.
/-- Both forms on the original square, simultaneously for all continuous
tests, including the null test. The uniform vector approximation is the
separate polynomial input CG418 (13). -/
theorem all_grams (β : ℝ) (record : ℕ → Ω → Finset L)
    (hm : ∀ i a, MeasurableSet {U | record i U = a})
    (hn : ∀ U, Monotone (fun i ↦ record i U))
    (hc : ∀ i U V, (∀ l ∈ record i U, U l = V l) → record i V = record i U)
    (k : ℕ) (x : Fin n → Λ) (r R : ℕ) (c : Bool → ℝ) (b : Fin n → Bool) (τ : ℝ)
    (hM : 2 ≤ M) (hb : 0 ≤ β) (hr : R / 2 + 2 ≤ r) (ht : 0 < τ) (hs : τ ≤ 1 / 32) :
    let Z := terminal β x r R c b τ
    ∃ E : Set Ω, MeasurableSet E ∧
    P₀ β N (E.indicator (fun _ ↦ 1)) ≤ Real.exp (24*β) * P₀ β N Z / τ^2 ∧
    ∀ U ∉ E, ∀ i < k, let h' := held (record i U) U;
      ∀ e' : L, h' e' = none → clearBelt x r h' → ¬near x (r+2) e'.1 →
      ∀ ε : Fin n → Bool,
      let X := site β R c b ε x
      let T := fun U ↦ Real.exp (source β R c b ε x U)
      let u := mass β h' e' (fun _ ↦ 1)
      let v := mass β h' e' T
      let g := mass β h' e' X
      let du := flux β h' e' (fun _ ↦ 1)
      let dv := flux β h' e' T
      let dg := flux β h' e' X
      let Y := fun z j ↦ likeCurrent (u z) (v z) (du z j) (dv z j) / ((u z)^2*v z)
      let C := fun z j ↦ signedCurrent (u z) (v z) (g z) (du z j) (dv z j) (dg z j) /
        ((u z)^2*v z)
      ∀ (H : G₂ → ℝ) (G J : G₂ → Fin 3 → ℝ), (∀ z, 0 < H z) → Continuous H →
        (∀ j, Continuous fun z ↦ G z j) → (∀ j, Continuous fun z ↦ J z j) →
        (∀ z, (∑ j, (J z j / H z - Y z j)^2) ≤ (1/(R:ℝ)^16)^2) →
        (∀ z, (∑ j, ((G z j-J z j) / H z - C z j)^2) ≤ (1/(R:ℝ)^16)^2) →
        ∀ φ : G₂ → ℝ, Continuous φ →
          gram φ J ≤ price β τ R * (∫ z, square φ H z ∂probHaar G₂) ∧
          gram φ G + gram φ J - 2 * mixed φ G J ≤
            price β τ R * (∫ z, square φ H z ∂probHaar G₂) := by
  intro Z
  obtain ⟨E,me,he,hu⟩ := all_trials β record hm hn hc k x r R c b τ hM hb hr ht hs
  refine ⟨E,me,he,?_⟩
  intro U hU i hi h' e' hf hclear he' ε X T u v g du dv dg Y C H G J hh ch cg cj hl hc' φ cf
  have ht' := hu U hU i hi e' hf hclear he' ε
  rw [← outer_gram cf cg cj]
  exact ⟨square_bound β hh ch cf cj (fun z ↦ (ht' z).1) hl,
    square_bound β hh ch cf (fun j ↦ (cg j).sub (cj j)) (fun z ↦ (ht' z).2) hc'⟩

/-- The same per-form price works for every pivot and every polynomial
degree. The onset inequality concerns only the Taylor error. -/
theorem list_price (β : ℝ) {ι : Type*} (I : Finset ι) {ω : ι → ℝ}
    {R a m : ℝ} (hb : 0 < β) (hr : 0 < R) (hm : 0 ≤ m)
    (hc : (I.card : ℝ) ≤ 2304 * m * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1) (he : 1 / R ^ 28 ≤ (a / 2 ^ 12) ^ 2) :
    let K := price β (a / (2^18 * β * R^2)) R
    (∑ i ∈ I, (ω i * K + ω i ^ 2 * K)) ≤ (a/8)^2 * m := by
  intro K
  let D := 6*(96*a/2^18)^2 + 2*(a/2^12)^2
  have hd : 0 ≤ D := by unfold D; positivity
  have hs : K ≤ D / R^4 := by
    rw [le_div_iff₀ (by positivity)]
    unfold K price D
    rw [show (2 * (3*(96*β*(a/(2^18 * β * R^2)))^2) + 2*(1/R^16)^2)*R^4 =
      6*(96*a/2^18)^2 + 2*(1/R^28) by field_simp; ring]
    linarith only [he]
  refine (weighted («L» := fun _ ↦ K) (C := fun _ ↦ K)
    I hr hd hd hc hw (fun _ _ ↦ hs) (fun _ _ ↦ hs)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hm
  unfold D
  linarith only [sq_nonneg a]

end
end Aperanton.TheStoppedOrdinaryWilsonForecastOnActualRawRecords4D
