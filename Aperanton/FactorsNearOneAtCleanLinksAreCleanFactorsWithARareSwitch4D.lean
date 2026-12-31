/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D

/-!
# Factors near one at clean links are clean factors with a rare switch

Namespace
`Aperanton.FactorsNearOneAtCleanLinksAreCleanFactorsWithARareSwitch4D`.

## What it binds

The laws of roots 2885 and 2895: links with laws `ν i`, terms with factors `E t` between
`ω > 0` and one that read the links of `rd t`, rough values `bad i`, collars with heights `hgt`.
`CollarLaw` asks a factor equal to ONE at a field that is rough at none of its links. Here a factor
AT LEAST `1 - ε` is asked there (`AlmostCollarLaw.near`). `switchLaw η`: a switch that is on with
the chance `η`. `Calm`: the links of a term are clean and its factor is at least `1 - ε`.
`switchCost`: the factor of a term with its switch, of the chance `2 ε`, which stands at one link
`c t` that the term reads: at a calm field one when the switch is off and `1 - (1 - E t) / (2 ε)`,
at least a half, when it is on; at every other field `E t`, whatever the switch says. `switchLaws`,
`badSwitch`: the links with their switches, all independent; a link is rough when its value is or
when a switch at it is on. The links, the terms, their neighbours, the heights and the collars stay
the same.

## What it proves

1. THE JOINT LAW IS CLEAN (`localCosts_switch`, `cleanUpTo_switch`): its factors lie between `ω` and
   one and are one at a field that is rough at none of their links. Its links are rough with the
   chance at most `ν i (bad i) + 2 a ε`, `a` the number of terms at a link
   (`switchLaws_badSwitch_le`).
2. THE JOINT LAW GIVES BACK THE LAW OF THE LINKS: at every field of the links the switches integrate
   to the product of the factors (`integral_prod_switchFactor`), so every function of the links has
   the same integral (`integral_linksOf`) and the marginal is the law itself (`map_linksOf`).
   Whatever the links are, a switch is on with the chance at most `2 ε` under the joint law
   (`integral_switch_on_le`).
3. THE BOUNDS OF ROOT 2895 HOLD FOR FACTORS NEAR ONE (`AlmostCollarLaw.joint`,
   `abs_costMean_sub_le_of_almost`, `abs_costCov_le_sqrt_of_almost`): the same influence and the
   same covariance through several collars, as soon as `ν i (bad i) + 2 a ε ≤ δ ^ 2 / 2`.
4. WHAT THIS ASKS OF THE WEIGHT OF THE PLAQUETTES ITSELF. Factors equal to one
   (`measure_clean_eq_zero`, `measure_rough_of_plaquette`): with Wilson's factor
   `exp (- β (s 1 - s (b v c)))` and a law of the link without atoms every link of a plaquette next
   to a clean height is rough with the chance one, for every choice of the rough values. Factors at
   least `1 - ε` (`one_le_rough_add_ball`): with an invariant law of the link the chance of a rough
   link and the mass of the turns `v` with `β (s 1 - s v) ≤ - log (1 - ε)` add up to at least one.

## The proof

At a calm field `(1 - 2 ε) · 1 + 2 ε · (1 - (1 - E) / (2 ε)) = E`. The switches of different terms
are different coordinates of a product law, so the integral of the product of the factors over them
is the product of the integrals. The rest is root 2895 for the joint law and the equality of the
means of functions of the links. For 4 the clean values of a link, the other links of the plaquette
held at clean values, all give the plaquette a factor one, or at least `1 - ε`.

## The row

Root 2895 needs a cost that vanishes below its threshold. Here a cost may have a small part
there: a term with the coefficient `lam κ` of the sharpness `κ` has `ε` of the order
`lam κ r ^ 2` on clean links of the radius `r`, against a chance of the order
`exp (- κ r ^ 2 / 2)` of a rough link.

## The constants at the values the hypotheses force

With `Δ = 361` and `a = 6` the numbers `2 ^ (Δ + 1) δ ≤ 1 / 2` and `12 ε ≤ δ ^ 2 / 2` force
`ε ≤ 2 ^ (- 730)`, so the coefficient `lam` of such a part is at most about `2 ^ (- 744)`: the
hypotheses hold for a positive `lam` that does not depend on the sharpness, and for no coefficient
of order one.

## The controls

`ε` to zero with factors one at clean links: root 2895. A weight with a constant part instead of
the calm fields: the part is at most the least value of the factor, exponentially small in the
coefficient. In the exact sums on 125 fields of three links the marginal agrees to sixteen digits,
the chance of a switch is at most `2 ε`, and at fixed switches every field of the links keeps a
positive density: off the calm fields both states of a switch carry the factor itself. The forged
claim leaves the factor two out of the chance of a rough link.

UPDATES OF ONE LINK. No kernel enters the statements here, and a statement on the visits of one-link
updates does not pass to the joint law index by index. The update of a link together with the
switches of all terms that READ it is the update of the law of the links, in the given and in the
reverse order. The update of one index of the joint law draws the link anew with the switches that
STAND at it alone (`c t = i`); it is another kernel, and so is the update with all switches held.

## The field it works towards

The member of the class of a level that reads far data, for steps whose cost has a small part below
its threshold; with root 2895 the class of the levels of the ladder with an explicit cost, for
the first clause of the statement on annulus orders (root 2371), the second premise of the end
theorem of SU(2) (root 2769). Part 4 gives the place of the collars: one step of the ladder, whose
links have sharp laws, and not the law of a box with the whole Wilson weight and invariant links.

## The names it supplies

`switchLaw`; `isProbabilityMeasure_switchLaw`; `switchLaw_on`; `integral_switchLaw`; `linksOf`;
`Calm`; `switchFactor`; `switchCost`; `badSwitch`; `integral_switchFactor`; `switchFactor_le_one`;
`le_switchFactor`; `switchFactor_on_le`; `calm_congr`; `measurableSet_calm`;
`measurable_switchFactor`; `measurable_linksOf`; `measurable_switchAt`; `localCosts_switch`;
`cleanUpTo_switch`; `switchLaws`; `isProbabilityMeasure_switchLaws`; `measurableSet_badSwitch`;
`switchLaws_badSwitch_le`; `integral_prod_seats`; `integral_prod_switchFactor`;
`integral_switchLaws`; `abs_switchFactor_le_one`; `integral_linksOf`; `map_linksOf`;
`integral_switch_on_le`; `AlmostCollarLaw`; `AlmostCollarLaw.joint`; `rareRough_badSwitch`;
`costMean_linksOf`; `switchCost_congr`; `abs_costMean_sub_le_of_almost`;
`abs_costCov_le_sqrt_of_almost`; `measure_clean_le`; `measure_clean_eq_zero`;
`subsingleton_plaquette_factor`; `measure_rough_of_plaquette`; `one_le_rough_add_ball`.

## The domain of the statements

Every finite set of links and terms, every measurable space of values, every family of probability
laws, every family of measurable factors between a positive number at most a half and one; part 4:
every group with a measurable product.
-/

namespace Aperanton.FactorsNearOneAtCleanLinksAreCleanFactorsWithARareSwitch4D

open MeasureTheory Finset Function
open scoped ENNReal
open Aperanton.IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D
open Aperanton.InfluenceThroughSeveralCollarsIsTheProductOfTheChancesOfTheirCrossings4D

noncomputable section
/-! ### 1. A factor near one is a factor equal to one and a rare switch -/

section Law

variable {η : ℝ}

/-- **(1) `switchLaw`.** The law of a switch that is on with the chance `η`. -/
def switchLaw (η : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - η) • Measure.dirac false + ENNReal.ofReal η • Measure.dirac true

theorem isProbabilityMeasure_switchLaw (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    IsProbabilityMeasure (switchLaw η) := by
  refine ⟨?_⟩
  unfold switchLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 h1) h0,
    sub_add_cancel, ENNReal.ofReal_one]

theorem switchLaw_on : switchLaw η {true} = ENNReal.ofReal η := by
  unfold switchLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp

theorem integral_switchLaw (h0 : 0 ≤ η) (h1 : η ≤ 1) (k : Bool → ℝ) :
    ∫ x, k x ∂switchLaw η = (1 - η) * k false + η * k true := by
  unfold switchLaw
  rw [integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

end Law

section Factor

variable {ι T S : Type*} (rd : T → Finset ι) (E : T → (ι → S) → ℝ) (bad : ι → Set S) (ε : ℝ)
  (c : T → ι)

/-- The links of a field of links with switches. -/
def linksOf (w : ι → S × (T → Bool)) : ι → S := fun i ↦ (w i).1

/-- **(1) `Calm`.** A term is calm at a field when its links have clean values and its factor is at
    least `1 - ε`. -/
def Calm (t : T) (z : ι → S) : Prop := (∀ i ∈ rd t, z i ∉ bad i) ∧ 1 - ε ≤ E t z

open Classical in
/-- **(1) `switchFactor`.** The factor of a term with a switch `x`: at a calm field one when the
    switch is off, `1 - (1 - E) / (2 ε)`, at least a half, when it is on; at every other field the
    factor `E` itself. -/
def switchFactor (t : T) (z : ι → S) (x : Bool) : ℝ :=
  if Calm rd E bad ε t z then if x = true then 1 - (1 - E t z) / (2 * ε) else 1 else E t z

/-- **(1) `switchCost`.** The factors of the joint law of the links and the switches; the switch of
    the term `t` stands at the link `c t`, one of the links that the term reads. -/
def switchCost (t : T) (w : ι → S × (T → Bool)) : ℝ :=
  switchFactor rd E bad ε t (linksOf w) ((w (c t)).2 t)

/-- **(1) `badSwitch`.** A link with its switches is rough when its value is rough or one of the
    switches that stand at it is on. -/
def badSwitch (i : ι) : Set (S × (T → Bool)) := {v | v.1 ∈ bad i ∨ ∃ t, c t = i ∧ v.2 t = true}

variable {rd E bad ε c} [MeasurableSpace S] {ω : ℝ}

omit [MeasurableSpace S] in
/-- **(1) The mean of the factor over its switch is the factor itself.** -/
theorem integral_switchFactor (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) (t : T) (z : ι → S) :
    ∫ x, switchFactor rd E bad ε t z x ∂switchLaw (2 * ε) = E t z := by
  rw [integral_switchLaw (by linarith) hε1]
  unfold switchFactor
  by_cases h : Calm rd E bad ε t z
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
    have h1 : 2 * ε * ((1 - E t z) / (2 * ε)) = 1 - E t z := by field_simp
    calc (1 - 2 * ε) * 1 + 2 * ε * (1 - (1 - E t z) / (2 * ε)) =
          1 - 2 * ε * ((1 - E t z) / (2 * ε)) := by ring
      _ = E t z := by
          rw [h1]
          ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

theorem switchFactor_le_one (hE : LocalCosts rd E ω) (hε : 0 < ε) (t : T) (z : ι → S)
    (x : Bool) : switchFactor rd E bad ε t z x ≤ 1 := by
  unfold switchFactor
  split_ifs
  · have h1 : 0 ≤ (1 - E t z) / (2 * ε) :=
      div_nonneg (sub_nonneg.2 (hE.le_one t z)) (by positivity)
    linarith
  · exact le_rfl
  · exact hE.le_one t z

theorem le_switchFactor (hE : LocalCosts rd E ω) (hε : 0 < ε) (hω : ω ≤ 1 / 2) (t : T)
    (z : ι → S) (x : Bool) : ω ≤ switchFactor rd E bad ε t z x := by
  unfold switchFactor
  split_ifs with h1 h2
  · have h3 : (1 - E t z) / (2 * ε) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h1.2]
    linarith
  · linarith
  · exact hE.ge t z

/-- A switch that is on costs at least as much as the term itself. -/
theorem switchFactor_on_le (hE : LocalCosts rd E ω) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) (t : T)
    (z : ι → S) : switchFactor rd E bad ε t z true ≤ E t z := by
  unfold switchFactor
  by_cases h : Calm rd E bad ε t z
  · rw [ite_eq_left h, ite_eq_left rfl]
    have h1 : 1 - E t z ≤ (1 - E t z) / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (sub_nonneg.2 (hE.le_one t z)) hε1
    linarith
  · rw [ite_eq_right h]

theorem calm_congr (hE : LocalCosts rd E ω) {t : T} {z z' : ι → S}
    (h : ∀ i ∈ rd t, z i = z' i) : Calm rd E bad ε t z ↔ Calm rd E bad ε t z' := by
  unfold Calm
  rw [hE.reads t z z' h]
  exact and_congr_left' (forall₂_congr fun i hi ↦ by rw [h i hi])

theorem measurableSet_calm (hE : LocalCosts rd E ω) (hb : ∀ i, MeasurableSet (bad i))
    (t : T) : MeasurableSet {z : ι → S | Calm rd E bad ε t z} := by
  have h1 : {z : ι → S | Calm rd E bad ε t z} =
      (⋂ i ∈ rd t, (fun z : ι → S ↦ z i) ⁻¹' (bad i)ᶜ) ∩ {z | 1 - ε ≤ E t z} := by
    ext z
    simp [Calm]
  rw [h1]
  exact (Finset.measurableSet_biInter _ fun i _ ↦ measurable_pi_apply i (hb i).compl).inter
    (measurableSet_le measurable_const (hE.meas t))

theorem measurable_switchFactor (hE : LocalCosts rd E ω)
    (hb : ∀ i, MeasurableSet (bad i)) (t : T) :
    Measurable fun v : (ι → S) × Bool ↦ switchFactor rd E bad ε t v.1 v.2 := by
  have h1 : MeasurableSet {v : (ι → S) × Bool | Calm rd E bad ε t v.1} :=
    measurable_fst (measurableSet_calm hE hb t)
  have h2 : MeasurableSet {v : (ι → S) × Bool | v.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have h3 : Measurable fun v : (ι → S) × Bool ↦ E t v.1 := (hE.meas t).comp measurable_fst
  unfold switchFactor
  exact Measurable.ite h1 (Measurable.ite h2
    (measurable_const.sub ((measurable_const.sub h3).div_const _)) measurable_const) h3

theorem measurable_linksOf :
    Measurable (linksOf : (ι → S × (T → Bool)) → ι → S) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).fst

theorem measurable_switchAt (t : T) (i : ι) :
    Measurable fun w : ι → S × (T → Bool) ↦ (w i).2 t :=
  (measurable_pi_apply t).comp (measurable_pi_apply i).snd

/-- **(1) The factors of the joint law are factors of a cost**: each reads the links of its term and
    lies between `ω` and one. -/
theorem localCosts_switch (hE : LocalCosts rd E ω) (hb : ∀ i, MeasurableSet (bad i))
    (hc : ∀ t, c t ∈ rd t) (hε : 0 < ε) (hω : ω ≤ 1 / 2) :
    LocalCosts rd (switchCost rd E bad ε c) ω where
  meas t := (measurable_switchFactor hE hb t).comp
    (measurable_linksOf.prodMk (measurable_switchAt t (c t)))
  reads t w w' h := by
    have h1 : ∀ i ∈ rd t, linksOf w i = linksOf w' i := fun i hi ↦ by
      unfold linksOf
      rw [h i hi]
    unfold switchCost switchFactor
    rw [h (c t) (hc t), hE.reads t _ _ h1]
    have h2 := calm_congr (bad := bad) (ε := ε) hE h1
    by_cases h3 : Calm rd E bad ε t (linksOf w)
    · rw [ite_eq_left h3, ite_eq_left (h2.1 h3)]
    · rw [ite_eq_right h3, ite_eq_right fun h4 ↦ h3 (h2.2 h4)]
  le_one t w := switchFactor_le_one hE hε t _ _
  ge t w := le_switchFactor hE hε hω t _ _

omit [MeasurableSpace S] in
/-- **(1) `cleanUpTo_switch`.** A TERM WHOSE FACTOR IS AT LEAST `1 - ε` AT CLEAN LINKS COSTS NOTHING
    AT CLEAN LINKS WITH ITS SWITCH OFF: the binder of the collars holds for the joint law. -/
theorem cleanUpTo_switch {lev : ι → ℕ} {n : ℕ} (hc : ∀ t, c t ∈ rd t)
    (h : ∀ t z, (∃ i ∈ rd t, lev i ≤ n) → (∀ i ∈ rd t, z i ∉ bad i) → 1 - ε ≤ E t z) :
    CleanUpTo rd (switchCost rd E bad ε c) (badSwitch bad c) lev n := by
  intro t w ht hw
  have h1 : ∀ i ∈ rd t, linksOf w i ∉ bad i := fun i hi h2 ↦ hw i hi (Or.inl h2)
  have h2 : (w (c t)).2 t ≠ true := fun h3 ↦ hw (c t) (hc t) (Or.inr ⟨t, rfl, h3⟩)
  have h3 : Calm rd E bad ε t (linksOf w) := ⟨h1, h t _ ht h1⟩
  unfold switchCost switchFactor
  rw [ite_eq_left h3, ite_eq_right h2]

variable (ε) in
/-- **(1) `switchLaws`.** The links with their laws `ν` and the switches of all terms at every link,
    all independent. -/
def switchLaws [Fintype T] (ν : ι → Measure S) (i : ι) : Measure (S × (T → Bool)) :=
  (ν i).prod (Measure.pi fun _ : T ↦ switchLaw (2 * ε))

theorem isProbabilityMeasure_switchLaws [Fintype T] (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    {ν : ι → Measure S} [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    IsProbabilityMeasure (switchLaws (T := T) ε ν i) := by
  have := isProbabilityMeasure_switchLaw (η := 2 * ε) (by linarith) hε1
  unfold switchLaws
  infer_instance

theorem measurableSet_badSwitch [Finite T] (hb : ∀ i, MeasurableSet (bad i)) (i : ι) :
    MeasurableSet (badSwitch bad c i) := by
  have h1 : badSwitch bad c i = Prod.fst ⁻¹' bad i ∪
      ⋃ t : T, {v : S × (T → Bool) | c t = i ∧ v.2 t = true} := by
    ext v
    simp [badSwitch]
  rw [h1]
  refine (measurable_fst (hb i)).union (MeasurableSet.iUnion fun t ↦ ?_)
  by_cases h : c t = i
  · have h2 : Measurable fun v : S × (T → Bool) ↦ v.2 t :=
      (measurable_pi_apply t).comp measurable_snd
    simp only [h, true_and]
    exact h2 (measurableSet_singleton true)
  · simp [h]

/-- **(1) `switchLaws_badSwitch_le`.** THE PRICE OF THE SWITCHES, before the factors: the chance of
    a rough link grows by at most `2 ε` for each of the at most `a` terms whose switch stands at
    it. -/
theorem switchLaws_badSwitch_le [Fintype T] [DecidableEq ι] (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    {ν : ι → Measure S} [∀ i, IsProbabilityMeasure (ν i)] {i : ι} (hb : MeasurableSet (bad i))
    {a : ℕ} (ha : (univ.filter fun t ↦ c t = i).card ≤ a) :
    switchLaws (T := T) ε ν i (badSwitch bad c i) ≤
      ν i (bad i) + ENNReal.ofReal (a * (2 * ε)) := by
  have := isProbabilityMeasure_switchLaw (η := 2 * ε) (by linarith) hε1
  set Q : Measure (T → Bool) := Measure.pi fun _ : T ↦ switchLaw (2 * ε) with hQ
  have hQp : IsProbabilityMeasure Q := by
    rw [hQ]
    infer_instance
  have h1 : badSwitch bad c i ⊆ Prod.fst ⁻¹' bad i ∪ ⋃ t ∈ univ.filter fun t ↦ c t = i,
      Prod.snd ⁻¹' (Function.eval t ⁻¹' ({true} : Set Bool)) := by
    rintro v (hv | ⟨t, ht, hv⟩)
    · exact Or.inl hv
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨t, mem_filter.2 ⟨mem_univ t, ht⟩, hv⟩)
  have h2 : (ν i).prod Q (Prod.fst ⁻¹' bad i) = ν i (bad i) :=
    measurePreserving_fst.measure_preimage hb.nullMeasurableSet
  have h3 : ∀ t, (ν i).prod Q (Prod.snd ⁻¹' (Function.eval t ⁻¹' ({true} : Set Bool))) =
      ENNReal.ofReal (2 * ε) := by
    intro t
    have h4 : MeasurableSet (Function.eval t ⁻¹' ({true} : Set Bool) : Set (T → Bool)) :=
      measurable_pi_apply t (measurableSet_singleton true)
    rw [measurePreserving_snd.measure_preimage h4.nullMeasurableSet, hQ,
      (measurePreserving_eval (fun _ : T ↦ switchLaw (2 * ε)) t).measure_preimage
        (measurableSet_singleton true).nullMeasurableSet, switchLaw_on]
  change (ν i).prod Q (badSwitch bad c i) ≤ _
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add h2.le ((measure_biUnion_finset_le _ _).trans ?_)
  rw [sum_congr rfl fun t _ ↦ h3 t, sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg a),
    ENNReal.ofReal_natCast]
  exact mul_le_mul' (Nat.cast_le.2 ha) le_rfl

end Factor

/-! ### 2. The joint law gives back the law of the links -/

section Joint

variable {ι T S : Type*} [Fintype ι] [Fintype T] {ε : ℝ}

/-- The switches of different terms are independent, at whatever links they stand. -/
theorem integral_prod_seats (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) (c : T → ι) (k : T → Bool → ℝ) :
    ∫ b : ι → T → Bool, ∏ t, k t (b (c t) t)
        ∂Measure.pi (fun _ : ι ↦ Measure.pi fun _ : T ↦ switchLaw (2 * ε)) =
      ∏ t, ∫ x, k t x ∂switchLaw (2 * ε) := by
  classical
  have hp := isProbabilityMeasure_switchLaw (η := 2 * ε) (by linarith) hε1
  have e1 : ∀ b : ι → T → Bool, ∏ t, k t (b (c t) t) =
      ∏ i, ∏ t, if c t = i then k t (b i t) else 1 := by
    intro b
    rw [prod_comm]
    exact prod_congr rfl fun t _ ↦ by rw [prod_ite_eq, ite_eq_left (mem_univ _)]
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod
    (fun (i : ι) (x : T → Bool) ↦ ∏ t, if c t = i then k t (x t) else 1)]
  have e2 : ∀ i, ∫ x : T → Bool, (∏ t, if c t = i then k t (x t) else 1)
      ∂Measure.pi (fun _ : T ↦ switchLaw (2 * ε)) =
      ∏ t, if c t = i then ∫ x, k t x ∂switchLaw (2 * ε) else 1 := by
    intro i
    rw [integral_fintype_prod_eq_prod (fun (t : T) (x : Bool) ↦ if c t = i then k t x else 1)]
    refine prod_congr rfl fun t _ ↦ ?_
    by_cases h : c t = i
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [prod_congr rfl fun i _ ↦ e2 i, prod_comm]
  exact prod_congr rfl fun t _ ↦ by rw [prod_ite_eq, ite_eq_left (mem_univ _)]

variable [MeasurableSpace S] {rd : T → Finset ι} {E : T → (ι → S) → ℝ} {bad : ι → Set S} {ω : ℝ}
  {c : T → ι}

omit [MeasurableSpace S] in
/-- **(2) `integral_prod_switchFactor`.** AT EVERY FIELD OF THE LINKS THE SWITCHES INTEGRATE TO THE
    PRODUCT OF THE FACTORS OF THE TERMS: the density of the joint law over one field of links is the
    density of the law of the links there. -/
theorem integral_prod_switchFactor (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) (z : ι → S) :
    ∫ b : ι → T → Bool, ∏ t, switchFactor rd E bad ε t z (b (c t) t)
        ∂Measure.pi (fun _ : ι ↦ Measure.pi fun _ : T ↦ switchLaw (2 * ε)) = ∏ t, E t z := by
  rw [integral_prod_seats hε hε1 c fun t x ↦ switchFactor rd E bad ε t z x]
  exact prod_congr rfl fun t _ ↦ integral_switchFactor hε hε1 t z

/-- An integral over the links and the switches, the switches first. -/
theorem integral_switchLaws (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) {ν : ι → Measure S}
    [∀ i, IsProbabilityMeasure (ν i)] {k : T → (ι → S) → Bool → ℝ}
    (hk : ∀ t, Measurable fun v : (ι → S) × Bool ↦ k t v.1 v.2) (hk1 : ∀ t z x, |k t z x| ≤ 1)
    {f : (ι → S) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ V, |f V| ≤ M) :
    ∫ w, (∏ t, k t (linksOf w) ((w (c t)).2 t)) * f (linksOf w)
        ∂Measure.pi (switchLaws (T := T) ε ν) =
      ∫ z, (∏ t, ∫ x, k t z x ∂switchLaw (2 * ε)) * f z ∂Measure.pi ν := by
  have hp := isProbabilityMeasure_switchLaw (η := 2 * ε) (by linarith) hε1
  set Q : Measure (ι → T → Bool) :=
    Measure.pi fun _ : ι ↦ Measure.pi fun _ : T ↦ switchLaw (2 * ε) with hQ
  have hQp : IsProbabilityMeasure Q := by
    rw [hQ]
    infer_instance
  set F : (ι → S) × (ι → T → Bool) → ℝ := fun v ↦
    (∏ t, k t v.1 (v.2 (c t) t)) * f v.1 with hF
  have hFm : Measurable F := (Finset.measurable_prod _ fun t _ ↦ (hk t).comp
    (measurable_fst.prodMk ((measurable_pi_apply t).comp
      ((measurable_pi_apply (c t)).comp measurable_snd)))).mul (hf.comp measurable_fst)
  have hFb : ∀ v, |F v| ≤ M := fun v ↦ by
    have h1 : |∏ t, k t v.1 (v.2 (c t) t)| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun t _ ↦ abs_nonneg _) fun t _ ↦ hk1 t _ _
    change |(∏ t, k t v.1 (v.2 (c t) t)) * f v.1| ≤ M
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hM _)
  have hFi : Integrable F ((Measure.pi ν).prod Q) :=
    Integrable.of_bound hFm.aestronglyMeasurable M (Filter.Eventually.of_forall hFb)
  have h1 := (measurePreserving_arrowProdEquivProdArrow S (T → Bool) ι ν
    fun _ : ι ↦ Measure.pi fun _ : T ↦ switchLaw (2 * ε)).integral_comp' F
  have h2 : ∫ w, (∏ t, k t (linksOf w) ((w (c t)).2 t)) * f (linksOf w)
      ∂Measure.pi (switchLaws (T := T) ε ν) = ∫ v, F v ∂(Measure.pi ν).prod Q := h1
  rw [h2, integral_prod _ hFi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change ∫ b, (∏ t, k t z (b (c t) t)) * f z ∂Q = _
  rw [integral_mul_const, hQ, integral_prod_seats hε hε1 c fun t x ↦ k t z x]

omit [Fintype ι] [Fintype T] in
theorem abs_switchFactor_le_one (hE : LocalCosts rd E ω) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 2)
    (hε : 0 < ε) (t : T) (z : ι → S) (x : Bool) : |switchFactor rd E bad ε t z x| ≤ 1 := by
  rw [abs_of_nonneg (hω.trans (le_switchFactor hE hε hω1 t z x))]
  exact switchFactor_le_one hE hε t z x

variable {ν : ι → Measure S} [∀ i, IsProbabilityMeasure (ν i)]

/-- **(2) `integral_linksOf`.** THE MARGINAL OF THE JOINT LAW ON THE LINKS IS THE LAW OF THE LINKS
    ITSELF, factors and all: equal integrals of every bounded measurable function of the links. -/
theorem integral_linksOf (hE : LocalCosts rd E ω) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 2)
    (hb : ∀ i, MeasurableSet (bad i)) (hc : ∀ t, c t ∈ rd t) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    {f : (ι → S) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ V, |f V| ≤ M) :
    ∫ w, f (linksOf w) ∂costLaw (switchLaws (T := T) ε ν) (switchCost rd E bad ε c) =
      ∫ V, f V ∂costLaw ν E := by
  have hpr : ∀ i, IsProbabilityMeasure (switchLaws (T := T) ε ν i) :=
    isProbabilityMeasure_switchLaws hε hε1
  rw [(localCosts_switch hE hb hc hε hω1).integral_costLaw hω, hE.integral_costLaw hω]
  have h1 := integral_switchLaws (c := c) (ν := ν) hε hε1
    (k := fun t z x ↦ switchFactor rd E bad ε t z x) (measurable_switchFactor hE hb)
    (abs_switchFactor_le_one hE hω hω1 hε) hf hM
  simp_rw [integral_switchFactor hε hε1] at h1
  exact h1

/-- **(2) `map_linksOf`.** The same as an equality of measures. -/
theorem map_linksOf (hE : LocalCosts rd E ω) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 2)
    (hb : ∀ i, MeasurableSet (bad i)) (hc : ∀ t, c t ∈ rd t) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) :
    (costLaw (switchLaws (T := T) ε ν) (switchCost rd E bad ε c)).map linksOf = costLaw ν E := by
  have hpr : ∀ i, IsProbabilityMeasure (switchLaws (T := T) ε ν i) :=
    isProbabilityMeasure_switchLaws hε hε1
  have hs := localCosts_switch hE hb hc hε hω1
  have h1 : IsFiniteMeasure (costLaw (switchLaws (T := T) ε ν) (switchCost rd E bad ε c)) :=
    hs.isFiniteMeasure
  have h2 : IsFiniteMeasure (costLaw ν E) := hE.isFiniteMeasure
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_linksOf hA]
  have h3 := integral_linksOf (ν := ν) hE hω hω1 hb hc hε hε1
    (f := A.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hA) (M := 1) fun V ↦ by
      by_cases hV : V ∈ A
      · simp [hV]
      · simp [hV]
  have h4 : ∀ w : ι → S × (T → Bool), A.indicator (fun _ ↦ (1 : ℝ)) (linksOf w) =
      (linksOf ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) w := fun w ↦ rfl
  simp_rw [h4] at h3
  rw [integral_indicator_const _ (measurable_linksOf hA), integral_indicator_const _ hA,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h3
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

/-- **(2) `integral_switch_on_le`.** THE CHANCE OF A SWITCH AFTER THE FACTORS: whatever the links
    are, the switch of a term is on with the chance at most `2 ε` under the joint law, stated
    against every nonnegative function of the links. -/
theorem integral_switch_on_le (hE : LocalCosts rd E ω) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 2)
    (hb : ∀ i, MeasurableSet (bad i)) (hc : ∀ t, c t ∈ rd t) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    (t₀ : T) {f : (ι → S) → ℝ} (hf : Measurable f) (hf0 : ∀ V, 0 ≤ f V) {M : ℝ}
    (hM : ∀ V, |f V| ≤ M) :
    ∫ w, (if (w (c t₀)).2 t₀ = true then 1 else 0) * f (linksOf w)
        ∂costLaw (switchLaws (T := T) ε ν) (switchCost rd E bad ε c) ≤
      2 * ε * ∫ V, f V ∂costLaw ν E := by
  classical
  have hpr : ∀ i, IsProbabilityMeasure (switchLaws (T := T) ε ν i) :=
    isProbabilityMeasure_switchLaws hε hε1
  set o : T → Bool → ℝ := fun t x ↦ if t = t₀ then (if x = true then 1 else 0) else 1 with ho
  have ho1 : ∀ t x, |o t x| ≤ 1 := by
    intro t x
    by_cases h1 : t = t₀
    · by_cases h2 : x = true
      · simp [ho, h1, h2]
      · simp [ho, h1, h2]
    · simp [ho, h1]
  have h1 := integral_switchLaws (c := c) (ν := ν) hε hε1
    (k := fun t z x ↦ o t x * switchFactor rd E bad ε t z x)
    (fun t ↦ ((measurable_of_countable (o t)).comp measurable_snd).mul
      (measurable_switchFactor hE hb t))
    (fun t z x ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ho1 t x)).trans
        (abs_switchFactor_le_one hE hω hω1 hε t z x)) hf hM
  have e1 : ∀ w : ι → S × (T → Bool), (∏ t, switchCost rd E bad ε c t w) *
      ((if (w (c t₀)).2 t₀ = true then 1 else 0) * f (linksOf w)) =
      (∏ t, o t ((w (c t)).2 t) * switchFactor rd E bad ε t (linksOf w) ((w (c t)).2 t)) *
        f (linksOf w) := by
    intro w
    have h2 : ∏ t, o t ((w (c t)).2 t) = if (w (c t₀)).2 t₀ = true then 1 else 0 := by
      simp only [ho]
      rw [prod_ite_eq', ite_eq_left (mem_univ _)]
    rw [prod_mul_distrib, h2]
    unfold switchCost
    ring
  rw [(localCosts_switch hE hb hc hε hω1).integral_costLaw hω, hE.integral_costLaw hω]
  simp_rw [e1]
  rw [h1, ← integral_const_mul]
  have h3 : ∀ t z, 0 ≤ ∫ x, o t x * switchFactor rd E bad ε t z x ∂switchLaw (2 * ε) ∧
      ∫ x, o t x * switchFactor rd E bad ε t z x ∂switchLaw (2 * ε) ≤
        (if t = t₀ then 2 * ε else 1) * E t z := by
    intro t z
    have h4 := hω.trans (le_switchFactor (bad := bad) hE hε hω1 t z true)
    by_cases h5 : t = t₀
    · have e2 : ∫ x, o t x * switchFactor rd E bad ε t z x ∂switchLaw (2 * ε) =
          2 * ε * switchFactor rd E bad ε t z true := by
        rw [integral_switchLaw (by linarith) hε1]
        simp [ho, h5]
      rw [e2, ite_eq_left h5]
      exact ⟨by positivity, mul_le_mul_of_nonneg_left (switchFactor_on_le hE hε hε1 t z)
        (by positivity)⟩
    · have e2 : ∀ x, o t x * switchFactor rd E bad ε t z x = switchFactor rd E bad ε t z x := by
        intro x
        simp [ho, h5]
      simp_rw [e2]
      rw [integral_switchFactor hε hε1, ite_eq_right h5, one_mul]
      exact ⟨hω.trans (hE.ge t z), le_rfl⟩
  have h6 : ∀ z, ∏ t, ∫ x, o t x * switchFactor rd E bad ε t z x ∂switchLaw (2 * ε) ≤
      2 * ε * ∏ t, E t z := by
    intro z
    refine (prod_le_prod₀ (fun t _ ↦ (h3 t z).1) fun t _ ↦ (h3 t z).2).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_ite_eq' univ t₀ fun _ ↦ 2 * ε, ite_eq_left (mem_univ _)]
  have h7 : ∀ z, |∏ t, E t z| ≤ 1 := fun z ↦ by
    rw [abs_prod]
    exact prod_le_one₀ (fun t _ ↦ abs_nonneg _) fun t _ ↦ by
      rw [abs_of_nonneg (hω.trans (hE.ge t z))]
      exact hE.le_one t z
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦
    mul_nonneg (prod_nonneg fun t _ ↦ (h3 t z).1) (hf0 z)) ?_
    (Filter.Eventually.of_forall fun z ↦ ?_)
  · refine (Integrable.of_bound ((Finset.measurable_prod _ fun t _ ↦ hE.meas t).mul
      hf).aestronglyMeasurable M (Filter.Eventually.of_forall fun z ↦ ?_)).const_mul _
    change |(∏ t, E t z) * f z| ≤ M
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h7 z)).trans (hM z)
  · calc (∏ t, ∫ x, o t x * switchFactor rd E bad ε t z x ∂switchLaw (2 * ε)) * f z ≤
          2 * ε * (∏ t, E t z) * f z := mul_le_mul_of_nonneg_right (h6 z) (hf0 z)
      _ = 2 * ε * ((∏ t, E t z) * f z) := mul_assoc _ _ _

end Joint

/-! ### 3. The collars with factors near one -/

section Collars

variable {ι T G κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace G]
  {rd : T → Finset ι} {nb : ι → Finset ι} {hgt : ι → ι → ℕ} {n a Δ K m : ℕ} {σ : Finset κ}
  {inn mid col : κ → Finset ι} {bad : ι → Set G} {ω δ ε : ℝ} {c : T → ι}

/-- **(3) `AlmostCollarLaw`.** A LAW OF INDEPENDENT LINKS WITH LOCAL COSTS whose factors at clean
    links of the collars are at least `1 - ε`, in the place of one, and whose links there are rough
    with a chance that leaves room for the switches: `2 ε` for each of the at most `a` terms at a
    link. At the other links nothing is asked but the bounds of the factors. -/
structure AlmostCollarLaw (rd : T → Finset ι) (hgt : ι → ι → ℕ) (n a : ℕ) (σ : Finset κ)
    (mid : κ → Finset ι) (bad : ι → Set G) (ω δ ε : ℝ) (ν : ι → Measure G)
    (E : T → (ι → G) → ℝ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (ν i)
  costs : LocalCosts rd E ω
  near : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ t z, (∃ i ∈ rd t, hgt y i ≤ n) → (∀ i ∈ rd t, z i ∉ bad i) →
    1 - ε ≤ E t z
  rare : ∀ s ∈ σ, ∀ y ∈ mid s, ∀ i, hgt y i ≤ n →
    ν i (bad i) + ENNReal.ofReal (a * (2 * ε)) ≤ ENNReal.ofReal (δ ^ 2 / 2)

variable {ν ν' : ι → Measure G} {E E' : T → (ι → G) → ℝ}

omit [Fintype ι] in
/-- **(3) `AlmostCollarLaw.joint`.** THE JOINT LAW OF THE LINKS AND THE SWITCHES IS A LAW OF CLEAN
    COLLARS (`CollarLaw`) with the same links, terms, heights and collars. -/
theorem AlmostCollarLaw.joint (h : AlmostCollarLaw rd hgt n a σ mid bad ω δ ε ν E)
    (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a) (hc : ∀ t, c t ∈ rd t)
    (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) (hω1 : ω ≤ 1 / 2) :
    CollarLaw rd hgt n σ mid (badSwitch bad c) ω δ (switchLaws (T := T) ε ν)
      (switchCost rd E bad ε c) where
  prob := by
    have := h.prob
    exact isProbabilityMeasure_switchLaws hε hε1
  costs := localCosts_switch h.costs hb hc hε hω1
  clean s hs y hy := cleanUpTo_switch hc (h.near s hs y hy)
  rare s hs y hy i hi := by
    have := h.prob
    refine (switchLaws_badSwitch_le hε hε1 (hb i) ?_).trans (h.rare s hs y hy i hi)
    refine (card_le_card fun t ht ↦ ?_).trans (hT.count i)
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2 ▸ hc t⟩

/-- The numbers of the crossing do not see the switches. -/
theorem rareRough_badSwitch {lev : ι → ℕ} {A₀ : Finset ι}
    (hr : RareRough rd nb lev A₀ a n Δ K m bad ω δ) (c : T → ι) :
    RareRough rd nb lev A₀ a n Δ K m (badSwitch bad c) ω δ where
  terms := hr.terms
  levels := hr.levels
  meas_bad := measurableSet_badSwitch hr.meas_bad
  cost_pos := hr.cost_pos
  cost_le := hr.cost_le
  dev_pos := hr.dev_pos
  dev_le := hr.dev_le
  cost_dev := hr.cost_dev
  one_le := hr.one_le
  le_height := hr.le_height
  growth := hr.growth

omit [DecidableEq ι] in
/-- The mean of a function of the links under the joint law is its mean under the law of the
    links. -/
theorem costMean_linksOf [∀ i, IsProbabilityMeasure (ν i)] (hE : LocalCosts rd E ω) (hω : 0 ≤ ω)
    (hω1 : ω ≤ 1 / 2) (hb : ∀ i, MeasurableSet (bad i)) (hc : ∀ t, c t ∈ rd t) (hε : 0 < ε)
    (hε1 : 2 * ε ≤ 1) {f : (ι → G) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ V, |f V| ≤ M) :
    costMean (switchLaws (T := T) ε ν) (switchCost rd E bad ε c) (fun w ↦ f (linksOf w)) =
      costMean ν E f := by
  have h1 := integral_linksOf (ν := ν) hE hω hω1 hb hc hε hε1 hf hM
  have h2 := integral_linksOf (ν := ν) hE hω hω1 hb hc hε hε1 (f := fun _ ↦ (1 : ℝ))
    measurable_const (M := 1) fun _ ↦ by simp
  simp only [integral_const, smul_eq_mul, mul_one] at h2
  unfold costMean
  rw [h1, h2]

omit [Fintype ι] [DecidableEq ι] [Fintype T] [MeasurableSpace G] in
theorem switchCost_congr {t : T} (h : E t = E' t) :
    switchCost rd E bad ε c t = switchCost rd E' bad ε c t := by
  funext w
  have h1 : Calm rd E bad ε t (linksOf w) ↔ Calm rd E' bad ε t (linksOf w) := by
    unfold Calm
    rw [h]
  unfold switchCost switchFactor
  rw [h]
  by_cases h2 : Calm rd E bad ε t (linksOf w)
  · rw [ite_eq_left h2, ite_eq_left (h1.1 h2)]
  · rw [ite_eq_right h2, ite_eq_right fun h3 ↦ h2 (h1.2 h3)]

/-- **(3) `abs_costMean_sub_le_of_almost`: THE INFLUENCE THROUGH COLLARS WITH FACTORS NEAR ONE.**
    The bound is that of clean collars; the price of a factor `1 - ε` in the place of one stands in
    the chance of a rough link alone, once for every term at the link and for each of the two
    copies. -/
theorem abs_costMean_sub_le_of_almost (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hω1 : ω ≤ 1 / 2) (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hseat : ∀ t, (rd t).Nonempty) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : AlmostCollarLaw rd hgt n a σ mid bad ω δ ε ν E)
    (h' : AlmostCollarLaw rd hgt n a σ mid bad ω δ ε ν' E')
    (hsame : ∀ s ∈ σ, ∀ t, (∃ i ∈ rd t, i ∈ inn s ∪ col s) → E t = E' t)
    (hν : ∀ s ∈ σ, ∀ i ∈ inn s ∪ col s, ν i = ν' i) {f : (ι → G) → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ V, |f V| ≤ M)
    (hfA : ∀ s ∈ σ, ∀ V V', (∀ i ∈ inn s, V i = V' i) → f V = f V') :
    |costMean ν E f - costMean ν' E' f| ≤
      2 * M * ∏ s ∈ σ, crossChance Δ m δ (mid s).card := by
  choose c hc using hseat
  have := h.prob
  have := h'.prob
  rw [← costMean_linksOf (c := c) h.costs hω.le hω1 hb hc hε hε1 hf hM,
    ← costMean_linksOf (c := c) h'.costs hω.le hω1 hb hc hε hε1 hf hM]
  exact abs_costMean_sub_le_of_collars hC hω hδ (measurableSet_badSwitch hb) hT
    (fun s hs y hy ↦ rareRough_badSwitch (hr s hs y hy) c)
    (h.joint hb hT hc hε hε1 hω1) (h'.joint hb hT hc hε hε1 hω1)
    (fun s hs t ht ↦ switchCost_congr (hsame s hs t ht))
    (fun s hs i hi ↦ by
      unfold switchLaws
      rw [hν s hs i hi]) (hf.comp measurable_linksOf) (fun w ↦ hM _)
    fun s hs w w' hw ↦ hfA s hs _ _ fun i hi ↦ by
      unfold linksOf
      rw [hw i hi]

/-- **(3) `abs_costCov_le_sqrt_of_almost`: THE COVARIANCE THROUGH COLLARS WITH FACTORS NEAR ONE**,
    with the variance of the second function. -/
theorem abs_costCov_le_sqrt_of_almost (hC : Collars nb hgt n σ inn mid col) (hω : 0 < ω)
    (hω1 : ω ≤ 1 / 2) (hδ : 0 ≤ δ) (hb : ∀ i, MeasurableSet (bad i)) (hT : TermsNear rd nb a)
    (hseat : ∀ t, (rd t).Nonempty) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1)
    (hr : ∀ s ∈ σ, ∀ y ∈ mid s, RareRough rd nb (hgt y) {y} a n Δ K m bad ω δ)
    (h : AlmostCollarLaw rd hgt n a σ mid bad ω δ ε ν E) {f g : (ι → G) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {M M' : ℝ} (hM : ∀ V, |f V| ≤ M) (hM' : ∀ V, |g V| ≤ M')
    (hfA : ∀ s ∈ σ, ∀ V V', (∀ i ∈ inn s, V i = V' i) → f V = f V')
    (hgA : ∀ s ∈ σ, ∀ V V', (∀ i, i ∉ inn s ∪ col s → V i = V' i) → g V = g V') :
    |costMean ν E (fun V ↦ f V * g V) - costMean ν E f * costMean ν E g| ≤
      2 * M * (∏ s ∈ σ, crossChance Δ m δ (mid s).card) *
        √(costMean ν E fun V ↦ (g V - costMean ν E g) ^ 2) := by
  choose c hc using hseat
  have := h.prob
  obtain ⟨V₀⟩ : Nonempty (ι → G) := nonempty_of_isProbabilityMeasure (Measure.pi ν)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM V₀)
  have e1 := costMean_linksOf (c := c) (ν := ν) h.costs hω.le hω1 hb hc hε hε1 hf hM
  have e2 := costMean_linksOf (c := c) (ν := ν) h.costs hω.le hω1 hb hc hε hε1 hg hM'
  have e3 := costMean_linksOf (c := c) (ν := ν) h.costs hω.le hω1 hb hc hε hε1 (hf.mul hg)
    (M := M * M') fun V ↦ by
      change |f V * g V| ≤ M * M'
      rw [abs_mul]
      exact mul_le_mul (hM V) (hM' V) (abs_nonneg _) hM0
  have e4 := costMean_linksOf (c := c) (ν := ν) h.costs hω.le hω1 hb hc hε hε1
    (f := fun V ↦ (g V - costMean ν E g) ^ 2) ((hg.sub_const _).pow_const 2)
    (M := (M' + |costMean ν E g|) ^ 2) fun V ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hM' V) le_rfl)) 2
  have h1 := abs_costCov_le_sqrt_of_collars hC hω hδ (measurableSet_badSwitch (c := c) hb) hT
    (fun s hs y hy ↦ rareRough_badSwitch (hr s hs y hy) c) (h.joint hb hT hc hε hε1 hω1)
    (hf.comp measurable_linksOf) (hg.comp measurable_linksOf) (fun w ↦ hM _) (fun w ↦ hM' _)
    (fun s hs w w' hw ↦ hfA s hs _ _ fun i hi ↦ by
      unfold linksOf
      rw [hw i hi])
    fun s hs w w' hw ↦ hgA s hs _ _ fun i hi ↦ by
      unfold linksOf
      rw [hw i hi]
  simp only [Function.comp_def] at h1
  rw [e2, e1, e4] at h1
  change |costMean _ _ (fun w ↦ (f * g) (linksOf w)) - _| ≤ _ at h1
  rw [e3] at h1
  exact h1

end Collars

/-! ### 4. The weight of the plaquettes itself -/

section Obstruction

variable {J T S : Type*} [DecidableEq J] {rd : T → Finset J} {E : T → (J → S) → ℝ}
  {bad : J → Set S} {lev : J → ℕ} {n : ℕ} {ε : ℝ}

/-- **(4) `measure_clean_le`.** WHAT CLEAN LINKS WITH FACTORS NEAR ONE ASK OF THE LAW OF ONE LINK:
    the mass of its clean values is at most that of the values at which the factor of a term next to
    it, the other links of the term held at clean values, is at least `1 - ε`. -/
theorem measure_clean_le [MeasurableSpace S]
    (hc : ∀ t z, (∃ i ∈ rd t, lev i ≤ n) → (∀ i ∈ rd t, z i ∉ bad i) → 1 - ε ≤ E t z) {t : T}
    {l : J} (hl : l ∈ rd t) (hn : lev l ≤ n) {V : J → S} (hV : ∀ i ∈ rd t, i ≠ l → V i ∉ bad i)
    (ν : Measure S) : ν (bad l)ᶜ ≤ ν {v | 1 - ε ≤ E t (update V l v)} := by
  refine measure_mono fun v hv ↦ ?_
  refine hc t (update V l v) ⟨l, hl, hn⟩ fun i hi ↦ ?_
  by_cases h1 : i = l
  · subst h1
    rw [update_self]
    exact hv
  · rw [update_of_ne h1]
    exact hV i hi h1

/-- **(4) `measure_clean_eq_zero`.** THE BINDER OF CLEAN COLLARS FAILS FOR LAWS WITHOUT ATOMS when a
    term next to a link is one at most at one value of the link: the clean values have the mass
    zero. -/
theorem measure_clean_eq_zero [MeasurableSpace S] (hc : CleanUpTo rd E bad lev n) {t : T} {l : J}
    (hl : l ∈ rd t) (hn : lev l ≤ n) {V : J → S} (hV : ∀ i ∈ rd t, i ≠ l → V i ∉ bad i)
    (hone : {v | E t (update V l v) = 1}.Subsingleton) (ν : Measure S) [NullSingletonClass ν] :
    ν (bad l)ᶜ = 0 := by
  refine measure_mono_null (fun v hv ↦ ?_) (hone.measure_zero ν)
  refine hc t (update V l v) ⟨l, hl, hn⟩ fun i hi ↦ ?_
  by_cases h1 : i = l
  · subst h1
    rw [update_self]
    exact hv
  · rw [update_of_ne h1]
    exact hV i hi h1

/-- **(4) The factor of a plaquette with Wilson's action is one at most at one value of a link of
    the plaquette**: `s` a function that has its value at the unit nowhere else, `b v c` the turn
    round the plaquette as a function of the link. -/
theorem subsingleton_plaquette_factor [Group S] {s : S → ℝ} (hs : ∀ u, s u = s 1 → u = 1) {β : ℝ}
    (hβ : 0 < β) (b c : S) :
    {v | Real.exp (-(β * (s 1 - s (b * v * c)))) = 1}.Subsingleton := by
  have h1 : ∀ v, Real.exp (-(β * (s 1 - s (b * v * c)))) = 1 → v = b⁻¹ * c⁻¹ := by
    intro v hv
    have h2 : -(β * (s 1 - s (b * v * c))) = 0 := (Real.exp_eq_one_iff _).1 hv
    have h3 : s 1 - s (b * v * c) = 0 :=
      (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hβ.ne'
    have h4 : b * v * c = 1 := hs _ (sub_eq_zero.1 h3).symm
    calc v = b⁻¹ * (b * v * c) * c⁻¹ := by group
      _ = b⁻¹ * c⁻¹ := by rw [h4, mul_one]
  intro v hv w hw
  rw [h1 v hv, h1 w hw]

/-- **(4) `measure_rough_of_plaquette`.** NO CHOICE OF ROUGH VALUES MAKES A LAW WITH WILSON'S
    PLAQUETTE FACTORS A LAW OF CLEAN COLLARS: a link of a plaquette next to a clean height, with a
    law without atoms, is rough with the chance one. -/
theorem measure_rough_of_plaquette [Group S] [MeasurableSpace S] (hc : CleanUpTo rd E bad lev n)
    {t : T} {l : J} (hl : l ∈ rd t) (hn : lev l ≤ n) {V : J → S}
    (hV : ∀ i ∈ rd t, i ≠ l → V i ∉ bad i) {s : S → ℝ} (hs : ∀ u, s u = s 1 → u = 1) {β : ℝ}
    (hβ : 0 < β) {b c : S}
    (hE : ∀ v, E t (update V l v) = Real.exp (-(β * (s 1 - s (b * v * c)))))
    (hb : MeasurableSet (bad l)) (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ν (bad l) = 1 := by
  have h1 : ν (bad l)ᶜ = 0 := measure_clean_eq_zero hc hl hn hV (by
    simp_rw [hE]
    exact subsingleton_plaquette_factor hs hβ b c) ν
  exact (prob_compl_eq_zero_iff hb).1 h1

/-- **(4) `one_le_rough_add_ball`.** WHAT FACTORS NEAR ONE ASK OF WILSON'S WEIGHT WITH INVARIANT
    LINK LAWS: the chance of a rough link and the mass of the turns `v` with
    `β (s 1 - s v) ≤ - log (1 - ε)` add up to at least one. The second falls to zero as `β` grows,
    so the first cannot be small. -/
theorem one_le_rough_add_ball [Group S] [MeasurableSpace S] [MeasurableMul₂ S]
    (hc : ∀ t z, (∃ i ∈ rd t, lev i ≤ n) → (∀ i ∈ rd t, z i ∉ bad i) → 1 - ε ≤ E t z) {t : T}
    {l : J} (hl : l ∈ rd t) (hn : lev l ≤ n) {V : J → S} (hV : ∀ i ∈ rd t, i ≠ l → V i ∉ bad i)
    {s : S → ℝ} (hε1 : ε < 1) {β : ℝ} {b c : S}
    (hE : ∀ v, E t (update V l v) = Real.exp (-(β * (s 1 - s (b * v * c)))))
    (hb : MeasurableSet (bad l)) (μ : Measure S) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] :
    1 ≤ μ (bad l) + μ {v | β * (s 1 - s v) ≤ -Real.log (1 - ε)} := by
  have h1 : {v | 1 - ε ≤ E t (update V l v)} =
      (fun v ↦ b * v) ⁻¹' ((fun v ↦ v * c) ⁻¹' {v | β * (s 1 - s v) ≤ -Real.log (1 - ε)}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hE]
    rw [← Real.log_le_iff_le_exp (by linarith)]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have h2 := measure_clean_le hc hl hn hV μ
  rw [h1, measure_preimage_mul, measure_preimage_mul_right] at h2
  calc (1 : ℝ≥0∞) = μ (bad l) + μ (bad l)ᶜ := (prob_add_prob_compl hb).symm
    _ ≤ _ := add_le_add le_rfl h2

end Obstruction

end

end Aperanton.FactorsNearOneAtCleanLinksAreCleanFactorsWithARareSwitch4D
