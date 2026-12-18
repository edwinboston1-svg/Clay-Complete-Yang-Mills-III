/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D
import Aperanton.GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D

/-!
# Local weights on a double cover with slabs: the integral of the cover against the square of
# the integral of the base

Namespace `Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D`.

The coordinates `ιf` of the cover lie over the coordinates `ιh` of the base, two over each, in
slabs modulo `2 n` over slabs modulo `n`; the plaquettes `Pf` of the cover lie over the
plaquettes `Ph` of the base in the same way; the weight of a plaquette of the cover is the
weight of its image at the vector that it reads, and the coordinates of one plaquette lie in
equal or neighbouring slabs. With one probability measure at every coordinate, the logarithm of
the integral of the product of all the weights of the cover is twice that of the base, up to
the connected coefficients, in the totals of the sets of coordinates, of the sets that do not
fit inside one window.

## The statements
* `integral_comp_first_copy`: the integral over the product of the cover of a function of the
  coordinates of the first of two copies is its integral over the product of the base.
* `near_proj`: the images of two blocks in equal or neighbouring slabs lie in equal
  or neighbouring slabs. `not_near_of_window_of_tau`: a block of a window and the exchange of a
  block of the same window do not lie in equal or neighbouring slabs. `tau_tau`.
* `PlaqCover`: the cover of the plaquettes. `wrapSets`: the sets of coordinates of the base
  that meet every slab.
* `setZ_of_window`: the total of a set of coordinates inside one window is the total of its
  image in the base.
* `log_integral_cover_sub_two_mul_log_integral_base_eq`: the exact formula.
* `abs_log_integral_cover_sub_two_mul_log_integral_base_le`: the bound from the sums of the
  connected coefficients of the sets of at least `n` coordinates through one coordinate.
-/

set_option autoImplicit false

namespace Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D

open MeasureTheory
open scoped BigOperators
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D
open Aperanton.GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D
open Aperanton.SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D

noncomputable section

/-! ## Section 1. The integral of a function of the first copy -/

/-- **THE INTEGRAL OF A FUNCTION OF THE FIRST OF TWO COPIES.** For one probability measure at
    every coordinate and `e` presenting the coordinates `ιf` as two copies of `ιh`. -/
theorem integral_comp_first_copy {ιh ιf : Type*} [Fintype ιh] [Fintype ιf] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (e : ιh ⊕ ιh ≃ ιf)
    (F : (ιh → E) → ℝ) :
    ∫ U : ιf → E, F (fun x ↦ U (e (Sum.inl x))) ∂(Measure.pi fun _ : ιf ↦ ν) =
      ∫ V : ιh → E, F V ∂(Measure.pi fun _ : ιh ↦ ν) := by
  have hA := measurePreserving_piCongrLeft (fun _ : ιf ↦ ν) e
  have hB := measurePreserving_sumPiEquivProdPi_symm (fun _ : ιh ⊕ ιh ↦ ν)
  have hpt : ∀ p : (ιh → E) × (ιh → E),
      F (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ : ιf ↦ E) e
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ιh ⊕ ιh ↦ E)).symm p)) (e (Sum.inl x))) =
      F p.1 := by
    intro p
    congr 1
    funext x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  calc ∫ U : ιf → E, F (fun x ↦ U (e (Sum.inl x))) ∂(Measure.pi fun _ : ιf ↦ ν)
      = ∫ z : ιh ⊕ ιh → E, F (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ : ιf ↦ E) e z)
          (e (Sum.inl x))) ∂(Measure.pi fun _ : ιh ⊕ ιh ↦ ν) :=
        (hA.integral_comp' (fun U : ιf → E ↦ F (fun x ↦ U (e (Sum.inl x))))).symm
    _ = ∫ p : (ιh → E) × (ιh → E), F (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ : ιf ↦ E) e
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ιh ⊕ ιh ↦ E)).symm p)) (e (Sum.inl x)))
          ∂((Measure.pi fun _ : ιh ↦ ν).prod (Measure.pi fun _ : ιh ↦ ν)) :=
        (hB.integral_comp' (fun z : ιh ⊕ ιh → E ↦
          F (fun x ↦ (MeasurableEquiv.piCongrLeft (fun _ : ιf ↦ E) e z) (e (Sum.inl x))))).symm
    _ = ∫ p : (ιh → E) × (ιh → E), F p.1
          ∂((Measure.pi fun _ : ιh ↦ ν).prod (Measure.pi fun _ : ιh ↦ ν)) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ V : ιh → E, F V ∂(Measure.pi fun _ : ιh ↦ ν) := by
        rw [integral_fun_fst, probReal_univ, one_smul]

/-! ## Section 2. Slabs of related coordinates -/

section Slabs

variable {B F : Type*}

/-- The images of two blocks in equal or neighbouring slabs lie in equal or neighbouring
    slabs. -/
theorem near_proj {n : ℕ} {π : F → B} {τ : F → F} {σb : B → ZMod n}
    {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) {a b : F}
    (hab : Near (2 * n) (σ a) (σ b)) : Near n (σb (π a)) (σb (π b)) := by
  obtain ⟨d, hd1, hd2, hd⟩ := hab
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (σ b)
  have ha : σ a = ((k + d : ℤ) : ZMod (2 * n)) := by
    rw [Int.cast_add, hk, ← hd]
    ring
  refine ⟨d, hd1, hd2, ?_⟩
  rw [h.slab_proj a (k + d) ha, h.slab_proj b k hk.symm]
  push_cast
  ring

/-- `τ` is an involution. -/
theorem tau_tau {n : ℕ} (hn : 0 < n) {π : F → B} {τ : F → F} {σb : B → ZMod n}
    {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) (v : F) : τ (τ v) = v := by
  have e : π v = π (τ (τ v)) := by rw [h.proj_tau, h.proj_tau]
  rcases h.fib v (τ (τ v)) e with h1 | h1
  · exact h1
  · exfalso
    have h2 := congrArg σ h1
    rw [h.slab_tau (τ v)] at h2
    exact natCast_ne_zero_of_pos hn (by linear_combination h2)

/-- A block of a window and the exchange of a block of the same window do not lie in equal or
    neighbouring slabs. -/
theorem not_near_of_window_of_tau {n : ℕ} {π : F → B} {τ : F → F} {σb : B → ZMod n}
    {σ : F → ZMod (2 * n)} (h : SlabCover n π τ σb σ) {c : ZMod (2 * n)} {a y : F}
    (ha : InWin n c (σ a)) (hy : InWin n c (σ y)) : ¬ Near (2 * n) (σ a) (σ (τ y)) := by
  rintro ⟨d, hd1, hd2, hd⟩
  obtain ⟨u, hu0, hun, hu⟩ := ha
  obtain ⟨u', hu0', hun', hu'⟩ := hy
  have e1 : ((u - u' - (n : ℤ) : ℤ) : ZMod (2 * n)) = ((d : ℤ) : ZMod (2 * n)) := by
    rw [← hd, h.slab_tau, hu, hu']
    push_cast
    ring
  have h2 := int_eq_of_intCast_eq (m := 2 * n)
    (by rw [abs_lt]; push_cast; constructor <;> omega) e1
  omega

end Slabs

/-! ## Section 3. The cover of the plaquettes and the totals of the sets inside one window -/

section Plaquettes

variable {ιh ιf : Type*} {Ph Pf : Type*}

/-- **A double cover of the plaquettes over a double cover of the coordinates.** `πP` maps the
    plaquettes of the cover onto those of the base, `τP` exchanges the two plaquettes over a
    plaquette of the base, and the sets of coordinates of the plaquettes follow `π` and `τ`. -/
structure PlaqCover [DecidableEq ιh] [DecidableEq ιf] (π : ιf → ιh) (τ : ιf → ιf)
    (supph : Ph → Finset ιh) (suppf : Pf → Finset ιf) (πP : Pf → Ph) (τP : Pf → Pf) :
    Prop where
  supp_proj : ∀ p, supph (πP p) = (suppf p).image π
  supp_tau : ∀ p, suppf (τP p) = (suppf p).image τ
  proj_tau : ∀ p, πP (τP p) = πP p
  fib : ∀ p p', πP p = πP p' → p' = p ∨ p' = τP p
  sur : Function.Surjective πP

open Classical in
/-- The sets of coordinates of the base that meet every slab. -/
def wrapSets [Fintype ιh] (n : ℕ) (σb : ιh → ZMod n) : Finset (Finset ιh) :=
  Finset.univ.filter fun X ↦ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀

theorem mem_wrapSets [Fintype ιh] {n : ℕ} {σb : ιh → ZMod n} {X : Finset ιh} :
    X ∈ wrapSets n σb ↔ ∀ c₀ : ZMod n, ∃ x ∈ X, σb x = c₀ := by
  classical
  unfold wrapSets
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

variable [Fintype ιh] [DecidableEq ιh] [Fintype ιf] [DecidableEq ιf] [Fintype Ph] [Fintype Pf]
  {E : Type*} [MeasurableSpace E]

/-- **THE TOTAL OF A SET OF COORDINATES INSIDE ONE WINDOW IS THE TOTAL OF ITS IMAGE IN THE
    BASE.** The weight of a plaquette of the cover is the weight of its image at the vector
    that it reads, and the coordinates of one plaquette lie in equal or neighbouring slabs. -/
theorem setZ_of_window (ν : Measure E) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {π : ιf → ιh} {τ : ιf → ιf} {σb : ιh → ZMod n} {σ : ιf → ZMod (2 * n)}
    (hcov : SlabCover n π τ σb σ) {supph : Ph → Finset ιh} {suppf : Pf → Finset ιf}
    {πP : Pf → Ph} {τP : Pf → Pf} (hP : PlaqCover π τ supph suppf πP τP)
    {wh : Ph → (ιh → E) → ℝ} {wf : Pf → (ιf → E) → ℝ} (hLf : LocalWeights suppf wf)
    (hw : ∀ (p : Pf) (U : ιf → E) (V : ιh → E), (∀ i ∈ suppf p, V (π i) = U i) →
      wf p U = wh (πP p) V)
    (hnear : ∀ p, ∀ a ∈ suppf p, ∀ b ∈ suppf p, Near (2 * n) (σ a) (σ b)) {Y : Finset ιf}
    (hY : Y ∈ windowSets n σ) : setZ ν suppf wf Y = setZ ν supph wh (Y.image π) := by
  obtain ⟨c, hc⟩ := mem_windowSets.mp hY
  obtain ⟨e, -, -, -, he4⟩ := exists_copyEquiv hcov.proj_tau hcov.fib hcov.sur
    (fun v ↦ InDom n c (σ v)) (fun v ↦ by
      rw [hcov.slab_tau]
      exact inDom_add_iff hn c (σ v))
  -- the plaquettes inside `Y` and the plaquettes inside its image
  have hkey : ∀ U : ιf → E, weightIn suppf wf Y U =
      weightIn supph wh (Y.image π) (fun x ↦ U (e (Sum.inl x))) := by
    intro U
    unfold weightIn
    refine Finset.prod_nbij πP ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hP.supp_proj]
      exact Finset.image_subset_image hp.2
    · intro p hp p' hp' hpp
      rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      rcases hP.fib p p' hpp with h1 | h1
      · exact h1.symm
      · exfalso
        obtain ⟨x, hx⟩ := hLf.nonempty p
        have hτx : τ x ∈ Y := by
          apply hp'.2
          rw [h1, hP.supp_tau]
          exact Finset.mem_image_of_mem τ hx
        have h2 := hc (τ x) hτx
        rw [hcov.slab_tau] at h2
        exact (hc x (hp.2 hx)).inDom.not_add h2.inDom
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨p₀, rfl⟩ := hP.sur q
      have hside : ∀ a ∈ suppf p₀, a ∈ Y ∨ ∃ y ∈ Y, a = τ y := by
        intro a ha
        have h1 : π a ∈ Y.image π := by
          apply hq.2
          rw [hP.supp_proj]
          exact Finset.mem_image_of_mem π ha
        obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp h1
        rcases hcov.fib y a hya with h2 | h2
        · exact Or.inl (by rw [h2]; exact hy)
        · exact Or.inr ⟨y, hy, h2⟩
      obtain ⟨a₀, ha₀⟩ := hLf.nonempty p₀
      rcases hside a₀ ha₀ with h0 | ⟨y₀, hy₀, hay₀⟩
      · refine ⟨p₀, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩
        rcases hside b hb with h1 | ⟨y, hy, hby⟩
        · exact h1
        · exfalso
          have h2 := hnear p₀ a₀ ha₀ b hb
          rw [hby] at h2
          exact not_near_of_window_of_tau hcov (hc a₀ h0) (hc y hy) h2
      · refine ⟨τP p₀, ?_, hP.proj_tau p₀⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩
        rw [hP.supp_tau] at hb
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        rcases hside b' hb' with h1 | ⟨y, hy, hby⟩
        · exfalso
          have h2 := (hnear p₀ a₀ ha₀ b' hb').symm
          rw [hay₀] at h2
          exact not_near_of_window_of_tau hcov (hc b' h1) (hc y₀ hy₀) h2
        · rw [hby, tau_tau hn hcov]
          exact hy
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact hw p U (fun x ↦ U (e (Sum.inl x))) fun i hi ↦ by
        rw [he4 i (hc i (hp.2 hi)).inDom]
  unfold setZ
  rw [show (fun U : ιf → E ↦ weightIn suppf wf Y U) =
    fun U ↦ weightIn supph wh (Y.image π) (fun x ↦ U (e (Sum.inl x))) from funext hkey]
  exact integral_comp_first_copy ν e (weightIn supph wh (Y.image π))

/-- **THE EXACT FORMULA FOR THE INTEGRALS.** The logarithm of the integral of the product of
    all the weights of the cover, minus twice that of the base, is the sum of the connected
    coefficients of the totals of the cover over the sets of coordinates outside the windows,
    minus twice the sum of the connected coefficients of the totals of the base over the sets
    that meet every slab. -/
theorem log_integral_cover_sub_two_mul_log_integral_base_eq (ν : Measure E)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) {π : ιf → ιh} {τ : ιf → ιf}
    {σb : ιh → ZMod n} {σ : ιf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ)
    {supph : Ph → Finset ιh} {suppf : Pf → Finset ιf} {πP : Pf → Ph} {τP : Pf → Pf}
    (hP : PlaqCover π τ supph suppf πP τP) {wh : Ph → (ιh → E) → ℝ}
    {wf : Pf → (ιf → E) → ℝ} (hLh : LocalWeights supph wh) (hLf : LocalWeights suppf wf)
    (hw : ∀ (p : Pf) (U : ιf → E) (V : ιh → E), (∀ i ∈ suppf p, V (π i) = U i) →
      wf p U = wh (πP p) V)
    (hnear : ∀ p, ∀ a ∈ suppf p, ∀ b ∈ suppf p, Near (2 * n) (σ a) (σ b)) :
    Real.log (∫ U, ∏ p, wf p U ∂(Measure.pi fun _ : ιf ↦ ν)) -
        2 * Real.log (∫ V, ∏ q, wh q V ∂(Measure.pi fun _ : ιh ↦ ν)) =
      ∑ Y ∈ Finset.univ \ windowSets n σ, conn (setZ ν suppf wf) Y -
        2 * ∑ X ∈ wrapSets n σb, conn (setZ ν supph wh) X := by
  have hRh : ∀ x x', (∃ q, x ∈ supph q ∧ x' ∈ supph q) → Near n (σb x) (σb x') := by
    rintro x x' ⟨q, hx, hx'⟩
    obtain ⟨p, rfl⟩ := hP.sur q
    rw [hP.supp_proj] at hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
    exact near_proj hcov (hnear p a ha b hb)
  have h := log_cover_sub_two_mul_log_base_eq hn hcov (setZ ν supph wh) (setZ ν suppf wf) hRh
    (hLh.setZ_pos ν) (hLh.setZ_empty ν)
    (fun X₁ X₂ hd hu ↦ hLh.setZ_union_of_unrelated ν hd fun a ha b hb hp ↦
      hu a ha b hb (Or.inl hp))
    (fun Y hY ↦ setZ_of_window ν hn hcov hP hLf hw hnear hY)
  rw [setZ_univ, setZ_univ] at h
  unfold wrapSets
  exact h

/-- **THE BOUND FOR THE INTEGRALS.** If the sums of the absolute values of the connected
    coefficients of the totals over the sets of at least `n` coordinates through one coordinate
    are at most `εh` in the base and `εf` in the cover, the difference of the logarithms is at
    most `|ιf| εf + 2 |ιh| εh` in absolute value. -/
theorem abs_log_integral_cover_sub_two_mul_log_integral_base_le (ν : Measure E)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) {π : ιf → ιh} {τ : ιf → ιf}
    {σb : ιh → ZMod n} {σ : ιf → ZMod (2 * n)} (hcov : SlabCover n π τ σb σ)
    {supph : Ph → Finset ιh} {suppf : Pf → Finset ιf} {πP : Pf → Ph} {τP : Pf → Pf}
    (hP : PlaqCover π τ supph suppf πP τP) {wh : Ph → (ιh → E) → ℝ}
    {wf : Pf → (ιf → E) → ℝ} (hLh : LocalWeights supph wh) (hLf : LocalWeights suppf wf)
    (hw : ∀ (p : Pf) (U : ιf → E) (V : ιh → E), (∀ i ∈ suppf p, V (π i) = U i) →
      wf p U = wh (πP p) V)
    (hnear : ∀ p, ∀ a ∈ suppf p, ∀ b ∈ suppf p, Near (2 * n) (σ a) (σ b)) {εh εf : ℝ}
    (hh : ∀ b : ιh, ∑ X ∈ (Finset.univ : Finset (Finset ιh)).filter
      (fun X ↦ b ∈ X ∧ n ≤ X.card), |conn (setZ ν supph wh) X| ≤ εh)
    (hf : ∀ b : ιf, ∑ Y ∈ (Finset.univ : Finset (Finset ιf)).filter
      (fun Y ↦ b ∈ Y ∧ n ≤ Y.card), |conn (setZ ν suppf wf) Y| ≤ εf) :
    |Real.log (∫ U, ∏ p, wf p U ∂(Measure.pi fun _ : ιf ↦ ν)) -
        2 * Real.log (∫ V, ∏ q, wh q V ∂(Measure.pi fun _ : ιh ↦ ν))| ≤
      (Fintype.card ιf : ℝ) * εf + 2 * ((Fintype.card ιh : ℝ) * εh) := by
  have hRh : ∀ x x', (∃ q, x ∈ supph q ∧ x' ∈ supph q) → Near n (σb x) (σb x') := by
    rintro x x' ⟨q, hx, hx'⟩
    obtain ⟨p, rfl⟩ := hP.sur q
    rw [hP.supp_proj] at hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
    exact near_proj hcov (hnear p a ha b hb)
  have hRf : ∀ v v', (∃ p, v ∈ suppf p ∧ v' ∈ suppf p) → Near (2 * n) (σ v) (σ v') := by
    rintro v v' ⟨p, hv, hv'⟩
    exact hnear p v hv v' hv'
  have h := abs_log_cover_sub_two_mul_log_base_le hn hcov (setZ ν supph wh) (setZ ν suppf wf)
    hRh hRf (hLh.setZ_pos ν) (hLf.setZ_pos ν) (hLh.setZ_empty ν)
    (fun X₁ X₂ hd hu ↦ hLh.setZ_union_of_unrelated ν hd fun a ha b hb hp ↦
      hu a ha b hb (Or.inl hp))
    (fun Y₁ Y₂ hd hu ↦ hLf.setZ_union_of_unrelated ν hd fun a ha b hb hp ↦
      hu a ha b hb (Or.inl hp))
    (fun Y hY ↦ setZ_of_window ν hn hcov hP hLf hw hnear hY) hh hf
  rw [setZ_univ, setZ_univ] at h
  exact h

end Plaquettes

end

end Aperanton.LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D
