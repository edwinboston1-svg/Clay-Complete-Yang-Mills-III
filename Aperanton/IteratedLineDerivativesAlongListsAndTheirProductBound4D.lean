/-
  Aperanton.IteratedLineDerivativesAlongListsAndTheirProductBound4D
  Iterated line derivatives of smooth complex functions along lists of directions: they do not
  depend on the order of the list, they obey a product bound, and under a linear map that sends
  the directions to multiples of fixed vectors they are multiples of the iterated derivatives
  along those vectors.  Every such derivative of a test of the outside statement of the continuum
  limit along coordinate directions is one of the partial derivatives of that statement.
-/
import Aperanton.TestsCarriedByDistinctPointsAreLimitsOfSumsOfSeparatedTensors4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# Iterated line derivatives along lists, and their product bound

## What it proves
* `itD l h`: the iterated line derivative of `h` along the list `l`, the head applied last.
* `IL1` (`lineDeriv_comm`, `itD_perm`): on smooth functions two line derivatives commute, and
  `itD` does not depend on the order of the list.
* `IL2` (`norm_itD_mul_le`): FROM bounds `A`, `B` at one point for all iterated derivatives of
  `u`, `w` of order at most `k` along the directions of one family: every such derivative of
  `u * w` of order at most `k` is at most `2 ^ k * A * B` at that point.
* `IL3` (`itD_comp_scaled`, `exists_bound_itD`): under a continuous linear map `A` with
  `A (e c) = s c • b c`, the iterated derivative of `h ∘ A` along the `e c` is the product of the
  `s c` times the iterated derivative of `h` along the `b c`; the iterated derivatives of bounded
  order of a smooth function of compact support along a finite family are bounded.
* `IL4` (`partialDeriv_eq_itD`, `exists_index_of_list`): `WilsonOS.partialDeriv α` is `itD` along
  the list of the coordinate directions of `α`, and on smooth tests every `itD` along a list of
  coordinate directions is `WilsonOS.partialDeriv α` for the multi-index `α` of the counts of the
  list.
* `IL5` (`DB`, `DB.mul`, `DB.sub`, `DB.partialDeriv`): the bound of all coordinate derivatives of
  order at most `k` at one point, with the product bound and the passage to
  `WilsonOS.partialDeriv`.

## Its use
The passage from the tests carried by compact sets of configurations of distinct points to all
flat tests of the outside statement: a flat test is multiplied by smooth cutoffs, and the
seminorm of the product is bounded by `IL2` to `IL5`.

## From which hypotheses
The ones each statement names. No object of the lattice theory enters.
-/

namespace Aperanton.OutsideIterated

open Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGrowth
open Aperanton.OutsideDerivatives Aperanton.OutsideDense

noncomputable section

/-! ## Part 1. Iterated line derivatives on a real normed space -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The iterated line derivative along a list of directions; the head of the list is applied
last. -/
def itD (l : List V) (h : V → ℂ) : V → ℂ :=
  l.foldr (fun v g x => lineDeriv ℝ g x v) h

theorem itD_nil (h : V → ℂ) : itD ([] : List V) h = h := rfl

theorem itD_cons (v : V) (l : List V) (h : V → ℂ) :
    itD (v :: l) h = fun x => lineDeriv ℝ (itD l h) x v := rfl

theorem itD_append (l₁ l₂ : List V) (h : V → ℂ) : itD (l₁ ++ l₂) h = itD l₁ (itD l₂ h) := by
  unfold itD
  rw [List.foldr_append]

theorem itD_replicate (k : ℕ) (v : V) (h : V → ℂ) :
    itD (List.replicate k v) h = (fun (g : V → ℂ) x => lineDeriv ℝ g x v)^[k] h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, itD_cons, ih, Function.iterate_succ_apply']

theorem lineDeriv_eq_fderiv_fun {u : V → ℂ} (hu : ContDiff ℝ ∞ u) (v : V) :
    (fun x => lineDeriv ℝ u x v) = fun x => fderiv ℝ u x v := by
  funext x
  exact ((hu.differentiable (by simp)) x).lineDeriv_eq_fderiv

theorem smooth_lineDeriv_gen {u : V → ℂ} (v : V) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => lineDeriv ℝ u x v) := by
  rw [lineDeriv_eq_fderiv_fun hu v]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_itD (l : List V) {h : V → ℂ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (itD l h) := by
  induction l with
  | nil => exact hh
  | cons v l ih => exact smooth_lineDeriv_gen v ih

theorem tsupport_lineDeriv_subset_gen (v : V) {u : V → ℂ} (hu : ContDiff ℝ ∞ u) :
    tsupport (fun x => lineDeriv ℝ u x v) ⊆ tsupport u := by
  rw [lineDeriv_eq_fderiv_fun hu v]
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport u)
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h0
  apply hx
  change fderiv ℝ u x v = 0
  rw [h0]
  rfl

theorem tsupport_itD_subset (l : List V) {h : V → ℂ} (hh : ContDiff ℝ ∞ h) :
    tsupport (itD l h) ⊆ tsupport h := by
  induction l with
  | nil => exact subset_rfl
  | cons v l ih => exact (tsupport_lineDeriv_subset_gen v (contDiff_itD l hh)).trans ih

theorem lineDeriv_add_gen {a b : V → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x v : V) :
    lineDeriv ℝ (a + b) x v = lineDeriv ℝ a x v + lineDeriv ℝ b x v := by
  have ha' : DifferentiableAt ℝ a x := (ha.differentiable (by simp)) x
  have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
  have h := (ha'.hasFDerivAt.add hb'.hasFDerivAt).fderiv
  rw [(ha'.add hb').lineDeriv_eq_fderiv, ha'.lineDeriv_eq_fderiv, hb'.lineDeriv_eq_fderiv]
  exact congrArg (fun L : V →L[ℝ] ℂ => L v) h

theorem lineDeriv_sub_gen {a b : V → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x v : V) :
    lineDeriv ℝ (a - b) x v = lineDeriv ℝ a x v - lineDeriv ℝ b x v := by
  have ha' : DifferentiableAt ℝ a x := (ha.differentiable (by simp)) x
  have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
  have h := (ha'.hasFDerivAt.sub hb'.hasFDerivAt).fderiv
  rw [(ha'.sub hb').lineDeriv_eq_fderiv, ha'.lineDeriv_eq_fderiv, hb'.lineDeriv_eq_fderiv]
  exact congrArg (fun L : V →L[ℝ] ℂ => L v) h

theorem lineDeriv_mul_gen {a b : V → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x v : V) :
    lineDeriv ℝ (a * b) x v = lineDeriv ℝ a x v * b x + a x * lineDeriv ℝ b x v := by
  have ha' : DifferentiableAt ℝ a x := (ha.differentiable (by simp)) x
  have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
  have h := (ha'.hasFDerivAt.mul hb'.hasFDerivAt).fderiv
  rw [(ha'.mul hb').lineDeriv_eq_fderiv, ha'.lineDeriv_eq_fderiv, hb'.lineDeriv_eq_fderiv]
  have h2 := congrArg (fun L : V →L[ℝ] ℂ => L v) h
  refine h2.trans ?_
  change a x * (fderiv ℝ b x) v + b x * (fderiv ℝ a x) v =
    (fderiv ℝ a x) v * b x + a x * (fderiv ℝ b x) v
  ring

theorem lineDeriv_const_mul_gen {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (P : ℂ) (x v : V) :
    lineDeriv ℝ (fun y => P * g y) x v = P * lineDeriv ℝ g x v := by
  have hg' : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
  have h := hg'.hasFDerivAt.const_mul P
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv, hg'.lineDeriv_eq_fderiv]
  rfl

theorem itD_sub (l : List V) {a b : V → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    itD l (a - b) = itD l a - itD l b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [itD_cons, itD_cons, itD_cons, ih]
    funext x
    exact lineDeriv_sub_gen (contDiff_itD l ha) (contDiff_itD l hb) x v

/-- An iterated line derivative of a constant is at most the constant in norm. -/
theorem norm_itD_const_le (l : List V) (c : ℂ) (x : V) : ‖itD l (fun _ : V => c) x‖ ≤ ‖c‖ := by
  have hconst : ∀ l : List V, ∃ c' : ℂ, itD l (fun _ : V => c) = fun _ => c' := by
    intro l
    induction l with
    | nil => exact ⟨c, rfl⟩
    | cons v l ih =>
      obtain ⟨c', hc'⟩ := ih
      refine ⟨0, ?_⟩
      rw [itD_cons, hc']
      funext y
      simp [lineDeriv]
  cases l with
  | nil => exact le_rfl
  | cons v l =>
    obtain ⟨c', hc'⟩ := hconst l
    rw [itD_cons, hc']
    simp [lineDeriv]

/-- **`IL1`.** Two line derivatives of a smooth function commute. -/
theorem lineDeriv_comm {h : V → ℂ} (hh : ContDiff ℝ ∞ h) (a b x : V) :
    lineDeriv ℝ (fun y => lineDeriv ℝ h y a) x b =
      lineDeriv ℝ (fun y => lineDeriv ℝ h y b) x a := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (m := ∞) (by simp)
  have hfdd : DifferentiableAt ℝ (fderiv ℝ h) x := (hfd.differentiable (by simp)) x
  have key : ∀ c d : V, lineDeriv ℝ (fun y => fderiv ℝ h y c) x d =
      fderiv ℝ (fderiv ℝ h) x d c := by
    intro c d
    have h1 : HasFDerivAt (fun y => fderiv ℝ h y c)
        ((ContinuousLinearMap.apply ℝ ℂ c).comp (fderiv ℝ (fderiv ℝ h) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ c).hasFDerivAt.comp x hfdd.hasFDerivAt
    rw [h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv]
    rfl
  rw [lineDeriv_eq_fderiv_fun hh a, lineDeriv_eq_fderiv_fun hh b, key a b, key b a]
  exact ((hh.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq b a

/-- **`IL1`.** The iterated line derivative of a smooth function does not depend on the order of
the list. -/
theorem itD_perm {l₁ l₂ : List V} (hp : l₁.Perm l₂) {h : V → ℂ} (hh : ContDiff ℝ ∞ h) :
    itD l₁ h = itD l₂ h := by
  induction hp with
  | nil => rfl
  | cons a _ ih => rw [itD_cons, itD_cons, ih]
  | swap a b l =>
    simp only [itD_cons]
    funext x
    exact lineDeriv_comm (contDiff_itD l hh) a b x
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The iterated line derivative with the head of the list applied first. -/
def itR (l : List V) (h : V → ℂ) : V → ℂ :=
  l.foldl (fun g v x => lineDeriv ℝ g x v) h

theorem itR_cons (v : V) (l : List V) (h : V → ℂ) :
    itR (v :: l) h = itR l (fun x => lineDeriv ℝ h x v) := rfl

theorem itD_eq_itR_reverse (l : List V) (h : V → ℂ) : itD l h = itR l.reverse h := by
  unfold itD itR
  rw [List.foldl_reverse]

theorem itR_add (l : List V) : ∀ {a b : V → ℂ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    itR l (a + b) = itR l a + itR l b := by
  induction l with
  | nil =>
    intro a b _ _
    rfl
  | cons v l ih =>
    intro a b ha hb
    rw [itR_cons, itR_cons, itR_cons]
    have h0 : (fun x => lineDeriv ℝ (a + b) x v) =
        (fun x => lineDeriv ℝ a x v) + fun x => lineDeriv ℝ b x v := by
      funext x
      exact lineDeriv_add_gen ha hb x v
    rw [h0]
    exact ih (smooth_lineDeriv_gen v ha) (smooth_lineDeriv_gen v hb)

variable {ι : Type*}

/-- The product bound, for the derivative with the head applied first. -/
theorem norm_itR_mul_le (e : ι → V) (x : V) : ∀ (l : List ι) (u w : V → ℂ),
    ContDiff ℝ ∞ u → ContDiff ℝ ∞ w → ∀ A B : ℝ,
    (∀ l' : List ι, l'.length ≤ l.length → ‖itR (l'.map e) u x‖ ≤ A) →
    (∀ l' : List ι, l'.length ≤ l.length → ‖itR (l'.map e) w x‖ ≤ B) →
    ‖itR (l.map e) (u * w) x‖ ≤ 2 ^ l.length * A * B := by
  intro l
  induction l with
  | nil =>
    intro u w _ _ A B hA hB
    have h1 := hA [] le_rfl
    have h2 := hB [] le_rfl
    change ‖u x * w x‖ ≤ 2 ^ 0 * A * B
    rw [norm_mul, pow_zero, one_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  | cons c l ih =>
    intro u w hu hw A B hA hB
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA [] (Nat.zero_le _))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
    have hsplit : (fun y => lineDeriv ℝ (u * w) y (e c)) =
        (fun y => lineDeriv ℝ u y (e c)) * w + u * fun y => lineDeriv ℝ w y (e c) := by
      funext y
      exact lineDeriv_mul_gen hu hw y (e c)
    have hdu := smooth_lineDeriv_gen (e c) hu
    have hdw := smooth_lineDeriv_gen (e c) hw
    rw [List.map_cons, itR_cons, hsplit,
      itR_add _ (a := (fun y => lineDeriv ℝ u y (e c)) * w)
        (b := u * fun y => lineDeriv ℝ w y (e c)) (hdu.mul hw) (hu.mul hdw)]
    have h1 := ih (fun y => lineDeriv ℝ u y (e c)) w hdu hw A B
      (fun l' hl' => by
        have h := hA (c :: l') (by simpa using hl')
        rwa [List.map_cons, itR_cons] at h)
      (fun l' hl' => hB l' (hl'.trans (by simp)))
    have h2 := ih u (fun y => lineDeriv ℝ w y (e c)) hu hdw A B
      (fun l' hl' => hA l' (hl'.trans (by simp)))
      (fun l' hl' => by
        have h := hB (c :: l') (by simpa using hl')
        rwa [List.map_cons, itR_cons] at h)
    refine (norm_add_le _ _).trans ?_
    have h3 : (2 : ℝ) ^ (c :: l).length * A * B =
        2 ^ l.length * A * B + 2 ^ l.length * A * B := by
      rw [List.length_cons, pow_succ]
      ring
    rw [h3]
    exact add_le_add h1 h2

/-- **`IL2`.** The product bound. -/
theorem norm_itD_mul_le (e : ι → V) {u w : V → ℂ} (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) {x : V} {k : ℕ} {A B : ℝ}
    (hA : ∀ l : List ι, l.length ≤ k → ‖itD (l.map e) u x‖ ≤ A)
    (hB : ∀ l : List ι, l.length ≤ k → ‖itD (l.map e) w x‖ ≤ B)
    (l : List ι) (hl : l.length ≤ k) : ‖itD (l.map e) (u * w) x‖ ≤ 2 ^ k * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA [] (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
  have conv : ∀ (l' : List ι) (g : V → ℂ), itR (l'.map e) g = itD (l'.reverse.map e) g := by
    intro l' g
    rw [itD_eq_itR_reverse, List.map_reverse, List.reverse_reverse]
  have h := norm_itR_mul_le e x l.reverse u w hu hw A B
    (fun l' hl' => by
      rw [conv]
      exact hA _ (by
        rw [List.length_reverse]
        exact hl'.trans (by rw [List.length_reverse]; exact hl)))
    (fun l' hl' => by
      rw [conv]
      exact hB _ (by
        rw [List.length_reverse]
        exact hl'.trans (by rw [List.length_reverse]; exact hl)))
  rw [conv, List.reverse_reverse, List.length_reverse] at h
  refine h.trans ?_
  have hpow : (2 : ℝ) ^ l.length ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hA0) hB0

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem lineDeriv_comp_linear (A : V →L[ℝ] W) (h : W → ℂ) (x v : V) :
    lineDeriv ℝ (fun y => h (A y)) x v = lineDeriv ℝ h (A x) (A v) := by
  unfold lineDeriv
  congr 1
  funext t
  change h (A (x + t • v)) = h (A x + t • A v)
  rw [map_add, map_smul]

/-- **`IL3`.** Under a continuous linear map that sends the directions `e c` to the multiples
`s c • b c`, the iterated derivative of `h ∘ A` along the `e c` is the product of the `s c` times
the iterated derivative of `h` along the `b c`. -/
theorem itD_comp_scaled (A : V →L[ℝ] W) (e : ι → V) (s : ι → ℝ) (b : ι → W)
    (hA : ∀ c, A (e c) = s c • b c) {h : W → ℂ} (hh : ContDiff ℝ ∞ h) (l : List ι) :
    itD (l.map e) (fun y => h (A y)) =
      fun y => (((l.map s).prod : ℝ) : ℂ) * itD (l.map b) h (A y) := by
  induction l with
  | nil =>
    funext y
    simp [itD_nil]
  | cons c l ih =>
    rw [List.map_cons, itD_cons, ih]
    funext y
    have hG : ContDiff ℝ ∞ fun z : V => itD (l.map b) h (A z) :=
      (contDiff_itD (l.map b) hh).comp A.contDiff
    rw [lineDeriv_const_mul_gen hG, lineDeriv_comp_linear A (itD (l.map b) h) y (e c), hA c,
      lineDeriv_smul, List.map_cons, List.prod_cons, List.map_cons, itD_cons, Complex.real_smul]
    push_cast
    ring

/-- **`IL3`.** The iterated derivatives of order at most `k` of a smooth function of compact
support along a finite family of directions are bounded. -/
theorem exists_bound_itD [Finite ι] (b : ι → W) {h : W → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List ι, l.length ≤ k → ∀ z, ‖itD (l.map b) h z‖ ≤ B := by
  have hfin := List.finite_length_le ι k
  have hb : ∀ l : List ι, ∃ C : ℝ, ∀ z, ‖itD (l.map b) h z‖ ≤ C := by
    intro l
    have hcont := (contDiff_itD (l.map b) hh).continuous
    have hcs : IsCompact (tsupport (itD (l.map b) h)) :=
      IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport _) (tsupport_itD_subset _ hh)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun z => ?_⟩
    by_cases hz : z ∈ tsupport (itD (l.map b) h)
    · exact (hC z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  choose C hC using hb
  refine ⟨∑ l ∈ hfin.toFinset, max (C l) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _,
    fun l hl z => ?_⟩
  exact (hC l z).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun l => max (C l) 0) (fun _ _ => le_max_right _ _)
      (hfin.mem_toFinset.mpr hl)))

end Generic

/-! ## Part 2. The partial derivatives of the outside statement -/

variable {n : ℕ}

/-- The unit vector of the coordinate `c.2` of the point `c.1`. -/
def ev (c : Fin n × Fin 4) : WilsonOS.Config n := Pi.single c.1 (Pi.single c.2 1)

/-- The list of the coordinates of a multi-index, in the order of `WilsonOS.partialDeriv`. -/
def canonIdx (α : WilsonOS.Index n) : List (Fin n × Fin 4) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange 4).flatMap fun μ => List.replicate (α i μ) (i, μ)

theorem foldr_itD {β : Type} (L : List β) (blk : β → List (WilsonOS.Config n))
    (op : β → WilsonOS.Test n → WilsonOS.Test n) (hop : ∀ b g, op b g = itD (blk b) g)
    (f : WilsonOS.Test n) : L.foldr op f = itD (L.flatMap blk) f := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [List.foldr_cons, ih, hop, List.flatMap_cons, itD_append]

/-- **`IL4`.** The partial derivative of the outside statement is the iterated line derivative
along the list of the coordinate directions of the multi-index. -/
theorem partialDeriv_eq_itD (α : WilsonOS.Index n) (f : WilsonOS.Test n) :
    WilsonOS.partialDeriv α f = itD ((canonIdx α).map ev) f := by
  have hlist : (canonIdx α).map ev = (List.finRange n).flatMap fun i =>
      (List.finRange 4).flatMap fun μ => List.replicate (α i μ) (ev (i, μ)) := by
    unfold canonIdx
    simp only [List.map_flatMap, List.map_replicate]
  rw [hlist]
  unfold WilsonOS.partialDeriv
  exact foldr_itD _ (fun i => (List.finRange 4).flatMap fun μ =>
      List.replicate (α i μ) (ev (i, μ))) _
    (fun i h => foldr_itD _ (fun μ => List.replicate (α i μ) (ev (i, μ))) _
      (fun μ g => (itD_replicate (α i μ) (ev (i, μ)) g).symm) h) f

theorem count_canonIdx (α : WilsonOS.Index n) (c : Fin n × Fin 4) :
    (canonIdx α).count c = α c.1 c.2 := by
  obtain ⟨c₁, c₂⟩ := c
  have hinner : ∀ i : Fin n, List.count (c₁, c₂)
      ((List.finRange 4).flatMap fun μ => List.replicate (α i μ) (i, μ)) =
      if i = c₁ then α i c₂ else 0 := by
    intro i
    rw [List.count_flatMap, ← Fin.sum_univ_def]
    by_cases hi : i = c₁
    · simp [hi, List.count_replicate]
    · simp [hi, List.count_replicate]
  unfold canonIdx
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  simp only [Function.comp_apply, hinner]
  simp

theorem length_canonIdx (α : WilsonOS.Index n) :
    (canonIdx α).length = ∑ i, ∑ μ, α i μ := by
  unfold canonIdx
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun μ _ => ?_
  exact List.length_replicate

/-- **`IL4`.** On smooth tests every iterated line derivative along a list of coordinate
directions is a partial derivative of the outside statement, of the order of the length of the
list. -/
theorem exists_index_of_list (l : List (Fin n × Fin 4)) :
    ∃ α : WilsonOS.Index n, (∑ i, ∑ μ, α i μ) = l.length ∧
      ∀ h : WilsonOS.Test n, ContDiff ℝ ∞ h →
        itD (l.map ev) h = WilsonOS.partialDeriv α h := by
  classical
  have hp : (canonIdx fun i μ => l.count (i, μ)).Perm l :=
    List.perm_iff_count.mpr fun c => count_canonIdx _ c
  refine ⟨fun i μ => l.count (i, μ), ?_, fun h hh => ?_⟩
  · rw [← length_canonIdx, hp.length_eq]
  · rw [partialDeriv_eq_itD]
    exact (itD_perm (hp.map ev) hh).symm

/-- Every coordinate derivative of `h` of order at most `k` is at most `A` at `x`. -/
def DB (k : ℕ) (h : WilsonOS.Test n) (x : WilsonOS.Config n) (A : ℝ) : Prop :=
  ∀ l : List (Fin n × Fin 4), l.length ≤ k → ‖itD (l.map ev) h x‖ ≤ A

theorem DB.nonneg {k : ℕ} {h : WilsonOS.Test n} {x : WilsonOS.Config n} {A : ℝ}
    (hA : DB k h x A) : 0 ≤ A :=
  (norm_nonneg _).trans (hA [] (Nat.zero_le _))

theorem DB.mono {k : ℕ} {h : WilsonOS.Test n} {x : WilsonOS.Config n} {A A' : ℝ}
    (hA : DB k h x A) (hAA : A ≤ A') : DB k h x A' := fun l hl => (hA l hl).trans hAA

/-- **`IL5`.** The product bound. -/
theorem DB.mul {k : ℕ} {u w : WilsonOS.Test n} {x : WilsonOS.Config n} {A B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hA : DB k u x A) (hB : DB k w x B) :
    DB k (u * w) x (2 ^ k * A * B) :=
  fun l hl => norm_itD_mul_le ev hu hw hA hB l hl

/-- **`IL5`.** The bound of a difference. -/
theorem DB.sub {k : ℕ} {u w : WilsonOS.Test n} {x : WilsonOS.Config n} {A B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hA : DB k u x A) (hB : DB k w x B) :
    DB k (u - w) x (A + B) := by
  intro l hl
  rw [itD_sub _ hu hw, Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hA l hl) (hB l hl))

/-- **`IL5`.** The bound of a constant. -/
theorem DB.const (k : ℕ) (c : ℂ) (x : WilsonOS.Config n) :
    DB k (fun _ : WilsonOS.Config n => c) x ‖c‖ :=
  fun _ _ => norm_itD_const_le _ c x

/-- **`IL5`.** A bound of all coordinate derivatives of order at most `k` bounds the partial
derivatives of the outside statement of order at most `k`. -/
theorem DB.partialDeriv {k : ℕ} {h : WilsonOS.Test n} {x : WilsonOS.Config n} {A : ℝ}
    (hA : DB k h x A) (α : WilsonOS.Index n) (hα : (∑ i, ∑ μ, α i μ) ≤ k) :
    ‖WilsonOS.partialDeriv α h x‖ ≤ A := by
  rw [partialDeriv_eq_itD]
  exact hA (canonIdx α) (by rw [length_canonIdx]; exact hα)

end

end Aperanton.OutsideIterated
