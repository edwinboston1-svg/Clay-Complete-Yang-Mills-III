/-
  Aperanton/SlabPolynomialCluster4D.lean -- THE SLAB POLYNOMIAL AS A FUNCTION OF THE CONFIGURATION,
  ITS MIRROR AND ITS TIME SHIFT; THE VARIANCE CLUSTER INEQUALITY READ ON FUNCTIONS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 54 (staked at b8f1c0a712, before any code and before any run).  The lattice half of (T),
  fifth module.

  `WordVarianceCluster4D` and `ColdCubeVarianceRate4D` state the cluster inequality on WORDS: the
  Wilson expectations of the monomials `plaqMono (wordIdx word)`.  The forms of a lattice family
  are expectations of products of FUNCTIONS of the configuration, a function read after the site
  reflection and a function read after a time shift.  This module is the dictionary.

  WHAT IS PROVED.  For weights `x` on the plaquettes of `cons4 L Ms`: `stepProd x t st` is the
  product of the weights of the step `st` at the time `t` (the slice `t` and the layer `t`),
  `wordProd x t word` the product of a word placed at `t`, by recursion.
   SP1.  `prod_wordIdx`: for `word.length ≤ L`, `∏ p, x p ^ wordIdx word p = wordProd x 0 word`.
   SP2.  `wordProd_append`, `wordProd_replicate_zero`.
   SP3.  `wordProd_shift`: `wordProd (x ∘ shift0PlaqEquiv j) t word = wordProd x (t + j) word`.
   SP4.  `wordProd_reflSlab`: `wordProd (x ∘ reflPlaq0) t (slabWord l o) =
         wordProd x (-(t + l.length)) (slabWord (reflSlab l o).2 (reflSlab l o).1)`.
   SP5.  `wordProd_const_slabWord`: the constant weight `β (2d + 1)` on a slab gives `slabC`.
   SP6.  `slabMono_reflLinkConfig0` (M1 of 54.1), `plaqMono_pairWord` (M2), `plaqMono_meanWord`.
   SP7.  `pairE_eq_expect`, `meanE_eq_expect`: with `slabPoly sl a = ∑ a_i · slabMono (sl i)`,
         `pairE x y = E[slabPoly (θU) · slabPoly (shift0Conf (x + 1) U)]`, `meanE s = E[slabPoly]`.
   SP8.  `abs_slabPoly_le`: at `β ≥ 0`, `|slabPoly sl a U| ≤ ∑ |a_i| slabC_i`.
   SP9.  `wilson_slabPoly_variance_cluster`: WV5 read on the function.
   SP10. `coldCube_slabPoly_variance_cluster`: CR4 read on the function.

  WHAT IS NOT PROVED.  That the polynomial of a chain of the cube field is a slab polynomial (the
  next module).  `MeshContraction`.  (UNB), (V), `hoffB`, `hrot`, `hUrsell4_lb`.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdCubeVarianceRate4D
import Aperanton.ClaySpecCellReflection4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.SlabPolynomialCluster4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.ColdCubeVarianceRate4D

noncomputable section

/-! ## Part 1. Lists -/

section Lists

variable {α : Type*} [Zero α]

lemma getD_replicate_zero (n k : ℕ) : (List.replicate n (0 : α)).getD k 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq]

lemma getD_replicate_append_cons_self (n : ℕ) (st : α) (word : List α) :
    (List.replicate n (0 : α) ++ st :: word).getD n 0 = st := by
  rw [List.getD_append_right _ _ _ _ (le_of_eq List.length_replicate), List.length_replicate,
    Nat.sub_self, List.getD_cons_zero]

lemma getD_replicate_succ_append_self (n : ℕ) (word : List α) :
    (List.replicate (n + 1) (0 : α) ++ word).getD n 0 = 0 := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega), getD_replicate_zero]

lemma getD_replicate_append_cons_ne (n : ℕ) (st : α) (word : List α) {k : ℕ} (hk : k ≠ n) :
    (List.replicate n (0 : α) ++ st :: word).getD k 0 =
      (List.replicate (n + 1) (0 : α) ++ word).getD k 0 := by
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact h),
      List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega), getD_replicate_zero,
      getD_replicate_zero]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
      List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
      List.length_replicate, List.length_replicate]
    obtain ⟨m, hm⟩ : ∃ m, k - n = m + 1 := ⟨k - n - 1, by omega⟩
    rw [hm, List.getD_cons_succ]
    congr 1
    omega

end Lists

/-! ## Part 2. The plaquettes of a time: the shift and the reflection on the indices -/

section Index

variable {L : ℕ} {Ms : Fin 3 → ℕ}

lemma shift0PlaqEquiv_inl (j : ℤ) (t : ZMod L) (e : Link3D Ms) :
    shift0PlaqEquiv j (plaqSplitEquiv L Ms (Sum.inl (t, e))) =
      plaqSplitEquiv L Ms (Sum.inl (t + (j : ZMod L), e)) := by
  rcases e with ⟨x, a⟩
  exact Prod.ext (shift0Site_consSite4D j t x) rfl

lemma shift0PlaqEquiv_inr (j : ℤ) (t : ZMod L) (q : Plaquette3D Ms) :
    shift0PlaqEquiv j (plaqSplitEquiv L Ms (Sum.inr (t, q))) =
      plaqSplitEquiv L Ms (Sum.inr (t + (j : ZMod L), q)) := by
  rcases q with ⟨x, ab⟩
  exact Prod.ext (shift0Site_consSite4D j t x) rfl

lemma update_consSite4D_neg (t : ZMod L) (x : Site3D Ms) :
    Function.update (consSite4D t x) 0 (-(consSite4D t x) 0 - 1) = consSite4D (-t - 1) x := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · simp only [Function.update_self]
    rfl
  · have h : Function.update (consSite4D t x) 0 (-(consSite4D t x) 0 - 1) (Fin.succ a) =
        consSite4D t x (Fin.succ a) := Function.update_of_ne (Fin.succ_ne_zero a) _ _
    rw [h]
    rfl

/-- The site reflection sends the layer `t` to the layer `-t - 1`. -/
lemma reflPlaq0_inl (t : ZMod L) (e : Link3D Ms) :
    reflPlaq0 (plaqSplitEquiv L Ms (Sum.inl (t, e))) =
      plaqSplitEquiv L Ms (Sum.inl (-t - 1, e)) := by
  rcases e with ⟨x, a⟩
  rw [plaqSplitEquiv_inl, plaqSplitEquiv_inl]
  simp only [reflPlaq0_apply, ↓reduceIte]
  exact Prod.ext (update_consSite4D_neg t x) rfl

/-- The site reflection sends the slice `t` to the slice `-t`. -/
lemma reflPlaq0_inr (t : ZMod L) (q : Plaquette3D Ms) :
    reflPlaq0 (plaqSplitEquiv L Ms (Sum.inr (t, q))) =
      plaqSplitEquiv L Ms (Sum.inr (-t, q)) := by
  rcases q with ⟨x, ab⟩
  rw [plaqSplitEquiv_inr, plaqSplitEquiv_inr]
  have hne : (Fin.succ ab.1.1 : Fin 4) ≠ 0 := Fin.succ_ne_zero _
  simp only [reflPlaq0_apply, hne, ↓reduceIte]
  exact Prod.ext (reflSite0_consSite4D t x) rfl

lemma reflPlaq0_reflPlaq0 {N : Fin 4 → ℕ} (p : Plaquette4D N) : reflPlaq0 (reflPlaq0 p) = p :=
  reflPlaq0.left_inv p

lemma shift0Site_shift0Site {N : Fin 4 → ℕ} (a b : ℤ) (x : Site4D N) :
    shift0Site b (shift0Site a x) = shift0Site (a + b) x := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [shift0Site, Function.update_self, Int.cast_add]
    ring
  · simp only [shift0Site, Function.update_of_ne hμ]

lemma shift0Conf_shift0Conf {N : Fin 4 → ℕ} {G : Type*} (a b : ℤ) (U : Link4D N → G) :
    shift0Conf a (shift0Conf b U) = shift0Conf (a + b) U := by
  funext e
  show U (shift0Site b (shift0Site a e.1), e.2) = U (shift0Site (a + b) e.1, e.2)
  rw [shift0Site_shift0Site]

lemma shift0Conf_zero {N : Fin 4 → ℕ} {G : Type*} (U : Link4D N → G) : shift0Conf 0 U = U := by
  funext e
  show U (shift0Site 0 e.1, e.2) = U e
  have h : shift0Site (0 : ℤ) e.1 = e.1 := by
    funext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [shift0Site, Function.update_self, Int.cast_zero, add_zero]
    · simp only [shift0Site, Function.update_of_ne hμ]
  rw [h]

end Index

/-! ## Part 3. The product of a word placed on the time circle -/

section Products

variable {L : ℕ} {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The product of the weights of the slice `t` with the exponents `sp`. -/
def sliceProd (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) (sp : Plaquette3D Ms → ℕ) : ℝ :=
  ∏ q : Plaquette3D Ms, x (plaqSplitEquiv L Ms (Sum.inr (t, q))) ^ sp q

/-- The product of the weights of the layer `t` with the exponents `tl`. -/
def layerProd (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) (tl : Link3D Ms → ℕ) : ℝ :=
  ∏ e : Link3D Ms, x (plaqSplitEquiv L Ms (Sum.inl (t, e))) ^ tl e

/-- The product of the weights of a step at the time `t`: its slice and its layer. -/
def stepProd (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) (st : Step Ms) : ℝ :=
  sliceProd x t st.1 * layerProd x t st.2

/-- The product of a word placed at the time `t`: its `k`-th step at the time `t + k`. -/
def wordProd (x : Plaquette4D (cons4 L Ms) → ℝ) : ZMod L → List (Step Ms) → ℝ
  | _, [] => 1
  | t, st :: word => stepProd x t st * wordProd x (t + 1) word

lemma wordProd_nil (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) :
    wordProd x t ([] : List (Step Ms)) = 1 := rfl

lemma wordProd_cons (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) (st : Step Ms)
    (word : List (Step Ms)) :
    wordProd x t (st :: word) = stepProd x t st * wordProd x (t + 1) word := rfl

lemma sliceProd_zero (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) :
    sliceProd x t (0 : Plaquette3D Ms → ℕ) = 1 :=
  Finset.prod_eq_one fun _ _ ↦ pow_zero _

lemma layerProd_zero (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) :
    layerProd x t (0 : Link3D Ms → ℕ) = 1 :=
  Finset.prod_eq_one fun _ _ ↦ pow_zero _

lemma stepProd_zero (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) :
    stepProd x t (0 : Step Ms) = 1 := by
  show sliceProd x t (0 : Plaquette3D Ms → ℕ) * layerProd x t (0 : Link3D Ms → ℕ) = 1
  rw [sliceProd_zero, layerProd_zero, one_mul]

/-- **SP2.** A word after a word. -/
theorem wordProd_append (x : Plaquette4D (cons4 L Ms) → ℝ) (A B : List (Step Ms)) :
    ∀ t : ZMod L,
      wordProd x t (A ++ B) = wordProd x t A * wordProd x (t + (A.length : ZMod L)) B := by
  induction A with
  | nil =>
    intro t
    rw [List.nil_append, wordProd_nil, one_mul, List.length_nil, Nat.cast_zero, add_zero]
  | cons st A ih =>
    intro t
    have e : t + 1 + (A.length : ZMod L) = t + (((st :: A).length : ℕ) : ZMod L) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [List.cons_append, wordProd_cons, wordProd_cons, ih (t + 1), e, mul_assoc]

/-- **SP2.** Empty steps give `1`. -/
theorem wordProd_replicate_zero (x : Plaquette4D (cons4 L Ms) → ℝ) (n : ℕ) :
    ∀ t : ZMod L, wordProd x t (List.replicate n (0 : Step Ms)) = 1 := by
  induction n with
  | zero =>
    intro t
    rfl
  | succ n ih =>
    intro t
    rw [List.replicate_succ, wordProd_cons, stepProd_zero, ih, one_mul]

/-- The product over the plaquettes with the exponents of a word, time by time. -/
lemma prod_wordIdx_eq_prod_step [NeZero L] (x : Plaquette4D (cons4 L Ms) → ℝ)
    (word : List (Step Ms)) :
    ∏ p : Plaquette4D (cons4 L Ms), x p ^ wordIdx word p =
      ∏ t : ZMod L, stepProd x t (word.getD (ZMod.val t) 0) := by
  rw [← (plaqSplitEquiv L Ms).prod_comp, Fintype.prod_sum_type, mul_comm, Fintype.prod_prod_type,
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  unfold stepProd sliceProd layerProd
  congr 1
  · exact Finset.prod_congr rfl fun q _ ↦ by rw [wordIdx_inr]
  · exact Finset.prod_congr rfl fun e _ ↦ by rw [wordIdx_inl]

/-- The product of the steps over the time circle is the product of the word by recursion, for a
word that does not wrap. -/
lemma prod_step_getD [NeZero L] (x : Plaquette4D (cons4 L Ms) → ℝ) (word : List (Step Ms)) :
    ∀ n : ℕ, n + word.length ≤ L →
      ∏ t : ZMod L,
          stepProd x t ((List.replicate n (0 : Step Ms) ++ word).getD (ZMod.val t) 0) =
        wordProd x (n : ZMod L) word := by
  induction word with
  | nil =>
    intro n _
    rw [List.append_nil, wordProd_nil]
    refine Finset.prod_eq_one fun t _ ↦ ?_
    rw [getD_replicate_zero, stepProd_zero]
  | cons st word ih =>
    intro n hn
    rw [List.length_cons] at hn
    have hnL : n < L := by omega
    have hih := ih (n + 1) (by omega)
    have hv : ZMod.val (n : ZMod L) = n := ZMod.val_cast_of_lt hnL
    have hpt : ∀ t : ZMod L,
        stepProd x t ((List.replicate n (0 : Step Ms) ++ st :: word).getD (ZMod.val t) 0) =
          (if t = (n : ZMod L) then stepProd x (n : ZMod L) st else 1) *
            stepProd x t
              ((List.replicate (n + 1) (0 : Step Ms) ++ word).getD (ZMod.val t) 0) := by
      intro t
      by_cases ht : t = (n : ZMod L)
      · rw [ite_eq_left ht, ht, hv, getD_replicate_append_cons_self,
          getD_replicate_succ_append_self, stepProd_zero, mul_one]
      · have hne : ZMod.val t ≠ n := fun h ↦ ht (by rw [← h, ZMod.natCast_zmod_val])
        rw [ite_eq_right ht, one_mul, getD_replicate_append_cons_ne n st word hne]
    have hite : ∏ t : ZMod L, (if t = (n : ZMod L) then stepProd x (n : ZMod L) st else 1) =
        stepProd x (n : ZMod L) st := by
      simp
    rw [Finset.prod_congr rfl fun t _ ↦ hpt t, Finset.prod_mul_distrib, hite, hih, wordProd_cons,
      Nat.cast_add_one]

/-- **SP1.** The product over the plaquettes with the exponents of a word that does not wrap is
the product of the word placed at the time `0`. -/
theorem prod_wordIdx [NeZero L] (x : Plaquette4D (cons4 L Ms) → ℝ) (word : List (Step Ms))
    (hlen : word.length ≤ L) :
    ∏ p : Plaquette4D (cons4 L Ms), x p ^ wordIdx word p = wordProd x 0 word := by
  rw [prod_wordIdx_eq_prod_step]
  have h := prod_step_getD x word 0 (by omega)
  rw [List.replicate_zero, List.nil_append, Nat.cast_zero] at h
  exact h

/-! ### The shift -/

lemma sliceProd_shift (x : Plaquette4D (cons4 L Ms) → ℝ) (j : ℤ) (t : ZMod L)
    (sp : Plaquette3D Ms → ℕ) :
    sliceProd (fun z ↦ x (shift0PlaqEquiv j z)) t sp = sliceProd x (t + (j : ZMod L)) sp := by
  unfold sliceProd
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  simp only [shift0PlaqEquiv_inr]

lemma layerProd_shift (x : Plaquette4D (cons4 L Ms) → ℝ) (j : ℤ) (t : ZMod L)
    (tl : Link3D Ms → ℕ) :
    layerProd (fun z ↦ x (shift0PlaqEquiv j z)) t tl = layerProd x (t + (j : ZMod L)) tl := by
  unfold layerProd
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [shift0PlaqEquiv_inl]

lemma stepProd_shift (x : Plaquette4D (cons4 L Ms) → ℝ) (j : ℤ) (t : ZMod L) (st : Step Ms) :
    stepProd (fun z ↦ x (shift0PlaqEquiv j z)) t st = stepProd x (t + (j : ZMod L)) st := by
  unfold stepProd
  rw [sliceProd_shift, layerProd_shift]

/-- **SP3.** The weights read after a time shift: the word moves. -/
theorem wordProd_shift (x : Plaquette4D (cons4 L Ms) → ℝ) (j : ℤ) (word : List (Step Ms)) :
    ∀ t : ZMod L,
      wordProd (fun z ↦ x (shift0PlaqEquiv j z)) t word = wordProd x (t + (j : ZMod L)) word := by
  induction word with
  | nil =>
    intro t
    rfl
  | cons st word ih =>
    intro t
    rw [wordProd_cons, wordProd_cons, ih (t + 1), stepProd_shift, add_right_comm]

/-! ### The reflection -/

lemma sliceProd_refl (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L)
    (sp : Plaquette3D Ms → ℕ) :
    sliceProd (fun z ↦ x (reflPlaq0 z)) t sp = sliceProd x (-t) sp := by
  unfold sliceProd
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  simp only [reflPlaq0_inr]

lemma layerProd_refl (x : Plaquette4D (cons4 L Ms) → ℝ) (t : ZMod L) (tl : Link3D Ms → ℕ) :
    layerProd (fun z ↦ x (reflPlaq0 z)) t tl = layerProd x (-t - 1) tl := by
  unfold layerProd
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [reflPlaq0_inl]

/-- The product of a slab after its first slice. -/
def tailProd (x : Plaquette4D (cons4 L Ms) → ℝ) : ZMod L → SlabTail Ms → ℝ
  | _, [] => 1
  | t, p :: l => layerProd x t p.1 * sliceProd x (t + 1) p.2 * tailProd x (t + 1) l

lemma wordProd_slabWord (x : Plaquette4D (cons4 L Ms) → ℝ) (l : SlabTail Ms) :
    ∀ (o : Plaquette3D Ms → ℕ) (t : ZMod L),
      wordProd x t (slabWord l o) = sliceProd x t o * tailProd x t l := by
  induction l with
  | nil =>
    intro o t
    show sliceProd x t o * layerProd x t (0 : Link3D Ms → ℕ) * 1 = sliceProd x t o * 1
    rw [layerProd_zero, mul_one]
  | cons p l ih =>
    intro o t
    show sliceProd x t o * layerProd x t p.1 * wordProd x (t + 1) (slabWord l p.2) =
      sliceProd x t o * (layerProd x t p.1 * sliceProd x (t + 1) p.2 * tailProd x (t + 1) l)
    rw [ih p.2 (t + 1)]
    ring

/-- The mirror of a slab, with an accumulator. -/
lemma mirror_aux (x : Plaquette4D (cons4 L Ms) → ℝ) (l : SlabTail Ms) :
    ∀ (o : Plaquette3D Ms → ℕ) (acc : SlabTail Ms) (t : ZMod L),
      sliceProd x (-(t + (l.length : ZMod L))) (revAux l o acc).1 *
          tailProd x (-(t + (l.length : ZMod L))) (revAux l o acc).2 =
        sliceProd (fun z ↦ x (reflPlaq0 z)) t o * tailProd (fun z ↦ x (reflPlaq0 z)) t l *
          tailProd x (-t) acc := by
  induction l with
  | nil =>
    intro o acc t
    show sliceProd x (-(t + ((0 : ℕ) : ZMod L))) o * tailProd x (-(t + ((0 : ℕ) : ZMod L))) acc =
      sliceProd (fun z ↦ x (reflPlaq0 z)) t o * 1 * tailProd x (-t) acc
    rw [Nat.cast_zero, add_zero, sliceProd_refl, mul_one]
  | cons p l ih =>
    intro o acc t
    have e : -(t + (((p :: l).length : ℕ) : ZMod L)) = -(t + 1 + (l.length : ZMod L)) := by
      rw [List.length_cons]
      push_cast
      ring
    have e1 : -(t + 1) + 1 = -t := by ring
    have e2 : -(t + 1) = -t - 1 := by ring
    show sliceProd x (-(t + (((p :: l).length : ℕ) : ZMod L)))
          (revAux l p.2 ((p.1, o) :: acc)).1 *
        tailProd x (-(t + (((p :: l).length : ℕ) : ZMod L)))
          (revAux l p.2 ((p.1, o) :: acc)).2 =
      sliceProd (fun z ↦ x (reflPlaq0 z)) t o *
          (layerProd (fun z ↦ x (reflPlaq0 z)) t p.1 *
              sliceProd (fun z ↦ x (reflPlaq0 z)) (t + 1) p.2 *
            tailProd (fun z ↦ x (reflPlaq0 z)) (t + 1) l) *
        tailProd x (-t) acc
    rw [e, ih p.2 ((p.1, o) :: acc) (t + 1)]
    show sliceProd (fun z ↦ x (reflPlaq0 z)) (t + 1) p.2 *
          tailProd (fun z ↦ x (reflPlaq0 z)) (t + 1) l *
        (layerProd x (-(t + 1)) p.1 * sliceProd x (-(t + 1) + 1) o *
          tailProd x (-(t + 1) + 1) acc) =
      sliceProd (fun z ↦ x (reflPlaq0 z)) t o *
          (layerProd (fun z ↦ x (reflPlaq0 z)) t p.1 *
              sliceProd (fun z ↦ x (reflPlaq0 z)) (t + 1) p.2 *
            tailProd (fun z ↦ x (reflPlaq0 z)) (t + 1) l) *
        tailProd x (-t) acc
    rw [e1, sliceProd_refl x t o, layerProd_refl x t p.1, e2]
    ring

/-- **SP4.** The weights read after the site reflection: the slab is read downwards, from the
mirror of its last slice. -/
theorem wordProd_reflSlab (x : Plaquette4D (cons4 L Ms) → ℝ) (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) (t : ZMod L) :
    wordProd (fun z ↦ x (reflPlaq0 z)) t (slabWord l o) =
      wordProd x (-(t + (l.length : ZMod L))) (slabWord (reflSlab l o).2 (reflSlab l o).1) := by
  rw [wordProd_slabWord, wordProd_slabWord]
  have h := mirror_aux x l o [] t
  rw [show tailProd x (-t) ([] : SlabTail Ms) = 1 from rfl, mul_one] at h
  exact h.symm

/-- **SP5.** The constant weight `β (2d + 1)` on a slab gives its constant. -/
theorem wordProd_const_slabWord (β : ℝ) (d : ℕ) (l : SlabTail Ms) :
    ∀ (o : Plaquette3D Ms → ℕ) (t : ZMod L),
      wordProd (fun _ : Plaquette4D (cons4 L Ms) ↦ β * (2 * (d : ℝ) + 1)) t (slabWord l o) =
        slabC β d l o := by
  induction l with
  | nil =>
    intro o t
    rw [wordProd_slabWord]
    show sliceB β d o * 1 = sliceB β d o
    rw [mul_one]
  | cons p l ih =>
    intro o t
    have h := ih p.2 (t + 1)
    rw [wordProd_slabWord] at h
    rw [wordProd_slabWord]
    show sliceB β d o * (layerB β d p.1 *
        sliceProd (fun _ : Plaquette4D (cons4 L Ms) ↦ β * (2 * (d : ℝ) + 1)) (t + 1) p.2 *
        tailProd (fun _ : Plaquette4D (cons4 L Ms) ↦ β * (2 * (d : ℝ) + 1)) (t + 1) l) =
      sliceB β d o * layerB β d p.1 * slabC β d l p.2
    rw [← h]
    ring

end Products

/-! ## Part 4. The monomials of a configuration -/

section Monomials

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The weights of a configuration: `β · shiftedChar` of the holonomies of the plaquettes. -/
def plaqW {N : Fin 4 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (U : Link4D N → G)
    (p : Plaquette4D N) : ℝ :=
  β * shiftedChar G R (plaquetteHolonomy4D U p)

lemma plaqMono_eq_prod {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (μ : Plaquette4D N → ℕ) (U : Link4D N → G) :
    plaqMono G R β μ U = ∏ p : Plaquette4D N, plaqW G R β U p ^ μ p := rfl

lemma plaqW_shift0Conf {N : Fin 4 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (j : ℤ)
    (U : Link4D N → G) :
    plaqW G R β (shift0Conf j U) = fun z ↦ plaqW G R β U (shift0PlaqEquiv j z) := by
  funext p
  unfold plaqW
  rw [plaquetteHolonomy4D_shift0Conf]

lemma shiftedChar_inv {d : ℕ} (R : ContUnitaryRep G d) (u : G) :
    shiftedChar G R u⁻¹ = shiftedChar G R u := by
  unfold shiftedChar
  rw [charPlaq_inv]

lemma plaqW_reflLinkConfig0 {N : Fin 4 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (U : Link4D N → G) :
    plaqW G R β (reflLinkConfig0 U) = fun z ↦ plaqW G R β U (reflPlaq0 z) := by
  funext p
  unfold plaqW
  have h := Aperanton.ClaySpecCellReflection4D.s_plaquetteHolonomy4D_reflPlaq0 (shiftedChar G R)
    (shiftedChar_conj G R) (shiftedChar_inv G R) U (reflPlaq0 p)
  rw [reflPlaq0_reflPlaq0] at h
  rw [h]

lemma continuous_plaqMono [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (μ : Plaquette4D N → ℕ) : Continuous (plaqMono G R β μ) := by
  unfold plaqMono shiftedChar
  refine continuous_finsetProd _ fun p _ ↦ ?_
  exact (continuous_const.mul ((continuous_const.add (continuous_charPlaq G R)).comp
    (continuous_plaquetteHolonomy4D G p))).pow _

omit [Group G] in
lemma continuous_shift0Conf {N : Fin 4 → ℕ} (j : ℤ) :
    Continuous (shift0Conf j : (Link4D N → G) → (Link4D N → G)) :=
  continuous_pi fun e ↦ continuous_apply (shift0Site j e.1, e.2)

variable {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The monomial of a word that does not wrap is the product of the word placed at `0`. -/
theorem plaqMono_wordIdx_eq_wordProd {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (word : List (Step Ms)) (hlen : word.length ≤ L) (U : Link4D (cons4 L Ms) → G) :
    plaqMono G R β (wordIdx (L := L) word) U = wordProd (plaqW G R β U) 0 word := by
  rw [plaqMono_eq_prod]
  exact prod_wordIdx (plaqW G R β U) word hlen

/-- The monomial of a slab at the position `0`. -/
def slabMono {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (s : SlabTail Ms × (Plaquette3D Ms → ℕ)) (U : Link4D (cons4 L Ms) → G) : ℝ :=
  plaqMono G R β (wordIdx (L := L) (slabWord s.1 s.2)) U

lemma continuous_slabMono [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (s : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    Continuous (slabMono G R β s : (Link4D (cons4 L Ms) → G) → ℝ) :=
  continuous_plaqMono G R β _

/-- **SP6 (M1).** The monomial of a slab after the site reflection is the monomial of the mirror
slab read `l.length` slices below. -/
theorem slabMono_reflLinkConfig0 {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) (hlen : l.length + 1 ≤ L) (U : Link4D (cons4 L Ms) → G) :
    slabMono G R β (l, o) (reflLinkConfig0 U) =
      slabMono G R β ((reflSlab l o).2, (reflSlab l o).1) (shift0Conf (-(l.length : ℤ)) U) := by
  show plaqMono G R β (wordIdx (L := L) (slabWord l o)) (reflLinkConfig0 U) =
    plaqMono G R β (wordIdx (L := L) (slabWord (reflSlab l o).2 (reflSlab l o).1))
      (shift0Conf (-(l.length : ℤ)) U)
  rw [plaqMono_wordIdx_eq_wordProd G R β (slabWord l o) (by rw [slabWord_length]; exact hlen),
    plaqMono_wordIdx_eq_wordProd G R β (slabWord (reflSlab l o).2 (reflSlab l o).1)
      (by rw [slabWord_length, reflSlab_length]; exact hlen),
    plaqW_reflLinkConfig0, plaqW_shift0Conf,
    wordProd_reflSlab (plaqW G R β U) l o 0,
    wordProd_shift (plaqW G R β U) (-(l.length : ℤ)) _ 0]
  congr 1
  push_cast
  ring

/-- **SP6 (M2).** The monomial of the word of a pair: the first slab after the reflection, the
second after the shift. -/
theorem plaqMono_pairWord {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {ι : Type*}
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) {w : ℕ} (hw : ∀ i, (sl i).1.length = w)
    (i j : ι) (x y : ℕ) (hlen : 2 * (w + 1) + x + y ≤ L) (U : Link4D (cons4 L Ms) → G) :
    plaqMono G R β (wordIdx (L := L) (pairWord sl i j x y)) U =
      slabMono G R β (sl i) (reflLinkConfig0 (shift0Conf (w : ℤ) U)) *
        slabMono G R β (sl j) (shift0Conf ((w + 1 + x : ℕ) : ℤ) U) := by
  have hA : slabMono G R β (sl i) (reflLinkConfig0 (shift0Conf (w : ℤ) U)) =
      wordProd (plaqW G R β U) 0
        (slabWord (reflSlab (sl i).1 (sl i).2).2 (reflSlab (sl i).1 (sl i).2).1) := by
    have h := slabMono_reflLinkConfig0 G R β (sl i).1 (sl i).2 (by rw [hw i]; omega)
      (shift0Conf (w : ℤ) U)
    rw [hw i, shift0Conf_shift0Conf, neg_add_cancel, shift0Conf_zero] at h
    have h' : slabMono G R β (sl i) (reflLinkConfig0 (shift0Conf (w : ℤ) U)) =
        slabMono G R β ((reflSlab (sl i).1 (sl i).2).2, (reflSlab (sl i).1 (sl i).2).1) U := h
    exact h'.trans (plaqMono_wordIdx_eq_wordProd G R β
      (slabWord (reflSlab (sl i).1 (sl i).2).2 (reflSlab (sl i).1 (sl i).2).1)
      (by rw [slabWord_length, reflSlab_length, hw i]; omega) U)
  have hB : slabMono G R β (sl j) (shift0Conf ((w + 1 + x : ℕ) : ℤ) U) =
      wordProd (plaqW G R β U) (((w + 1 + x : ℕ) : ℤ) : ZMod L)
        (slabWord (sl j).1 (sl j).2) := by
    unfold slabMono
    rw [plaqMono_wordIdx_eq_wordProd G R β _ (by rw [slabWord_length, hw j]; omega),
      plaqW_shift0Conf, wordProd_shift (plaqW G R β U) _ _ 0, zero_add]
  rw [hA, hB, plaqMono_wordIdx_eq_wordProd G R β _
    (by rw [pairWord_length sl hw]; omega)]
  unfold pairWord
  rw [wordProd_append, wordProd_append, wordProd_append, wordProd_replicate_zero,
    wordProd_replicate_zero, mul_one, mul_one]
  congr 2
  rw [List.length_append, List.length_replicate, slabWord_length, reflSlab_length, hw i]
  push_cast
  ring

/-- **SP6.** Empty steps after a slab do not change its monomial. -/
theorem plaqMono_meanWord {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {ι : Type*}
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) {w : ℕ} (hw : ∀ i, (sl i).1.length = w)
    (i : ι) (s : ℕ) (hlen : w + 1 + s ≤ L) (U : Link4D (cons4 L Ms) → G) :
    plaqMono G R β (wordIdx (L := L) (meanWord sl i s)) U = slabMono G R β (sl i) U := by
  unfold slabMono
  rw [plaqMono_wordIdx_eq_wordProd G R β _ (by rw [meanWord_length sl hw]; exact hlen),
    plaqMono_wordIdx_eq_wordProd G R β _ (by rw [slabWord_length, hw i]; omega)]
  unfold meanWord
  rw [wordProd_append, wordProd_replicate_zero, mul_one]

/-! ## Part 5. The polynomial of a family of slabs -/

/-- **A SLAB POLYNOMIAL**: a finite combination of the monomials of slabs at the position `0`. -/
def slabPoly {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ)
    (U : Link4D (cons4 L Ms) → G) : ℝ :=
  ∑ i, a i * slabMono G R β (sl i) U

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **SP7 (M3).** The reflected pair of the words is the expectation of the polynomial after the
reflection times the polynomial after the shift by `x + 1`. -/
theorem pairE_eq_expect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) {w : ℕ}
    (hw : ∀ i, (sl i).1.length = w) (x y : ℕ) (hL : 2 * (w + 1) + x + y = L) :
    pairE G R β L Ms sl a x y =
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦
        slabPoly G R β sl a (reflLinkConfig0 U) *
          slabPoly G R β sl a (shift0Conf ((x + 1 : ℕ) : ℤ) U)) := by
  have hterm : ∀ i j : ι,
      ymExpect4D G (charPlaq G R) β (cons4 L Ms)
          (plaqMono G R β (wordIdx (L := L) (pairWord sl i j x y))) =
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦
          slabMono G R β (sl i) (reflLinkConfig0 U) *
            slabMono G R β (sl j) (shift0Conf ((x + 1 : ℕ) : ℤ) U)) := by
    intro i j
    have h1 : plaqMono G R β (wordIdx (L := L) (pairWord sl i j x y)) =
        fun U ↦ (fun V : Link4D (cons4 L Ms) → G ↦
          slabMono G R β (sl i) (reflLinkConfig0 V) *
            slabMono G R β (sl j) (shift0Conf ((x + 1 : ℕ) : ℤ) V)) (shift0Conf (w : ℤ) U) := by
      funext U
      rw [plaqMono_pairWord G R β sl hw i j x y (by omega) U]
      show _ = slabMono G R β (sl i) (reflLinkConfig0 (shift0Conf (w : ℤ) U)) *
        slabMono G R β (sl j) (shift0Conf ((x + 1 : ℕ) : ℤ) (shift0Conf (w : ℤ) U))
      have e : ((x + 1 : ℕ) : ℤ) + (w : ℤ) = ((w + 1 + x : ℕ) : ℤ) := by
        push_cast
        ring
      rw [shift0Conf_shift0Conf, e]
    rw [h1]
    exact ymExpect4D_shift0Conf G (charPlaq G R) β (cons4 L Ms) (w : ℤ)
      (fun V : Link4D (cons4 L Ms) → G ↦
        slabMono G R β (sl i) (reflLinkConfig0 V) *
          slabMono G R β (sl j) (shift0Conf ((x + 1 : ℕ) : ℤ) V))
  have hcont : ∀ i j : ι, Continuous (fun U : Link4D (cons4 L Ms) → G ↦
      a i * a j * (slabMono G R β (sl i) (reflLinkConfig0 U) *
        slabMono G R β (sl j) (shift0Conf ((x + 1 : ℕ) : ℤ) U))) := fun i j ↦
    continuous_const.mul (((continuous_slabMono G R β (sl i)).comp
      (continuous_reflLinkConfig0 G)).mul
      ((continuous_slabMono G R β (sl j)).comp (continuous_shift0Conf G _)))
  have hsum : (fun U : Link4D (cons4 L Ms) → G ↦
      slabPoly G R β sl a (reflLinkConfig0 U) *
        slabPoly G R β sl a (shift0Conf ((x + 1 : ℕ) : ℤ) U)) =
      fun U ↦ ∑ i, ∑ j, a i * a j * (slabMono G R β (sl i) (reflLinkConfig0 U) *
        slabMono G R β (sl j) (shift0Conf ((x + 1 : ℕ) : ℤ) U)) := by
    funext U
    unfold slabPoly
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  unfold pairE
  rw [hsum, Aperanton.Peristrophe.ymExpect4D_sum (continuous_charPlaq G R) β Finset.univ _
    (fun i _ ↦ continuous_finsetSum _ fun j _ ↦ hcont i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Aperanton.Peristrophe.ymExpect4D_sum (continuous_charPlaq G R) β Finset.univ _
    (fun j _ ↦ hcont i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ymExpect4D_const_mul, hterm i j]

/-- **SP7.** The mean of the words is the expectation of the polynomial. -/
theorem meanE_eq_expect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) {w : ℕ}
    (hw : ∀ i, (sl i).1.length = w) (s : ℕ) (hlen : w + 1 + s ≤ L) :
    meanE G R β L Ms sl a s =
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) (slabPoly G R β sl a) := by
  have hfun : (slabPoly G R β sl a : (Link4D (cons4 L Ms) → G) → ℝ) =
      fun U ↦ ∑ i, a i * slabMono G R β (sl i) U := rfl
  have hcont : ∀ i : ι, Continuous (fun U : Link4D (cons4 L Ms) → G ↦
      a i * slabMono G R β (sl i) U) := fun i ↦
    continuous_const.mul (continuous_slabMono G R β (sl i))
  unfold meanE
  rw [hfun, Aperanton.Peristrophe.ymExpect4D_sum (continuous_charPlaq G R) β Finset.univ _
    (fun i _ ↦ hcont i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ymExpect4D_const_mul]
  congr 2
  funext U
  exact plaqMono_meanWord G R β sl hw i s hlen U

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The monomial of a slab is between `0` and the constant of the slab. -/
lemma slabMono_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (l : SlabTail Ms)
    (o : Plaquette3D Ms → ℕ) (hlen : l.length + 1 ≤ L) (U : Link4D (cons4 L Ms) → G) :
    0 ≤ slabMono G R β (l, o) U ∧ slabMono G R β (l, o) U ≤ slabC β d l o := by
  have hW0 : ∀ p, 0 ≤ plaqW G R β U p := fun p ↦
    mul_nonneg hβ (le_trans zero_le_one (shiftedChar_bounds G R _).1)
  have hWB : ∀ p, plaqW G R β U p ≤ β * (2 * (d : ℝ) + 1) := fun p ↦
    mul_le_mul_of_nonneg_left (shiftedChar_bounds G R _).2 hβ
  constructor
  · exact Finset.prod_nonneg fun p _ ↦ pow_nonneg (hW0 p) _
  · calc slabMono G R β (l, o) U
        = ∏ p : Plaquette4D (cons4 L Ms), plaqW G R β U p ^ wordIdx (slabWord l o) p := rfl
      _ ≤ ∏ p : Plaquette4D (cons4 L Ms),
            (β * (2 * (d : ℝ) + 1)) ^ wordIdx (slabWord l o) p :=
          prod_le_prod_real Finset.univ _ _ (fun p _ ↦ pow_nonneg (hW0 p) _)
            (fun p _ ↦ pow_le_pow_left₀ (hW0 p) (hWB p) _)
      _ = wordProd (fun _ : Plaquette4D (cons4 L Ms) ↦ β * (2 * (d : ℝ) + 1)) 0
            (slabWord l o) :=
          prod_wordIdx _ _ (by rw [slabWord_length]; exact hlen)
      _ = slabC β d l o := wordProd_const_slabWord β d l o 0

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **SP8.** The sup bound of a slab polynomial. -/
theorem abs_slabPoly_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) {w : ℕ}
    (hw : ∀ i, (sl i).1.length = w) (hlen : w + 1 ≤ L) (U : Link4D (cons4 L Ms) → G) :
    |slabPoly G R β sl a U| ≤ ∑ i, |a i| * slabC β d (sl i).1 (sl i).2 := by
  unfold slabPoly
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hb : 0 ≤ slabMono G R β (sl i) U ∧
      slabMono G R β (sl i) U ≤ slabC β d (sl i).1 (sl i).2 :=
    slabMono_bounds G R hβ (sl i).1 (sl i).2 (by rw [hw i]; exact hlen) U
  rw [abs_mul, abs_of_nonneg hb.1]
  exact mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)

/-! ## Part 6. The cluster inequality on functions -/

/-- **SP9. WV5 ON THE FUNCTION.**  The variance form of the cluster bound for a slab polynomial:
the reflected pair at the shift `g + h + 1` against the pair at the shift `g + 1`. -/
theorem wilson_slabPoly_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    {ι : Type*} [Fintype ι] (sl : ι → SlabTail Ms × (Plaquette3D Ms → ℕ)) (a : ι → ℝ) (w : ℕ)
    (hw : ∀ i, (sl i).1.length = w) (g h g' : ℕ)
    (hL : 2 * (w + 1) + g + h + g' = L) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦
          slabPoly G R β sl a (reflLinkConfig0 U) *
            slabPoly G R β sl a (shift0Conf ((g + h + 1 : ℕ) : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (slabPoly G R β sl a) ^ 2| ≤
      (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((h : ℝ) / (N : ℝ)) *
          (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦
              slabPoly G R β sl a (reflLinkConfig0 U) *
                slabPoly G R β sl a (shift0Conf ((g + 1 : ℕ) : ℤ) U)) -
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (slabPoly G R β sl a) ^ 2) +
        12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 *
          (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) := by
  have h1 := pairE_eq_expect G R β (L := L) sl a hw (g + h) g' (by omega)
  have h2 := pairE_eq_expect G R β (L := L) sl a hw g (g' + h) (by omega)
  have h3 := meanE_eq_expect G R β (L := L) sl a hw (w + 1 + g + h + g') (by omega)
  rw [← h1, ← h2, ← h3]
  exact wilson_slab_variance_cluster G R hβ Ms N L hA sl a w hw g h g' hL hg'

end Monomials

section ColdCube

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **SP10. CR4 ON THE FUNCTION.**  One cold box `N₀`, the torus of side `2^(k+1) N₀`: the pair of
a slab polynomial at the shift `g + h + 1` against the pair at the shift `g + 1`, at the rate of
the cold side. -/
theorem coldCube_slabPoly_variance_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    {ι : Type*} [Fintype ι]
    (sl : ι → SlabTail (fun _ : Fin 3 ↦ 2 * M) × (Plaquette3D (fun _ : Fin 3 ↦ 2 * M) → ℕ))
    (a : ι → ℝ) (w : ℕ) (hw : ∀ i, (sl i).1.length = w) (g h g' : ℕ)
    (hL : 2 * (w + 1) + g + h + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          slabPoly G R β sl a (reflLinkConfig0 U) *
            slabPoly G R β sl a (shift0Conf ((g + h + 1 : ℕ) : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (slabPoly G R β sl a) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
              slabPoly G R β sl a (reflLinkConfig0 U) *
                slabPoly G R β sl a (shift0Conf ((g + 1 : ℕ) : ℤ) U)) -
            ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              (slabPoly G R β sl a) ^ 2) 0 +
        12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have h1 := pairE_eq_expect G R β (L := 2 * M) sl a hw (g + h) g' (by omega)
  have h2 := pairE_eq_expect G R β (L := 2 * M) sl a hw g (g' + h) (by omega)
  have h3 := meanE_eq_expect G R β (L := 2 * M) sl a hw (w + 1 + g + h + g') (by omega)
  rw [← h1, ← h2, ← h3]
  exact coldCube_slab_variance_cluster G R hβ hN₀ hcold k M hM sl a w hw g h g' hL hg'

end ColdCube

end

end Aperanton.SlabPolynomialCluster4D
