/-
  Aperanton/PlaquetteWordTrace4D.lean -- THE WILSON EXPECTATION OF A MONOMIAL OF THE PLAQUETTE
  VARIABLES IS THE LIMIT OF A NORMALISED TRACE OF A PRODUCT OF STEP MATRICES READ OFF A WORD; THE
  PRODUCT SPLITS ALONG THE CONCATENATION OF WORDS AND A RUN OF EMPTY STEPS IS A POWER OF THE GRAM
  MATRIX.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 39 (staked before this module, commit f0aa2063b3).  Seat iii-6f, 2026-11-17.

  A step is a pair `(sp, tl)`: an exponent on every plaquette of space of a slice and on the
  plaquette with a time side over every link of the layer above it.  A word is a list of steps.
    `plaqMono μ U = Π_p (β sc(U_p))^{μ p}`; `plaqMono_zero`, `plaqMono_add` (K-2).
    PW1 `stepMat_zero`: the empty step has the matrix `gramSlice`.
    PW2 `plaqMono_wordIdx`: the monomial of a word, slice by slice and layer by layer.
    PW3 `integral_word_trace`: at every truncation the weighted integral of a word of length `L`
        is `tr ((word.map (stepMat K)).prod)`.
    PW4 `tendsto_word_trace`: its limit is `exp (card · β (d+1)) · ∫ wilson · plaqMono`.
    PW5 `tendsto_word_expect`: divided by `tr (gramSlice ^ L)` it tends to the Wilson expectation.
    PW6 `word_prod_split`: the product of `w₁ ++ empty^a ++ w₂ ++ empty^b` is
        `Π w₁ · gramSlice^a · Π w₂ · gramSlice^b`.

  WHAT THIS IS NOT.  No reflection, no transpose, no sum of words and no cluster bound.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WeightedSliceTrace4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.PlaquetteWordTrace4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D Aperanton.WeightedGramBlocks
open Aperanton.WeightedSliceTrace4D

noncomputable section

/-- A step: the exponents on the plaquettes of space of a slice and on the plaquettes with a time
side of the layer above it. -/
abbrev Step (Ms : Fin 3 → ℕ) : Type := (Plaquette3D Ms → ℕ) × (Link3D Ms → ℕ)

/-- The exponents on the plaquettes of `cons4 L Ms` read off a word: its `k`-th step at the
time `k`; a time beyond the word has no exponent. -/
def wordIdx {L : ℕ} {Ms : Fin 3 → ℕ} (word : List (Step Ms)) (p : Plaquette4D (cons4 L Ms)) : ℕ :=
  Sum.elim (fun te : ZMod L × Link3D Ms ↦ (word.getD (ZMod.val te.1) 0).2 te.2)
    (fun tq : ZMod L × Plaquette3D Ms ↦ (word.getD (ZMod.val tq.1) 0).1 tq.2)
    ((plaqSplitEquiv L Ms).symm p)

lemma wordIdx_inl {L : ℕ} {Ms : Fin 3 → ℕ} (word : List (Step Ms)) (te : ZMod L × Link3D Ms) :
    wordIdx word (plaqSplitEquiv L Ms (Sum.inl te)) = (word.getD (ZMod.val te.1) 0).2 te.2 := by
  unfold wordIdx
  rw [Equiv.symm_apply_apply]
  rfl

lemma wordIdx_inr {L : ℕ} {Ms : Fin 3 → ℕ} (word : List (Step Ms))
    (tq : ZMod L × Plaquette3D Ms) :
    wordIdx word (plaqSplitEquiv L Ms (Sum.inr tq)) = (word.getD (ZMod.val tq.1) 0).1 tq.2 := by
  unfold wordIdx
  rw [Equiv.symm_apply_apply]
  rfl

/-! ## Part 1. Monomials of the plaquette variables -/

section Monomials

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The monomial of the plaquette variables `β sc(U_p)` with the exponents `μ`. -/
def plaqMono {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (μ : Plaquette4D N → ℕ) (U : Link4D N → G) : ℝ :=
  ∏ p : Plaquette4D N, (β * shiftedChar G R (plaquetteHolonomy4D U p)) ^ μ p

/-- **K-2.** No exponent: the constant `1`. -/
theorem plaqMono_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (U : Link4D N → G) : plaqMono G R β (0 : Plaquette4D N → ℕ) U = 1 := by
  unfold plaqMono
  exact Finset.prod_eq_one fun p _ ↦ pow_zero _

/-- **K-2.** The exponents add: the monomials multiply. -/
theorem plaqMono_add {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (μ ν : Plaquette4D N → ℕ) (U : Link4D N → G) :
    plaqMono G R β (μ + ν) U = plaqMono G R β μ U * plaqMono G R β ν U := by
  unfold plaqMono
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ pow_add _ _ _

/-- The function of a slice of a step: the monomial of its plaquettes of space. -/
def stepSlice {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (sp : Plaquette3D Ms → ℕ) (V : Link3D Ms → G) : ℝ :=
  ∏ q : Plaquette3D Ms, (β * shiftedChar G R (plaquetteHolonomy3D V q)) ^ sp q

lemma stepSlice_zero {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) : stepSlice G R β (0 : Plaquette3D Ms → ℕ) = fun _ ↦ 1 := by
  funext V
  unfold stepSlice
  exact Finset.prod_eq_one fun q _ ↦ pow_zero _

lemma shiftedChar_conj {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    shiftedChar G R (h * u * h⁻¹) = shiftedChar G R u := by
  unfold shiftedChar
  rw [charPlaq_conj G R h u]

lemma stepSlice_gauge3D {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (sp : Plaquette3D Ms → ℕ) (g : Site3D Ms → G) (V : Link3D Ms → G) :
    stepSlice G R β sp (gauge3D g V) = stepSlice G R β sp V := by
  unfold stepSlice
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [plaquetteHolonomy3D_gauge3D, shiftedChar_conj]

lemma continuous_stepSlice [IsTopologicalGroup G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (sp : Plaquette3D Ms → ℕ) :
    Continuous (stepSlice G R β sp) := by
  unfold stepSlice shiftedChar
  refine continuous_finsetProd _ fun q _ ↦ ?_
  have hhol : Continuous (fun V : Link3D Ms → G ↦ plaquetteHolonomy3D V q) :=
    (((continuous_apply (q.1, q.2.1.1)).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.1, q.2.1.2))).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.2, q.2.1.1)).inv).mul
      (continuous_apply (q.1, q.2.1.2)).inv
  exact (continuous_const.mul ((continuous_const.add (continuous_charPlaq G R)).comp hhol)).pow _

omit [TopologicalSpace G] in
/-- A plaquette of space of the slice `t` of a configuration is a plaquette of that slice. -/
lemma hol_inr {L : ℕ} {Ms : Fin 3 → ℕ} (U : Link4D (cons4 L Ms) → G) (t : ZMod L)
    (q : Plaquette3D Ms) :
    plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inr (t, q))) =
      plaquetteHolonomy3D (sliceAt t U) q := by
  rcases q with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  rw [plaqSplitEquiv_inr]
  dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D, sliceAt]
  rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ]

/-- **PW2.** The monomial of a word, slice by slice and layer by layer. -/
theorem plaqMono_wordIdx {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (word : List (Step Ms)) (U : Link4D (cons4 L Ms) → G) :
    plaqMono G R β (wordIdx (L := L) word) U =
      (∏ t : ZMod L, stepSlice G R β (word.getD (ZMod.val t) 0).1 (sliceAt t U)) *
        ∏ te : ZMod L × Link3D Ms,
          (β * shiftedChar G R (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) ^
            (word.getD (ZMod.val te.1) 0).2 te.2 := by
  unfold plaqMono
  rw [← (plaqSplitEquiv L Ms).prod_comp, Fintype.prod_sum_type, mul_comm]
  congr 1
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    unfold stepSlice
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [wordIdx_inr, hol_inr]
  · refine Finset.prod_congr rfl fun te _ ↦ ?_
    rw [wordIdx_inl]

end Monomials

/-! ## Part 2. The step matrices of a word, the trace and its limit -/

section Words

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The matrix of a step: the Gram matrix with the function of the slice, times the diagonal
weight of the layer above it. -/
def stepMat (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (K : ℕ) [DecidableEq (SliceMode Ms d K)] (st : Step Ms) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  insGram G Ms R β (K := K) (stepSlice G R β st.1) *
    Matrix.diagonal (layerW (fun e n ↦ (n.descFactorial (st.2 e) : ℝ)))

omit [T2Space G] [SecondCountableTopology G] in
/-- **PW1.** The empty step has the matrix `gramSlice`. -/
theorem stepMat_zero (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] :
    stepMat G Ms R β K (0 : Step Ms) = gramSlice G Ms R β (K := K) := by
  unfold stepMat
  have h1 : (layerW (fun (e : Link3D Ms) (n : ℕ) ↦ (n.descFactorial ((0 : Step Ms).2 e) : ℝ)) :
      SliceMode Ms d K → ℝ) = fun _ ↦ 1 := by
    funext Γ
    unfold layerW
    exact Finset.prod_eq_one fun e _ ↦ by
      show ((Nat.descFactorial _ 0 : ℕ) : ℝ) = 1
      rw [Nat.descFactorial_zero, Nat.cast_one]
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  show insGram G Ms R β (stepSlice G R β (0 : Plaquette3D Ms → ℕ)) = _
  rw [stepSlice_zero, insGram_one]

/-- **PW3.** At every truncation the weighted integral of a word of length `L` is the trace of
the product of its step matrices. -/
theorem integral_word_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    {word : List (Step Ms)} (hlen : word.length = L) :
    (∫ U : Link4D (cons4 L Ms) → G,
        polyBoltzmannW G R β K
          (fun t e n ↦ (n.descFactorial ((word.getD (ZMod.val t) 0).2 e) : ℝ)) U *
          ∏ t : ZMod L, stepSlice G R β (word.getD (ZMod.val t) 0).1 (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms))) =
      ((word.map (stepMat G Ms R β K)).prod).trace := by
  rw [polyW_insertion_trace G R hβ L Ms _
    (fun t ↦ stepSlice G R β (word.getD (ZMod.val t) 0).1)
    (fun t ↦ continuous_stepSlice G R β _) (fun t g V ↦ stepSlice_gauge3D G R β _ g V) 0]
  rw [← chainProd_list (word.map (stepMat G Ms R β K)), List.length_map, hlen]
  congr 1
  refine chainProd_congr L fun j hj ↦ ?_
  have hval : ZMod.val ((0 : ZMod L) + (j : ZMod L)) = j := by
    rw [zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  have hj' : j < word.length := by rw [hlen]; exact hj
  show insGram G Ms R β (K := K)
        (stepSlice G R β (word.getD (ZMod.val ((0 : ZMod L) + (j : ZMod L))) 0).1) *
      Matrix.diagonal (layerW (fun e n ↦
        (n.descFactorial ((word.getD (ZMod.val ((0 : ZMod L) + (j : ZMod L))) 0).2 e) : ℝ))) =
    (word.map (stepMat G Ms R β K)).getD j 1
  rw [hval, List.getD_eq_getElem word 0 hj',
    List.getD_eq_getElem (word.map (stepMat G Ms R β K)) 1 (by rw [List.length_map]; exact hj'),
    List.getElem_map]
  rfl

/-- **PW4.** The trace of the product of the step matrices of a word tends to Wilson's integral
of its monomial, times the constant of the shift. -/
theorem tendsto_word_trace {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [∀ K : ℕ, DecidableEq (SliceMode Ms d K)]
    {word : List (Step Ms)} (hlen : word.length = L) :
    Tendsto (fun K : ℕ ↦ ((word.map (stepMat G Ms R β K)).prod).trace) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
        ∫ U : Link4D (cons4 L Ms) → G,
          wilsonBoltzmann4D (charPlaq G R) β U * plaqMono G R β (wordIdx (L := L) word) U
          ∂(linkHaar4D G (cons4 L Ms)))) := by
  have h8 := tendsto_integral_polyBoltzmannW G R hβ L Ms
    (fun t e ↦ (word.getD (ZMod.val t) 0).2 e)
    (O := fun U ↦ ∏ t : ZMod L, stepSlice G R β (word.getD (ZMod.val t) 0).1 (sliceAt t U))
    (continuous_finsetProd _ fun t _ ↦
      (continuous_stepSlice G R β _).comp (continuous_sliceAt t))
  have h9 := h8.congr fun K ↦ integral_word_trace G R hβ L Ms (K := K) hlen
  have hint : (∫ U : Link4D (cons4 L Ms) → G,
        wilsonBoltzmann4D (charPlaq G R) β U * plaqMono G R β (wordIdx (L := L) word) U
        ∂(linkHaar4D G (cons4 L Ms))) =
      ∫ U : Link4D (cons4 L Ms) → G,
        wilsonBoltzmann4D (charPlaq G R) β U *
          (∏ te : ZMod L × Link3D Ms,
            (β * shiftedChar G R
              (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inl te)))) ^
                (word.getD (ZMod.val te.1) 0).2 te.2) *
          ∏ t : ZMod L, stepSlice G R β (word.getD (ZMod.val t) 0).1 (sliceAt t U)
        ∂(linkHaar4D G (cons4 L Ms)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show wilsonBoltzmann4D (charPlaq G R) β U * plaqMono G R β (wordIdx (L := L) word) U = _
    rw [plaqMono_wordIdx]
    ring
  rw [hint]
  exact h9

/-- **PW5.** Divided by the trace of the power of the Gram matrix, the trace of a word tends to
the Wilson expectation of its monomial. -/
theorem tendsto_word_expect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [∀ K : ℕ, DecidableEq (SliceMode Ms d K)]
    {word : List (Step Ms)} (hlen : word.length = L) :
    Tendsto (fun K : ℕ ↦ ((word.map (stepMat G Ms R β K)).prod).trace /
        ((gramSlice G Ms R β (K := K)) ^ L).trace) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β (cons4 L Ms)
        (plaqMono G R β (wordIdx (L := L) word)))) := by
  have hnum := tendsto_word_trace G R hβ L Ms hlen
  have hden : Tendsto (fun K : ℕ ↦ ((gramSlice G Ms R β (K := K)) ^ L).trace) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) *
        wilsonPartition4D G (charPlaq G R) β (cons4 L Ms))) := by
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    exact (tendsto_polyPartition4D G R hβ (cons4 (m + 1) Ms)).congr fun K ↦
      polyPartition4D_eq_trace_pow G R hβ m Ms
  have hZ : 0 < wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) :=
    wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L Ms)
  have hc : 0 < Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1))) :=
    Real.exp_pos _
  have hdiv := hnum.div hden (mul_pos hc hZ).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at hdiv
  unfold ymExpect4D
  exact hdiv

omit [T2Space G] [SecondCountableTopology G] in
/-- **PW6.** The product of the step matrices splits along the concatenation of words, and a run
of empty steps is a power of the Gram matrix. -/
theorem word_prod_split (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) [DecidableEq (SliceMode Ms d K)] (w₁ w₂ : List (Step Ms)) (a b : ℕ) :
    ((w₁ ++ List.replicate a 0 ++ w₂ ++ List.replicate b 0).map (stepMat G Ms R β K)).prod =
      (w₁.map (stepMat G Ms R β K)).prod * (gramSlice G Ms R β (K := K)) ^ a *
        (w₂.map (stepMat G Ms R β K)).prod * (gramSlice G Ms R β (K := K)) ^ b := by
  simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    stepMat_zero]

end Words

end

#print axioms Aperanton.PlaquetteWordTrace4D.plaqMono_wordIdx
#print axioms Aperanton.PlaquetteWordTrace4D.stepMat_zero
#print axioms Aperanton.PlaquetteWordTrace4D.integral_word_trace
#print axioms Aperanton.PlaquetteWordTrace4D.tendsto_word_trace
#print axioms Aperanton.PlaquetteWordTrace4D.tendsto_word_expect
#print axioms Aperanton.PlaquetteWordTrace4D.word_prod_split

end Aperanton.PlaquetteWordTrace4D
