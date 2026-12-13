/-
  Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
  The box integral under a relabelling of the coordinates and under a splitting of the
  coordinates into two groups; layers of varying dimensions on one flat box, and the marginal
  of the innermost layer as the nested form.
-/
import Aperanton.BoxIterIntegralProductMeasureBridge4D
import Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D

/-!
# The coordinates of one flat box, cut into layers

WHY. The chart box of a region of blocks (the region form of the block step) numbers its
coordinates in an arbitrary order. The theorems on the fading of the exterior are about layers
of coordinates that are integrated one after the other. This module carries a density on one
flat box to the nested form: the coordinates are relabelled so that the layers are consecutive
groups, and the outer layers are integrated out one at a time.

WHAT THE MODULE PROVES.

* `BRS0` (`boxSetOn`, `setIntegral_boxSetOn_reindex`, `setIntegral_boxSetOn_sum`). For finite
  index types: the Lebesgue integral over the box `[a, b]^ι` is carried by a bijection of the
  index types, and over a disjoint union of two index types it is the iterated integral
  (Fubini on the compact product, for a continuous integrand).
* `BRS1` (`boxIterIntegral_reindex`, `boxProbExpect_reindex`, `boxFreeEnergy_reindex`). For a
  bijection `e : Fin D ≃ Fin D'`, `a ≤ b` and continuous functions: the box integral, the box
  mean and the free energy of `x ↦ f (x ∘ e.symm)` on `[a, b]^D` are those of `f` on
  `[a, b]^D'`.
* `BRS2` (`boxIterIntegral_append_split`, `boxIterIntegral_const_mul'`). The box integral over
  `Fin (D₁ + D₂)` is the box integral over the first `D₁` coordinates of the box integral over
  the last `D₂` coordinates (`Fin.append`); a constant factor leaves the box integral.
* `BRS3` (`flatDim`, `flatHead`, `flatTail`, `layeredExteriorV`, `flatLayeredDensity`, their
  continuity). Layers `0, …, n` of dimensions `D 0, …, D n`, the layer `0` outermost: the flat
  box has the dimension `D n + (D (n-1) + (… + D 0))`; `A k y x` couples the layer `k + 1`
  (coordinates `y`) to the layer `k` (coordinates `x`); `B t` is the potential of the exterior
  on the layer `0`. `flatLayeredDensity` is the sum of these terms on the flat box;
  `layeredExteriorV` is the exterior potential seen through the integrated layers.
* `BRS4` (`boxIterIntegral_flatLayered_eq`, `boxProbExpect_flatLayered_head_eq`). THE MARGINAL
  OF THE INNERMOST LAYER. For every continuous weight `h` of the innermost layer, the integral
  over the flat box of `h (head) * exp (-flatLayeredDensity)` is the integral over the
  innermost layer of `h * exp (-layeredExteriorV)`; and the mean over the flat box, under the
  density `A₀ (head) + flatLayeredDensity`, of a function `g` of the innermost layer is its
  mean over the innermost layer under `A₀ + layeredExteriorV`.

THE DOMAIN OF THE THEOREMS. Continuous integrands and densities on boxes with `a ≤ b`
(`a < b` where a logarithm of an integral is taken); every number of layers and every
sequence of dimensions; in the layered density a layer is coupled to the next layer only.
-/

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

namespace Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

noncomputable section

/-! ## Section 0 (`BRS0`). Boxes over finite index types -/

/-- The box `[a, b]^ι` over an index type `ι`. -/
def boxSetOn (ι : Type*) (a b : ℝ) : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc a b

/-- The box of the library over `Fin D` is the box over the index type `Fin D`. -/
theorem boxSet_eq_boxSetOn (D : ℕ) (a b : ℝ) : boxSet D a b = boxSetOn (Fin D) a b := rfl

/-- Mathlib's relabelling of a function by a bijection of the index types, at an image. -/
theorem piCongrLeft_const_apply_apply {ι ι' : Type*} (e : ι ≃ ι') (g : ι → ℝ) (i : ι) :
    (MeasurableEquiv.piCongrLeft (fun _ : ι' ↦ ℝ) e) g (e i) = g i := by
  rw [MeasurableEquiv.coe_piCongrLeft]
  exact Equiv.piCongrLeft_apply_apply (fun _ : ι' ↦ ℝ) e g i

/-- Mathlib's relabelling of a function by a bijection of the index types, at any index. -/
theorem piCongrLeft_const_apply {ι ι' : Type*} (e : ι ≃ ι') (g : ι → ℝ) (j : ι') :
    (MeasurableEquiv.piCongrLeft (fun _ : ι' ↦ ℝ) e) g j = g (e.symm j) := by
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  exact piCongrLeft_const_apply_apply e g i

/-- **`BRS0`, relabelling.** The Lebesgue integral over the box is carried by a bijection of the
    index types. -/
theorem setIntegral_boxSetOn_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (a b : ℝ) (f : (ι' → ℝ) → ℝ) :
    ∫ x in boxSetOn ι a b, f (fun j ↦ x (e.symm j)) = ∫ y in boxSetOn ι' a b, f y := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : ι' ↦ ℝ) e
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f
    (boxSetOn ι' a b)
  have hpre : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι' ↦ ℝ) e)) ⁻¹' boxSetOn ι' a b =
      boxSetOn ι a b := by
    ext x
    simp only [Set.mem_preimage, boxSetOn, Set.mem_univ_pi, piCongrLeft_const_apply]
    constructor
    · intro h i
      have h' := h (e i)
      rwa [e.symm_apply_apply] at h'
    · intro h j
      exact h (e.symm j)
  rw [← h1, hpre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact congrArg f (funext fun j ↦ (piCongrLeft_const_apply e x j).symm)

/-- The inverse of Mathlib's equivalence of functions on a disjoint union with pairs of
    functions is `Sum.elim`. -/
theorem sumPiEquivProdPi_symm_const_apply {ι ι' : Type*} (p : (ι → ℝ) × (ι' → ℝ)) :
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι' ↦ ℝ)).symm p = Sum.elim p.1 p.2 := by
  funext s
  rw [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
  cases s <;> rfl

/-- **`BRS0`, splitting.** Over a disjoint union of two index types the Lebesgue integral of a
    continuous function over the box is the iterated integral. -/
theorem setIntegral_boxSetOn_sum {ι ι' : Type*} [Fintype ι] [Fintype ι'] (a b : ℝ)
    {f : (ι ⊕ ι' → ℝ) → ℝ} (hf : Continuous f) :
    ∫ z in boxSetOn (ι ⊕ ι') a b, f z =
      ∫ x in boxSetOn ι a b, ∫ y in boxSetOn ι' a b, f (Sum.elim x y) := by
  have hmp := (volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι' ↦ ℝ)).symm
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι' ↦ ℝ))
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f
    (boxSetOn (ι ⊕ ι') a b)
  have hpre : (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι' ↦ ℝ)).symm) ⁻¹'
      boxSetOn (ι ⊕ ι') a b = boxSetOn ι a b ×ˢ boxSetOn ι' a b := by
    ext p
    simp only [Set.mem_preimage, sumPiEquivProdPi_symm_const_apply, Set.mem_prod, boxSetOn,
      Set.mem_univ_pi, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  have hK : IsCompact (boxSetOn ι a b ×ˢ boxSetOn ι' a b) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hcont : Continuous fun p : (ι → ℝ) × (ι' → ℝ) ↦ f (Sum.elim p.1 p.2) :=
    hf.comp (continuous_pi fun s ↦ by
      cases s with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr i => exact (continuous_apply i).comp continuous_snd)
  have hInt : IntegrableOn (fun p : (ι → ℝ) × (ι' → ℝ) ↦ f (Sum.elim p.1 p.2))
      (boxSetOn ι a b ×ˢ boxSetOn ι' a b) ((volume : Measure (ι → ℝ)).prod volume) :=
    ContinuousOn.integrableOn_compact hK hcont.continuousOn
  have h2 := setIntegral_prod (μ := (volume : Measure (ι → ℝ)))
    (ν := (volume : Measure (ι' → ℝ))) (fun p ↦ f (Sum.elim p.1 p.2)) hInt
  rw [← h1, hpre]
  simp_rw [sumPiEquivProdPi_symm_const_apply]
  rw [Measure.volume_eq_prod (ι → ℝ) (ι' → ℝ)]
  exact h2

/-! ## Section 1 (`BRS1`, `BRS2`). The box integral of the library -/

/-- **`BRS1` (`boxIterIntegral_reindex`).** THE BOX INTEGRAL UNDER A RELABELLING OF THE
    COORDINATES. -/
theorem boxIterIntegral_reindex {a b : ℝ} (hab : a ≤ b) {D D' : ℕ} (e : Fin D ≃ Fin D')
    {f : (Fin D' → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D a b (fun x ↦ f (fun j ↦ x (e.symm j))) = boxIterIntegral D' a b f := by
  have hcomp : Continuous fun x : Fin D → ℝ ↦ f (fun j ↦ x (e.symm j)) :=
    hf.comp (continuous_pi fun j ↦ continuous_apply (e.symm j))
  rw [boxIterIntegral_eq_setIntegral hab D hcomp, boxIterIntegral_eq_setIntegral hab D' hf]
  exact setIntegral_boxSetOn_reindex e a b f

/-- **`BRS1`, the mean.** The box mean under a relabelling of the coordinates. -/
theorem boxProbExpect_reindex {a b : ℝ} (hab : a ≤ b) {D D' : ℕ} (e : Fin D ≃ Fin D')
    {W φ : (Fin D' → ℝ) → ℝ} (hW : Continuous W) (hφ : Continuous φ) :
    boxProbExpect D a b (fun x ↦ W (fun j ↦ x (e.symm j))) (fun x ↦ φ (fun j ↦ x (e.symm j))) =
      boxProbExpect D' a b W φ := by
  have hE : Continuous fun y : Fin D' → ℝ ↦ Real.exp (-W y) :=
    Real.continuous_exp.comp hW.neg
  have h1 := boxIterIntegral_reindex hab e (f := fun y ↦ φ y * Real.exp (-W y)) (hφ.mul hE)
  have h2 := boxIterIntegral_reindex hab e (f := fun y ↦ Real.exp (-W y)) hE
  exact congrArg₂ (fun u v : ℝ ↦ u / v) h1 h2

/-- **`BRS1`, the free energy.** The free energy under a relabelling of the coordinates. -/
theorem boxFreeEnergy_reindex {a b : ℝ} (hab : a ≤ b) {D D' : ℕ} (e : Fin D ≃ Fin D')
    {W : (Fin D' → ℝ) → ℝ} (hW : Continuous W) :
    boxFreeEnergy D a b (fun x ↦ W (fun j ↦ x (e.symm j))) = boxFreeEnergy D' a b W := by
  have hE : Continuous fun y : Fin D' → ℝ ↦ Real.exp (-W y) :=
    Real.continuous_exp.comp hW.neg
  have h2 := boxIterIntegral_reindex hab e (f := fun y ↦ Real.exp (-W y)) hE
  exact congrArg (fun v : ℝ ↦ -Real.log v) h2

/-- A constant factor leaves the box integral. -/
theorem boxIterIntegral_const_mul' {a b : ℝ} (hab : a ≤ b) (D : ℕ) (c : ℝ)
    {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D a b (fun x ↦ c * f x) = c * boxIterIntegral D a b f := by
  have hc : Continuous fun x : Fin D → ℝ ↦ c * f x := continuous_const.mul hf
  rw [boxIterIntegral_eq_setIntegral hab D hc, boxIterIntegral_eq_setIntegral hab D hf,
    integral_const_mul]

/-- `Sum.elim` read through the equivalence of `Fin D₁ ⊕ Fin D₂` with `Fin (D₁ + D₂)` is
    `Fin.append`. -/
theorem sumElim_finSumFinEquiv_symm {D₁ D₂ : ℕ} (x : Fin D₁ → ℝ) (y : Fin D₂ → ℝ) :
    (fun j : Fin (D₁ + D₂) ↦ Sum.elim x y (finSumFinEquiv.symm j)) = Fin.append x y := by
  funext j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  rw [Equiv.symm_apply_apply]
  cases s with
  | inl i => simp only [Sum.elim_inl, finSumFinEquiv_apply_left, Fin.append_left]
  | inr i => simp only [Sum.elim_inr, finSumFinEquiv_apply_right, Fin.append_right]

/-- `(x, y) ↦ Fin.append x y` is continuous. -/
theorem continuous_append_pair (D₁ D₂ : ℕ) :
    Continuous fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) ↦
      (Fin.append p.1 p.2 : Fin (D₁ + D₂) → ℝ) := by
  refine continuous_pi fun j ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, Fin.append_left]
    exact (continuous_apply i).comp continuous_fst
  | inr i =>
    simp only [finSumFinEquiv_apply_right, Fin.append_right]
    exact (continuous_apply i).comp continuous_snd

/-- **`BRS2` (`boxIterIntegral_append_split`).** THE BOX INTEGRAL OVER TWO GROUPS OF
    COORDINATES IS THE ITERATED BOX INTEGRAL. -/
theorem boxIterIntegral_append_split {a b : ℝ} (hab : a ≤ b) (D₁ D₂ : ℕ)
    {f : (Fin (D₁ + D₂) → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral (D₁ + D₂) a b f =
      boxIterIntegral D₁ a b
        (fun x ↦ boxIterIntegral D₂ a b (fun y ↦ f (Fin.append x y))) := by
  have hjoint : Continuous fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) ↦ f (Fin.append p.1 p.2) :=
    hf.comp (continuous_append_pair D₁ D₂)
  have hinner : ∀ x : Fin D₁ → ℝ, Continuous fun y : Fin D₂ → ℝ ↦ f (Fin.append x y) :=
    fun x ↦ hjoint.comp ((continuous_const (y := x)).prodMk continuous_id)
  have houter : Continuous fun x : Fin D₁ → ℝ ↦
      boxIterIntegral D₂ a b (fun y ↦ f (Fin.append x y)) :=
    continuous_boxIterIntegral_parameter D₂ a b (F := fun x y ↦ f (Fin.append x y)) hjoint
  have h1 := setIntegral_boxSetOn_reindex
    (finSumFinEquiv : Fin D₁ ⊕ Fin D₂ ≃ Fin (D₁ + D₂)) a b f
  have hcs : Continuous fun s : Fin D₁ ⊕ Fin D₂ → ℝ ↦ f (fun j ↦ s (finSumFinEquiv.symm j)) :=
    hf.comp (continuous_pi fun j ↦ continuous_apply (finSumFinEquiv.symm j))
  have h2 := setIntegral_boxSetOn_sum (ι := Fin D₁) (ι' := Fin D₂) a b hcs
  have h3 : (∫ z in boxSet (D₁ + D₂) a b, f z) =
      ∫ x in boxSet D₁ a b, ∫ y in boxSet D₂ a b, f (Fin.append x y) := by
    have h := h1.symm.trans h2
    simp_rw [sumElim_finSumFinEquiv_symm] at h
    exact h
  rw [boxIterIntegral_eq_setIntegral hab (D₁ + D₂) hf,
    boxIterIntegral_eq_setIntegral hab D₁ houter, h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (boxIterIntegral_eq_setIntegral hab D₂ (hinner x)).symm

/-! ## Section 2 (`BRS3`). Layers of varying dimensions on one flat box -/

/-- The dimension of the flat box of the layers `0, …, n`: the layer `n` first. -/
def flatDim (D : ℕ → ℕ) : ℕ → ℕ
  | 0 => D 0
  | n + 1 => D (n + 1) + flatDim D n

/-- The coordinates of the layer `n` (the innermost layer, the first group) of a flat vector of
    the layers `0, …, n`. -/
def flatHead (D : ℕ → ℕ) : (n : ℕ) → (Fin (flatDim D n) → ℝ) → Fin (D n) → ℝ
  | 0 => fun z ↦ z
  | n + 1 => fun z i ↦ z (Fin.castAdd (flatDim D n) i)

/-- The coordinates of the layers `0, …, n` of a flat vector of the layers `0, …, n + 1`. -/
def flatTail (D : ℕ → ℕ) (n : ℕ) (z : Fin (flatDim D (n + 1)) → ℝ) : Fin (flatDim D n) → ℝ :=
  fun j ↦ z (Fin.natAdd (D (n + 1)) j)

/-- The head of an appended vector. -/
theorem flatHead_succ_append (D : ℕ → ℕ) (n : ℕ) (y : Fin (D (n + 1)) → ℝ)
    (w : Fin (flatDim D n) → ℝ) : flatHead D (n + 1) (Fin.append y w) = y :=
  funext fun i ↦ Fin.append_left y w i

/-- The tail of an appended vector. -/
theorem flatTail_append (D : ℕ → ℕ) (n : ℕ) (y : Fin (D (n + 1)) → ℝ)
    (w : Fin (flatDim D n) → ℝ) : flatTail D n (Fin.append y w) = w :=
  funext fun j ↦ Fin.append_right y w j

/-- The head is continuous. -/
theorem continuous_flatHead (D : ℕ → ℕ) : ∀ n : ℕ, Continuous (flatHead D n)
  | 0 => by
      change Continuous fun z : Fin (flatDim D 0) → ℝ ↦ z
      exact continuous_id
  | n + 1 => by
      change Continuous fun (z : Fin (flatDim D (n + 1)) → ℝ) (i : Fin (D (n + 1))) ↦
        z (Fin.castAdd (flatDim D n) i)
      exact continuous_pi fun i ↦ continuous_apply (Fin.castAdd (flatDim D n) i)

/-- The tail is continuous. -/
theorem continuous_flatTail (D : ℕ → ℕ) (n : ℕ) : Continuous (flatTail D n) := by
  change Continuous fun (z : Fin (flatDim D (n + 1)) → ℝ) (j : Fin (flatDim D n)) ↦
    z (Fin.natAdd (D (n + 1)) j)
  exact continuous_pi fun j ↦ continuous_apply (Fin.natAdd (D (n + 1)) j)

/-- The exterior potential seen through `n` integrated layers of the dimensions
    `D 0, …, D (n - 1)`: `A k y x` couples the layer `k + 1` (coordinates `y`) to the layer `k`
    (coordinates `x`), and `B t` is the potential of the exterior on the layer `0`. -/
def layeredExteriorV (D : ℕ → ℕ) (a b : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) : (n : ℕ) → ℝ → (Fin (D n) → ℝ) → ℝ
  | 0 => B
  | n + 1 => fun t y ↦
      boxFreeEnergy (D n) a b (fun x ↦ A n y x + layeredExteriorV D a b A B n t x)

/-- The density of the layers `0, …, n` on one flat box, without the own term of the layer
    `n`. -/
def flatLayeredDensity (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) : (n : ℕ) → ℝ → (Fin (flatDim D n) → ℝ) → ℝ
  | 0 => B
  | n + 1 => fun t z ↦
      A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
        flatLayeredDensity D A B n t (flatTail D n z)

/-- The exterior potential through one more layer. -/
theorem layeredExteriorV_succ (D : ℕ → ℕ) (a b : ℝ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (n : ℕ) (t : ℝ) (y : Fin (D (n + 1)) → ℝ) :
    layeredExteriorV D a b A B (n + 1) t y =
      boxFreeEnergy (D n) a b (fun x ↦ A n y x + layeredExteriorV D a b A B n t x) := rfl

/-- The flat density at an appended vector. -/
theorem flatLayeredDensity_succ_append (D : ℕ → ℕ)
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (n : ℕ) (t : ℝ) (y : Fin (D (n + 1)) → ℝ)
    (w : Fin (flatDim D n) → ℝ) :
    flatLayeredDensity D A B (n + 1) t (Fin.append y w) =
      A n y (flatHead D n w) + flatLayeredDensity D A B n t w := by
  change A n (flatHead D (n + 1) (Fin.append y w))
      (flatHead D n (flatTail D n (Fin.append y w))) +
    flatLayeredDensity D A B n t (flatTail D n (Fin.append y w)) = _
  rw [flatHead_succ_append, flatTail_append]

/-- The exterior potential through `n` layers is continuous. -/
theorem continuous_layeredExteriorV {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      Continuous (layeredExteriorV D a b A B n t)
  | 0, _ => hBc
  | n + 1, hAc => by
      have hcont : Continuous (layeredExteriorV D a b A B n t) :=
        continuous_layeredExteriorV hlt hBc n (fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk))
      have hAn := hAc n (Nat.lt_succ_self n)
      have hjoint : Continuous fun p : (Fin (D (n + 1)) → ℝ) × (Fin (D n) → ℝ) ↦
          Real.exp (-(A n p.1 p.2 + layeredExteriorV D a b A B n t p.2)) :=
        Real.continuous_exp.comp ((hAn.add (hcont.comp continuous_snd)).neg)
      have hI : Continuous fun y : Fin (D (n + 1)) → ℝ ↦ boxIterIntegral (D n) a b
          (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x))) :=
        continuous_boxIterIntegral_parameter (D n) a b
          (F := fun y x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x))) hjoint
      have hcy : ∀ y : Fin (D (n + 1)) → ℝ,
          Continuous fun x : Fin (D n) → ℝ ↦ A n y x + layeredExteriorV D a b A B n t x :=
        fun y ↦ (hAn.comp ((continuous_const (y := y)).prodMk continuous_id)).add hcont
      have hpos : ∀ y : Fin (D (n + 1)) → ℝ, boxIterIntegral (D n) a b
          (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x))) ≠ 0 := fun y ↦
        (boxPartition_pos hlt (hcy y)).ne'
      exact (hI.log hpos).neg

/-- The flat density of the layers is continuous. -/
theorem continuous_flatLayeredDensity {D : ℕ → ℕ}
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      Continuous (flatLayeredDensity D A B n t)
  | 0, _ => hBc
  | n + 1, hAc => by
      have hcont : Continuous (flatLayeredDensity D A B n t) :=
        continuous_flatLayeredDensity hBc n (fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk))
      have h1 : Continuous fun z : Fin (flatDim D (n + 1)) → ℝ ↦
          A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) :=
        (hAc n (Nat.lt_succ_self n)).comp ((continuous_flatHead D (n + 1)).prodMk
          ((continuous_flatHead D n).comp (continuous_flatTail D n)))
      exact h1.add (hcont.comp (continuous_flatTail D n))

/-! ## Section 3 (`BRS4`). The marginal of the innermost layer -/

/-- **`BRS4` (`boxIterIntegral_flatLayered_eq`).** THE OUTER LAYERS OF A FLAT BOX INTEGRATE TO
    THE NESTED EXTERIOR POTENTIAL: for every continuous weight `h` of the innermost layer. -/
theorem boxIterIntegral_flatLayered_eq {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) :
    ∀ n : ℕ, (∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
        A k p.1 p.2) →
      ∀ h : (Fin (D n) → ℝ) → ℝ, Continuous h →
      boxIterIntegral (flatDim D n) a b
          (fun z ↦ h (flatHead D n z) * Real.exp (-flatLayeredDensity D A B n t z)) =
        boxIterIntegral (D n) a b
          (fun x ↦ h x * Real.exp (-layeredExteriorV D a b A B n t x))
  | 0, _, _, _ => rfl
  | n + 1, hAc, h, hh => by
      have hAn := hAc n (Nat.lt_succ_self n)
      have hAc' : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
          A k p.1 p.2 := fun k hk ↦ hAc k (Nat.lt_succ_of_lt hk)
      have hdens : Continuous (flatLayeredDensity D A B n t) :=
        continuous_flatLayeredDensity hBc n hAc'
      have hLE : Continuous (layeredExteriorV D a b A B n t) :=
        continuous_layeredExteriorV hlt hBc n hAc'
      have hfc : Continuous fun z : Fin (D (n + 1) + flatDim D n) → ℝ ↦
          h (flatHead D (n + 1) z) * Real.exp (-flatLayeredDensity D A B (n + 1) t z) :=
        (hh.comp (continuous_flatHead D (n + 1))).mul
          (Real.continuous_exp.comp (continuous_flatLayeredDensity hBc (n + 1) hAc).neg)
      have hsplit := boxIterIntegral_append_split hlt.le (D (n + 1)) (flatDim D n) hfc
      have hinner : ∀ y : Fin (D (n + 1)) → ℝ,
          boxIterIntegral (flatDim D n) a b (fun w ↦
            h (flatHead D (n + 1) (Fin.append y w)) *
              Real.exp (-flatLayeredDensity D A B (n + 1) t (Fin.append y w))) =
            h y * Real.exp (-layeredExteriorV D a b A B (n + 1) t y) := by
        intro y
        have e3 : (fun w : Fin (flatDim D n) → ℝ ↦
            h (flatHead D (n + 1) (Fin.append y w)) *
              Real.exp (-flatLayeredDensity D A B (n + 1) t (Fin.append y w))) =
            fun w ↦ h y * (Real.exp (-A n y (flatHead D n w)) *
              Real.exp (-flatLayeredDensity D A B n t w)) := by
          funext w
          rw [flatHead_succ_append, flatLayeredDensity_succ_append, neg_add, Real.exp_add]
        have hgc : Continuous fun w : Fin (flatDim D n) → ℝ ↦
            Real.exp (-A n y (flatHead D n w)) *
              Real.exp (-flatLayeredDensity D A B n t w) :=
          (Real.continuous_exp.comp ((hAn.comp ((continuous_const (y := y)).prodMk
            (continuous_flatHead D n))).neg)).mul (Real.continuous_exp.comp hdens.neg)
        have hy : Continuous fun x : Fin (D n) → ℝ ↦ Real.exp (-A n y x) :=
          Real.continuous_exp.comp
            ((hAn.comp ((continuous_const (y := y)).prodMk continuous_id)).neg)
        have ih := boxIterIntegral_flatLayered_eq hlt hBc n hAc'
          (fun x ↦ Real.exp (-A n y x)) hy
        have e4 : (fun x : Fin (D n) → ℝ ↦ Real.exp (-A n y x) *
            Real.exp (-layeredExteriorV D a b A B n t x)) =
            fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x)) := by
          funext x
          rw [neg_add, Real.exp_add]
        have hcy : Continuous fun x : Fin (D n) → ℝ ↦
            A n y x + layeredExteriorV D a b A B n t x :=
          (hAn.comp ((continuous_const (y := y)).prodMk continuous_id)).add hLE
        have hpos := boxPartition_pos hlt hcy
        have e5 : Real.exp (-layeredExteriorV D a b A B (n + 1) t y) =
            boxIterIntegral (D n) a b
              (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x))) := by
          change Real.exp (- -Real.log (boxIterIntegral (D n) a b
            (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x))))) = _
          rw [neg_neg, Real.exp_log hpos]
        calc boxIterIntegral (flatDim D n) a b (fun w ↦
              h (flatHead D (n + 1) (Fin.append y w)) *
                Real.exp (-flatLayeredDensity D A B (n + 1) t (Fin.append y w)))
            = boxIterIntegral (flatDim D n) a b (fun w ↦
                h y * (Real.exp (-A n y (flatHead D n w)) *
                  Real.exp (-flatLayeredDensity D A B n t w))) := by rw [e3]
          _ = h y * boxIterIntegral (flatDim D n) a b (fun w ↦
                Real.exp (-A n y (flatHead D n w)) *
                  Real.exp (-flatLayeredDensity D A B n t w)) :=
              boxIterIntegral_const_mul' hlt.le (flatDim D n) (h y) hgc
          _ = h y * boxIterIntegral (D n) a b (fun x ↦ Real.exp (-A n y x) *
                Real.exp (-layeredExteriorV D a b A B n t x)) :=
              congrArg (fun v : ℝ ↦ h y * v) ih
          _ = h y * boxIterIntegral (D n) a b
                (fun x ↦ Real.exp (-(A n y x + layeredExteriorV D a b A B n t x))) := by
              rw [e4]
          _ = h y * Real.exp (-layeredExteriorV D a b A B (n + 1) t y) := by rw [e5]
      refine hsplit.trans ?_
      exact congrArg (boxIterIntegral (D (n + 1)) a b) (funext hinner)

/-- **`BRS4`, the mean (`boxProbExpect_flatLayered_head_eq`).** THE MARGINAL OF THE INNERMOST
    LAYER OF A FLAT LAYERED BOX IS THE NESTED FORM: the mean, under the flat density
    `A₀ (head) + flatLayeredDensity`, of a function of the innermost layer is its mean over the
    innermost layer under `A₀ + layeredExteriorV`. -/
theorem boxProbExpect_flatLayered_head_eq {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t)) (n : ℕ)
    (hAc : ∀ k < n, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2)
    {A₀ g : (Fin (D n) → ℝ) → ℝ} (hA₀ : Continuous A₀) (hg : Continuous g) :
    boxProbExpect (flatDim D n) a b
        (fun z ↦ A₀ (flatHead D n z) + flatLayeredDensity D A B n t z)
        (fun z ↦ g (flatHead D n z)) =
      boxProbExpect (D n) a b (fun x ↦ A₀ x + layeredExteriorV D a b A B n t x) g := by
  have hE : Continuous fun x : Fin (D n) → ℝ ↦ Real.exp (-A₀ x) :=
    Real.continuous_exp.comp hA₀.neg
  have hnum := boxIterIntegral_flatLayered_eq hlt hBc n hAc
    (fun x ↦ g x * Real.exp (-A₀ x)) (hg.mul hE)
  have hden := boxIterIntegral_flatLayered_eq hlt hBc n hAc (fun x ↦ Real.exp (-A₀ x)) hE
  have e1 : (fun z : Fin (flatDim D n) → ℝ ↦ g (flatHead D n z) *
      Real.exp (-(A₀ (flatHead D n z) + flatLayeredDensity D A B n t z))) =
      fun z ↦ g (flatHead D n z) * Real.exp (-A₀ (flatHead D n z)) *
        Real.exp (-flatLayeredDensity D A B n t z) := by
    funext z
    rw [neg_add, Real.exp_add, mul_assoc]
  have e2 : (fun z : Fin (flatDim D n) → ℝ ↦
      Real.exp (-(A₀ (flatHead D n z) + flatLayeredDensity D A B n t z))) =
      fun z ↦ Real.exp (-A₀ (flatHead D n z)) *
        Real.exp (-flatLayeredDensity D A B n t z) := by
    funext z
    rw [neg_add, Real.exp_add]
  have e3 : (fun x : Fin (D n) → ℝ ↦ g x *
      Real.exp (-(A₀ x + layeredExteriorV D a b A B n t x))) =
      fun x ↦ g x * Real.exp (-A₀ x) * Real.exp (-layeredExteriorV D a b A B n t x) := by
    funext x
    rw [neg_add, Real.exp_add, mul_assoc]
  have e4 : (fun x : Fin (D n) → ℝ ↦
      Real.exp (-(A₀ x + layeredExteriorV D a b A B n t x))) =
      fun x ↦ Real.exp (-A₀ x) * Real.exp (-layeredExteriorV D a b A B n t x) := by
    funext x
    rw [neg_add, Real.exp_add]
  have hN : boxIterIntegral (flatDim D n) a b (fun z ↦ g (flatHead D n z) *
      Real.exp (-(A₀ (flatHead D n z) + flatLayeredDensity D A B n t z))) =
      boxIterIntegral (D n) a b (fun x ↦ g x *
        Real.exp (-(A₀ x + layeredExteriorV D a b A B n t x))) := by
    rw [e1, e3]
    exact hnum
  have hDn : boxIterIntegral (flatDim D n) a b (fun z ↦
      Real.exp (-(A₀ (flatHead D n z) + flatLayeredDensity D A B n t z))) =
      boxIterIntegral (D n) a b (fun x ↦
        Real.exp (-(A₀ x + layeredExteriorV D a b A B n t x))) := by
    rw [e2, e4]
    exact hden
  exact congrArg₂ (fun u v : ℝ ↦ u / v) hN hDn

end

end Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
