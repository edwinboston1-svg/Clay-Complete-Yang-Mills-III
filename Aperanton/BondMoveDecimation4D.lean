/-
  Aperanton/BondMoveDecimation4D.lean -- ΜΕΤΑΚΙΝΗΣΙΣ (lane A16, 2026-11-15): the bond move and the
  decimation on one axis of the four-dimensional periodic lattice, for the Haar measure of every
  compact group, as an exact inequality between two partition functions at two sides.

  Objects. `planePartition4D G w N` is the partition function of a plaquette weight `w` that may
  depend on the plane of the plaquette (`wilsonPartition4D G s β N` is the case `w = exp (β s)` on
  every plane: `wilsonPartition4D_eq_planePartition4D`). `hconv` is the convolution for the
  normalised Haar measure. `step0 w` replaces the weight of the three planes that contain the
  axis `0` by its convolution square and the weight of the other three by its pointwise square.

  The step (`planePartition4D_axis0_step`): if the weights of the planes of the axis `0` are
  continuous nonnegative class functions and the other three are continuous, then

      planePartition4D G w (cons4 (2 n) Ms) ≤ planePartition4D G (step0 G w) (cons4 n Ms).

  There is no constant. Proof: in the slice variables of `sliceSplit`, (a) the weights of the odd
  time slices are moved onto the even ones (`bondMove_slice`: `2 E O ≤ E² + O²` and the unit time
  shift), (b) the spatial links of the odd slices are integrated out, each pair of plaquettes
  joined along the axis becoming one doubled plaquette with the convolution square of the weight
  (`decimate_slice`, `integral_two_plaq`, `integral_tempW_mul_tempW`).

  What the module does NOT hold. It bounds partition functions from above. The swap defect is
  `2 log Z_half - log Z_full`, and the only consequence for it is a LOWER bound
  (`swapDefect4D_ge_of_step`): no cold box follows. The Wilson form of the step
  (`wilsonPartition4D_axis0_step_wilson`) has the same couplings for every compact group, and a
  form with a free constant holds for every pair of couplings and boxes
  (`wilsonPartition4D_le_const_mul`), so neither defines a shift of the coupling. The rate of the
  cold field is not proved here. The continuum gap is not proved.

  Technique: textbook (the Migdal-Kadanoff bond move as a bound, Cauchy-Schwarz and translation;
  integration of a link shared by two plaquettes of a class function). The tree already holds the
  two one-sided bounds on an abstract finite configuration set (`BondMoving.lean`); here they are
  carried to the tree's own lattice and measure, with the decimation and the change of side.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.SliceInsertionTrace4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.BondMoveDecimation4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D

noncomputable section

/-! ## Part 1. Plane-dependent plaquette weights -/

/-- The six coordinate planes of the four-dimensional lattice. -/
abbrev Plane4 : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- The three coordinate planes of a time slice. -/
abbrev Plane3 : Type := { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }

/-- The plane spanned by the axis `0` and the spatial axis `a`. -/
def tempPlane (a : Fin 3) : Plane4 := planeSplitEquiv (Sum.inl a)

/-- The plane of the time slice spanned by two spatial axes. -/
def spatPlane (ab : Plane3) : Plane4 := planeSplitEquiv (Sum.inr ab)

section Defs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Boltzmann weight of a plaquette weight that may depend on the plane of the plaquette. -/
def planeBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (w : Plane4 → G → ℝ)
    (U : Link4D N → G) : ℝ :=
  ∏ p : Plaquette4D N, w p.2 (plaquetteHolonomy4D U p)

/-- The partition function of a plane-dependent plaquette weight on the periodic lattice of
sides `N`. -/
def planePartition4D (w : Plane4 → G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → G, planeBoltzmann4D G w U ∂(linkHaar4D G N)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The Wilson Boltzmann weight is the plane-independent weight `exp (β s)`. -/
theorem wilsonBoltzmann4D_eq_planeBoltzmann4D (s : G → ℝ) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    wilsonBoltzmann4D s β U = planeBoltzmann4D G (fun _ g ↦ Real.exp (β * s g)) U := by
  unfold wilsonBoltzmann4D wilsonAction4D planeBoltzmann4D
  rw [Finset.mul_sum, Real.exp_sum]

/-- **The bridge**: the Wilson partition function of the tree is the partition function of the
plane-independent weight `exp (β s)`. -/
theorem wilsonPartition4D_eq_planePartition4D (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β N = planePartition4D G (fun _ g ↦ Real.exp (β * s g)) N := by
  unfold wilsonPartition4D planePartition4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact wilsonBoltzmann4D_eq_planeBoltzmann4D G s β U

/-- The product of the weights of the plaquettes between two consecutive time slices: `τ` are the
time-like links, `V` the lower slice, `V'` the upper slice. -/
def tempW {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (w : Plane4 → G → ℝ)
    (τ : Site3D Ms → G) (V V' : Link3D Ms → G) : ℝ :=
  ∏ e : Link3D Ms,
    w (tempPlane e.2) (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)

/-- The product of the weights of the plaquettes of one time slice. -/
def spatW {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (w : Plane4 → G → ℝ)
    (V : Link3D Ms → G) : ℝ :=
  ∏ p : Plaquette3D Ms, w (spatPlane p.2) (plaquetteHolonomy3D V p)

/-- The Boltzmann weight in the slice variables of `sliceSplit`. -/
lemma planeBoltzmann_sliceSplit (w : Plane4 → G → ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (T : ZMod L → Site3D Ms → G) (S : ZMod L → Link3D Ms → G) :
    planeBoltzmann4D G w (sliceSplit G L Ms (T, S)) =
      ∏ t : ZMod L, (tempW G w (T t) (S t) (S (t + 1)) * spatW G w (S t)) := by
  unfold planeBoltzmann4D
  rw [← (plaqSplitEquiv L Ms).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  congr 1
  · unfold tempW
    refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inl]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
      sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
    rfl
  · unfold spatW
    refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inr]
    dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
    rfl

/-- The partition function in the slice variables. -/
lemma planePartition4D_slice (w : Plane4 → G → ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] :
    planePartition4D G w (cons4 L Ms) =
      ∫ p : (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G),
        ∏ t : ZMod L, (tempW G w (p.1 t) (p.2 t) (p.2 (t + 1)) * spatW G w (p.2 t))
        ∂((Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms).prod
          (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms)) := by
  unfold planePartition4D
  rw [← (measurePreserving_sliceSplit G L Ms).integral_comp' (planeBoltzmann4D G w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  rcases p with ⟨T, S⟩
  exact planeBoltzmann_sliceSplit G w L Ms T S

end Defs

/-! ## Part 2. Even and odd times on a circle of even length -/

section Parity

variable (n : ℕ) [NeZero n]

/-- The even times of the circle of length `2 n`. -/
def dbl (s : ZMod n) : ZMod (2 * n) := ((2 * s.val : ℕ) : ZMod (2 * n))

lemma dbl_val (s : ZMod n) : (dbl n s).val = 2 * s.val := by
  unfold dbl
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt s
  omega

lemma dbl_add_one_val (s : ZMod n) : (dbl n s + 1).val = 2 * s.val + 1 := by
  have h : dbl n s + 1 = ((2 * s.val + 1 : ℕ) : ZMod (2 * n)) := by
    unfold dbl
    push_cast
    rfl
  rw [h]
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt s
  omega

lemma dbl_succ (s : ZMod n) : dbl n (s + 1) = dbl n s + 1 + 1 := by
  unfold dbl
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
    ← Nat.mul_mod_mul_left 2 (s.val + 1) n, ZMod.natCast_mod]
  push_cast
  ring

/-- The circle of length `2 n` is the disjoint union of its even and its odd times. -/
def parEquiv : ZMod n ⊕ ZMod n ≃ ZMod (2 * n) :=
  Equiv.ofBijective (Sum.elim (dbl n) (fun s ↦ dbl n s + 1)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h
      · simp only [Sum.elim_inl] at h
        have hv := congrArg ZMod.val h
        rw [dbl_val, dbl_val] at hv
        exact congrArg Sum.inl (ZMod.val_injective n (by omega))
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        have hv := congrArg ZMod.val h
        rw [dbl_val, dbl_add_one_val] at hv
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        have hv := congrArg ZMod.val h
        rw [dbl_val, dbl_add_one_val] at hv
        omega
      · simp only [Sum.elim_inr] at h
        have hv := congrArg ZMod.val h
        rw [dbl_add_one_val, dbl_add_one_val] at hv
        exact congrArg Sum.inr (ZMod.val_injective n (by omega))
    · rw [Fintype.card_sum, ZMod.card, ZMod.card]
      ring)

@[simp] lemma parEquiv_inl (s : ZMod n) : parEquiv n (Sum.inl s) = dbl n s := rfl

@[simp] lemma parEquiv_inr (s : ZMod n) : parEquiv n (Sum.inr s) = dbl n s + 1 := rfl

/-- A product over the circle of length `2 n` as a product over pairs of consecutive times. -/
lemma prod_zmod_two_mul (f : ZMod (2 * n) → ℝ) :
    ∏ t : ZMod (2 * n), f t = ∏ s : ZMod n, (f (dbl n s) * f (dbl n s + 1)) := by
  rw [← (parEquiv n).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rfl

/-- A family indexed by the circle of length `2 n` from its even and its odd members. -/
def eoSplit (X : Type*) [MeasurableSpace X] :
    (ZMod n → X) × (ZMod n → X) ≃ᵐ (ZMod (2 * n) → X) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ZMod n ⊕ ZMod n ↦ X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ZMod (2 * n) ↦ X) (parEquiv n))

lemma eoSplit_even (X : Type*) [MeasurableSpace X] (fe fo : ZMod n → X) (s : ZMod n) :
    eoSplit n X (fe, fo) (dbl n s) = fe s := by
  have hl : dbl n s = parEquiv n (Sum.inl s) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : ZMod (2 * n) ↦ X) (parEquiv n)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ZMod n ⊕ ZMod n ↦ X)).symm (fe, fo))
    (parEquiv n (Sum.inl s)) = fe s
  rw [Equiv.piCongrLeft_apply_apply]
  simp [MeasurableEquiv.sumPiEquivProdPi]

lemma eoSplit_odd (X : Type*) [MeasurableSpace X] (fe fo : ZMod n → X) (s : ZMod n) :
    eoSplit n X (fe, fo) (dbl n s + 1) = fo s := by
  have hl : dbl n s + 1 = parEquiv n (Sum.inr s) := rfl
  rw [hl]
  change Equiv.piCongrLeft (fun _ : ZMod (2 * n) ↦ X) (parEquiv n)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ZMod n ⊕ ZMod n ↦ X)).symm (fe, fo))
    (parEquiv n (Sum.inr s)) = fo s
  rw [Equiv.piCongrLeft_apply_apply]
  simp [MeasurableEquiv.sumPiEquivProdPi]

lemma measurePreserving_eoSplit (X : Type*) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (eoSplit n X)
      ((Measure.pi fun _ : ZMod n ↦ μ).prod (Measure.pi fun _ : ZMod n ↦ μ))
      (Measure.pi fun _ : ZMod (2 * n) ↦ μ) :=
  (MeasureTheory.measurePreserving_piCongrLeft (fun _ : ZMod (2 * n) ↦ μ) (parEquiv n)).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : ZMod n ⊕ ZMod n ↦ μ))

lemma continuous_eoSplit (X : Type*) [MeasurableSpace X] [TopologicalSpace X] :
    Continuous (eoSplit n X) := by
  refine continuous_pi fun t ↦ ?_
  obtain ⟨s, rfl⟩ := (parEquiv n).surjective t
  rcases s with s | s
  · have hev : (fun p : (ZMod n → X) × (ZMod n → X) ↦ eoSplit n X p (parEquiv n (Sum.inl s))) =
        fun p ↦ p.1 s := by
      funext p
      rcases p with ⟨fe, fo⟩
      exact eoSplit_even n X fe fo s
    rw [hev]
    exact (continuous_apply s).comp continuous_fst
  · have hev : (fun p : (ZMod n → X) × (ZMod n → X) ↦ eoSplit n X p (parEquiv n (Sum.inr s))) =
        fun p ↦ p.2 s := by
      funext p
      rcases p with ⟨fe, fo⟩
      exact eoSplit_odd n X fe fo s
    rw [hev]
    exact (continuous_apply s).comp continuous_snd

end Parity

/-! ## Part 3. Convolution of class functions and the integral over one link -/

section Convolution

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The convolution of two functions on the group with respect to the normalised Haar measure:
`(f * g)(x) = ∫ f (x y⁻¹) g (y) dy`. -/
def hconv (f g : G → ℝ) (x : G) : ℝ :=
  ∫ y : G, f (x * y⁻¹) * g y ∂(probHaar G)

omit [T2Space G] in
/-- The convolution of two continuous functions is continuous. -/
lemma continuous_hconv {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (hconv G f g) := by
  unfold hconv
  refine continuous_integral_compact (probHaar G) (fun x y ↦ f (x * y⁻¹) * g y) ?_
  exact (hf.comp (continuous_fst.mul continuous_snd.inv)).mul (hg.comp continuous_snd)

omit [T2Space G] [SecondCountableTopology G] in
/-- The convolution of two nonnegative functions is nonnegative. -/
lemma hconv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ hconv G f g x :=
  integral_nonneg fun y ↦ mul_nonneg (hf _) (hg _)

omit [T2Space G] [SecondCountableTopology G] in
/-- The convolution is monotone in both arguments on nonnegative functions. -/
lemma hconv_mono {f f' g g' : G → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hg : Continuous g) (hg' : Continuous g')
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hff : ∀ x, f x ≤ f' x) (hgg : ∀ x, g x ≤ g' x) (x : G) :
    hconv G f g x ≤ hconv G f' g' x := by
  unfold hconv
  have hc : ∀ {a b : G → ℝ}, Continuous a → Continuous b →
      Integrable (fun y : G ↦ a (x * y⁻¹) * b y) (probHaar G) := fun ha hb ↦
    continuous_integrable_probHaar
      ((ha.comp (continuous_const.mul continuous_inv)).mul hb)
  refine integral_mono (hc hf hg) (hc hf' hg') fun y ↦ ?_
  exact mul_le_mul (hff _) (hgg _) (hg0 _) ((hf0 _).trans (hff _))

omit [T2Space G] [SecondCountableTopology G] in
/-- The convolution of two class functions is a class function. -/
lemma hconv_conj {f g : G → ℝ} (hf : ∀ a u : G, f (a * u * a⁻¹) = f u)
    (hg : ∀ a u : G, g (a * u * a⁻¹) = g u) (a x : G) :
    hconv G f g (a * x * a⁻¹) = hconv G f g x := by
  unfold hconv
  calc ∫ y : G, f (a * x * a⁻¹ * y⁻¹) * g y ∂(probHaar G)
      = ∫ y : G, (fun v ↦ f (a * x * a⁻¹ * v⁻¹) * g v) (a * y) ∂(probHaar G) :=
        (integral_mul_left_eq_self (μ := probHaar G) (fun v ↦ f (a * x * a⁻¹ * v⁻¹) * g v) a).symm
    _ = ∫ y : G, (fun v ↦ f (a * x * a⁻¹ * (a * v)⁻¹) * g (a * v)) (y * a⁻¹) ∂(probHaar G) :=
        (integral_mul_right_eq_self (μ := probHaar G)
          (fun v ↦ f (a * x * a⁻¹ * (a * v)⁻¹) * g (a * v)) a⁻¹).symm
    _ = ∫ y : G, f (x * y⁻¹) * g y ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have e1 : a * x * a⁻¹ * (a * (y * a⁻¹))⁻¹ = a * (x * y⁻¹) * a⁻¹ := by group
        have e2 : a * (y * a⁻¹) = a * y * a⁻¹ := by group
        rw [e1, e2, hf, hg]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The integral over one link shared by two plaquettes.** For a class function `w`,
`∫ w (A u B) w (C u⁻¹) du = (w * w)(A C B)`. -/
lemma integral_two_plaq {w : G → ℝ} (hw : ∀ a u : G, w (a * u * a⁻¹) = w u) (A B C : G) :
    ∫ u : G, w (A * u * B) * w (C * u⁻¹) ∂(probHaar G) = hconv G w w (A * C * B) := by
  unfold hconv
  calc ∫ u : G, w (A * u * B) * w (C * u⁻¹) ∂(probHaar G)
      = ∫ u : G, (fun v ↦ w (A * v * B) * w (C * v⁻¹)) (A⁻¹ * u) ∂(probHaar G) :=
        (integral_mul_left_eq_self (μ := probHaar G)
          (fun v ↦ w (A * v * B) * w (C * v⁻¹)) A⁻¹).symm
    _ = ∫ u : G, (fun v ↦ w (A * (A⁻¹ * v) * B) * w (C * (A⁻¹ * v)⁻¹)) (u * B⁻¹)
          ∂(probHaar G) :=
        (integral_mul_right_eq_self (μ := probHaar G)
          (fun v ↦ w (A * (A⁻¹ * v) * B) * w (C * (A⁻¹ * v)⁻¹)) B⁻¹).symm
    _ = ∫ y : G, w (A * C * B * y⁻¹) * w y ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have e1 : A * (A⁻¹ * (y * B⁻¹)) * B = y := by group
        have e2 : C * (A⁻¹ * (y * B⁻¹))⁻¹ = A⁻¹ * (A * C * B * y⁻¹) * A⁻¹⁻¹ := by group
        rw [e1, e2, hw, mul_comm]

/-- **The step on the axis `0`.** On the planes that contain the axis `0` the weight is replaced
by its convolution square (two plaquettes joined along the axis); on the other planes it is
replaced by its pointwise square (the weight of the deleted time slice moved onto the kept one). -/
def step0 (w : Plane4 → G → ℝ) : Plane4 → G → ℝ := fun p ↦
  if p.1.1 = 0 then hconv G (w p) (w p) else fun g ↦ (w p g) ^ 2

omit [T2Space G] [SecondCountableTopology G] in
lemma step0_tempPlane (w : Plane4 → G → ℝ) (a : Fin 3) :
    step0 G w (tempPlane a) = hconv G (w (tempPlane a)) (w (tempPlane a)) := by
  have h : (tempPlane a).1.1 = 0 := rfl
  simp [step0, h]

omit [T2Space G] [SecondCountableTopology G] in
lemma step0_spatPlane (w : Plane4 → G → ℝ) (ab : Plane3) :
    step0 G w (spatPlane ab) = fun g ↦ (w (spatPlane ab) g) ^ 2 := by
  have h : (spatPlane ab).1.1 ≠ 0 := by
    change Fin.succ ab.1.1 ≠ 0
    exact Fin.succ_ne_zero _
  simp [step0, h]

omit [T2Space G] in
lemma continuous_step0 {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (p : Plane4) :
    Continuous (step0 G w p) := by
  unfold step0
  split_ifs with h
  · exact continuous_hconv G (hw p) (hw p)
  · exact (hw p).pow 2

omit [T2Space G] [SecondCountableTopology G] in
lemma step0_nonneg {w : Plane4 → G → ℝ} (hw0 : ∀ p g, 0 ≤ w p g) (p : Plane4) (g : G) :
    0 ≤ step0 G w p g := by
  unfold step0
  split_ifs with h
  · exact hconv_nonneg G (hw0 p) (hw0 p) g
  · exact sq_nonneg _

omit [T2Space G] [SecondCountableTopology G] in
lemma step0_conj {w : Plane4 → G → ℝ} (hwc : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u)
    (p : Plane4) (a u : G) : step0 G w p (a * u * a⁻¹) = step0 G w p u := by
  unfold step0
  split_ifs with h
  · exact hconv_conj G (hwc p) (hwc p) a u
  · simp only [hwc p a u]

end Convolution

/-! ## Part 4. The two moves on the axis `0` in the slice variables -/

section Moves

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The measure of the time-like links of a lattice with `L` time slices. -/
abbrev timeHaar (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    Measure (ZMod L → Site3D Ms → G) :=
  Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms

/-- The measure of the spatial links of a lattice with `L` time slices. -/
abbrev spaceHaar (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    Measure (ZMod L → Link3D Ms → G) :=
  Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms

omit [T2Space G] in
instance instIsMulLeftInvariantSiteHaar3D (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    (siteHaar3D G Ms).IsMulLeftInvariant := by
  unfold siteHaar3D
  infer_instance

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_tempW {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) :
    Continuous (fun q : (Site3D Ms → G) × (Link3D Ms → G) × (Link3D Ms → G) ↦
      tempW G w q.1 q.2.1 q.2.2) := by
  unfold tempW
  refine continuous_finsetProd _ fun e _ ↦ (hw _).comp ?_
  exact ((((continuous_apply e.1).comp continuous_fst).mul
    ((continuous_apply e).comp (continuous_snd.comp continuous_snd))).mul
    ((continuous_apply (shiftSite3D e.1 e.2)).comp continuous_fst).inv).mul
    ((continuous_apply e).comp (continuous_fst.comp continuous_snd)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_spatW {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) :
    Continuous (fun V : Link3D Ms → G ↦ spatW G w V) := by
  unfold spatW
  refine continuous_finsetProd _ fun p _ ↦ (hw _).comp ?_
  unfold plaquetteHolonomy3D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- `tempW` along continuous maps. -/
lemma continuous_tempW_comp {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) {Y : Type*} [TopologicalSpace Y]
    {a : Y → Site3D Ms → G} {b c : Y → Link3D Ms → G}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun y ↦ tempW G w (a y) (b y) (c y)) := by
  have h := (continuous_tempW G (Ms := Ms) hw).comp (ha.prodMk (hb.prodMk hc))
  exact h

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- `spatW` along a continuous map. -/
lemma continuous_spatW_comp {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) {Y : Type*} [TopologicalSpace Y]
    {b : Y → Link3D Ms → G} (hb : Continuous b) :
    Continuous (fun y ↦ spatW G w (b y)) := by
  have h := (continuous_spatW G (Ms := Ms) hw).comp hb
  exact h

/-- A continuous function on a compact space is integrable for a finite measure. -/
lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The unit shift of a family indexed by a circle. -/
def shiftFam (L : ℕ) (X : Type*) [MeasurableSpace X] : (ZMod L → X) ≃ᵐ (ZMod L → X) :=
  MeasurableEquiv.piCongrLeft (fun _ : ZMod L ↦ X) (Equiv.subRight (1 : ZMod L))

lemma shiftFam_apply (L : ℕ) (X : Type*) [MeasurableSpace X] (f : ZMod L → X) (t : ZMod L) :
    shiftFam L X f t = f (t + 1) := by
  have ht : t = Equiv.subRight (1 : ZMod L) (t + 1) := by simp
  conv_lhs => rw [ht]
  change Equiv.piCongrLeft (fun _ : ZMod L ↦ X) (Equiv.subRight (1 : ZMod L)) f
    (Equiv.subRight (1 : ZMod L) (t + 1)) = _
  rw [Equiv.piCongrLeft_apply_apply]

lemma measurePreserving_shiftFam (L : ℕ) [NeZero L] (X : Type*) [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (shiftFam L X) (Measure.pi fun _ : ZMod L ↦ μ)
      (Measure.pi fun _ : ZMod L ↦ μ) :=
  MeasureTheory.measurePreserving_piCongrLeft (fun _ : ZMod L ↦ μ) (Equiv.subRight (1 : ZMod L))

/-- A product measure of two copies of a left-invariant probability measure on a compact group:
the integral of a function of the product is the integral of the function. -/
lemma integral_mul_collapse {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {H : X → ℝ}
    (hH : Continuous H) :
    ∫ x : X × X, H (x.1 * x.2) ∂(μ.prod μ) = ∫ x, H x ∂μ := by
  have hint : Integrable (fun x : X × X ↦ H (x.1 * x.2)) (μ.prod μ) :=
    integrable_of_continuous_compact _ (hH.comp (continuous_fst.mul continuous_snd))
  rw [integral_prod _ hint]
  simp_rw [integral_mul_left_eq_self (μ := μ) H]
  simp

variable (n : ℕ) [NeZero n] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [T2Space G] in
/-- **THE BOND MOVE ON THE AXIS `0`.** On a lattice with an even number `2 n` of time slices, the
weights of the plaquettes of the odd slices may be moved onto the even slices: the partition
function does not decrease. Only the nonnegativity of the weights of the planes that contain the
axis `0` is used. -/
theorem bondMove_slice {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ (a : Fin 3) (g : G), 0 ≤ w (tempPlane a) g) :
    ∫ p : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G),
        ∏ t : ZMod (2 * n), (tempW G w (p.1 t) (p.2 t) (p.2 (t + 1)) * spatW G w (p.2 t))
        ∂((timeHaar G (2 * n) Ms).prod (spaceHaar G (2 * n) Ms)) ≤
      ∫ p : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G),
        (∏ t : ZMod (2 * n), tempW G w (p.1 t) (p.2 t) (p.2 (t + 1))) *
          (∏ s : ZMod n, spatW G w (p.2 (dbl n s))) ^ 2
        ∂((timeHaar G (2 * n) Ms).prod (spaceHaar G (2 * n) Ms)) := by
  set μ := (timeHaar G (2 * n) Ms).prod (spaceHaar G (2 * n) Ms) with hμ
  let Kf : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G) → ℝ :=
    fun p ↦ ∏ t : ZMod (2 * n), tempW G w (p.1 t) (p.2 t) (p.2 (t + 1))
  let Ef : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G) → ℝ :=
    fun p ↦ ∏ s : ZMod n, spatW G w (p.2 (dbl n s))
  let Of : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G) → ℝ :=
    fun p ↦ ∏ s : ZMod n, spatW G w (p.2 (dbl n s + 1))
  have hK0 : ∀ p, 0 ≤ Kf p := fun p ↦
    Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun e _ ↦ hpos _ _
  have hcK : Continuous Kf :=
    continuous_finsetProd _ fun t _ ↦ continuous_tempW_comp G hw
      ((continuous_apply t).comp continuous_fst)
      ((continuous_apply t).comp continuous_snd)
      ((continuous_apply (t + 1)).comp continuous_snd)
  have hcE : Continuous Ef :=
    continuous_finsetProd _ fun s _ ↦ continuous_spatW_comp G hw
      ((continuous_apply (dbl n s)).comp continuous_snd)
  have hcO : Continuous Of :=
    continuous_finsetProd _ fun s _ ↦ continuous_spatW_comp G hw
      ((continuous_apply (dbl n s + 1)).comp continuous_snd)
  have hpt : ∀ p : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G),
      ∏ t : ZMod (2 * n), (tempW G w (p.1 t) (p.2 t) (p.2 (t + 1)) * spatW G w (p.2 t)) =
        Kf p * (Ef p * Of p) := by
    intro p
    rw [Finset.prod_mul_distrib, prod_zmod_two_mul n (fun t ↦ spatW G w (p.2 t)),
      Finset.prod_mul_distrib]
  have hle : ∀ p, Kf p * (Ef p * Of p) ≤ (Kf p * Ef p ^ 2 + Kf p * Of p ^ 2) / 2 := by
    intro p
    nlinarith [hK0 p, sq_nonneg (Ef p - Of p), mul_nonneg (hK0 p) (sq_nonneg (Ef p - Of p))]
  let sh : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G) ≃ᵐ
      (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G) :=
    (shiftFam (2 * n) (Site3D Ms → G)).prodCongr (shiftFam (2 * n) (Link3D Ms → G))
  have hsh : MeasurePreserving sh μ μ :=
    (measurePreserving_shiftFam (2 * n) (Site3D Ms → G) (siteHaar3D G Ms)).prod
      (measurePreserving_shiftFam (2 * n) (Link3D Ms → G) (sliceHaar3D G Ms))
  have hshift : ∀ p, Kf (sh p) * Ef (sh p) ^ 2 = Kf p * Of p ^ 2 := by
    rintro ⟨T, S⟩
    have hK : Kf (sh (T, S)) = Kf (T, S) := by
      show ∏ t : ZMod (2 * n), tempW G w (shiftFam (2 * n) (Site3D Ms → G) T t)
          (shiftFam (2 * n) (Link3D Ms → G) S t) (shiftFam (2 * n) (Link3D Ms → G) S (t + 1)) =
        ∏ t : ZMod (2 * n), tempW G w (T t) (S t) (S (t + 1))
      simp_rw [shiftFam_apply]
      exact Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * n)))
        (fun t ↦ tempW G w (T t) (S t) (S (t + 1)))
    have hE : Ef (sh (T, S)) = Of (T, S) := by
      show ∏ s : ZMod n, spatW G w (shiftFam (2 * n) (Link3D Ms → G) S (dbl n s)) =
        ∏ s : ZMod n, spatW G w (S (dbl n s + 1))
      simp_rw [shiftFam_apply]
    rw [hK, hE]
  have hiE : Integrable (fun p ↦ Kf p * Ef p ^ 2) μ :=
    integrable_of_continuous_compact μ (hcK.mul (hcE.pow 2))
  have hiO : Integrable (fun p ↦ Kf p * Of p ^ 2) μ :=
    integrable_of_continuous_compact μ (hcK.mul (hcO.pow 2))
  have hint_eq : ∫ p, Kf p * Of p ^ 2 ∂μ = ∫ p, Kf p * Ef p ^ 2 ∂μ := by
    rw [← hsh.integral_comp' (fun p ↦ Kf p * Ef p ^ 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hshift p).symm)
  calc ∫ p, ∏ t : ZMod (2 * n), (tempW G w (p.1 t) (p.2 t) (p.2 (t + 1)) * spatW G w (p.2 t)) ∂μ
      = ∫ p, Kf p * (Ef p * Of p) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ ≤ ∫ p, (Kf p * Ef p ^ 2 + Kf p * Of p ^ 2) / 2 ∂μ :=
        integral_mono (integrable_of_continuous_compact μ (hcK.mul (hcE.mul hcO)))
          ((hiE.add hiO).div_const 2) hle
    _ = (∫ p, Kf p * Ef p ^ 2 ∂μ + ∫ p, Kf p * Of p ^ 2 ∂μ) / 2 := by
        rw [integral_div, integral_add hiE hiO]
    _ = ∫ p, Kf p * Ef p ^ 2 ∂μ := by
        rw [hint_eq]
        ring

end Moves

/-! ## Part 5. The decimation on the axis `0` and the step of the partition function -/

section Decimation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- On the planes of the time slice the step squares the weight of the slice. -/
lemma spatW_step0 {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (w : Plane4 → G → ℝ)
    (V : Link3D Ms → G) : spatW G (step0 G w) V = (spatW G w V) ^ 2 := by
  unfold spatW
  simp_rw [step0_spatPlane]
  rw [Finset.prod_pow]

omit [T2Space G] in
/-- **The integral over one time slice shared by two layers of plaquettes**: the two layers
become one layer of doubled plaquettes, with the convolution square of the weight and the product
of the two sets of time-like links. -/
lemma integral_tempW_mul_tempW {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {w : Plane4 → G → ℝ}
    (hconj : ∀ (a : Fin 3) (g u : G), w (tempPlane a) (g * u * g⁻¹) = w (tempPlane a) u)
    (τ1 τ2 : Site3D Ms → G) (V1 V2 : Link3D Ms → G) :
    ∫ V : Link3D Ms → G, tempW G w τ1 V1 V * tempW G w τ2 V V2 ∂(sliceHaar3D G Ms) =
      tempW G (step0 G w) (τ1 * τ2) V1 V2 := by
  unfold tempW sliceHaar3D
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun (e : Link3D Ms) (u : G) ↦
      w (tempPlane e.2) (τ1 e.1 * u * (τ1 (shiftSite3D e.1 e.2))⁻¹ * (V1 e)⁻¹) *
      w (tempPlane e.2) (τ2 e.1 * V2 e * (τ2 (shiftSite3D e.1 e.2))⁻¹ * u⁻¹))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [step0_tempPlane]
  have e1 : ∀ u : G, τ1 e.1 * u * (τ1 (shiftSite3D e.1 e.2))⁻¹ * (V1 e)⁻¹ =
      τ1 e.1 * u * ((τ1 (shiftSite3D e.1 e.2))⁻¹ * (V1 e)⁻¹) := fun u ↦ by group
  simp_rw [e1]
  rw [integral_two_plaq G (hconj e.2)]
  congr 1
  simp only [Pi.mul_apply]
  group

variable (n : ℕ) [NeZero n] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [T2Space G] in
/-- **THE DECIMATION ON THE AXIS `0`.** After the bond move the odd time slices carry no plaquette
of their own; their spatial links are integrated out, each pair of plaquettes joined along the
axis `0` becomes one doubled plaquette with the convolution square of the weight, and the pairs of
time-like links become single links. The result is the slice form of the partition function of
the weight `step0 w` on the lattice with `n` time slices. Used: the weights of the planes that
contain the axis `0` are class functions. -/
theorem decimate_slice {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hconj : ∀ (a : Fin 3) (g u : G), w (tempPlane a) (g * u * g⁻¹) = w (tempPlane a) u) :
    ∫ p : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G),
        (∏ t : ZMod (2 * n), tempW G w (p.1 t) (p.2 t) (p.2 (t + 1))) *
          (∏ s : ZMod n, spatW G w (p.2 (dbl n s))) ^ 2
        ∂((timeHaar G (2 * n) Ms).prod (spaceHaar G (2 * n) Ms)) =
      ∫ q : (ZMod n → Site3D Ms → G) × (ZMod n → Link3D Ms → G),
        ∏ s : ZMod n, (tempW G (step0 G w) (q.1 s) (q.2 s) (q.2 (s + 1)) *
          spatW G (step0 G w) (q.2 s))
        ∂((timeHaar G n Ms).prod (spaceHaar G n Ms)) := by
  -- the coarse integrand
  let Ψ' : (ZMod n → Site3D Ms → G) → (ZMod n → Link3D Ms → G) → ℝ := fun T' S' ↦
    (∏ s : ZMod n, tempW G (step0 G w) (T' s) (S' s) (S' (s + 1))) *
      (∏ s : ZMod n, spatW G w (S' s)) ^ 2
  have hw' : ∀ p, Continuous (step0 G w p) := continuous_step0 G hw
  have hcΨ' : Continuous (fun q : (ZMod n → Site3D Ms → G) × (ZMod n → Link3D Ms → G) ↦
      Ψ' q.1 q.2) :=
    (continuous_finsetProd _ fun s _ ↦ continuous_tempW_comp G hw'
      ((continuous_apply s).comp continuous_fst)
      ((continuous_apply s).comp continuous_snd)
      ((continuous_apply (s + 1)).comp continuous_snd)).mul
    ((continuous_finsetProd _ fun s _ ↦ continuous_spatW_comp G hw
      ((continuous_apply s).comp continuous_snd)).pow 2)
  let H : (ZMod n → Site3D Ms → G) → ℝ := fun T' ↦ ∫ S', Ψ' T' S' ∂(spaceHaar G n Ms)
  have hcH : Continuous H := continuous_integral_compact (spaceHaar G n Ms) Ψ' hcΨ'
  -- the right side is the integral of `H`
  have hR : ∫ q : (ZMod n → Site3D Ms → G) × (ZMod n → Link3D Ms → G),
        ∏ s : ZMod n, (tempW G (step0 G w) (q.1 s) (q.2 s) (q.2 (s + 1)) *
          spatW G (step0 G w) (q.2 s))
        ∂((timeHaar G n Ms).prod (spaceHaar G n Ms)) = ∫ T', H T' ∂(timeHaar G n Ms) := by
    have hpt : ∀ q : (ZMod n → Site3D Ms → G) × (ZMod n → Link3D Ms → G),
        ∏ s : ZMod n, (tempW G (step0 G w) (q.1 s) (q.2 s) (q.2 (s + 1)) *
          spatW G (step0 G w) (q.2 s)) = Ψ' q.1 q.2 := by
      intro q
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      exact spatW_step0 G w (q.2 s)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    exact integral_prod _ (integrable_of_continuous_compact _ hcΨ')
  rw [hR]
  -- the left side: Fubini, then the even and odd variables of each kind of link
  let F : (ZMod (2 * n) → Site3D Ms → G) → (ZMod (2 * n) → Link3D Ms → G) → ℝ := fun T S ↦
    (∏ t : ZMod (2 * n), tempW G w (T t) (S t) (S (t + 1))) *
      (∏ s : ZMod n, spatW G w (S (dbl n s))) ^ 2
  have hcF : Continuous (fun p : (ZMod (2 * n) → Site3D Ms → G) ×
      (ZMod (2 * n) → Link3D Ms → G) ↦ F p.1 p.2) :=
    (continuous_finsetProd _ fun t _ ↦ continuous_tempW_comp G hw
      ((continuous_apply t).comp continuous_fst)
      ((continuous_apply t).comp continuous_snd)
      ((continuous_apply (t + 1)).comp continuous_snd)).mul
    ((continuous_finsetProd _ fun s _ ↦ continuous_spatW_comp G hw
      ((continuous_apply (dbl n s)).comp continuous_snd)).pow 2)
  have hL : ∫ p : (ZMod (2 * n) → Site3D Ms → G) × (ZMod (2 * n) → Link3D Ms → G),
        (∏ t : ZMod (2 * n), tempW G w (p.1 t) (p.2 t) (p.2 (t + 1))) *
          (∏ s : ZMod n, spatW G w (p.2 (dbl n s))) ^ 2
        ∂((timeHaar G (2 * n) Ms).prod (spaceHaar G (2 * n) Ms)) =
      ∫ T, ∫ S, F T S ∂(spaceHaar G (2 * n) Ms) ∂(timeHaar G (2 * n) Ms) :=
    integral_prod _ (integrable_of_continuous_compact _ hcF)
  rw [hL]
  have hmT := measurePreserving_eoSplit n (Site3D Ms → G) (siteHaar3D G Ms)
  have hmS := measurePreserving_eoSplit n (Link3D Ms → G) (sliceHaar3D G Ms)
  rw [← hmT.integral_comp' (fun T ↦ ∫ S, F T S ∂(spaceHaar G (2 * n) Ms))]
  -- the inner integral over the spatial links, the odd slices first
  have hinner : ∀ x : (ZMod n → Site3D Ms → G) × (ZMod n → Site3D Ms → G),
      ∫ S, F (eoSplit n (Site3D Ms → G) x) S ∂(spaceHaar G (2 * n) Ms) = H (x.1 * x.2) := by
    rintro ⟨Te, To⟩
    rw [← hmS.integral_comp' (fun S ↦ F (eoSplit n (Site3D Ms → G) (Te, To)) S)]
    have hΨ : ∀ y : (ZMod n → Link3D Ms → G) × (ZMod n → Link3D Ms → G),
        F (eoSplit n (Site3D Ms → G) (Te, To)) (eoSplit n (Link3D Ms → G) y) =
          (∏ s : ZMod n, (tempW G w (Te s) (y.1 s) (y.2 s) *
            tempW G w (To s) (y.2 s) (y.1 (s + 1)))) *
            (∏ s : ZMod n, spatW G w (y.1 s)) ^ 2 := by
      rintro ⟨Se, So⟩
      show (∏ t : ZMod (2 * n), tempW G w (eoSplit n (Site3D Ms → G) (Te, To) t)
          (eoSplit n (Link3D Ms → G) (Se, So) t) (eoSplit n (Link3D Ms → G) (Se, So) (t + 1))) *
          (∏ s : ZMod n, spatW G w (eoSplit n (Link3D Ms → G) (Se, So) (dbl n s))) ^ 2 =
        (∏ s : ZMod n, (tempW G w (Te s) (Se s) (So s) *
            tempW G w (To s) (So s) (Se (s + 1)))) *
            (∏ s : ZMod n, spatW G w (Se s)) ^ 2
      rw [prod_zmod_two_mul n]
      simp only [eoSplit_even, eoSplit_odd, ← dbl_succ]
    rw [integral_congr_ae (Filter.Eventually.of_forall hΨ)]
    have hc2 : Continuous (fun y : (ZMod n → Link3D Ms → G) × (ZMod n → Link3D Ms → G) ↦
        (∏ s : ZMod n, (tempW G w (Te s) (y.1 s) (y.2 s) *
            tempW G w (To s) (y.2 s) (y.1 (s + 1)))) *
            (∏ s : ZMod n, spatW G w (y.1 s)) ^ 2) :=
      (continuous_finsetProd _ fun s _ ↦
        (continuous_tempW_comp G hw continuous_const
          ((continuous_apply s).comp continuous_fst)
          ((continuous_apply s).comp continuous_snd)).mul
        (continuous_tempW_comp G hw continuous_const
          ((continuous_apply s).comp continuous_snd)
          ((continuous_apply (s + 1)).comp continuous_fst))).mul
      ((continuous_finsetProd _ fun s _ ↦ continuous_spatW_comp G hw
        ((continuous_apply s).comp continuous_fst)).pow 2)
    rw [integral_prod _ (integrable_of_continuous_compact _ hc2)]
    show ∫ Se, ∫ So, (∏ s : ZMod n, (tempW G w (Te s) (Se s) (So s) *
        tempW G w (To s) (So s) (Se (s + 1)))) *
        (∏ s : ZMod n, spatW G w (Se s)) ^ 2 ∂(spaceHaar G n Ms) ∂(spaceHaar G n Ms) =
      ∫ S', (∏ s : ZMod n, tempW G (step0 G w) ((Te * To) s) (S' s) (S' (s + 1))) *
        (∏ s : ZMod n, spatW G w (S' s)) ^ 2 ∂(spaceHaar G n Ms)
    refine integral_congr_ae (Filter.Eventually.of_forall fun Se ↦ ?_)
    show ∫ So, (∏ s : ZMod n, (tempW G w (Te s) (Se s) (So s) *
        tempW G w (To s) (So s) (Se (s + 1)))) *
        (∏ s : ZMod n, spatW G w (Se s)) ^ 2 ∂(spaceHaar G n Ms) =
      (∏ s : ZMod n, tempW G (step0 G w) ((Te * To) s) (Se s) (Se (s + 1))) *
        (∏ s : ZMod n, spatW G w (Se s)) ^ 2
    rw [integral_mul_const]
    congr 1
    rw [integral_fintype_prod_eq_prod (fun (s : ZMod n) (V : Link3D Ms → G) ↦
      tempW G w (Te s) (Se s) V * tempW G w (To s) V (Se (s + 1)))]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    exact integral_tempW_mul_tempW G hconj (Te s) (To s) (Se s) (Se (s + 1))
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  exact integral_mul_collapse (timeHaar G n Ms) hcH

/-- **THE STEP ON THE AXIS `0`, EXACT.** For plaquette weights that may depend on the plane:
if the weights of the three planes that contain the axis `0` are continuous nonnegative class
functions and the other three are continuous, then the partition function on the lattice with
`2 n` time slices is at most the partition function of the weight `step0 w` on the lattice with
`n` time slices and the same slice. There is no constant in the inequality. -/
theorem planePartition4D_axis0_step {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ (a : Fin 3) (g : G), 0 ≤ w (tempPlane a) g)
    (hconj : ∀ (a : Fin 3) (g u : G), w (tempPlane a) (g * u * g⁻¹) = w (tempPlane a) u) :
    planePartition4D G w (cons4 (2 * n) Ms) ≤ planePartition4D G (step0 G w) (cons4 n Ms) := by
  rw [planePartition4D_slice, planePartition4D_slice]
  exact (bondMove_slice G n hw hpos).trans_eq (decimate_slice G n hw hconj)

/-- **THE STEP ON THE AXIS `0` FOR THE WILSON PARTITION FUNCTION OF THE TREE.** For every compact
group, every continuous class function `s` and every real `β`. -/
theorem wilsonPartition4D_axis0_step {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (β : ℝ) :
    wilsonPartition4D G s β (cons4 (2 * n) Ms) ≤
      planePartition4D G (step0 G (fun _ g ↦ Real.exp (β * s g))) (cons4 n Ms) := by
  rw [wilsonPartition4D_eq_planePartition4D]
  exact planePartition4D_axis0_step G n
    (fun _ ↦ Real.continuous_exp.comp (continuous_const.mul hs))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ g u ↦ by simp only [hsc])

end Decimation

#print axioms bondMove_slice
#print axioms decimate_slice
#print axioms planePartition4D_axis0_step
#print axioms wilsonPartition4D_axis0_step

/-! ## Part 6. Corollaries: the swap-defect boxes, the Wilson form for every group, and the
form with a free constant -/

section Corollaries

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The partition function depends on the sides only. -/
lemma planePartition4D_congr_sides (w : Plane4 → G → ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [h1 : ∀ μ, NeZero (N₁ μ)] [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) :
    planePartition4D G w N₁ = planePartition4D G w N₂ := by
  subst h
  rfl

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_planeBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) :
    Continuous (planeBoltzmann4D G w : (Link4D N → G) → ℝ) := by
  unfold planeBoltzmann4D
  exact continuous_finsetProd _ fun p _ ↦ (hw p.2).comp (continuous_plaquetteHolonomy4D G p)

/-- The partition function is monotone in the weight on nonnegative weights. -/
theorem planePartition4D_mono {w w' : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hw' : ∀ p, Continuous (w' p)) (h0 : ∀ p g, 0 ≤ w p g) (hle : ∀ p g, w p g ≤ w' p g)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    planePartition4D G w N ≤ planePartition4D G w' N := by
  unfold planePartition4D
  refine integral_mono (integrable_continuous_linkHaar4D G (continuous_planeBoltzmann4D G hw))
    (integrable_continuous_linkHaar4D G (continuous_planeBoltzmann4D G hw')) fun U ↦ ?_
  unfold planeBoltzmann4D
  exact prod_le_prod_real Finset.univ _ _ (fun p _ ↦ h0 _ _) (fun p _ ↦ hle _ _)

lemma boxFull4D_eq_cons4 (L : ℕ) : boxFull4D L = cons4 (2 * L) (fun _ ↦ 2 * L) := by
  funext μ
  fin_cases μ <;> rfl

lemma boxHalf4D_eq_cons4 (L : ℕ) : boxHalf4D L = cons4 L (fun _ ↦ 2 * L) := by
  funext μ
  fin_cases μ <;> rfl

/-- **THE TWO BOXES OF THE SWAP DEFECT.** The full box `(2L)⁴` is the half box `L × (2L)³` with
the axis `0` doubled, so the step on the axis `0` bounds the partition function of the full box by
a partition function ON THE HALF BOX with the transformed weight. -/
theorem wilsonPartition4D_boxFull_le {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (β : ℝ) (L : ℕ) [NeZero L] :
    wilsonPartition4D G s β (boxFull4D L) ≤
      planePartition4D G (step0 G (fun _ g ↦ Real.exp (β * s g))) (boxHalf4D L) := by
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) := fun _ ↦ inferInstance
  rw [wilsonPartition4D_congr_sides G (boxFull4D_eq_cons4 L),
    planePartition4D_congr_sides G _ (boxHalf4D_eq_cons4 L)]
  exact wilsonPartition4D_axis0_step G L hs hsc β

/-- **A LOWER BOUND OF THE SWAP DEFECT BY TWO PARTITION FUNCTIONS OF THE HALF BOX.** This is the
hot direction: it bounds the defect from below. It is not a rung and gives no cold box. -/
theorem swapDefect4D_ge_of_step {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (planePartition4D G (step0 G (fun _ g ↦ Real.exp (β * s g))) (boxHalf4D L)) ≤
      swapDefect4D G s β L := by
  have : NeZero L := ⟨hL.ne'⟩
  rw [swapDefect4D_of_nonneg G s hβ hL]
  have hpos : 0 < wilsonPartition4D G s β (boxFull4D L) := wilsonPartition4D_pos G hs β _
  have hle := wilsonPartition4D_boxFull_le G hs hsc β L
  have hlog := Real.log_le_log hpos hle
  linarith

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- For every unitary representation of every group:
`Re χ (x y⁻¹) + Re χ (y) ≤ 3 d / 2 + Re χ (x) / 2`. -/
lemma charPlaq_mul_inv_add_le {d : ℕ} (R : ContUnitaryRep G d) (x y : G) :
    charPlaq G R (x * y⁻¹) + charPlaq G R y ≤ 3 * (d : ℝ) / 2 + charPlaq G R x / 2 := by
  have hI := shiftedChar_mul_inv_eq_sum G R
  have h1 : charPlaq G R (1 : G) = (d : ℝ) := by
    unfold charPlaq ContUnitaryRep.char
    rw [R.ρ_one]
    simp
  have hs1 : shiftedChar G R (1 : G) = 2 * (d : ℝ) + 1 := by
    unfold shiftedChar
    rw [h1]
    ring
  have hyx := hI y x
  have hy1 := hI y 1
  have hx1 := hI x 1
  have hyy := hI y y
  have hxx := hI x x
  have h11 := hI 1 1
  simp only [inv_one, mul_one, mul_inv_cancel] at hy1 hx1 hyy hxx h11
  rw [hs1] at hyy hxx h11
  have hinv : charPlaq G R (y * x⁻¹) = charPlaq G R (x * y⁻¹) := by
    rw [← charPlaq_inv G R (x * y⁻¹)]
    congr 1
    group
  have hsq : 0 ≤ ∑ α : BaseMode d,
      (2 * baseModeFn G R α y - baseModeFn G R α x - baseModeFn G R α 1) ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ sq_nonneg _
  have hexp : ∑ α : BaseMode d,
      (2 * baseModeFn G R α y - baseModeFn G R α x - baseModeFn G R α 1) ^ 2 =
      4 * (∑ α : BaseMode d, baseModeFn G R α y * baseModeFn G R α y) +
        (∑ α : BaseMode d, baseModeFn G R α x * baseModeFn G R α x) +
        (∑ α : BaseMode d, baseModeFn G R α 1 * baseModeFn G R α 1) -
        4 * (∑ α : BaseMode d, baseModeFn G R α y * baseModeFn G R α x) -
        4 * (∑ α : BaseMode d, baseModeFn G R α y * baseModeFn G R α 1) +
        2 * (∑ α : BaseMode d, baseModeFn G R α x * baseModeFn G R α 1) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hexp, ← hyy, ← hxx, ← h11, ← hyx, ← hy1, ← hx1] at hsq
  unfold shiftedChar at hsq
  rw [hinv] at hsq
  linarith

omit [T2Space G] [SecondCountableTopology G] in
/-- **The convolution of two Wilson weights, for every compact group**: at most the Wilson
weight of half the coupling times `exp (3 d a / 2)`. -/
lemma hconv_wilson_le {d : ℕ} (R : ContUnitaryRep G d) {a : ℝ} (ha : 0 ≤ a) (x : G) :
    hconv G (fun g ↦ Real.exp (a * charPlaq G R g)) (fun g ↦ Real.exp (a * charPlaq G R g)) x ≤
      Real.exp (3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x) := by
  unfold hconv
  have hpt : ∀ y : G, Real.exp (a * charPlaq G R (x * y⁻¹)) * Real.exp (a * charPlaq G R y) ≤
      Real.exp (3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x) := by
    intro y
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h := charPlaq_mul_inv_add_le G R x y
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  have hcont : Continuous (fun y : G ↦
      Real.exp (a * charPlaq G R (x * y⁻¹)) * Real.exp (a * charPlaq G R y)) :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_charPlaq G R).comp
      (continuous_const.mul continuous_inv)))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R)))
  have h := integral_mono (continuous_integrable_probHaar hcont)
    (integrable_const (μ := probHaar G) (Real.exp (3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x)))
    hpt
  simpa using h

/-- The anisotropic Wilson weight after one step on the axis `0`: half the coupling and the
constant `3 d β / 2` on the planes that contain the axis `0`, twice the coupling on the others. -/
def anisoWilson {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) : Plane4 → G → ℝ := fun p g ↦
  if p.1.1 = 0 then Real.exp (3 * (d : ℝ) * β / 2 + β / 2 * charPlaq G R g)
  else Real.exp (2 * β * charPlaq G R g)

variable (n : ℕ) [NeZero n] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- **THE WILSON FORM OF THE STEP, THE SAME FOR EVERY COMPACT GROUP.** For every compact group,
every continuous unitary representation of dimension `d` and every `β ≥ 0`: the Wilson partition
function with `2 n` time slices is at most the partition function, with `n` time slices, of the
anisotropic Wilson weight with coupling `β / 2` on the planes of the axis `0` and `2 β` on the
others. The couplings do not depend on the group. -/
theorem wilsonPartition4D_axis0_step_wilson {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) :
    wilsonPartition4D G (charPlaq G R) β (cons4 (2 * n) Ms) ≤
      planePartition4D G (anisoWilson G R β) (cons4 n Ms) := by
  refine (wilsonPartition4D_axis0_step G n (continuous_charPlaq G R)
    (fun g u ↦ charPlaq_conj G R g u) β).trans ?_
  have hc : Continuous (fun g : G ↦ Real.exp (β * charPlaq G R g)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))
  refine planePartition4D_mono G (continuous_step0 G fun _ ↦ hc) ?_
    (step0_nonneg G fun _ _ ↦ (Real.exp_pos _).le) ?_ _
  · intro p
    unfold anisoWilson
    split_ifs with h
    · exact Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul (continuous_charPlaq G R)))
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))
  · intro p g
    unfold step0 anisoWilson
    split_ifs with h
    · exact hconv_wilson_le G R hβ g
    · show Real.exp (β * charPlaq G R g) ^ 2 ≤ Real.exp (2 * β * charPlaq G R g)
      rw [← Real.exp_nat_mul]
      refine le_of_eq (congrArg Real.exp ?_)
      push_cast
      ring

/-- **THE FORM WITH A FREE CONSTANT HOLDS FOR EVERY PAIR OF COUPLINGS AND EVERY PAIR OF BOXES.**
For every compact group and every bounded continuous single-plaquette function: any Wilson
partition function is at most any other times the exponential of a multiple of the numbers of
plaquettes. An inequality of this form therefore defines no shift of the coupling. -/
theorem wilsonPartition4D_le_const_mul {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (hB0 : 0 ≤ B) (β β' : ℝ)
    (N₁ N₂ : Fin 4 → ℕ) [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] :
    wilsonPartition4D G s β' N₁ ≤
      Real.exp (|β'| * B * (6 * ∏ μ : Fin 4, (N₁ μ : ℝ)) + |β| * B * (6 * ∏ μ : Fin 4, (N₂ μ : ℝ))) *
        wilsonPartition4D G s β N₂ := by
  have h1 := (wilsonPartition4D_bounds G hs hB hB0 β' N₁).2
  have h2 := (wilsonPartition4D_bounds G hs hB hB0 β N₂).1
  have hp : 0 < Real.exp (|β'| * B * (6 * ∏ μ : Fin 4, (N₁ μ : ℝ))) := Real.exp_pos _
  calc wilsonPartition4D G s β' N₁
      ≤ Real.exp (|β'| * B * (6 * ∏ μ : Fin 4, (N₁ μ : ℝ))) := h1
    _ = Real.exp (|β'| * B * (6 * ∏ μ : Fin 4, (N₁ μ : ℝ)) +
          |β| * B * (6 * ∏ μ : Fin 4, (N₂ μ : ℝ))) *
          Real.exp (-|β| * B * (6 * ∏ μ : Fin 4, (N₂ μ : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (|β'| * B * (6 * ∏ μ : Fin 4, (N₁ μ : ℝ)) +
          |β| * B * (6 * ∏ μ : Fin 4, (N₂ μ : ℝ))) * wilsonPartition4D G s β N₂ :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

end Corollaries

#print axioms wilsonPartition4D_boxFull_le
#print axioms swapDefect4D_ge_of_step
#print axioms wilsonPartition4D_axis0_step_wilson
#print axioms wilsonPartition4D_le_const_mul

end

end Aperanton.BondMoveDecimation4D
