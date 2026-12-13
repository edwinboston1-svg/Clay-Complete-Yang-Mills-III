/-
  Aperanton/LayerReflectionForm4D.lean -- THE REFLECTION THROUGH A LAYER AS A POSITIVE FORM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 101
  (staked before this module, commit 03dfe9921f), rows LF1 to LF5, at the level of the blocks of
  LayerBlockSplit4D.  It serves the record's 5.1 (ii) through input 4 of Claim F of the slope
  page and nothing else.

  The torus is `cons4 (2 (m + 1)) Ms` with `0 < m`: two blocks of at least two slices.  The
  plane of the reflection lies half a layer below the bottom slice of the first block.

  Part 1.  The algebra of a layer of time-like plaquettes: a gauge transformation of the upper
    slice is a multiplication of the time-like links; the layer read downwards.
  Part 2.  `gaugeBot`: the gauge transformation at the sites of the bottom slice of a block,
    measure preserving (LF1).
  Part 3.  `revBlock`: the reversal of a block in time, an involution, measure preserving (LF1).
  Part 4.  The weight of a block is invariant under both (LF1); the three kernels through which
    the weight of the two cut layers becomes the product of the link kernels of the two cut
    slices.
  Part 5.  A form moved along measure preserving maps of one of its variables.
  Part 6.  **LF2**: `integral_wilson_eq_form`, the integral of Wilson's weight times
    `A (block 1) * B (reversed block 2)` is the form of the kernel `kMir` on `A * halfW` and
    `B * halfW`.  Wilson's weight itself, Fubini and Haar invariance: no cut link is fixed by
    hand and no trace formula is used.
  Part 7.  For a plaquette function with features, `s (g u⁻¹) = ∑ j, b j g * b j u`: `kMir` is
    the exponential of a feature kernel; **LF3** positivity, **LF4** the Schwarz inequality.
  Part 8.  **LF5**: the shift inequality for a combination of products of one feature of each of
    four distinct links of the bottom slice (PositiveFormShift's `shift_exp_weight`).

  What is NOT in this module.  The instance for the character of a unitary carrier (LF6), the
  reading of the reversal as the kernel's reflection of configurations (LF7) and the statements
  for functions of the configuration: the next module.  Inputs 1, 3a and 3b of Claim F and (V).
  Nothing of the record's 5.1 is shortened by this module.  The four-dimensional continuum gap
  is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LayerBlockSplit4D
import Aperanton.PositiveFormShift

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory

namespace Aperanton.LayerReflectionForm4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift

noncomputable section

/-! ## Part 1. The algebra of a layer -/

section LayerAlgebra

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The weight of a layer whose time-like links are trivial: the link kernel of two slices. -/
def linkK (w : Plane4 → G → ℝ) (V V' : Link3D Ms → G) : ℝ := tempW G w 1 V V'

lemma linkK_eq (w : Plane4 → G → ℝ) (V V' : Link3D Ms → G) :
    linkK w V V' = ∏ e : Link3D Ms, w (tempPlane e.2) (V' e * (V e)⁻¹) := by
  unfold linkK tempW
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [Pi.one_apply, one_mul, inv_one, mul_one]

/-- A gauge transformation of the upper slice of a layer is a multiplication of its time-like
links on the right. -/
lemma tempW_gauge_upper (w : Plane4 → G → ℝ) (τ g : Site3D Ms → G) (V V' : Link3D Ms → G) :
    tempW G w τ V (gauge3D g V') = tempW G w (τ * g) V V' := by
  unfold tempW
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  congr 1
  simp only [gauge3D, Pi.mul_apply]
  group

/-- A gauge transformation of the lower slice of a layer, with the multiplication of its
time-like links on the left, leaves the layer unchanged, for a class function. -/
lemma tempW_gauge_lower {w : Plane4 → G → ℝ} (hconj : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u)
    (τ g : Site3D Ms → G) (V V' : Link3D Ms → G) :
    tempW G w (g * τ) (gauge3D g V) V' = tempW G w τ V V' := by
  unfold tempW
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← hconj (tempPlane e.2) (g e.1)
    (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)]
  congr 1
  simp only [gauge3D, Pi.mul_apply]
  group

/-- A layer read downwards: the time-like links inverted and the two slices exchanged. -/
lemma tempW_inv_swap {w : Plane4 → G → ℝ} (hconj : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u)
    (hinv : ∀ p (u : G), w p u⁻¹ = w p u) (τ : Site3D Ms → G) (V V' : Link3D Ms → G) :
    tempW G w τ⁻¹ V' V = tempW G w τ V V' := by
  unfold tempW
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← hinv (tempPlane e.2) (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹),
    ← hconj (tempPlane e.2) (τ e.1)⁻¹
      (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)⁻¹]
  congr 1
  simp only [Pi.inv_apply]
  group

/-- The plaquettes of a slice do not see a gauge transformation, for a class function. -/
lemma spatW_gauge {w : Plane4 → G → ℝ} (hconj : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u)
    (g : Site3D Ms → G) (V : Link3D Ms → G) : spatW G w (gauge3D g V) = spatW G w V := by
  unfold spatW
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy3D_gauge3D, hconj]

end LayerAlgebra

/-- Wilson's weight is continuous. -/
lemma continuous_wilsonP {G : Type*} [TopologicalSpace G] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (p : Plane4) : Continuous (wilsonP s β p) :=
  Real.continuous_exp.comp (continuous_const.mul hs)

/-- Wilson's weight of a class function is a class function. -/
lemma wilsonP_conj {G : Type*} [Group G] {s : G → ℝ}
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) (β : ℝ) (p : Plane4) (a u : G) :
    wilsonP s β p (a * u * a⁻¹) = wilsonP s β p u :=
  congrArg (fun t ↦ Real.exp (β * t)) (hconj a u)

/-- Wilson's weight of a function that does not see the inversion does not see it. -/
lemma wilsonP_inv {G : Type*} [Group G] {s : G → ℝ} (hinv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (p : Plane4) (u : G) : wilsonP s β p u⁻¹ = wilsonP s β p u :=
  congrArg (fun t ↦ Real.exp (β * t)) (hinv u)

/-! ## Part 2. The gauge transformation of the bottom slice of a block (LF1) -/

section GaugeBot

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ}

/-- The coordinate maps of the gauge transformation at the sites of the bottom slice of a
block. -/
def gbCoord (hm : 0 < m) (g : Site3D Ms → G) : BlockIdx Ms m → G → G :=
  Sum.elim
    (fun (je : Fin (m + 1) × Link3D Ms) (u : G) ↦
      if je.1 = 0 then g je.2.1 * u * (g (shiftSite3D je.2.1 je.2.2))⁻¹ else u)
    (Sum.elim
      (fun (jy : Fin m × Site3D Ms) (u : G) ↦ if jy.1 = ⟨0, hm⟩ then g jy.2 * u else u)
      (fun (_ : Site3D Ms) (u : G) ↦ u))

lemma gbCoord_slice (hm : 0 < m) (g : Site3D Ms → G) (j : Fin (m + 1)) (e : Link3D Ms)
    (u : G) :
    gbCoord hm g (Sum.inl (j, e)) u =
      if j = 0 then g e.1 * u * (g (shiftSite3D e.1 e.2))⁻¹ else u := rfl

lemma gbCoord_inner (hm : 0 < m) (g : Site3D Ms → G) (j : Fin m) (y : Site3D Ms) (u : G) :
    gbCoord hm g (Sum.inr (Sum.inl (j, y))) u = if j = ⟨0, hm⟩ then g y * u else u := rfl

/-- The gauge transformation at the sites of the bottom slice of a block, on the links of the
block: the bottom slice is transformed and the time-like links above it are multiplied on the
left. The cut links of the block below are not links of the block. -/
def gaugeBot (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m) : Block G Ms m :=
  fun i ↦ gbCoord hm g i (x i)

lemma bS_gaugeBot_zero (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m) :
    bS (gaugeBot hm g x) 0 = gauge3D g (bS x 0) :=
  funext fun e ↦ (gbCoord_slice hm g 0 e (x (Sum.inl (0, e)))).trans (ite_eq_left rfl)

lemma bS_gaugeBot_of_ne (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m)
    {j : Fin (m + 1)} (hj : j ≠ 0) : bS (gaugeBot hm g x) j = bS x j :=
  funext fun e ↦ (gbCoord_slice hm g j e (x (Sum.inl (j, e)))).trans (ite_eq_right hj)

lemma bI_gaugeBot_zero (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m) :
    bI (gaugeBot hm g x) ⟨0, hm⟩ = g * bI x ⟨0, hm⟩ :=
  funext fun y ↦
    (gbCoord_inner hm g ⟨0, hm⟩ y (x (Sum.inr (Sum.inl (⟨0, hm⟩, y))))).trans (ite_eq_left rfl)

lemma bI_gaugeBot_of_ne (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m) {j : Fin m}
    (hj : j ≠ ⟨0, hm⟩) : bI (gaugeBot hm g x) j = bI x j :=
  funext fun y ↦ (gbCoord_inner hm g j y (x (Sum.inr (Sum.inl (j, y))))).trans (ite_eq_right hj)

lemma bC_gaugeBot (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m) :
    bC (gaugeBot hm g x) = bC x := rfl

end GaugeBot

lemma measurePreserving_gbCoord (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Ms : Fin 3 → ℕ} {m : ℕ} (hm : 0 < m) (g : Site3D Ms → G) (i : BlockIdx Ms m) :
    MeasurePreserving (gbCoord hm g i) (probHaar G) (probHaar G) := by
  have hL : ∀ a : G, MeasurePreserving (fun u : G ↦ a * u) (probHaar G) (probHaar G) :=
    fun a ↦ ⟨measurable_const_mul a, probHaar_mul_left G a⟩
  have hR : ∀ a : G, MeasurePreserving (fun u : G ↦ u * a) (probHaar G) (probHaar G) :=
    fun a ↦ ⟨measurable_mul_const a, probHaar_mul_right G a⟩
  rcases i with ⟨j, e⟩ | ⟨j, y⟩ | y
  · by_cases hj : j = 0
    · have hf : gbCoord hm g (Sum.inl (j, e)) =
          (fun u : G ↦ u * (g (shiftSite3D e.1 e.2))⁻¹) ∘ fun u : G ↦ g e.1 * u :=
        funext fun u ↦ (gbCoord_slice hm g j e u).trans (ite_eq_left hj)
      rw [hf]
      exact (hR _).comp (hL _)
    · have hf : gbCoord hm g (Sum.inl (j, e)) = id :=
        funext fun u ↦ (gbCoord_slice hm g j e u).trans (ite_eq_right hj)
      rw [hf]
      exact MeasurePreserving.id _
  · by_cases hj : j = ⟨0, hm⟩
    · have hf : gbCoord hm g (Sum.inr (Sum.inl (j, y))) = fun u : G ↦ g y * u :=
        funext fun u ↦ (gbCoord_inner hm g j y u).trans (ite_eq_left hj)
      rw [hf]
      exact hL _
    · have hf : gbCoord hm g (Sum.inr (Sum.inl (j, y))) = id :=
        funext fun u ↦ (gbCoord_inner hm g j y u).trans (ite_eq_right hj)
      rw [hf]
      exact MeasurePreserving.id _
  · have hf : gbCoord hm g (Sum.inr (Sum.inr y)) = id := rfl
    rw [hf]
    exact MeasurePreserving.id _

/-- **LF1.** The gauge transformation of the bottom slice preserves the measure of a block. -/
theorem measurePreserving_gaugeBot (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {m : ℕ} (hm : 0 < m) (g : Site3D Ms → G) :
    MeasurePreserving (gaugeBot hm g) (blockHaar G Ms m) (blockHaar G Ms m) := by
  unfold blockHaar
  exact measurePreserving_pi (fun _ : BlockIdx Ms m ↦ probHaar G) (fun _ ↦ probHaar G)
    (fun i ↦ measurePreserving_gbCoord G hm g i)

/-! ## Part 3. The reversal of a block in time (LF1) -/

/-- The reversal of the indices of a block: the slices in the reverse order, the inner
time-like links in the reverse order, the cut links in place. -/
def revIdx (Ms : Fin 3 → ℕ) (m : ℕ) : BlockIdx Ms m → BlockIdx Ms m :=
  Sum.elim (fun je : Fin (m + 1) × Link3D Ms ↦ Sum.inl (je.1.rev, je.2))
    (Sum.elim (fun jy : Fin m × Site3D Ms ↦ Sum.inr (Sum.inl (jy.1.rev, jy.2)))
      (fun y : Site3D Ms ↦ Sum.inr (Sum.inr y)))

lemma revIdx_involutive (Ms : Fin 3 → ℕ) (m : ℕ) : Function.Involutive (revIdx Ms m) := by
  rintro (⟨j, e⟩ | ⟨j, y⟩ | y)
  · exact congrArg (fun k ↦ (Sum.inl (k, e) : BlockIdx Ms m)) (Fin.rev_rev j)
  · exact congrArg (fun k ↦ (Sum.inr (Sum.inl (k, y)) : BlockIdx Ms m)) (Fin.rev_rev j)
  · rfl

/-- The reversal of the indices of a block as a permutation. -/
def revEquiv (Ms : Fin 3 → ℕ) (m : ℕ) : BlockIdx Ms m ≃ BlockIdx Ms m :=
  (revIdx_involutive Ms m).toPerm (revIdx Ms m)

section Reversal

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ}

/-- The coordinate maps of the reversal: the inner time-like links are inverted. -/
def rvCoord : BlockIdx Ms m → G → G :=
  Sum.elim (fun (_ : Fin (m + 1) × Link3D Ms) (u : G) ↦ u)
    (Sum.elim (fun (_ : Fin m × Site3D Ms) (u : G) ↦ u⁻¹) (fun (_ : Site3D Ms) (u : G) ↦ u))

/-- The reversal of a block in time: the slice `j` becomes the slice `m - j`, the inner
time-like links are reversed and inverted, the cut links stay. -/
def revBlock (x : Block G Ms m) : Block G Ms m := fun i ↦ rvCoord i (x (revIdx Ms m i))

lemma bS_revBlock (x : Block G Ms m) (j : Fin (m + 1)) : bS (revBlock x) j = bS x j.rev := rfl

lemma bI_revBlock (x : Block G Ms m) (j : Fin m) : bI (revBlock x) j = (bI x j.rev)⁻¹ := rfl

lemma bC_revBlock (x : Block G Ms m) : bC (revBlock x) = bC x := rfl

/-- The reversal is an involution. -/
lemma revBlock_revBlock (x : Block G Ms m) : revBlock (revBlock x) = x := by
  funext i
  rcases i with ⟨j, e⟩ | ⟨j, y⟩ | y
  · change x (Sum.inl (j.rev.rev, e)) = x (Sum.inl (j, e))
    rw [Fin.rev_rev]
  · change ((x (Sum.inr (Sum.inl (j.rev.rev, y))))⁻¹)⁻¹ = x (Sum.inr (Sum.inl (j, y)))
    rw [inv_inv, Fin.rev_rev]
  · rfl

lemma continuous_revBlock [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (revBlock : Block G Ms m → Block G Ms m) := by
  refine continuous_pi fun i ↦ ?_
  rcases i with je | jy | y
  · exact continuous_apply (revIdx Ms m (Sum.inl je))
  · exact (continuous_apply (revIdx Ms m (Sum.inr (Sum.inl jy)))).inv
  · exact continuous_apply (revIdx Ms m (Sum.inr (Sum.inr y)))

end Reversal

lemma measurePreserving_rvCoord (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Ms : Fin 3 → ℕ} {m : ℕ} (i : BlockIdx Ms m) :
    MeasurePreserving (rvCoord (G := G) i) (probHaar G) (probHaar G) := by
  rcases i with je | jy | y
  · have hf : rvCoord (G := G) (Sum.inl je : BlockIdx Ms m) = id := rfl
    rw [hf]
    exact MeasurePreserving.id _
  · have hf : rvCoord (G := G) (Sum.inr (Sum.inl jy) : BlockIdx Ms m) = Inv.inv := rfl
    rw [hf]
    exact ⟨continuous_inv.measurable, probHaar_inv G⟩
  · have hf : rvCoord (G := G) (Sum.inr (Sum.inr y) : BlockIdx Ms m) = id := rfl
    rw [hf]
    exact MeasurePreserving.id _

/-- **LF1.** The reversal preserves the measure of a block. -/
theorem measurePreserving_revBlock (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ) :
    MeasurePreserving (revBlock : Block G Ms m → Block G Ms m) (blockHaar G Ms m)
      (blockHaar G Ms m) := by
  have hfun : (revBlock : Block G Ms m → Block G Ms m) =
      (fun (a : Block G Ms m) (i : BlockIdx Ms m) ↦ rvCoord i (a i)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : BlockIdx Ms m ↦ G) (revEquiv Ms m)) := by
    funext x i
    change rvCoord i (x (revIdx Ms m i)) =
      rvCoord i (Equiv.piCongrLeft (fun _ : BlockIdx Ms m ↦ G) (revEquiv Ms m) x i)
    obtain ⟨a, rfl⟩ := (revEquiv Ms m).surjective i
    rw [Equiv.piCongrLeft_apply_apply]
    change rvCoord (revIdx Ms m a) (x (revIdx Ms m (revIdx Ms m a))) =
      rvCoord (revIdx Ms m a) (x a)
    rw [revIdx_involutive Ms m a]
  rw [hfun]
  unfold blockHaar
  exact (measurePreserving_pi (fun _ : BlockIdx Ms m ↦ probHaar G) (fun _ ↦ probHaar G)
      (fun i ↦ measurePreserving_rvCoord G i)).comp
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : BlockIdx Ms m ↦ probHaar G)
      (revEquiv Ms m))

/-! ## Part 4. The weight of a block under the two maps (LF1), and the three kernels -/

section BlockKernels

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}

/-- **LF1.** The weight of a block does not see a gauge transformation of its bottom slice. -/
theorem halfW_gaugeBot {w : Plane4 → G → ℝ} (hconj : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u)
    (hm : 0 < m) (g : Site3D Ms → G) (x : Block G Ms m) :
    halfW w (gaugeBot hm g x) = halfW w x := by
  have h1 : ∏ j : Fin m, tempW G w (bI (gaugeBot hm g x) j) (bS (gaugeBot hm g x) j.castSucc)
      (bS (gaugeBot hm g x) j.succ) =
      ∏ j : Fin m, tempW G w (bI x j) (bS x j.castSucc) (bS x j.succ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      have h0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
      rw [bI_gaugeBot_zero, h0, bS_gaugeBot_zero,
        bS_gaugeBot_of_ne hm g x (Fin.succ_ne_zero _), tempW_gauge_lower hconj]
    · have hc : j.castSucc ≠ (0 : Fin (m + 1)) := fun h ↦ by
        have hv : (j.castSucc : ℕ) = ((0 : Fin (m + 1)) : ℕ) := congrArg Fin.val h
        have hv' : (j : ℕ) = ((⟨0, hm⟩ : Fin m) : ℕ) := hv
        exact hj (Fin.ext hv')
      rw [bI_gaugeBot_of_ne hm g x hj, bS_gaugeBot_of_ne hm g x hc,
        bS_gaugeBot_of_ne hm g x (Fin.succ_ne_zero j)]
  have h2 : ∏ j : Fin (m + 1), spatW G w (bS (gaugeBot hm g x) j) =
      ∏ j : Fin (m + 1), spatW G w (bS x j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      rw [bS_gaugeBot_zero, spatW_gauge hconj]
    · rw [bS_gaugeBot_of_ne hm g x hj]
  unfold halfW
  rw [h1, h2]

/-- **LF1.** The weight of a block does not see its reversal in time. -/
theorem halfW_revBlock {w : Plane4 → G → ℝ} (hconj : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u)
    (hinv : ∀ p (u : G), w p u⁻¹ = w p u) (x : Block G Ms m) :
    halfW w (revBlock x) = halfW w x := by
  have h1 : ∏ j : Fin m, tempW G w (bI (revBlock x) j) (bS (revBlock x) j.castSucc)
      (bS (revBlock x) j.succ) =
      ∏ j : Fin m, tempW G w (bI x j) (bS x j.castSucc) (bS x j.succ) := by
    refine Eq.trans ?_ (Equiv.prod_comp Fin.revPerm
      (fun j : Fin m ↦ tempW G w (bI x j) (bS x j.castSucc) (bS x j.succ)))
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change tempW G w (bI (revBlock x) j) (bS (revBlock x) j.castSucc)
        (bS (revBlock x) j.succ) =
      tempW G w (bI x j.rev) (bS x j.rev.castSucc) (bS x j.rev.succ)
    rw [bI_revBlock, bS_revBlock, bS_revBlock, Fin.rev_castSucc, Fin.rev_succ,
      tempW_inv_swap hconj hinv]
  have h2 : ∏ j : Fin (m + 1), spatW G w (bS (revBlock x) j) =
      ∏ j : Fin (m + 1), spatW G w (bS x j) :=
    Equiv.prod_comp Fin.revPerm (fun j : Fin (m + 1) ↦ spatW G w (bS x j))
  unfold halfW
  rw [h1, h2]

/-- The weight of the cut layers after the cut links of the first block are taken out. -/
def kHalf (w : Plane4 → G → ℝ) (x x' : Block G Ms m) : ℝ :=
  linkK w (bS x (Fin.last m)) (bS x' 0) * tempW G w (bC x') (bS x' (Fin.last m)) (bS x 0)

/-- The weight of the cut layers after all the cut links are taken out: the link kernels from
the top slice of each block to the bottom slice of the other. -/
def kLink (w : Plane4 → G → ℝ) (x x' : Block G Ms m) : ℝ :=
  linkK w (bS x (Fin.last m)) (bS x' 0) * linkK w (bS x' (Fin.last m)) (bS x 0)

/-- The kernel of the reflection through the layer: the link kernels of the two top slices and
of the two bottom slices. -/
def kMir (w : Plane4 → G → ℝ) (x y : Block G Ms m) : ℝ :=
  linkK w (bS x (Fin.last m)) (bS y (Fin.last m)) * linkK w (bS y 0) (bS x 0)

/-- The gauge transformation of the bottom slice of the second block by the inverse of the cut
links of the first takes those cut links out of the weight. -/
lemma kRaw_gaugeBot_right (w : Plane4 → G → ℝ) (hm : 0 < m) (x x' : Block G Ms m) :
    kRaw w x (gaugeBot hm (bC x)⁻¹ x') = kHalf w x x' := by
  have hl : Fin.last m ≠ (0 : Fin (m + 1)) := fun h ↦ hm.ne' (congrArg Fin.val h)
  unfold kRaw kHalf linkK
  rw [bS_gaugeBot_zero, bC_gaugeBot, bS_gaugeBot_of_ne hm _ x' hl, tempW_gauge_upper,
    mul_inv_cancel]

/-- The same for the first block and the cut links of the second. -/
lemma kHalf_gaugeBot_left (w : Plane4 → G → ℝ) (hm : 0 < m) (x x' : Block G Ms m) :
    kHalf w (gaugeBot hm (bC x')⁻¹ x) x' = kLink w x x' := by
  have hl : Fin.last m ≠ (0 : Fin (m + 1)) := fun h ↦ hm.ne' (congrArg Fin.val h)
  unfold kHalf kLink linkK
  rw [bS_gaugeBot_zero, bS_gaugeBot_of_ne hm _ x hl, tempW_gauge_upper, mul_inv_cancel]

/-- The reversal of the second block exchanges its top and its bottom slice. -/
lemma kLink_revBlock_right (w : Plane4 → G → ℝ) (x y : Block G Ms m) :
    kLink w x (revBlock y) = kMir w x y := by
  unfold kLink kMir
  rw [bS_revBlock, bS_revBlock, Fin.rev_zero, Fin.rev_last]

section Continuity

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma kcont_kRaw {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    KCont (kRaw w : Block G Ms m → Block G Ms m → ℝ) := by
  have h1 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w (bC p.1) (bS p.1 (Fin.last m)) (bS p.2 0) :=
    continuous_tempW_comp G hw (continuous_bC.comp continuous_fst)
      ((continuous_bS (Fin.last m)).comp continuous_fst) ((continuous_bS 0).comp continuous_snd)
  have h2 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w (bC p.2) (bS p.2 (Fin.last m)) (bS p.1 0) :=
    continuous_tempW_comp G hw (continuous_bC.comp continuous_snd)
      ((continuous_bS (Fin.last m)).comp continuous_snd) ((continuous_bS 0).comp continuous_fst)
  exact h1.mul h2

lemma kcont_kHalf {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    KCont (kHalf w : Block G Ms m → Block G Ms m → ℝ) := by
  have h1 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w 1 (bS p.1 (Fin.last m)) (bS p.2 0) :=
    continuous_tempW_comp G hw continuous_const
      ((continuous_bS (Fin.last m)).comp continuous_fst) ((continuous_bS 0).comp continuous_snd)
  have h2 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w (bC p.2) (bS p.2 (Fin.last m)) (bS p.1 0) :=
    continuous_tempW_comp G hw (continuous_bC.comp continuous_snd)
      ((continuous_bS (Fin.last m)).comp continuous_snd) ((continuous_bS 0).comp continuous_fst)
  exact h1.mul h2

lemma kcont_kLink {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    KCont (kLink w : Block G Ms m → Block G Ms m → ℝ) := by
  have h1 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w 1 (bS p.1 (Fin.last m)) (bS p.2 0) :=
    continuous_tempW_comp G hw continuous_const
      ((continuous_bS (Fin.last m)).comp continuous_fst) ((continuous_bS 0).comp continuous_snd)
  have h2 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w 1 (bS p.2 (Fin.last m)) (bS p.1 0) :=
    continuous_tempW_comp G hw continuous_const
      ((continuous_bS (Fin.last m)).comp continuous_snd) ((continuous_bS 0).comp continuous_fst)
  exact h1.mul h2

lemma kcont_kMir {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    KCont (kMir w : Block G Ms m → Block G Ms m → ℝ) := by
  have h1 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w 1 (bS p.1 (Fin.last m)) (bS p.2 (Fin.last m)) :=
    continuous_tempW_comp G hw continuous_const
      ((continuous_bS (Fin.last m)).comp continuous_fst)
      ((continuous_bS (Fin.last m)).comp continuous_snd)
  have h2 : Continuous fun p : Block G Ms m × Block G Ms m ↦
      tempW G w 1 (bS p.2 0) (bS p.1 0) :=
    continuous_tempW_comp G hw continuous_const
      ((continuous_bS 0).comp continuous_snd) ((continuous_bS 0).comp continuous_fst)
  exact h1.mul h2

end Continuity

end BlockKernels

/-! ## Part 5. A form moved along measure preserving maps -/

/-- The integral of a continuous function along a measure preserving map. -/
lemma integral_comp_of_measurePreserving {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {φ : X → X} (hφ : MeasurePreserving φ μ μ)
    {f : X → ℝ} (hf : Continuous f) : ∫ x, f (φ x) ∂μ = ∫ x, f x ∂μ := by
  have hm : AEStronglyMeasurable f (Measure.map φ μ) := by
    rw [hφ.map_eq]
    exact hf.aestronglyMeasurable
  have h := MeasureTheory.integral_map hφ.aemeasurable hm
  rw [hφ.map_eq] at h
  exact h.symm

/-- The form with its two arguments exchanged is the form of the transposed kernel. -/
lemma form_swap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (Q : X → X → ℝ)
    (u v : X → ℝ) : form μ Q u v = form μ (fun x y ↦ Q y x) v u :=
  calc form μ Q u v
      = ∫ p : X × X, (fun q : X × X ↦ v q.1 * Q q.2 q.1 * u q.2) p.swap ∂(μ.prod μ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          (by ring : u p.1 * Q p.1 p.2 * v p.2 = v p.2 * Q p.1 p.2 * u p.1))
    _ = form μ (fun x y ↦ Q y x) v u :=
        integral_prod_swap (fun q : X × X ↦ v q.1 * Q q.2 q.1 * u q.2)

/-- The transposed kernel of a continuous kernel is continuous. -/
lemma kcont_swap {X : Type*} [TopologicalSpace X] {Q : X → X → ℝ} (hQ : KCont Q) :
    KCont (fun x y ↦ Q y x) :=
  hQ.comp continuous_swap

section FormMoves

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A change of the second variable of a form by measure preserving maps that may depend on
the first variable. -/
lemma form_comp_right {φ : X → X → X} (hφ : ∀ x, MeasurePreserving (φ x) μ μ)
    {Q Q' : X → X → ℝ} (hQ : KCont Q) (hQ' : KCont Q') {u v v' : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hv' : Continuous v')
    (hQφ : ∀ x y, Q x (φ x y) = Q' x y) (hvφ : ∀ x y, v (φ x y) = v' y) :
    form μ Q u v = form μ Q' u v' := by
  unfold form
  rw [integral_prod _ (integrable_integrand μ hQ hu hv),
    integral_prod _ (integrable_integrand μ hQ' hu hv')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change ∫ y, u x * Q x y * v y ∂μ = ∫ y, u x * Q' x y * v' y ∂μ
  have hq : Continuous fun y : X ↦ Q x y := hQ.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous fun y : X ↦ u x * Q x y * v y := (continuous_const.mul hq).mul hv
  rw [← integral_comp_of_measurePreserving (hφ x) hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change u x * Q x (φ x y) * v (φ x y) = u x * Q' x y * v' y
  rw [hQφ, hvφ]

/-- A change of the first variable of a form by measure preserving maps that may depend on the
second variable. -/
lemma form_comp_left {ψ : X → X → X} (hψ : ∀ y, MeasurePreserving (ψ y) μ μ)
    {Q Q' : X → X → ℝ} (hQ : KCont Q) (hQ' : KCont Q') {u u' v : X → ℝ}
    (hu : Continuous u) (hu' : Continuous u') (hv : Continuous v)
    (hQψ : ∀ x y, Q (ψ y x) y = Q' x y) (huψ : ∀ x y, u (ψ y x) = u' x) :
    form μ Q u v = form μ Q' u' v := by
  rw [form_swap μ Q u v, form_swap μ Q' u' v]
  exact form_comp_right μ hψ (kcont_swap hQ) (kcont_swap hQ') hv hu hu'
    (fun y x ↦ hQψ x y) (fun y x ↦ huψ x y)

end FormMoves

/-- The square of a quotient under the product of two quotients. -/
lemma div_sq_le_div_mul_div {a b c Z : ℝ} (hZ : 0 < Z) (h : a ^ 2 ≤ b * c) :
    (a / Z) ^ 2 ≤ b / Z * (c / Z) := by
  have h1 : (a / Z) ^ 2 = a ^ 2 / (Z * Z) := by rw [div_pow, pow_two Z]
  have h2 : b / Z * (c / Z) = b * c / (Z * Z) := div_mul_div_comm b Z c Z
  rw [h1, h2]
  exact div_le_div_of_nonneg_right h (mul_pos hZ hZ).le

/-- The square of a quotient under a multiple of a quotient. -/
lemma div_sq_le_mul_div {a c d Z : ℝ} (hZ : 0 < Z) (h : a ^ 2 ≤ c * d * Z) :
    (a / Z) ^ 2 ≤ c * (d / Z) := by
  have h1 : (a / Z) ^ 2 = a ^ 2 / (Z * Z) := by rw [div_pow, pow_two Z]
  have h2 : c * (d / Z) = c * d * Z / (Z * Z) :=
    (mul_div_assoc c d Z).symm.trans (mul_div_mul_right (c * d) Z hZ.ne').symm
  rw [h1, h2]
  exact div_le_div_of_nonneg_right h (mul_pos hZ hZ).le

/-! ## Part 6. The identity of the reflection through a layer (LF2) -/

/-- A function of a block that does not see the gauge transformations of its bottom slice. -/
def BotInv {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ} (hm : 0 < m)
    (A : Block G Ms m → ℝ) : Prop :=
  ∀ (g : Site3D Ms → G) (x : Block G Ms m), A (gaugeBot hm g x) = A x

/-- The form of the weight of the two cut layers is the form of the kernel of the reflection,
with the second function read on the reversed block: two changes of variables take the cut
links out, a third reverses the second block. -/
theorem form_kRaw_eq_form_kMir {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (hm : 0 < m)
    {u v : Block G Ms m → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hub : BotInv hm u) (hvb : BotInv hm v) :
    form (blockHaar G Ms m) (kRaw w) u v =
      form (blockHaar G Ms m) (kMir w) u (fun y ↦ v (revBlock y)) :=
  calc form (blockHaar G Ms m) (kRaw w) u v
      = form (blockHaar G Ms m) (kHalf w) u v :=
        form_comp_right (blockHaar G Ms m)
          (fun x ↦ measurePreserving_gaugeBot G Ms hm (bC x)⁻¹) (kcont_kRaw hw)
          (kcont_kHalf hw) hu hv hv (fun x y ↦ kRaw_gaugeBot_right w hm x y)
          (fun x y ↦ hvb (bC x)⁻¹ y)
    _ = form (blockHaar G Ms m) (kLink w) u v :=
        form_comp_left (blockHaar G Ms m)
          (fun y ↦ measurePreserving_gaugeBot G Ms hm (bC y)⁻¹) (kcont_kHalf hw)
          (kcont_kLink hw) hu hu hv (fun x y ↦ kHalf_gaugeBot_left w hm x y)
          (fun x y ↦ hub (bC y)⁻¹ x)
    _ = form (blockHaar G Ms m) (kMir w) u (fun y ↦ v (revBlock y)) :=
        form_comp_right (blockHaar G Ms m) (fun _ ↦ measurePreserving_revBlock G Ms m)
          (kcont_kLink hw) (kcont_kMir hw) hu hv (hv.comp continuous_revBlock)
          (fun x y ↦ kLink_revBlock_right w x y) (fun _ _ ↦ rfl)

/-- **LF2.** For a continuous class function `s` that does not see the inversion: if a
function `F` of the configuration is, on the configuration made of two blocks, `A` of the
first times `B` of the reversal of the second, with `A` invariant under the gauge
transformations of its bottom slice and `B` of its top slice, then the integral of Wilson's
weight times `F` is the form of the kernel of the reflection on `A * halfW` and
`B * halfW`. -/
theorem integral_wilson_eq_form {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {s : G → ℝ} (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u)
    (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (hm : 0 < m) {A B : Block G Ms m → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAb : BotInv hm A)
    (hBt : BotInv hm (fun x ↦ B (revBlock x)))
    {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hF : ∀ x x' : Block G Ms m, F (blockEquiv G Ms m (x, x')) = A x * B (revBlock x')) :
    ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
      form (blockHaar G Ms m) (kMir (wilsonP s β))
        (fun x ↦ A x * halfW (wilsonP s β) x) (fun x ↦ B x * halfW (wilsonP s β) x) := by
  have hw : ∀ p, Continuous (wilsonP s β p) := continuous_wilsonP hs β
  have hwc : ∀ p (a u : G), wilsonP s β p (a * u * a⁻¹) = wilsonP s β p u :=
    wilsonP_conj hconj β
  have hwi : ∀ p (u : G), wilsonP s β p u⁻¹ = wilsonP s β p u := wilsonP_inv hinv β
  have hH : Continuous fun x : Block G Ms m ↦ halfW (wilsonP s β) x := continuous_halfW hw
  have hu : Continuous fun x : Block G Ms m ↦ A x * halfW (wilsonP s β) x := hA.mul hH
  have hv : Continuous fun x : Block G Ms m ↦ B (revBlock x) * halfW (wilsonP s β) x :=
    (hB.comp continuous_revBlock).mul hH
  have hub : BotInv hm (fun x : Block G Ms m ↦ A x * halfW (wilsonP s β) x) := fun g x ↦ by
    change A (gaugeBot hm g x) * halfW (wilsonP s β) (gaugeBot hm g x) =
      A x * halfW (wilsonP s β) x
    rw [hAb g x, halfW_gaugeBot hwc hm g x]
  have hvb : BotInv hm (fun x : Block G Ms m ↦ B (revBlock x) * halfW (wilsonP s β) x) :=
    fun g x ↦ by
      have hB' : B (revBlock (gaugeBot hm g x)) = B (revBlock x) := hBt g x
      change B (revBlock (gaugeBot hm g x)) * halfW (wilsonP s β) (gaugeBot hm g x) =
        B (revBlock x) * halfW (wilsonP s β) x
      rw [hB', halfW_gaugeBot hwc hm g x]
  have hfun : (fun y : Block G Ms m ↦
      B (revBlock (revBlock y)) * halfW (wilsonP s β) (revBlock y)) =
      fun x ↦ B x * halfW (wilsonP s β) x := by
    funext y
    rw [revBlock_revBlock, halfW_revBlock hwc hwi]
  rw [integral_wilson_blocks s β Ms m F]
  calc ∫ p : Block G Ms m × Block G Ms m,
        halfW (wilsonP s β) p.1 * halfW (wilsonP s β) p.2 * kRaw (wilsonP s β) p.1 p.2 *
          F (blockEquiv G Ms m p) ∂((blockHaar G Ms m).prod (blockHaar G Ms m))
      = form (blockHaar G Ms m) (kRaw (wilsonP s β))
          (fun x ↦ A x * halfW (wilsonP s β) x)
          (fun x ↦ B (revBlock x) * halfW (wilsonP s β) x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        rcases p with ⟨x, x'⟩
        change halfW (wilsonP s β) x * halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x' *
            F (blockEquiv G Ms m (x, x')) =
          A x * halfW (wilsonP s β) x * kRaw (wilsonP s β) x x' *
            (B (revBlock x') * halfW (wilsonP s β) x')
        rw [hF x x']
        ring
    _ = form (blockHaar G Ms m) (kMir (wilsonP s β))
          (fun x ↦ A x * halfW (wilsonP s β) x)
          (fun y ↦ B (revBlock (revBlock y)) * halfW (wilsonP s β) (revBlock y)) :=
        form_kRaw_eq_form_kMir hw hm hu hv hub hvb
    _ = form (blockHaar G Ms m) (kMir (wilsonP s β))
          (fun x ↦ A x * halfW (wilsonP s β) x) (fun x ↦ B x * halfW (wilsonP s β) x) := by
        rw [hfun]

/-- **LF2 at the constant function.** The partition function is the form of the kernel of the
reflection on the weight of a block: the hypotheses of LF2 can be met. -/
theorem wilsonPartition4D_eq_form {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {s : G → ℝ} (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u)
    (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (hm : 0 < m) :
    wilsonPartition4D G s β (cons4 (2 * (m + 1)) Ms) =
      form (blockHaar G Ms m) (kMir (wilsonP s β)) (halfW (wilsonP s β))
        (halfW (wilsonP s β)) := by
  have h := integral_wilson_eq_form hs hconj hinv β hm (Ms := Ms) (A := fun _ ↦ 1)
    (B := fun _ ↦ 1) continuous_const continuous_const (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (F := fun _ ↦ 1) (fun _ _ ↦ (mul_one (1 : ℝ)).symm)
  simp only [one_mul, mul_one] at h
  unfold wilsonPartition4D
  exact h

/-! ## Part 7. Features: positivity (LF3) and the Schwarz inequality (LF4) -/

/-- A function with features does not see the inversion. -/
lemma feat_inv {G : Type*} [Group G] {s : G → ℝ} {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) (u : G) : s u⁻¹ = s u := by
  have h1 : s (1 * u⁻¹) = ∑ j, b j 1 * b j u := hfeat 1 u
  have h2 : s (u * 1⁻¹) = ∑ j, b j u * b j 1 := hfeat u 1
  rw [one_mul] at h1
  rw [inv_one, mul_one] at h2
  rw [h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

section Features

variable {G : Type*} {Ms : Fin 3 → ℕ} {m : ℕ} {J : Type*}

/-- The features of a slice of a block: one feature of the group at each link. -/
def sliceFeat (b : J → G → ℝ) (c : Fin (m + 1)) : Link3D Ms × J → Block G Ms m → ℝ :=
  fun ej x ↦ b ej.2 (bS x c ej.1)

/-- The features of the two cut slices of a block. -/
def mirFeat (b : J → G → ℝ) : (Link3D Ms × J) ⊕ (Link3D Ms × J) → Block G Ms m → ℝ :=
  Sum.elim (sliceFeat b (Fin.last m)) (sliceFeat b 0)

/-- The features of four links of the bottom slice. -/
def plaqFeat (b : J → G → ℝ) (ℓ : Fin 4 → Link3D Ms) : Fin 4 → J → Block G Ms m → ℝ :=
  fun i j x ↦ b j (bS x 0 (ℓ i))

/-- The features of the two cut slices without the four links. -/
def restFeat [∀ a, NeZero (Ms a)] (b : J → G → ℝ) (ℓ : Fin 4 → Link3D Ms) :
    (Link3D Ms × J) ⊕ ({e : Link3D Ms // e ∈ (Finset.univ.image ℓ)ᶜ} × J) →
      Block G Ms m → ℝ :=
  Sum.elim (sliceFeat b (Fin.last m)) (fun ej x ↦ b ej.2 (bS x 0 ej.1.1))

lemma featK_sliceFeat [∀ a, NeZero (Ms a)] [Fintype J] (b : J → G → ℝ) (c : Fin (m + 1))
    (x y : Block G Ms m) :
    featK (sliceFeat b c) x y = ∑ e : Link3D Ms, ∑ j, b j (bS x c e) * b j (bS y c e) := by
  simp only [featK, sliceFeat, Fintype.sum_prod_type]

lemma featK_mirFeat [∀ a, NeZero (Ms a)] [Fintype J] (b : J → G → ℝ) (x y : Block G Ms m) :
    featK (mirFeat b) x y =
      featK (sliceFeat b (Fin.last m)) x y + featK (sliceFeat b 0) x y := by
  simp only [featK, mirFeat, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The link kernel of Wilson's weight between the slices `c` of two blocks is the exponential
of the feature kernel of that slice. -/
lemma linkK_wilson_feat [Group G] [∀ a, NeZero (Ms a)] [Fintype J] {s : G → ℝ}
    {b : J → G → ℝ} (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) (β : ℝ)
    (c : Fin (m + 1)) (x y : Block G Ms m) :
    linkK (wilsonP s β) (bS x c) (bS y c) = Real.exp (β * featK (sliceFeat b c) x y) := by
  have hsum : featK (sliceFeat b c) x y = ∑ e : Link3D Ms, s (bS y c e * (bS x c e)⁻¹) := by
    rw [featK_sliceFeat]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hfeat]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hprod : (∏ e : Link3D Ms, Real.exp (β * s (bS y c e * (bS x c e)⁻¹))) =
      Real.exp (β * featK (sliceFeat b c) x y) := by
    rw [hsum, Finset.mul_sum, Real.exp_sum]
  exact (linkK_eq (wilsonP s β) (bS x c) (bS y c)).trans hprod

/-- The kernel of the reflection for Wilson's weight is the exponential of the feature kernel
of the two cut slices. -/
lemma kMir_wilson_feat [Group G] [∀ a, NeZero (Ms a)] [Fintype J] {s : G → ℝ}
    {b : J → G → ℝ} (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) (β : ℝ)
    (x y : Block G Ms m) :
    kMir (wilsonP s β) x y = Real.exp (β * featK (mirFeat b) x y) * 1 := by
  unfold kMir
  rw [linkK_wilson_feat hfeat β (Fin.last m) x y, linkK_wilson_feat hfeat β 0 y x,
    featK_symm (sliceFeat b 0) y x, featK_mirFeat, mul_add, Real.exp_add, mul_one]

/-- The kernel of the reflection for Wilson's weight is symmetric. -/
lemma kMir_symm [Group G] [∀ a, NeZero (Ms a)] [Fintype J] {s : G → ℝ} {b : J → G → ℝ}
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) (β : ℝ) (x y : Block G Ms m) :
    kMir (wilsonP s β) x y = kMir (wilsonP s β) y x := by
  rw [kMir_wilson_feat hfeat β x y, kMir_wilson_feat hfeat β y x, featK_symm (mirFeat b) x y]

/-- The summed kernel of the four links is a sum of four values of `s`. -/
lemma sumK_plaqFeat [Group G] [Fintype J] {s : G → ℝ} {b : J → G → ℝ}
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) (ℓ : Fin 4 → Link3D Ms)
    (x y : Block G Ms m) :
    sumK (plaqFeat b ℓ) x y = ∑ i : Fin 4, s (bS x 0 (ℓ i) * (bS y 0 (ℓ i))⁻¹) := by
  simp only [sumK, featK, plaqFeat]
  exact Finset.sum_congr rfl fun i _ ↦ (hfeat _ _).symm

/-- The summed kernel of the four links is bounded by four times a bound of `s`. -/
lemma abs_sumK_plaqFeat_le [Group G] [Fintype J] {s : G → ℝ} {b : J → G → ℝ}
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {Bd : ℝ}
    (hsB : ∀ g : G, |s g| ≤ Bd) (ℓ : Fin 4 → Link3D Ms) (x y : Block G Ms m) :
    |sumK (plaqFeat b ℓ) x y| ≤ 4 * Bd := by
  rw [sumK_plaqFeat hfeat]
  calc |∑ i : Fin 4, s (bS x 0 (ℓ i) * (bS y 0 (ℓ i))⁻¹)|
      ≤ ∑ i : Fin 4, |s (bS x 0 (ℓ i) * (bS y 0 (ℓ i))⁻¹)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, Bd := Finset.sum_le_sum fun i _ ↦ hsB _
    _ = 4 * Bd := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- The feature kernel of the two cut slices is the summed kernel of the four links plus the
feature kernel of the rest, when the four links are distinct. -/
lemma featK_mirFeat_split [∀ a, NeZero (Ms a)] [Fintype J] (b : J → G → ℝ)
    {ℓ : Fin 4 → Link3D Ms} (hℓ : Function.Injective ℓ) (x y : Block G Ms m) :
    featK (mirFeat b) x y = sumK (plaqFeat b ℓ) x y + featK (restFeat b ℓ) x y := by
  have h1 : sumK (plaqFeat b ℓ) x y =
      ∑ i : Fin 4, ∑ j, b j (bS x 0 (ℓ i)) * b j (bS y 0 (ℓ i)) := by
    simp only [sumK, featK, plaqFeat]
  have h2 : featK (restFeat b ℓ) x y = featK (sliceFeat b (Fin.last m)) x y +
      ∑ e ∈ (Finset.univ.image ℓ)ᶜ, ∑ j, b j (bS x 0 e) * b j (bS y 0 e) := by
    simp only [featK, restFeat, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type]
    exact congrArg (HAdd.hAdd _)
      (Finset.sum_subtype ((Finset.univ.image ℓ)ᶜ) (fun _ ↦ Iff.rfl)
        (fun e ↦ ∑ j, b j (bS x 0 e) * b j (bS y 0 e))).symm
  have h3 : ∑ i : Fin 4, ∑ j, b j (bS x 0 (ℓ i)) * b j (bS y 0 (ℓ i)) =
      ∑ e ∈ Finset.univ.image ℓ, ∑ j, b j (bS x 0 e) * b j (bS y 0 e) := by
    have hinj : Set.InjOn ℓ (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
      fun a _ a' _ h ↦ hℓ h
    rw [Finset.sum_image hinj]
  rw [featK_mirFeat, featK_sliceFeat b 0, h1, h2, h3,
    ← Finset.sum_add_sum_compl (Finset.univ.image ℓ)]
  ring

/-- The kernel of the reflection split at four distinct links of the bottom slice. -/
lemma kMir_split [Group G] [∀ a, NeZero (Ms a)] [Fintype J] {s : G → ℝ} {b : J → G → ℝ}
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) (β : ℝ) {ℓ : Fin 4 → Link3D Ms}
    (hℓ : Function.Injective ℓ) (x y : Block G Ms m) :
    kMir (wilsonP s β) x y = Real.exp (β * sumK (plaqFeat b ℓ) x y) *
      (Real.exp (β * featK (restFeat b ℓ) x y) * 1) := by
  rw [kMir_wilson_feat hfeat β x y, featK_mirFeat_split b hℓ x y, mul_add, Real.exp_add,
    mul_assoc]

section FeatureContinuity

variable [TopologicalSpace G]

lemma continuous_sliceFeat {b : J → G → ℝ} (hb : ∀ j, Continuous (b j)) (c : Fin (m + 1))
    (ej : Link3D Ms × J) : Continuous (sliceFeat b c ej : Block G Ms m → ℝ) :=
  (hb ej.2).comp ((continuous_apply ej.1).comp (continuous_bS c))

lemma continuous_mirFeat {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (i : (Link3D Ms × J) ⊕ (Link3D Ms × J)) :
    Continuous (mirFeat b i : Block G Ms m → ℝ) := by
  rcases i with ej | ej
  · exact continuous_sliceFeat hb (Fin.last m) ej
  · exact continuous_sliceFeat hb 0 ej

lemma continuous_plaqFeat {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (ℓ : Fin 4 → Link3D Ms) (i : Fin 4) (j : J) :
    Continuous (plaqFeat b ℓ i j : Block G Ms m → ℝ) :=
  (hb j).comp ((continuous_apply (ℓ i)).comp (continuous_bS 0))

lemma continuous_restFeat [∀ a, NeZero (Ms a)] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (ℓ : Fin 4 → Link3D Ms)
    (i : (Link3D Ms × J) ⊕ ({e : Link3D Ms // e ∈ (Finset.univ.image ℓ)ᶜ} × J)) :
    Continuous (restFeat b ℓ i : Block G Ms m → ℝ) := by
  rcases i with ej | ej
  · exact continuous_sliceFeat hb (Fin.last m) ej
  · exact (hb ej.2).comp ((continuous_apply ej.1.1).comp (continuous_bS 0))

end FeatureContinuity

end Features

/-- **LF3, the form.** For a plaquette function with continuous features and `0 ≤ β`, the
kernel of the reflection through a layer is positive as a form. -/
theorem isPosForm_kMir {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} {s : G → ℝ} {J : Type*}
    [Fintype J] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {β : ℝ} (hβ : 0 ≤ β) :
    IsPosForm (blockHaar G Ms m)
      (kMir (wilsonP s β) : Block G Ms m → Block G Ms m → ℝ) := by
  intro u hu
  rw [form_congr (blockHaar G Ms m) (fun x y ↦ kMir_wilson_feat hfeat β x y) u u]
  exact isPosForm_exp_mul (blockHaar G Ms m) (continuous_mirFeat hb) hβ
    (continuous_const : KCont (fun _ _ : Block G Ms m ↦ (1 : ℝ)))
    (isPosForm_one (blockHaar G Ms m)) u hu

/-- **LF3.** The expectation of `A` of the first block times `A` of the reversal of the second
is nonnegative, for `A` invariant at both ends. -/
theorem ymExpect4D_layer_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {s : G → ℝ} (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*}
    [Fintype J] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 0 < m) {A : Block G Ms m → ℝ} (hA : Continuous A) (hAb : BotInv hm A)
    (hAt : BotInv hm (fun x ↦ A (revBlock x)))
    {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hF : ∀ x x' : Block G Ms m, F (blockEquiv G Ms m (x, x')) = A x * A (revBlock x')) :
    0 ≤ ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) F := by
  have hH : Continuous (halfW (wilsonP s β) : Block G Ms m → ℝ) :=
    continuous_halfW (continuous_wilsonP hs β)
  unfold ymExpect4D
  rw [integral_wilson_eq_form hs hconj (feat_inv hfeat) β hm hA hA hAb hAt hF]
  exact div_nonneg (isPosForm_kMir hb hfeat hβ _ (hA.mul hH))
    (wilsonPartition4D_pos G hs β _).le

/-- **LF4.** The Schwarz inequality of the reflection through a layer, for `A` and `B`
invariant at both ends. -/
theorem ymExpect4D_layer_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {s : G → ℝ} (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*}
    [Fintype J] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 0 < m) {A B : Block G Ms m → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hAb : BotInv hm A) (hAt : BotInv hm (fun x ↦ A (revBlock x))) (hBb : BotInv hm B)
    (hBt : BotInv hm (fun x ↦ B (revBlock x)))
    {FAB FAA FBB : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hFAB : ∀ x x' : Block G Ms m, FAB (blockEquiv G Ms m (x, x')) = A x * B (revBlock x'))
    (hFAA : ∀ x x' : Block G Ms m, FAA (blockEquiv G Ms m (x, x')) = A x * A (revBlock x'))
    (hFBB : ∀ x x' : Block G Ms m, FBB (blockEquiv G Ms m (x, x')) = B x * B (revBlock x')) :
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) FAB ^ 2 ≤
      ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) FAA *
        ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) FBB := by
  have hw : ∀ p, Continuous (wilsonP s β p) := continuous_wilsonP hs β
  have hinv : ∀ u : G, s u⁻¹ = s u := feat_inv hfeat
  have hH : Continuous (halfW (wilsonP s β) : Block G Ms m → ℝ) := continuous_halfW hw
  have hZ := wilsonPartition4D_pos G hs β (cons4 (2 * (m + 1)) Ms)
  unfold ymExpect4D
  rw [integral_wilson_eq_form hs hconj hinv β hm hA hB hAb hBt hFAB,
    integral_wilson_eq_form hs hconj hinv β hm hA hA hAb hAt hFAA,
    integral_wilson_eq_form hs hconj hinv β hm hB hB hBb hBt hFBB]
  exact div_sq_le_div_mul_div hZ
    (form_sq_le (blockHaar G Ms m) (kcont_kMir hw) (kMir_symm hfeat β)
      (isPosForm_kMir hb hfeat hβ) (hA.mul hH) (hB.mul hH))

/-! ## Part 8. The shift inequality of the reflection through a layer (LF5) -/

/-- **LF5, the form.** For Wilson's weight with features and `0 < β`: a combination of
products of one feature of each of four distinct links of the bottom slice, against a
nonnegative weight, is bounded by the form of the kernel of the reflection. -/
theorem layer_shift_form {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} {s : G → ℝ} {J : Type*}
    [Fintype J] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {β : ℝ} (hβ : 0 < β)
    {ℓ : Fin 4 → Link3D Ms} (hℓ : Function.Injective ℓ) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ) {y lo : ℝ} (hy0 : 0 ≤ y)
    (hy : ∀ x x' : Block G Ms m, |sumK (plaqFeat b ℓ) x x'| ≤ y)
    (hlo : ∀ x x' : Block G Ms m, lo ≤ sumK (plaqFeat b ℓ) x x')
    {u ξ : Block G Ms m → ℝ} (hu : Continuous u) (hξ : Continuous ξ) (hξ0 : ∀ x, 0 ≤ ξ x) :
    form (blockHaar G Ms m) (kMir (wilsonP s β))
        (fun x ↦ u x * ∑ a, lam a * ∏ i, b (ι a i) (bS x 0 (ℓ i))) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * shiftConst 4 β y * Real.exp (-(β * lo)) *
        form (blockHaar G Ms m) (kMir (wilsonP s β)) u u *
        form (blockHaar G Ms m) (kMir (wilsonP s β)) ξ ξ := by
  have hrest : ∀ i, Continuous (restFeat b ℓ i : Block G Ms m → ℝ) := continuous_restFeat hb ℓ
  have hK : ∀ x x' : Block G Ms m, kMir (wilsonP s β) x x' =
      Real.exp (β * sumK (plaqFeat b ℓ) x x') *
        (Real.exp (β * featK (restFeat b ℓ) x x') * 1) :=
    fun x x' ↦ kMir_split hfeat β hℓ x x'
  have hRc : KCont (fun x x' : Block G Ms m ↦
      Real.exp (β * featK (restFeat b ℓ) x x') * 1) :=
    kcont_mul (kcont_exp (kcont_featK hrest) β)
      (continuous_const : KCont (fun _ _ : Block G Ms m ↦ (1 : ℝ)))
  have hRpos : IsPosForm (blockHaar G Ms m)
      (fun x x' : Block G Ms m ↦ Real.exp (β * featK (restFeat b ℓ) x x') * 1) :=
    isPosForm_exp_mul (blockHaar G Ms m) hrest hβ.le
      (continuous_const : KCont (fun _ _ : Block G Ms m ↦ (1 : ℝ)))
      (isPosForm_one (blockHaar G Ms m))
  rw [form_congr (blockHaar G Ms m) hK, form_congr (blockHaar G Ms m) hK,
    form_congr (blockHaar G Ms m) hK]
  exact shift_exp_weight (blockHaar G Ms m) (continuous_plaqFeat hb ℓ) hι lam hRc
    (fun x x' ↦ congrArg (fun t ↦ Real.exp (β * t) * 1) (featK_symm (restFeat b ℓ) x x'))
    hRpos (fun x x' ↦ mul_nonneg (Real.exp_pos _).le zero_le_one) hβ hy0 hy hlo hu hξ hξ0

/-- **LF5.** Input 4 at the level of the blocks. For `A` invariant at both ends and `Mo` a
function of the first block that does not see the gauge transformations of its bottom slice
and is a combination of products of one feature of each of four distinct links of that slice:
the square of the expectation of `A * Mo` is at most a constant times the expectation of `A`
of the first block times `A` of the reversal of the second. `Bd` is a bound of `|s|`. -/
theorem ymExpect4D_layer_shift {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    {s : G → ℝ} (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*}
    [Fintype J] {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {Bd : ℝ}
    (hsB : ∀ g : G, |s g| ≤ Bd) {β : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {ℓ : Fin 4 → Link3D Ms} (hℓ : Function.Injective ℓ) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ)
    {A : Block G Ms m → ℝ} (hA : Continuous A) (hAb : BotInv hm A)
    (hAt : BotInv hm (fun x ↦ A (revBlock x))) {Mo : Block G Ms m → ℝ} (hMob : BotInv hm Mo)
    (hMo : ∀ x, Mo x = ∑ a, lam a * ∏ i, b (ι a i) (bS x 0 (ℓ i)))
    {H F2 : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hH : ∀ x x' : Block G Ms m, H (blockEquiv G Ms m (x, x')) = A x * Mo x)
    (hF2 : ∀ x x' : Block G Ms m, F2 (blockEquiv G Ms m (x, x')) = A x * A (revBlock x')) :
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) H ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) F2 := by
  have hw : ∀ p, Continuous (wilsonP s β p) := continuous_wilsonP hs β
  have hinv : ∀ u : G, s u⁻¹ = s u := feat_inv hfeat
  have hHc : Continuous (halfW (wilsonP s β) : Block G Ms m → ℝ) := continuous_halfW hw
  have hZ := wilsonPartition4D_pos G hs β (cons4 (2 * (m + 1)) Ms)
  have hB0 : 0 ≤ Bd := (abs_nonneg (s 1)).trans (hsB 1)
  have hMoc : Continuous Mo := by
    rw [funext hMo]
    exact continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ continuous_plaqFeat hb ℓ i (ι a i))
  have hAMb : BotInv hm (fun x : Block G Ms m ↦ A x * Mo x) := fun g x ↦ by
    change A (gaugeBot hm g x) * Mo (gaugeBot hm g x) = A x * Mo x
    rw [hAb g x, hMob g x]
  have hNH : ∫ U, wilsonBoltzmann4D s β U * H U ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
      form (blockHaar G Ms m) (kMir (wilsonP s β))
        (fun x ↦ A x * halfW (wilsonP s β) x * ∑ a, lam a * ∏ i, b (ι a i) (bS x 0 (ℓ i)))
        (halfW (wilsonP s β)) := by
    have h : ∫ U, wilsonBoltzmann4D s β U * H U ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
        form (blockHaar G Ms m) (kMir (wilsonP s β))
          (fun x ↦ A x * Mo x * halfW (wilsonP s β) x)
          (fun x ↦ 1 * halfW (wilsonP s β) x) :=
      integral_wilson_eq_form hs hconj hinv β hm (A := fun x ↦ A x * Mo x) (B := fun _ ↦ 1)
        (hA.mul hMoc) continuous_const hAMb (fun _ _ ↦ rfl)
        (fun x x' ↦ (hH x x').trans (mul_one _).symm)
    have h1 : (fun x : Block G Ms m ↦ A x * Mo x * halfW (wilsonP s β) x) =
        fun x ↦ A x * halfW (wilsonP s β) x *
          ∑ a, lam a * ∏ i, b (ι a i) (bS x 0 (ℓ i)) := by
      funext x
      rw [hMo x]
      ring
    have h2 : (fun x : Block G Ms m ↦ 1 * halfW (wilsonP s β) x) = halfW (wilsonP s β) :=
      funext fun x ↦ one_mul _
    rw [h1, h2] at h
    exact h
  have hN2 : ∫ U, wilsonBoltzmann4D s β U * F2 U ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
      form (blockHaar G Ms m) (kMir (wilsonP s β))
        (fun x ↦ A x * halfW (wilsonP s β) x) (fun x ↦ A x * halfW (wilsonP s β) x) :=
    integral_wilson_eq_form hs hconj hinv β hm hA hA hAb hAt hF2
  have hZf : wilsonPartition4D G s β (cons4 (2 * (m + 1)) Ms) =
      form (blockHaar G Ms m) (kMir (wilsonP s β)) (halfW (wilsonP s β))
        (halfW (wilsonP s β)) := wilsonPartition4D_eq_form hs hconj hinv β hm
  have hy : ∀ x x' : Block G Ms m, |sumK (plaqFeat b ℓ) x x'| ≤ 4 * Bd :=
    abs_sumK_plaqFeat_le hfeat hsB ℓ
  have hlo : ∀ x x' : Block G Ms m, -(4 * Bd) ≤ sumK (plaqFeat b ℓ) x x' := fun x x' ↦
    neg_le_of_abs_le (hy x x')
  have hmain : form (blockHaar G Ms m) (kMir (wilsonP s β))
        (fun x ↦ A x * halfW (wilsonP s β) x * ∑ a, lam a * ∏ i, b (ι a i) (bS x 0 (ℓ i)))
        (halfW (wilsonP s β)) ^ 2 ≤
      (∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (-(β * -(4 * Bd))) *
        form (blockHaar G Ms m) (kMir (wilsonP s β))
          (fun x ↦ A x * halfW (wilsonP s β) x) (fun x ↦ A x * halfW (wilsonP s β) x) *
        form (blockHaar G Ms m) (kMir (wilsonP s β)) (halfW (wilsonP s β))
          (halfW (wilsonP s β)) :=
    layer_shift_form hb hfeat hβ hℓ hι lam (mul_nonneg (by norm_num) hB0) hy hlo
      (hA.mul hHc) hHc (halfW_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hexp : Real.exp (-(β * -(4 * Bd))) = Real.exp (β * (4 * Bd)) := by
    congr 1
    ring
  rw [hexp, ← hNH, ← hN2, ← hZf] at hmain
  unfold ymExpect4D
  exact div_sq_le_mul_div hZ hmain

end

end Aperanton.LayerReflectionForm4D

#print axioms Aperanton.LayerReflectionForm4D.measurePreserving_gaugeBot
#print axioms Aperanton.LayerReflectionForm4D.measurePreserving_revBlock
#print axioms Aperanton.LayerReflectionForm4D.halfW_gaugeBot
#print axioms Aperanton.LayerReflectionForm4D.halfW_revBlock
#print axioms Aperanton.LayerReflectionForm4D.form_kRaw_eq_form_kMir
#print axioms Aperanton.LayerReflectionForm4D.integral_wilson_eq_form
#print axioms Aperanton.LayerReflectionForm4D.wilsonPartition4D_eq_form
#print axioms Aperanton.LayerReflectionForm4D.isPosForm_kMir
#print axioms Aperanton.LayerReflectionForm4D.ymExpect4D_layer_nonneg
#print axioms Aperanton.LayerReflectionForm4D.ymExpect4D_layer_sq_le
#print axioms Aperanton.LayerReflectionForm4D.layer_shift_form
#print axioms Aperanton.LayerReflectionForm4D.ymExpect4D_layer_shift
