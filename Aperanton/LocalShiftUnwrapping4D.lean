/-
  LocalShiftUnwrapping4D: the half box as one block, and the swap representation of the defect
  (the slope page's section 130; the plan of 2026-11-20 06:4x, Front 1B, as far as it is exact;
  seat iii-5e, 2026-11-20).

  `LayerBlockSplit4D` writes the torus of time extent `2 (m + 1)` as two blocks of `m + 1`
  slices.  This module writes the torus of time extent `m + 1` as ONE block closed on itself,
  and composes the two.  For a compact group `G`, a continuous `s`, sides of space `Ms`:

  * UW1 `selfEquiv`, `measurePreserving_selfEquiv`, `continuous_selfEquiv`,
    `continuous_selfEquiv_symm`: the links of the torus `cons4 (m + 1) Ms` are the links of one
    block; the block closed on itself is measure preserving and continuous both ways.
  * UW2 `planeBoltzmann4D_selfBlock`, `wilsonBoltzmann4D_selfBlock`,
    `integral_wilson_selfBlock`: the weight of a block closed on itself is `halfW * kSelf`,
    with `kSelf` the layer from its top slice to its own bottom slice.
  * UW3 `swapMean_eq`: THE SWAP REPRESENTATION.  With `swapWeight U U' = kRaw / (kSelf * kSelf)`
    (the two cut layers of the torus made of both blocks over each block's own cut layer), at
    every real `β`,
      `E_β[U ↦ E_β[U' ↦ swapWeight U U']] = Z (cons4 (2 (m + 1)) Ms) / Z (cons4 (m + 1) Ms) ^ 2`.
  * UW4 `exp_neg_swapDefect4D`, `swapDefect4D_le_iff_swapMean`: at `β ≥ 0`,
    `exp (-swapDefect4D G s β (m + 1))` is that mean on the time-first half box, and the defect
    is at most `c` exactly when `exp (-c)` is at most the mean.
  * UW5 `ymExpect4D_firstBlock_mul_swapMean`, `unwrap_covariance`: THE UNWRAPPING.  For a
    continuous `φ` of a configuration of the half box,
      `E_full[φ ∘ firstBlock] * mean = E_half[φ * inner]`,   `inner U = E_half[swapWeight U ·]`,
    so the difference of the two means of `φ`, times the mean, is minus the covariance of `φ`
    and `inner` in the half box.

  WHAT IT IS NOT.  A bound.  Jensen on UW3 gives the defect at most `β` times the cut's area
  times a mean deficit (a crossed plaquette holds one link of the other copy, which is Haar
  distributed): nothing at the bar, and not in this module.  That the plaquettes of
  `localShift` are functions of the first block is not in this module.  Every row holds for
  every compact group, the circle included.  `(UNB)` is not proved.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LayerBlockSplit4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory

namespace Aperanton.LocalShiftUnwrapping4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D

noncomputable section

/-! ## Part 1. The circle of length `m + 1` -/

section Circle

variable (m : ℕ)

/-- The time `j` of the circle of length `m + 1`. -/
def timeOf (j : Fin (m + 1)) : ZMod (m + 1) := ((j.val : ℕ) : ZMod (m + 1))

lemma timeOf_val (j : Fin (m + 1)) : (timeOf m j).val = j.val := by
  unfold timeOf
  exact ZMod.val_natCast_of_lt j.isLt

/-- Inside the circle the next time is the next index. -/
lemma timeOf_castSucc_add_one (j : Fin m) : timeOf m j.castSucc + 1 = timeOf m j.succ := by
  unfold timeOf
  rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]

/-- After the last time comes the first: the circle closes. -/
lemma timeOf_last_add_one : timeOf m (Fin.last m) + 1 = timeOf m 0 := by
  unfold timeOf
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  have h1 : ((m : ℕ) : ZMod (m + 1)) + 1 = ((m + 1 : ℕ) : ZMod (m + 1)) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [Fin.val_last, h0, h1, ZMod.natCast_self, Nat.cast_zero]

/-- The circle of length `m + 1`, indexed by `Fin (m + 1)`. -/
def timeIdx : Fin (m + 1) ≃ ZMod (m + 1) :=
  Equiv.ofBijective (timeOf m) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ ?_, ?_⟩
    · have hv : (timeOf m a).val = (timeOf m b).val := congrArg ZMod.val h
      rw [timeOf_val, timeOf_val] at hv
      exact Fin.ext hv
    · rw [Fintype.card_fin, ZMod.card])

/-- A product over the circle of length `m + 1` as a product over `Fin (m + 1)`. -/
lemma prod_zmod_circle (f : ZMod (m + 1) → ℝ) :
    ∏ t : ZMod (m + 1), f t = ∏ j : Fin (m + 1), f (timeOf m j) := by
  rw [← (timeIdx m).prod_comp]
  rfl

end Circle

/-! ## Part 2. UW1: the torus of time extent `m + 1` as one block -/

/-- The links of the torus of time extent `m + 1` are the links of one block. -/
def selfLinkEquiv (Ms : Fin 3 → ℕ) (m : ℕ) : BlockIdx Ms m ≃ Link4D (cons4 (m + 1) Ms) :=
  (blockLinks Ms m).trans
    ((Equiv.sumCongr ((timeIdx m).prodCongr (Equiv.refl (Site3D Ms)))
        ((timeIdx m).prodCongr (Equiv.refl (Link3D Ms)))).trans
      (linkSplitEquiv (m + 1) Ms))

section LinkEval

variable (Ms : Fin 3 → ℕ) (m : ℕ)

lemma selfLinkEquiv_slice (j : Fin (m + 1)) (e : Link3D Ms) :
    selfLinkEquiv Ms m (Sum.inl (j, e)) = (consSite4D (timeOf m j) e.1, Fin.succ e.2) := rfl

lemma selfLinkEquiv_inner (j : Fin m) (y : Site3D Ms) :
    selfLinkEquiv Ms m (Sum.inr (Sum.inl (j, y))) =
      (consSite4D (timeOf m j.castSucc) y, 0) := rfl

lemma selfLinkEquiv_cut (y : Site3D Ms) :
    selfLinkEquiv Ms m (Sum.inr (Sum.inr y)) =
      (consSite4D (timeOf m (Fin.last m)) y, 0) := rfl

end LinkEval

/-- A configuration of the torus of time extent `m + 1` from one block: the block closed on
itself. -/
def selfEquiv (G : Type*) [MeasurableSpace G] (Ms : Fin 3 → ℕ) (m : ℕ) :
    Block G Ms m ≃ᵐ (Link4D (cons4 (m + 1) Ms) → G) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D (cons4 (m + 1) Ms) ↦ G) (selfLinkEquiv Ms m)

section SelfEval

variable (G : Type*) [MeasurableSpace G] (Ms : Fin 3 → ℕ) (m : ℕ)

/-- The block closed on itself, read at a link of the block. -/
lemma selfEquiv_apply (x : Block G Ms m) (i : BlockIdx Ms m) :
    selfEquiv G Ms m x (selfLinkEquiv Ms m i) = x i := by
  change Equiv.piCongrLeft (fun _ : Link4D (cons4 (m + 1) Ms) ↦ G) (selfLinkEquiv Ms m) x
    (selfLinkEquiv Ms m i) = x i
  rw [Equiv.piCongrLeft_apply_apply]

lemma selfEquiv_symm_apply (U : Link4D (cons4 (m + 1) Ms) → G) (i : BlockIdx Ms m) :
    (selfEquiv G Ms m).symm U i = U (selfLinkEquiv Ms m i) := by
  have h := selfEquiv_apply G Ms m ((selfEquiv G Ms m).symm U) i
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

lemma sliceAt_selfEquiv (x : Block G Ms m) (j : Fin (m + 1)) :
    sliceAt (timeOf m j) (selfEquiv G Ms m x) = bS x j := by
  funext e
  have h := selfEquiv_apply G Ms m x (Sum.inl (j, e))
  rw [selfLinkEquiv_slice] at h
  exact h

lemma timeAt_selfEquiv_inner (x : Block G Ms m) (j : Fin m) :
    timeAt (timeOf m j.castSucc) (selfEquiv G Ms m x) = bI x j := by
  funext y
  have h := selfEquiv_apply G Ms m x (Sum.inr (Sum.inl (j, y)))
  rw [selfLinkEquiv_inner] at h
  exact h

lemma timeAt_selfEquiv_cut (x : Block G Ms m) :
    timeAt (timeOf m (Fin.last m)) (selfEquiv G Ms m x) = bC x := by
  funext y
  have h := selfEquiv_apply G Ms m x (Sum.inr (Sum.inr y))
  rw [selfLinkEquiv_cut] at h
  exact h

/-- **UW1.** The block closed on itself is a continuous function of the block. -/
lemma continuous_selfEquiv [TopologicalSpace G] : Continuous (selfEquiv G Ms m) := by
  refine continuous_pi fun l ↦ ?_
  obtain ⟨i, rfl⟩ := (selfLinkEquiv Ms m).surjective l
  have hev : (fun x : Block G Ms m ↦ selfEquiv G Ms m x (selfLinkEquiv Ms m i)) =
      fun x ↦ x i := funext fun x ↦ selfEquiv_apply G Ms m x i
  rw [hev]
  exact continuous_apply i

/-- **UW1.** The block of a configuration of the torus of time extent `m + 1` is a continuous
function of the configuration. -/
lemma continuous_selfEquiv_symm [TopologicalSpace G] :
    Continuous (selfEquiv G Ms m).symm := by
  refine continuous_pi fun i ↦ ?_
  have hev : (fun U : Link4D (cons4 (m + 1) Ms) → G ↦ (selfEquiv G Ms m).symm U i) =
      fun U ↦ U (selfLinkEquiv Ms m i) := funext fun U ↦ selfEquiv_symm_apply G Ms m U i
  rw [hev]
  exact continuous_apply _

end SelfEval

/-- **UW1.** The block closed on itself is measure preserving from the Haar measure of the
block to the Haar measure of the torus of time extent `m + 1`. -/
theorem measurePreserving_selfEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ) :
    MeasurePreserving (selfEquiv G Ms m) (blockHaar G Ms m)
      (linkHaar4D G (cons4 (m + 1) Ms)) :=
  MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Link4D (cons4 (m + 1) Ms) ↦ probHaar G) (selfLinkEquiv Ms m)

/-! ## Part 3. UW2: the weight of a block closed on itself -/

section Weights

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}

/-- The weight of the cut layer of a block closed on itself: from its top slice to its own
bottom slice. -/
def kSelf (w : Plane4 → G → ℝ) (x : Block G Ms m) : ℝ :=
  tempW G w (bC x) (bS x (Fin.last m)) (bS x 0)

/-- The swap weight of two blocks: the two cut layers of the torus made of both, over the cut
layer of each block closed on itself. -/
def swapW (w : Plane4 → G → ℝ) (x x' : Block G Ms m) : ℝ :=
  kRaw w x x' / (kSelf w x * kSelf w x')

/-- Wilson's weight of the cut layer of a block closed on itself is positive. -/
lemma kSelf_wilsonP_pos (s : G → ℝ) (β : ℝ) (x : Block G Ms m) :
    0 < kSelf (wilsonP s β) x := by
  unfold kSelf tempW
  exact Finset.prod_pos fun e _ ↦ Real.exp_pos _

lemma continuous_kSelf [TopologicalSpace G] [IsTopologicalGroup G] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) : Continuous (fun x : Block G Ms m ↦ kSelf w x) :=
  continuous_tempW_comp G hw continuous_bC (continuous_bS (Fin.last m)) (continuous_bS 0)

lemma continuous_kRaw [TopologicalSpace G] [IsTopologicalGroup G] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) :
    Continuous (fun p : Block G Ms m × Block G Ms m ↦ kRaw w p.1 p.2) := by
  unfold kRaw
  exact (continuous_tempW_comp G hw (continuous_bC.comp continuous_fst)
      ((continuous_bS (Fin.last m)).comp continuous_fst)
      ((continuous_bS 0).comp continuous_snd)).mul
    (continuous_tempW_comp G hw (continuous_bC.comp continuous_snd)
      ((continuous_bS (Fin.last m)).comp continuous_snd)
      ((continuous_bS 0).comp continuous_fst))

end Weights

/-- **UW2.** The weight of a block closed on itself is the weight of the block times its own
cut layer, for every plaquette weight. -/
theorem planeBoltzmann4D_selfBlock {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (w : Plane4 → G → ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) (x : Block G Ms m) :
    planeBoltzmann4D G w (selfEquiv G Ms m x) = halfW w x * kSelf w x := by
  rw [planeBoltzmann4D_slices w (m + 1) Ms, prod_zmod_circle m, Fin.prod_univ_castSucc]
  simp only [timeOf_castSucc_add_one, timeOf_last_add_one, sliceAt_selfEquiv,
    timeAt_selfEquiv_inner, timeAt_selfEquiv_cut]
  unfold halfW kSelf
  rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
  ring

/-- **UW2 for Wilson's weight**, for every plaquette function. -/
theorem wilsonBoltzmann4D_selfBlock {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) (x : Block G Ms m) :
    wilsonBoltzmann4D s β (selfEquiv G Ms m x) =
      halfW (wilsonP s β) x * kSelf (wilsonP s β) x := by
  rw [wilsonBoltzmann4D_eq_planeBoltzmann4D G s β]
  exact planeBoltzmann4D_selfBlock (wilsonP s β) Ms m x

/-- **UW2, the integral.** The integral of Wilson's weight times a function of the
configuration of the torus of time extent `m + 1` is an integral over one block. -/
theorem integral_wilson_selfBlock {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) (F : (Link4D (cons4 (m + 1) Ms) → G) → ℝ) :
    ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G (cons4 (m + 1) Ms)) =
      ∫ x : Block G Ms m,
        halfW (wilsonP s β) x * kSelf (wilsonP s β) x * F (selfEquiv G Ms m x)
          ∂(blockHaar G Ms m) := by
  rw [← (measurePreserving_selfEquiv G Ms m).integral_comp'
    (fun U ↦ wilsonBoltzmann4D s β U * F U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change wilsonBoltzmann4D s β (selfEquiv G Ms m x) * F (selfEquiv G Ms m x) =
    halfW (wilsonP s β) x * kSelf (wilsonP s β) x * F (selfEquiv G Ms m x)
  rw [wilsonBoltzmann4D_selfBlock s β Ms m x]

/-! ## Part 4. The swap weight, and the master identity -/

section Swap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The swap weight of two configurations of the torus of time extent `m + 1`: the two cut
layers of the torus of time extent `2 (m + 1)` made of their two blocks, over the cut layer of
each. -/
def swapWeight (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (U U' : Link4D (cons4 (m + 1) Ms) → G) : ℝ :=
  swapW (wilsonP s β) ((selfEquiv G Ms m).symm U) ((selfEquiv G Ms m).symm U')

/-- The first block of a configuration of the torus of time extent `2 (m + 1)`, closed on
itself. -/
def firstBlock (G : Type*) [MeasurableSpace G] (Ms : Fin 3 → ℕ) (m : ℕ)
    (V : Link4D (cons4 (2 * (m + 1)) Ms) → G) : Link4D (cons4 (m + 1) Ms) → G :=
  selfEquiv G Ms m ((blockEquiv G Ms m).symm V).1

/-- The integral of Wilson's weight against the swap weight, in the second configuration. -/
def swapInt (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (U : Link4D (cons4 (m + 1) Ms) → G) : ℝ :=
  ∫ U', wilsonBoltzmann4D s β U' * swapWeight s β Ms m U U'
    ∂(linkHaar4D G (cons4 (m + 1) Ms))

/-- The integral of the two cut layers against the weight of the second block. -/
def crossInt (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (x : Block G Ms m) : ℝ :=
  ∫ x' : Block G Ms m, halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x' ∂(blockHaar G Ms m)

/-- The weight of two blocks with a function of the first. -/
def pairW (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ) (p : Block G Ms m × Block G Ms m) : ℝ :=
  halfW (wilsonP s β) p.1 * halfW (wilsonP s β) p.2 * kRaw (wilsonP s β) p.1 p.2 *
    φ (selfEquiv G Ms m p.1)

/-- The inner mean of the swap weight: the mean in the second configuration. -/
def swapInner (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (U : Link4D (cons4 (m + 1) Ms) → G) : ℝ :=
  ymExpect4D G s β (cons4 (m + 1) Ms) (fun U' ↦ swapWeight s β Ms m U U')

/-- The swap mean: the mean, in two independent configurations of the torus of time extent
`m + 1`, of the swap weight. -/
def swapMean (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ) : ℝ :=
  ymExpect4D G s β (cons4 (m + 1) Ms) (swapInner s β Ms m)

variable [T2Space G] [SecondCountableTopology G]

/-- The inner integral at the configuration of a block: the cross integral over the cut layer
of the block. -/
theorem swapInt_selfEquiv (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    (x : Block G Ms m) :
    swapInt s β Ms m (selfEquiv G Ms m x) =
      crossInt s β Ms m x / kSelf (wilsonP s β) x := by
  unfold swapInt
  rw [integral_wilson_selfBlock s β Ms m
    (fun U' ↦ swapWeight s β Ms m (selfEquiv G Ms m x) U')]
  unfold crossInt
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  have hk := (kSelf_wilsonP_pos s β x).ne'
  have hk' := (kSelf_wilsonP_pos s β x').ne'
  change halfW (wilsonP s β) x' * kSelf (wilsonP s β) x' *
      swapWeight s β Ms m (selfEquiv G Ms m x) (selfEquiv G Ms m x') =
    halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x' / kSelf (wilsonP s β) x
  unfold swapWeight swapW
  rw [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
  field_simp

/-- **The master identity.** Wilson's weight of the torus of time extent `m + 1` against a
function of its configuration and the inner swap integral is Wilson's weight of the torus of
time extent `2 (m + 1)` against that function of the first block. -/
theorem integral_wilson_swap_unwrap {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hφ : Continuous φ) :
    ∫ U, wilsonBoltzmann4D s β U * (φ U * swapInt s β Ms m U)
        ∂(linkHaar4D G (cons4 (m + 1) Ms)) =
      ∫ V, wilsonBoltzmann4D s β V * φ (firstBlock G Ms m V)
        ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) := by
  have hw : ∀ p, Continuous (wilsonP s β p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hcont : Continuous (pairW s β Ms m φ) := by
    unfold pairW
    exact ((((continuous_halfW hw).comp continuous_fst).mul
      ((continuous_halfW hw).comp continuous_snd)).mul (continuous_kRaw hw)).mul
      (hφ.comp ((continuous_selfEquiv G Ms m).comp continuous_fst))
  have hint : Integrable (pairW s β Ms m φ)
      ((blockHaar G Ms m).prod (blockHaar G Ms m)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : ∫ U, wilsonBoltzmann4D s β U * (φ U * swapInt s β Ms m U)
        ∂(linkHaar4D G (cons4 (m + 1) Ms)) =
      ∫ x : Block G Ms m, halfW (wilsonP s β) x * kSelf (wilsonP s β) x *
        (φ (selfEquiv G Ms m x) * swapInt s β Ms m (selfEquiv G Ms m x))
          ∂(blockHaar G Ms m) :=
    integral_wilson_selfBlock s β Ms m (fun U ↦ φ U * swapInt s β Ms m U)
  have hB : ∀ x : Block G Ms m,
      halfW (wilsonP s β) x * kSelf (wilsonP s β) x *
          (φ (selfEquiv G Ms m x) * swapInt s β Ms m (selfEquiv G Ms m x)) =
        ∫ x' : Block G Ms m, pairW s β Ms m φ (x, x') ∂(blockHaar G Ms m) := by
    intro x
    have hk := (kSelf_wilsonP_pos s β x).ne'
    have hpull : (∫ x' : Block G Ms m, pairW s β Ms m φ (x, x') ∂(blockHaar G Ms m)) =
        halfW (wilsonP s β) x * φ (selfEquiv G Ms m x) * crossInt s β Ms m x := by
      unfold crossInt
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
      change halfW (wilsonP s β) x * halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x' *
          φ (selfEquiv G Ms m x) =
        halfW (wilsonP s β) x * φ (selfEquiv G Ms m x) *
          (halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x')
      ring
    rw [hpull, swapInt_selfEquiv s β Ms m x]
    field_simp
  have hD : ∫ V, wilsonBoltzmann4D s β V * φ (firstBlock G Ms m V)
        ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
      ∫ p : Block G Ms m × Block G Ms m, pairW s β Ms m φ p
        ∂((blockHaar G Ms m).prod (blockHaar G Ms m)) := by
    rw [integral_wilson_blocks s β Ms m (fun V ↦ φ (firstBlock G Ms m V))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change halfW (wilsonP s β) p.1 * halfW (wilsonP s β) p.2 * kRaw (wilsonP s β) p.1 p.2 *
        φ (firstBlock G Ms m (blockEquiv G Ms m p)) = pairW s β Ms m φ p
    unfold firstBlock pairW
    rw [MeasurableEquiv.symm_apply_apply]
  rw [hA, hD, integral_prod _ hint]
  exact integral_congr_ae (Filter.Eventually.of_forall hB)

/-! ## Part 5. UW3: the swap representation -/

/-- The mean of a function of the configuration times the inner swap mean, on the torus of
time extent `m + 1`, is the integral of Wilson's weight of the torus of time extent
`2 (m + 1)` against that function of the first block, over the square of the partition
function. -/
theorem ymExpect4D_mul_swapInner {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ φ U * swapInner s β Ms m U) =
      (∫ V, wilsonBoltzmann4D s β V * φ (firstBlock G Ms m V)
        ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms))) /
        wilsonPartition4D G s β (cons4 (m + 1) Ms) ^ 2 := by
  have hmaster := integral_wilson_swap_unwrap hs β Ms m hφ
  have hstep : ∫ U, wilsonBoltzmann4D s β U * (φ U * swapInner s β Ms m U)
        ∂(linkHaar4D G (cons4 (m + 1) Ms)) =
      (∫ U, wilsonBoltzmann4D s β U * (φ U * swapInt s β Ms m U)
        ∂(linkHaar4D G (cons4 (m + 1) Ms))) /
        wilsonPartition4D G s β (cons4 (m + 1) Ms) := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change wilsonBoltzmann4D s β U *
        (φ U * (swapInt s β Ms m U / wilsonPartition4D G s β (cons4 (m + 1) Ms))) =
      wilsonBoltzmann4D s β U * (φ U * swapInt s β Ms m U) /
        wilsonPartition4D G s β (cons4 (m + 1) Ms)
    ring
  unfold ymExpect4D
  rw [hstep, hmaster, div_div, ← sq]

/-- **UW3, THE SWAP REPRESENTATION.** At every real coupling, the swap mean is the partition
function of the torus of time extent `2 (m + 1)` over the square of the partition function of
the torus of time extent `m + 1`. -/
theorem swapMean_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) :
    swapMean s β Ms m =
      wilsonPartition4D G s β (cons4 (2 * (m + 1)) Ms) /
        wilsonPartition4D G s β (cons4 (m + 1) Ms) ^ 2 := by
  have h := ymExpect4D_mul_swapInner hs β Ms m (φ := fun _ ↦ 1) continuous_const
  have h1 : (fun U : Link4D (cons4 (m + 1) Ms) → G ↦ (1 : ℝ) * swapInner s β Ms m U) =
      swapInner s β Ms m := funext fun U ↦ one_mul _
  have h2 : (∫ V, wilsonBoltzmann4D s β V * (1 : ℝ)
        ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms))) =
      wilsonPartition4D G s β (cons4 (2 * (m + 1)) Ms) := by
    unfold wilsonPartition4D
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_one _)
  rw [h1, h2] at h
  exact h

/-- The swap mean is positive. -/
theorem swapMean_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) : 0 < swapMean s β Ms m := by
  rw [swapMean_eq hs β Ms m]
  exact div_pos (wilsonPartition4D_pos G hs β _) (pow_pos (wilsonPartition4D_pos G hs β _) 2)

/-! ## Part 6. UW5: the unwrapping of an observable of the first block -/

/-- **UW5, THE UNWRAPPING.** The mean, on the torus of time extent `2 (m + 1)`, of a function
of the first block, times the swap mean, is the mean on the torus of time extent `m + 1` of
that function times the inner swap mean. -/
theorem ymExpect4D_firstBlock_mul_swapMean {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ)
    {φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) (fun V ↦ φ (firstBlock G Ms m V)) *
        swapMean s β Ms m =
      ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ φ U * swapInner s β Ms m U) := by
  have hZ := (wilsonPartition4D_pos G hs β (cons4 (m + 1) Ms)).ne'
  have hZ2 := (wilsonPartition4D_pos G hs β (cons4 (2 * (m + 1)) Ms)).ne'
  rw [ymExpect4D_mul_swapInner hs β Ms m hφ, swapMean_eq hs β Ms m]
  unfold ymExpect4D
  field_simp

/-- **UW5, the covariance form.** The difference of the two means of a function of the
configuration, of the torus of time extent `m + 1` and of the first block of the torus of time
extent `2 (m + 1)`, times the swap mean, is minus the covariance of the function and the inner
swap mean. -/
theorem unwrap_covariance {s : G → ℝ} (hs : Continuous s) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) {φ : (Link4D (cons4 (m + 1) Ms) → G) → ℝ}
    (hφ : Continuous φ) :
    (ymExpect4D G s β (cons4 (m + 1) Ms) φ -
        ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) (fun V ↦ φ (firstBlock G Ms m V))) *
        swapMean s β Ms m =
      ymExpect4D G s β (cons4 (m + 1) Ms) φ * swapMean s β Ms m -
        ymExpect4D G s β (cons4 (m + 1) Ms) (fun U ↦ φ U * swapInner s β Ms m U) := by
  rw [sub_mul, ymExpect4D_firstBlock_mul_swapMean hs β Ms m hφ]

/-! ## Part 7. UW4: the swap defect -/

/-- The sides of space of the two boxes of the swap defect at the side `m + 1`. -/
abbrev spaceSides (m : ℕ) : Fin 3 → ℕ := fun _ ↦ 2 * (m + 1)

instance instNeZeroSpaceSides (m : ℕ) (a : Fin 3) : NeZero (spaceSides m a) :=
  ⟨Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero m)⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] in
/-- The exponential of minus the defect of two logarithms. -/
lemma exp_neg_two_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(2 * Real.log a - Real.log b)) = b / a ^ 2 := by
  rw [neg_sub, Real.exp_sub, Real.exp_log hb, two_mul, Real.exp_add, Real.exp_log ha, ← sq]

/-- **UW4.** At a coupling that is not negative, the exponential of minus the swap defect of
the side `m + 1` is the swap mean on the time-first half box. -/
theorem exp_neg_swapDefect4D {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    Real.exp (-(swapDefect4D G s β (m + 1))) = swapMean s β (spaceSides m) m := by
  have hD := swapDefect4D_of_nonneg G s hβ (Nat.succ_pos m)
  have hh : wilsonPartition4D G s β (boxHalf4D (m + 1)) =
      wilsonPartition4D G s β (cons4 (m + 1) (spaceSides m)) :=
    wilsonPartition4D_congr_sides G (boxHalf4D_eq_cons4 (m + 1))
  have hf : wilsonPartition4D G s β (boxFull4D (m + 1)) =
      wilsonPartition4D G s β (cons4 (2 * (m + 1)) (spaceSides m)) :=
    wilsonPartition4D_congr_sides G (boxFull4D_eq_cons4 (m + 1))
  rw [swapMean_eq hs β (spaceSides m) m, hD, hh, hf]
  exact exp_neg_two_log_sub_log (wilsonPartition4D_pos G hs β _)
    (wilsonPartition4D_pos G hs β _)

/-- **UW4, the cold criterion.** At a coupling that is not negative, the swap defect of the
side `m + 1` is at most `c` exactly when `exp (-c)` is at most the swap mean. -/
theorem swapDefect4D_le_iff_swapMean {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (c : ℝ) :
    swapDefect4D G s β (m + 1) ≤ c ↔ Real.exp (-c) ≤ swapMean s β (spaceSides m) m := by
  rw [← exp_neg_swapDefect4D hs hβ m, Real.exp_le_exp, neg_le_neg_iff]

/-- **UW4.** A swap mean at least `exp (-c)` gives a swap defect at most `c`. -/
theorem swapDefect4D_le_of_swapMean {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) {c : ℝ} (hmean : Real.exp (-c) ≤ swapMean s β (spaceSides m) m) :
    swapDefect4D G s β (m + 1) ≤ c :=
  (swapDefect4D_le_iff_swapMean hs hβ m c).mpr hmean

/-- **UW4.** A swap defect at most `c` gives a swap mean at least `exp (-c)`. -/
theorem swapMean_ge_of_swapDefect4D_le {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) {c : ℝ} (hD : swapDefect4D G s β (m + 1) ≤ c) :
    Real.exp (-c) ≤ swapMean s β (spaceSides m) m :=
  (swapDefect4D_le_iff_swapMean hs hβ m c).mp hD

end Swap

end

end Aperanton.LocalShiftUnwrapping4D

#print axioms Aperanton.LocalShiftUnwrapping4D.measurePreserving_selfEquiv
#print axioms Aperanton.LocalShiftUnwrapping4D.continuous_selfEquiv_symm
#print axioms Aperanton.LocalShiftUnwrapping4D.planeBoltzmann4D_selfBlock
#print axioms Aperanton.LocalShiftUnwrapping4D.integral_wilson_selfBlock
#print axioms Aperanton.LocalShiftUnwrapping4D.integral_wilson_swap_unwrap
#print axioms Aperanton.LocalShiftUnwrapping4D.swapMean_eq
#print axioms Aperanton.LocalShiftUnwrapping4D.swapMean_pos
#print axioms Aperanton.LocalShiftUnwrapping4D.ymExpect4D_firstBlock_mul_swapMean
#print axioms Aperanton.LocalShiftUnwrapping4D.unwrap_covariance
#print axioms Aperanton.LocalShiftUnwrapping4D.exp_neg_swapDefect4D
#print axioms Aperanton.LocalShiftUnwrapping4D.swapDefect4D_le_iff_swapMean
#print axioms Aperanton.LocalShiftUnwrapping4D.swapDefect4D_le_of_swapMean
#print axioms Aperanton.LocalShiftUnwrapping4D.swapMean_ge_of_swapDefect4D_le
