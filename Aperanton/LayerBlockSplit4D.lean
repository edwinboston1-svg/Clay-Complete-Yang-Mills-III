/-
  Aperanton/LayerBlockSplit4D.lean -- WILSON'S WEIGHT ON TWO BLOCKS OF SLICES.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 101
  (staked before this module, commit 03dfe9921f), rows LB1 to LB4.  It serves the record's
  5.1 (ii) through input 4 of Claim F of the slope page and nothing else.

  The torus is `cons4 (2 (m + 1)) Ms`: an even time extent, cut into two blocks of `m + 1`
  consecutive slices.  A block is one product over an index type, `BlockIdx Ms m → G`: the links
  of space of its slices (`bS x j`), the time-like links between two of its slices (`bI x j`,
  from the slice `j` to the slice `j + 1`), and the time-like links above its top slice
  (`bC x`, the cut links of the block).

  Part 1.  `timeLo`, `timeHi`, `blockIdx`: the circle of length `2 (m + 1)` is the disjoint
    union of its two halves; the four successor identities (LB2).
  Part 2.  `timeAt`, and `planeBoltzmann4D_slices`: the weight of a configuration in its own
    slices (LB1; the kernel's `planeBoltzmann_sliceSplit` read at an arbitrary configuration).
  Part 3.  `blockEquiv`: a configuration from its two blocks, measure preserving from the
    product of the two block measures to `linkHaar4D`, continuous (LB3).
  Part 4.  `halfW`, `kRaw`, `planeBoltzmann4D_blocks`, `wilsonBoltzmann4D_blocks`,
    `integral_wilson_blocks`: the weight is the weight of each block times the two cut layers
    (LB4), for every plaquette weight, with no invariance of the weight used.

  What is NOT in this module.  No reflection, no positivity, no inequality: the layer reflection
  is the next module (rows LF1 to LF7 of the same section).  Nothing of the record's 5.1 is
  shortened by this module.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.BondMoveDecimation4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory

namespace Aperanton.LayerBlockSplit4D

open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D

noncomputable section

/-! ## Part 1. The two halves of a circle of even length (LB2) -/

section Halves

variable (m : ℕ)

/-- The time `j` of the first half of the circle of length `2 (m + 1)`. -/
def timeLo (j : Fin (m + 1)) : ZMod (2 * (m + 1)) := ((j.val : ℕ) : ZMod (2 * (m + 1)))

/-- The time `m + 1 + j` of the second half of the circle of length `2 (m + 1)`. -/
def timeHi (j : Fin (m + 1)) : ZMod (2 * (m + 1)) :=
  ((m + 1 + j.val : ℕ) : ZMod (2 * (m + 1)))

lemma timeLo_val (j : Fin (m + 1)) : (timeLo m j).val = j.val := by
  unfold timeLo
  apply ZMod.val_natCast_of_lt
  have := j.isLt
  omega

lemma timeHi_val (j : Fin (m + 1)) : (timeHi m j).val = m + 1 + j.val := by
  unfold timeHi
  apply ZMod.val_natCast_of_lt
  have := j.isLt
  omega

/-- Inside the first half the next time is the next index. -/
lemma timeLo_castSucc_add_one (j : Fin m) :
    timeLo m j.castSucc + 1 = timeLo m j.succ := by
  unfold timeLo
  rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]

/-- After the last time of the first half comes the first time of the second. -/
lemma timeLo_last_add_one : timeLo m (Fin.last m) + 1 = timeHi m 0 := by
  unfold timeLo timeHi
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  rw [Fin.val_last, h0, Nat.add_zero, Nat.cast_add, Nat.cast_one]

/-- Inside the second half the next time is the next index. -/
lemma timeHi_castSucc_add_one (j : Fin m) :
    timeHi m j.castSucc + 1 = timeHi m j.succ := by
  unfold timeHi
  rw [Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc, Nat.cast_add (m + 1 + j.val) 1,
    Nat.cast_one]

/-- After the last time of the second half comes the first time of the first: the circle
closes. -/
lemma timeHi_last_add_one : timeHi m (Fin.last m) + 1 = timeLo m 0 := by
  unfold timeLo timeHi
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  have h2 : ((m + 1 + m : ℕ) : ZMod (2 * (m + 1))) + 1 =
      ((2 * (m + 1) : ℕ) : ZMod (2 * (m + 1))) := by
    rw [← Nat.cast_one (R := ZMod (2 * (m + 1))), ← Nat.cast_add]
    congr 1
    omega
  rw [Fin.val_last, h0, h2, ZMod.natCast_self, Nat.cast_zero]

/-- The circle of length `2 (m + 1)` is the disjoint union of its two halves. -/
def blockIdx : Fin (m + 1) ⊕ Fin (m + 1) ≃ ZMod (2 * (m + 1)) :=
  Equiv.ofBijective (Sum.elim (timeLo m) (timeHi m)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h
      · have h' : timeLo m a = timeLo m b := h
        have hv : (timeLo m a).val = (timeLo m b).val := congrArg ZMod.val h'
        rw [timeLo_val, timeLo_val] at hv
        exact congrArg Sum.inl (Fin.ext hv)
      · have h' : timeLo m a = timeHi m b := h
        have hv : (timeLo m a).val = (timeHi m b).val := congrArg ZMod.val h'
        rw [timeLo_val, timeHi_val] at hv
        have := a.isLt
        omega
      · have h' : timeHi m a = timeLo m b := h
        have hv : (timeHi m a).val = (timeLo m b).val := congrArg ZMod.val h'
        rw [timeHi_val, timeLo_val] at hv
        have := b.isLt
        omega
      · have h' : timeHi m a = timeHi m b := h
        have hv : (timeHi m a).val = (timeHi m b).val := congrArg ZMod.val h'
        rw [timeHi_val, timeHi_val] at hv
        exact congrArg Sum.inr (Fin.ext (by omega))
    · rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]
      ring)

@[simp] lemma blockIdx_inl (j : Fin (m + 1)) : blockIdx m (Sum.inl j) = timeLo m j := rfl

@[simp] lemma blockIdx_inr (j : Fin (m + 1)) : blockIdx m (Sum.inr j) = timeHi m j := rfl

/-- A product over the circle of length `2 (m + 1)` as the product over its two halves. -/
lemma prod_zmod_halves (f : ZMod (2 * (m + 1)) → ℝ) :
    ∏ t : ZMod (2 * (m + 1)), f t =
      (∏ j : Fin (m + 1), f (timeLo m j)) * ∏ j : Fin (m + 1), f (timeHi m j) := by
  rw [← (blockIdx m).prod_comp, Fintype.prod_sum_type]
  rfl

end Halves

/-! ## Part 2. The weight of a configuration in its own slices (LB1) -/

/-- The time-like links above the slice `t` of a configuration on `cons4 L Ms`. -/
def timeAt {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) : Site3D Ms → G :=
  fun y ↦ U (consSite4D t y, 0)

/-- **LB1.** The weight of a configuration in its own slices: the kernel's
`planeBoltzmann_sliceSplit`, read at an arbitrary configuration. -/
theorem planeBoltzmann4D_slices {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (w : Plane4 → G → ℝ) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (U : Link4D (cons4 L Ms) → G) :
    planeBoltzmann4D G w U =
      ∏ t : ZMod L, (tempW G w (timeAt t U) (sliceAt t U) (sliceAt (t + 1) U) *
        spatW G w (sliceAt t U)) := by
  obtain ⟨⟨T, S⟩, rfl⟩ := (sliceSplit G L Ms).surjective U
  have hT : ∀ t : ZMod L, timeAt t (sliceSplit G L Ms (T, S)) = T t := fun t ↦
    funext fun y ↦ sliceSplit_zero G L Ms T S t y
  have hS : ∀ t : ZMod L, sliceAt t (sliceSplit G L Ms (T, S)) = S t := fun t ↦
    sliceAt_sliceSplit G L Ms (T, S) t
  rw [planeBoltzmann_sliceSplit G w L Ms T S]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [hT t, hS t, hS (t + 1)]

/-! ## Part 3. Blocks, and a configuration from its two blocks (LB3) -/

/-- The index of the links of a block of `m + 1` slices: the links of space of its slices, the
time-like links between two of its slices, and the time-like links above its top slice. -/
abbrev BlockIdx (Ms : Fin 3 → ℕ) (m : ℕ) : Type :=
  (Fin (m + 1) × Link3D Ms) ⊕ ((Fin m × Site3D Ms) ⊕ Site3D Ms)

/-- A block of `m + 1` slices: a group element on each of its links. -/
abbrev Block (G : Type*) (Ms : Fin 3 → ℕ) (m : ℕ) : Type _ := BlockIdx Ms m → G

section Coordinates

variable {G : Type*} {Ms : Fin 3 → ℕ} {m : ℕ}

/-- The slice `j` of a block. -/
def bS (x : Block G Ms m) (j : Fin (m + 1)) : Link3D Ms → G :=
  fun e ↦ x (Sum.inl (j, e))

/-- The time-like links of a block from its slice `j` to its slice `j + 1`. -/
def bI (x : Block G Ms m) (j : Fin m) : Site3D Ms → G :=
  fun y ↦ x (Sum.inr (Sum.inl (j, y)))

/-- The time-like links above the top slice of a block: its cut links. -/
def bC (x : Block G Ms m) : Site3D Ms → G :=
  fun y ↦ x (Sum.inr (Sum.inr y))

lemma continuous_bS [TopologicalSpace G] (j : Fin (m + 1)) :
    Continuous (fun x : Block G Ms m ↦ bS x j) :=
  continuous_pi fun e ↦ continuous_apply (Sum.inl (j, e) : BlockIdx Ms m)

lemma continuous_bI [TopologicalSpace G] (j : Fin m) :
    Continuous (fun x : Block G Ms m ↦ bI x j) :=
  continuous_pi fun y ↦ continuous_apply (Sum.inr (Sum.inl (j, y)) : BlockIdx Ms m)

lemma continuous_bC [TopologicalSpace G] :
    Continuous (fun x : Block G Ms m ↦ bC x) :=
  continuous_pi fun y ↦ continuous_apply (Sum.inr (Sum.inr y) : BlockIdx Ms m)

end Coordinates

/-- The product Haar measure of a block. -/
def blockHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) : Measure (Block G Ms m) :=
  Measure.pi (fun _ : BlockIdx Ms m ↦ probHaar G)

instance instProbBlockHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) : IsProbabilityMeasure (blockHaar G Ms m) := by
  unfold blockHaar
  infer_instance

/-- The time-like links above each slice and the slices of a block, from its three kinds of
links: the cut links are the time-like links above the last slice. -/
def blockLinks (Ms : Fin 3 → ℕ) (m : ℕ) :
    BlockIdx Ms m ≃ (Fin (m + 1) × Site3D Ms) ⊕ (Fin (m + 1) × Link3D Ms) where
  toFun i := Sum.elim (fun je : Fin (m + 1) × Link3D Ms ↦ Sum.inr je)
    (Sum.elim (fun jy : Fin m × Site3D Ms ↦ Sum.inl (jy.1.castSucc, jy.2))
      (fun y : Site3D Ms ↦ Sum.inl (Fin.last m, y))) i
  invFun i := Sum.elim
    (fun jy : Fin (m + 1) × Site3D Ms ↦
      Fin.lastCases (motive := fun _ ↦ BlockIdx Ms m) (Sum.inr (Sum.inr jy.2))
        (fun k ↦ Sum.inr (Sum.inl (k, jy.2))) jy.1)
    (fun je : Fin (m + 1) × Link3D Ms ↦ Sum.inl je) i
  left_inv := by
    rintro (je | ⟨j, y⟩ | y)
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, Fin.lastCases_castSucc]
    · simp only [Sum.elim_inr, Sum.elim_inl, Fin.lastCases_last]
  right_inv := by
    rintro (⟨j, y⟩ | je)
    · induction j using Fin.lastCases with
      | last => simp only [Sum.elim_inl, Fin.lastCases_last, Sum.elim_inr]
      | cast k => simp only [Sum.elim_inl, Fin.lastCases_castSucc, Sum.elim_inr]
    · rfl

/-- Two families of two kinds over one index, sorted by kind. -/
def sumSortEquiv (I A B : Type*) :
    ((I × A) ⊕ (I × B)) ⊕ ((I × A) ⊕ (I × B)) ≃ ((I ⊕ I) × A) ⊕ ((I ⊕ I) × B) where
  toFun i := Sum.elim
    (Sum.elim (fun ia : I × A ↦ Sum.inl (Sum.inl ia.1, ia.2))
      (fun ib : I × B ↦ Sum.inr (Sum.inl ib.1, ib.2)))
    (Sum.elim (fun ia : I × A ↦ Sum.inl (Sum.inr ia.1, ia.2))
      (fun ib : I × B ↦ Sum.inr (Sum.inr ib.1, ib.2))) i
  invFun i := Sum.elim
    (fun sa : (I ⊕ I) × A ↦ Sum.elim (fun k : I ↦ Sum.inl (Sum.inl (k, sa.2)))
      (fun k : I ↦ Sum.inr (Sum.inl (k, sa.2))) sa.1)
    (fun sb : (I ⊕ I) × B ↦ Sum.elim (fun k : I ↦ Sum.inl (Sum.inr (k, sb.2)))
      (fun k : I ↦ Sum.inr (Sum.inr (k, sb.2))) sb.1) i
  left_inv := by
    rintro ((⟨k, a⟩ | ⟨k, b⟩) | (⟨k, a⟩ | ⟨k, b⟩)) <;> rfl
  right_inv := by
    rintro (⟨k | k, a⟩ | ⟨k | k, b⟩) <;> rfl

/-- The links of the torus of time extent `2 (m + 1)` are the links of two blocks. -/
def blockLinkEquiv (Ms : Fin 3 → ℕ) (m : ℕ) :
    BlockIdx Ms m ⊕ BlockIdx Ms m ≃ Link4D (cons4 (2 * (m + 1)) Ms) :=
  ((Equiv.sumCongr (blockLinks Ms m) (blockLinks Ms m)).trans
      (sumSortEquiv (Fin (m + 1)) (Site3D Ms) (Link3D Ms))).trans
    ((Equiv.sumCongr ((blockIdx m).prodCongr (Equiv.refl (Site3D Ms)))
        ((blockIdx m).prodCongr (Equiv.refl (Link3D Ms)))).trans
      (linkSplitEquiv (2 * (m + 1)) Ms))

section LinkEval

variable (Ms : Fin 3 → ℕ) (m : ℕ)

lemma blockLinkEquiv_fst_slice (j : Fin (m + 1)) (e : Link3D Ms) :
    blockLinkEquiv Ms m (Sum.inl (Sum.inl (j, e))) =
      (consSite4D (timeLo m j) e.1, Fin.succ e.2) := rfl

lemma blockLinkEquiv_fst_inner (j : Fin m) (y : Site3D Ms) :
    blockLinkEquiv Ms m (Sum.inl (Sum.inr (Sum.inl (j, y)))) =
      (consSite4D (timeLo m j.castSucc) y, 0) := rfl

lemma blockLinkEquiv_fst_cut (y : Site3D Ms) :
    blockLinkEquiv Ms m (Sum.inl (Sum.inr (Sum.inr y))) =
      (consSite4D (timeLo m (Fin.last m)) y, 0) := rfl

lemma blockLinkEquiv_snd_slice (j : Fin (m + 1)) (e : Link3D Ms) :
    blockLinkEquiv Ms m (Sum.inr (Sum.inl (j, e))) =
      (consSite4D (timeHi m j) e.1, Fin.succ e.2) := rfl

lemma blockLinkEquiv_snd_inner (j : Fin m) (y : Site3D Ms) :
    blockLinkEquiv Ms m (Sum.inr (Sum.inr (Sum.inl (j, y)))) =
      (consSite4D (timeHi m j.castSucc) y, 0) := rfl

lemma blockLinkEquiv_snd_cut (y : Site3D Ms) :
    blockLinkEquiv Ms m (Sum.inr (Sum.inr (Sum.inr y))) =
      (consSite4D (timeHi m (Fin.last m)) y, 0) := rfl

end LinkEval

/-- A configuration of the torus of time extent `2 (m + 1)` from its two blocks. -/
def blockEquiv (G : Type*) [MeasurableSpace G] (Ms : Fin 3 → ℕ) (m : ℕ) :
    Block G Ms m × Block G Ms m ≃ᵐ (Link4D (cons4 (2 * (m + 1)) Ms) → G) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : BlockIdx Ms m ⊕ BlockIdx Ms m ↦ G)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Link4D (cons4 (2 * (m + 1)) Ms) ↦ G)
      (blockLinkEquiv Ms m))

section BlockEval

variable (G : Type*) [MeasurableSpace G] (Ms : Fin 3 → ℕ) (m : ℕ)

/-- The configuration made of two blocks, read at a link of one of them. -/
lemma blockEquiv_apply (x x' : Block G Ms m) (i : BlockIdx Ms m ⊕ BlockIdx Ms m) :
    blockEquiv G Ms m (x, x') (blockLinkEquiv Ms m i) = Sum.elim x x' i := by
  change Equiv.piCongrLeft (fun _ : Link4D (cons4 (2 * (m + 1)) Ms) ↦ G) (blockLinkEquiv Ms m)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : BlockIdx Ms m ⊕ BlockIdx Ms m ↦ G)).symm
      (x, x')) (blockLinkEquiv Ms m i) = Sum.elim x x' i
  rw [Equiv.piCongrLeft_apply_apply]
  rcases i with i | i <;> rfl

lemma sliceAt_blockEquiv_lo (x x' : Block G Ms m) (j : Fin (m + 1)) :
    sliceAt (timeLo m j) (blockEquiv G Ms m (x, x')) = bS x j := by
  funext e
  have h := blockEquiv_apply G Ms m x x' (Sum.inl (Sum.inl (j, e)))
  rw [blockLinkEquiv_fst_slice] at h
  exact h

lemma sliceAt_blockEquiv_hi (x x' : Block G Ms m) (j : Fin (m + 1)) :
    sliceAt (timeHi m j) (blockEquiv G Ms m (x, x')) = bS x' j := by
  funext e
  have h := blockEquiv_apply G Ms m x x' (Sum.inr (Sum.inl (j, e)))
  rw [blockLinkEquiv_snd_slice] at h
  exact h

lemma timeAt_blockEquiv_lo_inner (x x' : Block G Ms m) (j : Fin m) :
    timeAt (timeLo m j.castSucc) (blockEquiv G Ms m (x, x')) = bI x j := by
  funext y
  have h := blockEquiv_apply G Ms m x x' (Sum.inl (Sum.inr (Sum.inl (j, y))))
  rw [blockLinkEquiv_fst_inner] at h
  exact h

lemma timeAt_blockEquiv_lo_cut (x x' : Block G Ms m) :
    timeAt (timeLo m (Fin.last m)) (blockEquiv G Ms m (x, x')) = bC x := by
  funext y
  have h := blockEquiv_apply G Ms m x x' (Sum.inl (Sum.inr (Sum.inr y)))
  rw [blockLinkEquiv_fst_cut] at h
  exact h

lemma timeAt_blockEquiv_hi_inner (x x' : Block G Ms m) (j : Fin m) :
    timeAt (timeHi m j.castSucc) (blockEquiv G Ms m (x, x')) = bI x' j := by
  funext y
  have h := blockEquiv_apply G Ms m x x' (Sum.inr (Sum.inr (Sum.inl (j, y))))
  rw [blockLinkEquiv_snd_inner] at h
  exact h

lemma timeAt_blockEquiv_hi_cut (x x' : Block G Ms m) :
    timeAt (timeHi m (Fin.last m)) (blockEquiv G Ms m (x, x')) = bC x' := by
  funext y
  have h := blockEquiv_apply G Ms m x x' (Sum.inr (Sum.inr (Sum.inr y)))
  rw [blockLinkEquiv_snd_cut] at h
  exact h

/-- The configuration is a continuous function of its two blocks. -/
lemma continuous_blockEquiv [TopologicalSpace G] : Continuous (blockEquiv G Ms m) := by
  refine continuous_pi fun l ↦ ?_
  obtain ⟨i, rfl⟩ := (blockLinkEquiv Ms m).surjective l
  have hev : (fun p : Block G Ms m × Block G Ms m ↦
      blockEquiv G Ms m p (blockLinkEquiv Ms m i)) = fun p ↦ Sum.elim p.1 p.2 i := by
    funext p
    rcases p with ⟨x, x'⟩
    exact blockEquiv_apply G Ms m x x' i
  rw [hev]
  rcases i with i | i
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd

end BlockEval

/-- **LB3.** The configuration made of two blocks is measure preserving from the product of the
two block measures to the Haar measure of the torus. -/
theorem measurePreserving_blockEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ) :
    MeasurePreserving (blockEquiv G Ms m) ((blockHaar G Ms m).prod (blockHaar G Ms m))
      (linkHaar4D G (cons4 (2 * (m + 1)) Ms)) :=
  (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Link4D (cons4 (2 * (m + 1)) Ms) ↦ probHaar G) (blockLinkEquiv Ms m)).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (fun _ : BlockIdx Ms m ⊕ BlockIdx Ms m ↦ probHaar G))

/-! ## Part 4. The weight of two blocks (LB4) -/

section Weights

variable {G : Type*} [Group G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}

/-- The weight of a block: its layers of time-like plaquettes and the plaquettes of space of
its slices. It does not read the cut links of the block. -/
def halfW (w : Plane4 → G → ℝ) (x : Block G Ms m) : ℝ :=
  (∏ j : Fin m, tempW G w (bI x j) (bS x j.castSucc) (bS x j.succ)) *
    ∏ j : Fin (m + 1), spatW G w (bS x j)

/-- The weight of the two cut layers: from the top slice of each block to the bottom slice of
the other. -/
def kRaw (w : Plane4 → G → ℝ) (x x' : Block G Ms m) : ℝ :=
  tempW G w (bC x) (bS x (Fin.last m)) (bS x' 0) *
    tempW G w (bC x') (bS x' (Fin.last m)) (bS x 0)

/-- The weight of a block is nonnegative when the plaquette weight is. -/
lemma halfW_nonneg {w : Plane4 → G → ℝ} (hw : ∀ p g, 0 ≤ w p g) (x : Block G Ms m) :
    0 ≤ halfW w x := by
  unfold halfW tempW spatW
  exact mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun e _ ↦ hw _ _)
    (Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun p _ ↦ hw _ _)

/-- The weight of a block is a continuous function of the block. -/
lemma continuous_halfW [TopologicalSpace G] [IsTopologicalGroup G] {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) : Continuous (fun x : Block G Ms m ↦ halfW w x) := by
  have h1 : Continuous (fun x : Block G Ms m ↦
      ∏ j : Fin m, tempW G w (bI x j) (bS x j.castSucc) (bS x j.succ)) :=
    continuous_finsetProd _ fun j _ ↦ continuous_tempW_comp G hw (continuous_bI j)
      (continuous_bS j.castSucc) (continuous_bS j.succ)
  have h2 : Continuous (fun x : Block G Ms m ↦ ∏ j : Fin (m + 1), spatW G w (bS x j)) :=
    continuous_finsetProd _ fun j _ ↦ continuous_spatW_comp G hw (continuous_bS j)
  exact h1.mul h2

variable [MeasurableSpace G]

/-- The layers and the slices of the first block, with the cut layer above it. -/
lemma prod_lo_half (w : Plane4 → G → ℝ) (x x' : Block G Ms m) :
    ∏ j : Fin (m + 1),
        (tempW G w (timeAt (timeLo m j) (blockEquiv G Ms m (x, x')))
            (sliceAt (timeLo m j) (blockEquiv G Ms m (x, x')))
            (sliceAt (timeLo m j + 1) (blockEquiv G Ms m (x, x'))) *
          spatW G w (sliceAt (timeLo m j) (blockEquiv G Ms m (x, x')))) =
      halfW w x * tempW G w (bC x) (bS x (Fin.last m)) (bS x' 0) := by
  rw [Fin.prod_univ_castSucc]
  simp only [timeLo_castSucc_add_one, timeLo_last_add_one, sliceAt_blockEquiv_lo,
    sliceAt_blockEquiv_hi, timeAt_blockEquiv_lo_inner, timeAt_blockEquiv_lo_cut]
  unfold halfW
  rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
  ring

/-- The layers and the slices of the second block, with the cut layer above it. -/
lemma prod_hi_half (w : Plane4 → G → ℝ) (x x' : Block G Ms m) :
    ∏ j : Fin (m + 1),
        (tempW G w (timeAt (timeHi m j) (blockEquiv G Ms m (x, x')))
            (sliceAt (timeHi m j) (blockEquiv G Ms m (x, x')))
            (sliceAt (timeHi m j + 1) (blockEquiv G Ms m (x, x'))) *
          spatW G w (sliceAt (timeHi m j) (blockEquiv G Ms m (x, x')))) =
      halfW w x' * tempW G w (bC x') (bS x' (Fin.last m)) (bS x 0) := by
  rw [Fin.prod_univ_castSucc]
  simp only [timeHi_castSucc_add_one, timeHi_last_add_one, sliceAt_blockEquiv_lo,
    sliceAt_blockEquiv_hi, timeAt_blockEquiv_hi_inner, timeAt_blockEquiv_hi_cut]
  unfold halfW
  rw [Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
  ring

end Weights

/-- **LB4.** The weight of a configuration made of two blocks is the weight of each block
times the weight of the two cut layers, for every plaquette weight. -/
theorem planeBoltzmann4D_blocks {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (w : Plane4 → G → ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) (x x' : Block G Ms m) :
    planeBoltzmann4D G w (blockEquiv G Ms m (x, x')) =
      halfW w x * halfW w x' * kRaw w x x' := by
  rw [planeBoltzmann4D_slices w (2 * (m + 1)) Ms, prod_zmod_halves m, prod_lo_half w x x',
    prod_hi_half w x x']
  unfold kRaw
  ring

/-- Wilson's weight of one plaquette, the same on every plane. -/
abbrev wilsonP {G : Type*} (s : G → ℝ) (β : ℝ) : Plane4 → G → ℝ :=
  fun _ g ↦ Real.exp (β * s g)

/-- **LB4 for Wilson's weight**, for every plaquette function: no invariance of it is used. -/
theorem wilsonBoltzmann4D_blocks {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) (x x' : Block G Ms m) :
    wilsonBoltzmann4D s β (blockEquiv G Ms m (x, x')) =
      halfW (wilsonP s β) x * halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x' := by
  rw [wilsonBoltzmann4D_eq_planeBoltzmann4D G s β]
  exact planeBoltzmann4D_blocks (wilsonP s β) Ms m x x'

/-- **LB4, the integral.** The integral of Wilson's weight times a function of the
configuration is an integral over the two blocks. -/
theorem integral_wilson_blocks {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (β : ℝ) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (m : ℕ) (F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ) :
    ∫ U, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G (cons4 (2 * (m + 1)) Ms)) =
      ∫ p : Block G Ms m × Block G Ms m,
        halfW (wilsonP s β) p.1 * halfW (wilsonP s β) p.2 * kRaw (wilsonP s β) p.1 p.2 *
          F (blockEquiv G Ms m p) ∂((blockHaar G Ms m).prod (blockHaar G Ms m)) := by
  rw [← (measurePreserving_blockEquiv G Ms m).integral_comp'
    (fun U ↦ wilsonBoltzmann4D s β U * F U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  rcases p with ⟨x, x'⟩
  change wilsonBoltzmann4D s β (blockEquiv G Ms m (x, x')) * F (blockEquiv G Ms m (x, x')) =
    halfW (wilsonP s β) x * halfW (wilsonP s β) x' * kRaw (wilsonP s β) x x' *
      F (blockEquiv G Ms m (x, x'))
  rw [wilsonBoltzmann4D_blocks s β Ms m x x']

end

end Aperanton.LayerBlockSplit4D

#print axioms Aperanton.LayerBlockSplit4D.blockIdx
#print axioms Aperanton.LayerBlockSplit4D.planeBoltzmann4D_slices
#print axioms Aperanton.LayerBlockSplit4D.blockLinkEquiv
#print axioms Aperanton.LayerBlockSplit4D.measurePreserving_blockEquiv
#print axioms Aperanton.LayerBlockSplit4D.continuous_blockEquiv
#print axioms Aperanton.LayerBlockSplit4D.planeBoltzmann4D_blocks
#print axioms Aperanton.LayerBlockSplit4D.wilsonBoltzmann4D_blocks
#print axioms Aperanton.LayerBlockSplit4D.integral_wilson_blocks
