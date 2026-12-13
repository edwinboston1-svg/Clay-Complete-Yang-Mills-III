/-
  Aperanton/WilsonSlabCluster4D.lean -- the Wilson expectation clusters between two slabs of time
  slices at the rate of the axis-0 swap defect.

  On the periodic lattice `cons4 L Ms`, at a coupling `β ≥ 0`, for the single-plaquette function
  `charPlaq G R` of a continuous unitary representation `R` of a compact group `G`: let `F₁` be a
  product of bounded continuous gauge-invariant functions of the spatial links of `s₁` consecutive
  time slices, `F₂` such a product on `s₂` consecutive slices, `g` free slices between the two
  slabs and `g'` free slices on the other side of the time circle (`s₁ + g + s₂ + g' = L`). With
  `A = exactAxis0Defect G R β N Ms = 2 log Z(N) - log Z(2N)` (time extents `N`, `2N`, the same
  spatial sides) and `η = e^A - 1 < 1`, `N ≤ g' + 1`:

      | ⟨F₁ F₂⟩ - ⟨F₁⟩ ⟨F₂⟩ |  ≤  C₁ C₂ ( η^((g+1)/N) + 6 η^⌊(g'+1)/N⌋ )

  (`wilson_two_slab_cluster`), `C₁`, `C₂` the products of the bounds. The same bound holds for
  combinations of such products with the sums of the weights in the place of `C₁`, `C₂`
  (`IsSlabSum`, `wilson_slabSum_cluster`).

  The proof: the trace formula with insertions of `SliceInsertionTrace4D` at every degree `K` of
  the kernel's polynomial model, the finite-dimensional bound `transfer_cluster_bound`, and the
  limit `K → ∞` by dominated convergence.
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
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.WilsonSlabCluster4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.TransferClusterBound Aperanton.SliceInsertionTrace4D

noncomputable section

/-! ## Part 1. Slice observables -/

/-- **A SLICE OBSERVABLE**: a continuous gauge-invariant function of the spatial links of one time
slice, with a bound. -/
structure SliceObs (G : Type*) [Group G] [TopologicalSpace G] (Ms : Fin 3 → ℕ) where
  toFun : (Link3D Ms → G) → ℝ
  cont : Continuous toFun
  gauge : ∀ (g : Site3D Ms → G) (V : Link3D Ms → G), toFun (gauge3D g V) = toFun V
  B : ℝ
  bound : ∀ V : Link3D Ms → G, |toFun V| ≤ B

section Obs

variable {G : Type*} [Group G] [TopologicalSpace G] {Ms : Fin 3 → ℕ}

lemma SliceObs.B_nonneg (o : SliceObs G Ms) : 0 ≤ o.B :=
  le_trans (abs_nonneg _) (o.bound (fun _ ↦ 1))

instance : One (SliceObs G Ms) :=
  ⟨{ toFun := fun _ ↦ 1
     cont := continuous_const
     gauge := fun _ _ ↦ rfl
     B := 1
     bound := fun _ ↦ by simp }⟩

@[simp] lemma SliceObs.one_toFun (V : Link3D Ms → G) : (1 : SliceObs G Ms).toFun V = 1 := rfl

@[simp] lemma SliceObs.one_B : (1 : SliceObs G Ms).B = 1 := rfl

instance : Mul (SliceObs G Ms) :=
  ⟨fun o o' ↦
    { toFun := fun V ↦ o.toFun V * o'.toFun V
      cont := o.cont.mul o'.cont
      gauge := fun g V ↦ by
        show o.toFun (gauge3D g V) * o'.toFun (gauge3D g V) = o.toFun V * o'.toFun V
        rw [o.gauge, o'.gauge]
      B := o.B * o'.B
      bound := fun V ↦ by
        show |o.toFun V * o'.toFun V| ≤ o.B * o'.B
        rw [abs_mul]
        exact mul_le_mul (o.bound V) (o'.bound V) (abs_nonneg _) o.B_nonneg }⟩

@[simp] lemma SliceObs.mul_toFun (o o' : SliceObs G Ms) (V : Link3D Ms → G) :
    (o * o').toFun V = o.toFun V * o'.toFun V := rfl

@[simp] lemma SliceObs.mul_B (o o' : SliceObs G Ms) : (o * o').B = o.B * o'.B := rfl

/-! ## Part 2. Slabs -/

/-- The product of a list of slice observables on consecutive time slices, from the slice `p`. -/
def slabFn {L : ℕ} : ZMod L → List (SliceObs G Ms) → (Link4D (cons4 L Ms) → G) → ℝ
  | _, [], _ => 1
  | p, o :: ℓ, U => o.toFun (sliceAt p U) * slabFn (p + 1) ℓ U

/-- The product of the bounds of a list of slice observables. -/
def slabC (ℓ : List (SliceObs G Ms)) : ℝ := (ℓ.map SliceObs.B).prod

@[simp] lemma slabFn_nil {L : ℕ} (p : ZMod L) (U : Link4D (cons4 L Ms) → G) :
    slabFn p ([] : List (SliceObs G Ms)) U = 1 := rfl

lemma slabFn_cons {L : ℕ} (p : ZMod L) (o : SliceObs G Ms) (ℓ : List (SliceObs G Ms))
    (U : Link4D (cons4 L Ms) → G) :
    slabFn p (o :: ℓ) U = o.toFun (sliceAt p U) * slabFn (p + 1) ℓ U := rfl

@[simp] lemma slabC_nil : slabC ([] : List (SliceObs G Ms)) = 1 := by simp [slabC]

lemma slabC_cons (o : SliceObs G Ms) (ℓ : List (SliceObs G Ms)) :
    slabC (o :: ℓ) = o.B * slabC ℓ := by simp [slabC]

lemma slabC_append (ℓ ℓ' : List (SliceObs G Ms)) : slabC (ℓ ++ ℓ') = slabC ℓ * slabC ℓ' := by
  simp [slabC]

lemma slabC_replicate_one (r : ℕ) : slabC (List.replicate r (1 : SliceObs G Ms)) = 1 := by
  simp [slabC]

lemma slabC_nonneg (ℓ : List (SliceObs G Ms)) : 0 ≤ slabC ℓ := by
  induction ℓ with
  | nil => simp
  | cons o ℓ ih =>
    rw [slabC_cons]
    exact mul_nonneg o.B_nonneg ih

lemma slabFn_append {L : ℕ} (ℓ ℓ' : List (SliceObs G Ms)) (U : Link4D (cons4 L Ms) → G) :
    ∀ p : ZMod L,
      slabFn p (ℓ ++ ℓ') U = slabFn p ℓ U * slabFn (p + (ℓ.length : ZMod L)) ℓ' U := by
  induction ℓ with
  | nil =>
    intro p
    simp
  | cons o ℓ ih =>
    intro p
    have e : p + 1 + (ℓ.length : ZMod L) = p + (((o :: ℓ).length : ℕ) : ZMod L) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [List.cons_append, slabFn_cons, slabFn_cons, ih (p + 1), e, mul_assoc]

lemma slabFn_replicate_one {L : ℕ} (U : Link4D (cons4 L Ms) → G) :
    ∀ (r : ℕ) (p : ZMod L), slabFn p (List.replicate r (1 : SliceObs G Ms)) U = 1
  | 0, _ => rfl
  | r + 1, p => by
    rw [List.replicate_succ, slabFn_cons, slabFn_replicate_one U r (p + 1), SliceObs.one_toFun,
      mul_one]

lemma continuous_slabFn {L : ℕ} (ℓ : List (SliceObs G Ms)) :
    ∀ p : ZMod L, Continuous (slabFn p ℓ : (Link4D (cons4 L Ms) → G) → ℝ) := by
  induction ℓ with
  | nil =>
    intro p
    have h : (slabFn p ([] : List (SliceObs G Ms)) : (Link4D (cons4 L Ms) → G) → ℝ) =
        fun _ ↦ 1 := funext fun U ↦ rfl
    rw [h]
    exact continuous_const
  | cons o ℓ ih =>
    intro p
    have h : (slabFn p (o :: ℓ) : (Link4D (cons4 L Ms) → G) → ℝ) =
        fun U ↦ o.toFun (sliceAt p U) * slabFn (p + 1) ℓ U := funext fun U ↦ rfl
    rw [h]
    exact (o.cont.comp (continuous_sliceAt p)).mul (ih (p + 1))

lemma abs_slabFn_le {L : ℕ} (ℓ : List (SliceObs G Ms)) (U : Link4D (cons4 L Ms) → G) :
    ∀ p : ZMod L, |slabFn p ℓ U| ≤ slabC ℓ := by
  induction ℓ with
  | nil =>
    intro p
    simp
  | cons o ℓ ih =>
    intro p
    rw [slabFn_cons, slabC_cons, abs_mul]
    exact mul_le_mul (o.bound _) (ih (p + 1)) (abs_nonneg _) o.B_nonneg

/-- A slab as a product over the positions. -/
lemma slabFn_eq_prod_range {L : ℕ} (ℓ : List (SliceObs G Ms)) (U : Link4D (cons4 L Ms) → G) :
    ∀ p : ZMod L, slabFn p ℓ U =
      ∏ j ∈ Finset.range ℓ.length, (ℓ.getD j 1).toFun (sliceAt (p + (j : ZMod L)) U) := by
  induction ℓ with
  | nil =>
    intro p
    simp
  | cons o ℓ ih =>
    intro p
    rw [slabFn_cons, ih (p + 1), List.length_cons, Finset.prod_range_succ']
    have h0 : ((o :: ℓ).getD 0 1).toFun (sliceAt (p + ((0 : ℕ) : ZMod L)) U) =
        o.toFun (sliceAt p U) := by
      rw [List.getD_cons_zero, Nat.cast_zero, add_zero]
    have hs : ∀ j : ℕ, ((o :: ℓ).getD (j + 1) 1).toFun (sliceAt (p + ((j + 1 : ℕ) : ZMod L)) U) =
        (ℓ.getD j 1).toFun (sliceAt (p + 1 + (j : ZMod L)) U) := by
      intro j
      have e : p + ((j + 1 : ℕ) : ZMod L) = p + 1 + (j : ZMod L) := by
        push_cast
        ring
      rw [List.getD_cons_succ, e]
    rw [h0, Finset.prod_congr rfl (fun j _ ↦ hs j), mul_comm]

/-- A list of the length of the time circle, read around the circle from the slice `p`. -/
lemma prod_circle_eq_slabFn {L : ℕ} [NeZero L] (p : ZMod L) (ℓ : List (SliceObs G Ms))
    (hlen : ℓ.length = L) (U : Link4D (cons4 L Ms) → G) :
    ∏ t : ZMod L, (ℓ.getD (ZMod.val (t - p)) 1).toFun (sliceAt t U) = slabFn p ℓ U := by
  rw [slabFn_eq_prod_range, hlen]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  let zeqv : Fin (m + 1) ≃ ZMod (m + 1) :=
    { toFun := fun r ↦ (r.1 : ZMod (m + 1))
      invFun := fun t ↦ ⟨ZMod.val t, ZMod.val_lt t⟩
      left_inv := fun r ↦ by
        ext
        dsimp only
        rw [ZMod.val_natCast]
        exact Nat.mod_eq_of_lt r.2
      right_inv := fun t ↦ ZMod.natCast_zmod_val t }
  have h1 : ∏ t : ZMod (m + 1), (ℓ.getD (ZMod.val (t - p)) 1).toFun (sliceAt t U) =
      ∏ r : Fin (m + 1), (ℓ.getD (ZMod.val (p + (r.1 : ZMod (m + 1)) - p)) 1).toFun
        (sliceAt (p + (r.1 : ZMod (m + 1))) U) :=
    (Fintype.prod_equiv (zeqv.trans (Equiv.addLeft p)) _ _ fun r ↦ rfl).symm
  have h2 : ∀ r : Fin (m + 1),
      (ℓ.getD (ZMod.val (p + (r.1 : ZMod (m + 1)) - p)) 1).toFun
        (sliceAt (p + (r.1 : ZMod (m + 1))) U) =
      (ℓ.getD r.1 1).toFun (sliceAt (p + (r.1 : ZMod (m + 1))) U) := by
    intro r
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt r.2]
  rw [h1, Finset.prod_congr rfl (fun r _ ↦ h2 r)]
  exact Fin.prod_univ_eq_prod_range
    (fun j : ℕ ↦ (ℓ.getD j 1).toFun (sliceAt (p + (j : ZMod (m + 1))) U)) (m + 1)

lemma slabFn_shift0Conf {L : ℕ} (j : ℤ) (ℓ : List (SliceObs G Ms))
    (U : Link4D (cons4 L Ms) → G) :
    ∀ p : ZMod L, slabFn p ℓ (shift0Conf j U) = slabFn (p + (j : ZMod L)) ℓ U := by
  induction ℓ with
  | nil =>
    intro p
    rfl
  | cons o ℓ ih =>
    intro p
    have e : p + 1 + (j : ZMod L) = p + (j : ZMod L) + 1 := by ring
    rw [slabFn_cons, slabFn_cons, ih (p + 1), sliceAt_shift0Conf, e]

lemma slabFn_reflLinkConfig0 {L : ℕ} (ℓ : List (SliceObs G Ms)) (U : Link4D (cons4 L Ms) → G) :
    ∀ p : ZMod L, slabFn p ℓ (reflLinkConfig0 U) =
      slabFn (-(p + (ℓ.length : ZMod L)) + 1) ℓ.reverse U := by
  induction ℓ with
  | nil =>
    intro p
    rfl
  | cons o ℓ ih =>
    intro p
    have hpos : (-(p + (((o :: ℓ).length : ℕ) : ZMod L)) + 1) =
        -(p + 1 + (ℓ.length : ZMod L)) + 1 := by
      rw [List.length_cons]
      push_cast
      ring
    have hlast : -(p + 1 + (ℓ.length : ZMod L)) + 1 + ((ℓ.reverse.length : ℕ) : ZMod L) = -p := by
      rw [List.length_reverse]
      ring
    calc slabFn p (o :: ℓ) (reflLinkConfig0 U)
        = o.toFun (sliceAt (-p) U) *
            slabFn (-(p + 1 + (ℓ.length : ZMod L)) + 1) ℓ.reverse U := by
          rw [slabFn_cons, ih (p + 1), sliceAt_reflLinkConfig0]
      _ = slabFn (-(p + 1 + (ℓ.length : ZMod L)) + 1) ℓ.reverse U *
            slabFn (-(p + 1 + (ℓ.length : ZMod L)) + 1 + ((ℓ.reverse.length : ℕ) : ZMod L))
              [o] U := by
          rw [hlast, slabFn_cons, slabFn_nil, mul_one]
          exact mul_comm _ _
      _ = slabFn (-(p + 1 + (ℓ.length : ZMod L)) + 1) (ℓ.reverse ++ [o]) U :=
          (slabFn_append _ _ U _).symm
      _ = slabFn (-(p + (((o :: ℓ).length : ℕ) : ZMod L)) + 1) (o :: ℓ).reverse U := by
          rw [hpos, List.reverse_cons]

lemma slabFn_zipWith_mul {L : ℕ} (U : Link4D (cons4 L Ms) → G) :
    ∀ (ℓ ℓ' : List (SliceObs G Ms)), ℓ.length = ℓ'.length → ∀ p : ZMod L,
      slabFn p (List.zipWith (· * ·) ℓ ℓ') U = slabFn p ℓ U * slabFn p ℓ' U
  | [], [], _, p => by simp
  | o :: ℓ, o' :: ℓ', h, p => by
    have h' : ℓ.length = ℓ'.length := by simpa using h
    have ih := slabFn_zipWith_mul U ℓ ℓ' h' (p + 1)
    simp only [List.zipWith_cons_cons, slabFn_cons, SliceObs.mul_toFun, ih]
    ring
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

lemma slabC_zipWith_mul :
    ∀ (ℓ ℓ' : List (SliceObs G Ms)), ℓ.length = ℓ'.length →
      slabC (List.zipWith (· * ·) ℓ ℓ') = slabC ℓ * slabC ℓ'
  | [], [], _ => by simp
  | o :: ℓ, o' :: ℓ', h => by
    have h' : ℓ.length = ℓ'.length := by simpa using h
    have ih := slabC_zipWith_mul ℓ ℓ' h'
    simp only [List.zipWith_cons_cons, slabC_cons, SliceObs.mul_B, ih]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## Part 3. Combinations of slabs -/

/-- `IsSlabSum p s W F`: `F` is a combination of products of slice observables on the `s`
consecutive time slices from `p`, the weights times the bounds summing to at most `W`. -/
inductive IsSlabSum {L : ℕ} (p : ZMod L) (s : ℕ) :
    ℝ → ((Link4D (cons4 L Ms) → G) → ℝ) → Prop
  | single (ℓ : List (SliceObs G Ms)) (hlen : ℓ.length = s) :
      IsSlabSum p s (slabC ℓ) (slabFn p ℓ)
  | add {W₁ W₂ : ℝ} {F₁ F₂ : (Link4D (cons4 L Ms) → G) → ℝ} :
      IsSlabSum p s W₁ F₁ → IsSlabSum p s W₂ F₂ → IsSlabSum p s (W₁ + W₂) (fun U ↦ F₁ U + F₂ U)
  | smul (c : ℝ) {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ} :
      IsSlabSum p s W F → IsSlabSum p s (|c| * W) (fun U ↦ c * F U)
  | mono {W W' : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ} :
      IsSlabSum p s W F → W ≤ W' → IsSlabSum p s W' F

section SlabSum

variable {L : ℕ} {p : ZMod L} {s : ℕ}

lemma IsSlabSum.congr {W W' : ℝ} {F F' : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) (hW : W = W') (hF : F = F') : IsSlabSum p s W' F' := by
  subst hW
  subst hF
  exact h

lemma IsSlabSum.continuous {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) : Continuous F := by
  induction h with
  | single ℓ hlen => exact continuous_slabFn ℓ p
  | add h₁ h₂ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c h ih => exact continuous_const.mul ih
  | mono h hle ih => exact ih

lemma IsSlabSum.weight_nonneg {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) : 0 ≤ W := by
  induction h with
  | single ℓ hlen => exact slabC_nonneg ℓ
  | add h₁ h₂ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | smul c h ih => exact mul_nonneg (abs_nonneg c) ih
  | mono h hle ih => exact le_trans ih hle

lemma IsSlabSum.abs_le {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) (U : Link4D (cons4 L Ms) → G) : |F U| ≤ W := by
  induction h with
  | single ℓ hlen => exact abs_slabFn_le ℓ U p
  | add h₁ h₂ ih₁ ih₂ => exact le_trans (abs_add_le _ _) (add_le_add ih₁ ih₂)
  | smul c h ih =>
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg c)
  | mono h hle ih => exact le_trans ih hle

/-- A functional that is additive and homogeneous on continuous functions and bounded by `C · b`
on the slabs is bounded by `W · b` on their combinations. -/
lemma IsSlabSum.bound_of_linear (Φ : ((Link4D (cons4 L Ms) → G) → ℝ) → ℝ)
    (hadd : ∀ {F F' : (Link4D (cons4 L Ms) → G) → ℝ}, Continuous F → Continuous F' →
      Φ (fun U ↦ F U + F' U) = Φ F + Φ F')
    (hsmul : ∀ (c : ℝ) {F : (Link4D (cons4 L Ms) → G) → ℝ}, Continuous F →
      Φ (fun U ↦ c * F U) = c * Φ F)
    {b : ℝ} (hb : 0 ≤ b)
    (hsingle : ∀ ℓ : List (SliceObs G Ms), ℓ.length = s → |Φ (slabFn p ℓ)| ≤ slabC ℓ * b)
    {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ} (h : IsSlabSum p s W F) : |Φ F| ≤ W * b := by
  induction h with
  | single ℓ hlen => exact hsingle ℓ hlen
  | add h₁ h₂ ih₁ ih₂ =>
    rw [hadd h₁.continuous h₂.continuous, add_mul]
    exact le_trans (abs_add_le _ _) (add_le_add ih₁ ih₂)
  | smul c h ih =>
    rw [hsmul c h.continuous, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg c)
  | mono h hle ih => exact le_trans ih (mul_le_mul_of_nonneg_right hle hb)

lemma IsSlabSum.refl {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ} (h : IsSlabSum p s W F) :
    IsSlabSum (-(p + (s : ZMod L)) + 1) s W (fun U ↦ F (reflLinkConfig0 U)) := by
  induction h with
  | single ℓ hlen =>
    have hf : slabFn (-(p + (s : ZMod L)) + 1) ℓ.reverse =
        (fun U : Link4D (cons4 L Ms) → G ↦ slabFn p ℓ (reflLinkConfig0 U)) := by
      funext U
      rw [slabFn_reflLinkConfig0, hlen]
    have hc : slabC ℓ.reverse = slabC ℓ := by
      simp [slabC, List.map_reverse, List.prod_reverse]
    exact (IsSlabSum.single ℓ.reverse (by rw [List.length_reverse, hlen])).congr hc hf
  | add h₁ h₂ ih₁ ih₂ => exact IsSlabSum.add ih₁ ih₂
  | smul c h ih => exact IsSlabSum.smul c ih
  | mono h hle ih => exact IsSlabSum.mono ih hle

lemma IsSlabSum.shift (j : ℤ) {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) :
    IsSlabSum (p + (j : ZMod L)) s W (fun U ↦ F (shift0Conf j U)) := by
  induction h with
  | single ℓ hlen =>
    have hf : slabFn (p + (j : ZMod L)) ℓ =
        (fun U : Link4D (cons4 L Ms) → G ↦ slabFn p ℓ (shift0Conf j U)) := by
      funext U
      rw [slabFn_shift0Conf]
    exact (IsSlabSum.single ℓ hlen).congr rfl hf
  | add h₁ h₂ ih₁ ih₂ => exact IsSlabSum.add ih₁ ih₂
  | smul c h ih => exact IsSlabSum.smul c ih
  | mono h hle ih => exact IsSlabSum.mono ih hle

lemma IsSlabSum.pad {s' : ℕ} (hss : s ≤ s') {W : ℝ} {F : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) : IsSlabSum p s' W F := by
  induction h with
  | single ℓ hlen =>
    have hf : slabFn p (ℓ ++ List.replicate (s' - s) (1 : SliceObs G Ms)) = slabFn p ℓ := by
      funext U
      rw [slabFn_append, slabFn_replicate_one, mul_one]
    have hc : slabC (ℓ ++ List.replicate (s' - s) (1 : SliceObs G Ms)) = slabC ℓ := by
      rw [slabC_append, slabC_replicate_one, mul_one]
    exact (IsSlabSum.single (ℓ ++ List.replicate (s' - s) (1 : SliceObs G Ms))
      (by rw [List.length_append, List.length_replicate, hlen]; omega)).congr hc hf
  | add h₁ h₂ ih₁ ih₂ => exact IsSlabSum.add ih₁ ih₂
  | smul c h ih => exact IsSlabSum.smul c ih
  | mono h hle ih => exact IsSlabSum.mono ih hle

lemma IsSlabSum.const (p : ZMod L) (s : ℕ) (c : ℝ) :
    IsSlabSum p s |c| (fun _ : Link4D (cons4 L Ms) → G ↦ c) := by
  have h := IsSlabSum.smul c (IsSlabSum.single (p := p) (List.replicate s (1 : SliceObs G Ms))
    (List.length_replicate ..))
  refine h.congr (by rw [slabC_replicate_one, mul_one]) ?_
  funext U
  rw [slabFn_replicate_one, mul_one]

/-- A slice observable read at the position `n < s` of the slab. -/
lemma IsSlabSum.slice (p : ZMod L) {n : ℕ} (hn : n < s) (o : SliceObs G Ms) :
    IsSlabSum p s o.B
      (fun U : Link4D (cons4 L Ms) → G ↦ o.toFun (sliceAt (p + (n : ZMod L)) U)) := by
  have h := IsSlabSum.single (p := p) (s := s)
    (List.replicate n (1 : SliceObs G Ms) ++ [o] ++ List.replicate (s - n - 1) 1)
    (by
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega)
  refine h.congr ?_ ?_
  · simp only [slabC_append, slabC_replicate_one, slabC_cons, slabC_nil, mul_one, one_mul]
  · funext U
    simp only [slabFn_append, slabFn_replicate_one, slabFn_cons, slabFn_nil,
      List.length_replicate, mul_one, one_mul]

lemma IsSlabSum.sum {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (F : ι → (Link4D (cons4 L Ms) → G) → ℝ) (h : ∀ i ∈ S, IsSlabSum p s (w i) (F i)) :
    IsSlabSum p s (∑ i ∈ S, w i) (fun U ↦ ∑ i ∈ S, F i U) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsSlabSum.const p s 0).congr abs_zero rfl
  | insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    refine (IsSlabSum.add h1 h2).congr (by rw [Finset.sum_insert ha]) ?_
    funext U
    rw [Finset.sum_insert ha]

lemma IsSlabSum.mul {W W' : ℝ} {F F' : (Link4D (cons4 L Ms) → G) → ℝ}
    (h : IsSlabSum p s W F) (h' : IsSlabSum p s W' F') :
    IsSlabSum p s (W * W') (fun U ↦ F U * F' U) := by
  induction h with
  | single ℓ hlen =>
    induction h' with
    | single ℓ' hlen' =>
      have hll : ℓ.length = ℓ'.length := by rw [hlen, hlen']
      have hf : slabFn p (List.zipWith (· * ·) ℓ ℓ') =
          (fun U : Link4D (cons4 L Ms) → G ↦ slabFn p ℓ U * slabFn p ℓ' U) := by
        funext U
        rw [slabFn_zipWith_mul U ℓ ℓ' hll p]
      exact (IsSlabSum.single (List.zipWith (· * ·) ℓ ℓ')
        (by rw [List.length_zipWith, hll, min_self, hlen'])).congr
          (slabC_zipWith_mul ℓ ℓ' hll) hf
    | add h₁ h₂ ih₁ ih₂ =>
      refine (IsSlabSum.add ih₁ ih₂).congr (by ring) ?_
      funext U
      ring
    | smul c h ih =>
      refine (IsSlabSum.smul c ih).congr (by ring) ?_
      funext U
      ring
    | mono h hle ih =>
      exact IsSlabSum.mono ih (mul_le_mul_of_nonneg_left hle (slabC_nonneg ℓ))
  | add h₁ h₂ ih₁ ih₂ =>
    refine (IsSlabSum.add ih₁ ih₂).congr (by ring) ?_
    funext U
    ring
  | smul c h ih =>
    refine (IsSlabSum.smul c ih).congr (by ring) ?_
    funext U
    ring
  | mono h hle ih =>
    exact IsSlabSum.mono ih (mul_le_mul_of_nonneg_right hle h'.weight_nonneg)

end SlabSum

end Obs

/-! ## Part 4. The polynomial model with a slab -/

section Poly

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Gram matrix of a slice observable. -/
def insOf (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (o : SliceObs G Ms) : Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  insGram G Ms R β o.toFun

omit [T2Space G] [SecondCountableTopology G] in
lemma insOf_one (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) : insOf G Ms R β (K := K) (1 : SliceObs G Ms) = gramSlice G Ms R β :=
  insGram_one G Ms R β

lemma polyPartition4D_eq_trace_pow' {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)] :
    polyPartition4D G R β K (cons4 L Ms) = ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  exact polyPartition4D_eq_trace_pow G R hβ m Ms

/-- **THE TRACE FORMULA FOR A LIST OF SLICE OBSERVABLES AROUND THE TIME CIRCLE.** -/
theorem poly_slab_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] [DecidableEq (SliceMode Ms d K)]
    (p : ZMod L) (ℓ : List (SliceObs G Ms)) (hlen : ℓ.length = L) :
    (∫ U : Link4D (cons4 L Ms) → G, polyBoltzmann4D G R β K U * slabFn p ℓ U
        ∂(linkHaar4D G (cons4 L Ms))) =
      ((ℓ.map (insOf G Ms R β (K := K))).prod).trace := by
  have hfun : ∀ U : Link4D (cons4 L Ms) → G, slabFn p ℓ U =
      ∏ t : ZMod L, (ℓ.getD (ZMod.val (t - p)) 1).toFun (sliceAt t U) :=
    fun U ↦ (prod_circle_eq_slabFn p ℓ hlen U).symm
  simp_rw [hfun]
  rw [poly_insertion_trace G R hβ L Ms (fun t ↦ (ℓ.getD (ZMod.val (t - p)) 1).toFun)
    (fun t ↦ (ℓ.getD (ZMod.val (t - p)) 1).cont)
    (fun t ↦ (ℓ.getD (ZMod.val (t - p)) 1).gauge) p]
  congr 1
  rw [← chainProd_list, List.length_map, hlen]
  apply chainProd_congr
  intro j hj
  have h1 : ZMod.val ((p + (j : ZMod L)) - p) = j := by
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hj]
  show insGram G Ms R β (ℓ.getD (ZMod.val (p + (j : ZMod L) - p)) 1).toFun =
    (ℓ.map (insOf G Ms R β (K := K))).getD j 1
  rw [h1, List.getD_eq_getElem _ _ (by rw [hlen]; exact hj),
    List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hj), List.getElem_map]
  rfl

/-- The expectation of the polynomial model. -/
def polyExpect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (F : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, polyBoltzmann4D G R β K U * F U ∂(linkHaar4D G N)) /
    polyPartition4D G R β K N

/-- **THE POLYNOMIAL EXPECTATIONS CONVERGE TO THE WILSON EXPECTATION.** -/
lemma tendsto_polyExpect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    {B : ℝ} (hB : ∀ U, |F U| ≤ B) :
    Tendsto (fun K : ℕ ↦ polyExpect G R β K N F) atTop
      (𝓝 (ymExpect4D G (charPlaq G R) β N F)) := by
  obtain ⟨c, hcpos, hpt, hden⟩ : ∃ c : ℝ, 0 < c ∧
      (∀ U : Link4D N → G, Tendsto (fun K : ℕ ↦ polyBoltzmann4D G R β K U) atTop
        (𝓝 (c * wilsonBoltzmann4D (charPlaq G R) β U))) ∧
      Tendsto (fun K : ℕ ↦ polyPartition4D G R β K N) atTop
        (𝓝 (c * wilsonPartition4D G (charPlaq G R) β N)) := by
    refine ⟨Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))), Real.exp_pos _,
      fun U ↦ ?_, tendsto_polyPartition4D G R hβ N⟩
    have hprod := tendsto_finsetProd (Finset.univ : Finset (Plaquette4D N))
      (fun p _ ↦ tendsto_wPoly G R β (plaquetteHolonomy4D U p))
    have heq : (∏ p : Plaquette4D N, Real.exp (β * shiftedChar G R (plaquetteHolonomy4D U p))) =
        Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
          wilsonBoltzmann4D (charPlaq G R) β U := by
      rw [← Real.exp_sum]
      unfold wilsonBoltzmann4D wilsonAction4D shiftedChar
      rw [← Real.exp_add]
      congr 1
      have hlin : (∑ p : Plaquette4D N,
            β * ((d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy4D U p))) =
          (∑ _p : Plaquette4D N, β * ((d : ℝ) + 1)) +
            β * ∑ p : Plaquette4D N, charPlaq G R (plaquetteHolonomy4D U p) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hlin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rwa [heq] at hprod
  set Bp : ℝ := (Real.exp (β * (2 * (d : ℝ) + 1))) ^ (Fintype.card (Plaquette4D N)) with hBp
  have hmeas : ∀ K : ℕ, AEStronglyMeasurable
      (fun U : Link4D N → G ↦ polyBoltzmann4D G R β K U * F U) (linkHaar4D G N) := fun K ↦
    ((continuous_polyBoltzmann4D G R β K).mul hF).aestronglyMeasurable
  have hbound : ∀ K : ℕ, ∀ᵐ U ∂(linkHaar4D G N),
      ‖polyBoltzmann4D G R β K U * F U‖ ≤ Bp * B := by
    intro K
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hnn : 0 ≤ polyBoltzmann4D G R β K U :=
      Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1
    have hle : polyBoltzmann4D G R β K U ≤ Bp := by
      calc polyBoltzmann4D G R β K U
          ≤ ∏ _p : Plaquette4D N, Real.exp (β * (2 * (d : ℝ) + 1)) :=
            prod_le_prod_real Finset.univ
              (fun p ↦ wPoly G R β K (plaquetteHolonomy4D U p))
              (fun _ ↦ Real.exp (β * (2 * (d : ℝ) + 1)))
              (fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
              (fun p _ ↦ (wPoly_bounds G R hβ K _).2)
        _ = Bp := by simp [Bp]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul hle (hB U) (abs_nonneg _) (le_trans hnn hle)
  have hlim_pt : ∀ᵐ U ∂(linkHaar4D G N),
      Tendsto (fun K : ℕ ↦ polyBoltzmann4D G R β K U * F U) atTop
        (𝓝 (c * wilsonBoltzmann4D (charPlaq G R) β U * F U)) :=
    Filter.Eventually.of_forall fun U ↦ (hpt U).mul_const (F U)
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Bp * B)
    hmeas (integrable_const (Bp * B)) hbound hlim_pt
  have e : (∫ U : Link4D N → G, c * wilsonBoltzmann4D (charPlaq G R) β U * F U
        ∂(linkHaar4D G N)) =
      c * ∫ U : Link4D N → G, wilsonBoltzmann4D (charPlaq G R) β U * F U ∂(linkHaar4D G N) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show c * wilsonBoltzmann4D (charPlaq G R) β U * F U =
      c * (wilsonBoltzmann4D (charPlaq G R) β U * F U)
    ring
  rw [e] at hdom
  have hZpos := wilsonPartition4D_pos G (continuous_charPlaq G R) β N
  have hdiv := hdom.div hden (mul_pos hcpos hZpos).ne'
  have hlim_eq : (c * ∫ U : Link4D N → G, wilsonBoltzmann4D (charPlaq G R) β U * F U
        ∂(linkHaar4D G N)) / (c * wilsonPartition4D G (charPlaq G R) β N) =
      ymExpect4D G (charPlaq G R) β N F := by
    unfold ymExpect4D
    rw [mul_div_mul_left _ _ hcpos.ne']
  rw [hlim_eq] at hdiv
  exact hdiv

/-- **THE CLUSTER BOUND OF THE POLYNOMIAL MODEL**, at a degree `K` at which its swap defect is at
most `log 2`. -/
lemma poly_two_slab_cluster {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hη1 : Real.exp (polyAxis0Defect G R β K N Ms) - 1 ≤ 1)
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G Ms)) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ []) (g g' : ℕ)
    (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : N ≤ g' + 1) :
    |polyExpect G R β K (cons4 L Ms)
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) -
      polyExpect G R β K (cons4 L Ms) (slabFn p ℓ₁) *
        polyExpect G R β K (cons4 L Ms) (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂)| ≤
      slabC ℓ₁ * slabC ℓ₂ *
        ((Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
          6 * (Real.exp (polyAxis0Defect G R β K N Ms) - 1) ^ ((g' + 1) / N)) := by
  classical
  have hN2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  -- the partition functions as traces
  have hZ : polyPartition4D G R β K (cons4 L Ms) =
      ((gramSlice G Ms R β (K := K)) ^ L).trace := polyPartition4D_eq_trace_pow' G R hβ L Ms
  have hZN : polyPartition4D G R β K (cons4 N Ms) =
      ((gramSlice G Ms R β (K := K)) ^ N).trace := polyPartition4D_eq_trace_pow' G R hβ N Ms
  have hZ2N : polyPartition4D G R β K (cons4 (2 * N) Ms) =
      ((gramSlice G Ms R β (K := K)) ^ (2 * N)).trace :=
    polyPartition4D_eq_trace_pow' G R hβ (2 * N) Ms
  have ha : 0 < ((gramSlice G Ms R β (K := K)) ^ N).trace := by
    rw [← hZN]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 N Ms))
  have hb2 : 0 < ((gramSlice G Ms R β (K := K)) ^ (2 * N)).trace := by
    rw [← hZ2N]
    exact lt_of_lt_of_le one_pos (one_le_polyPartition4D G R hβ (cons4 (2 * N) Ms))
  have htr : 0 < (gramSlice G Ms R β (K := K)).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 Ms)
    rw [polyPartition4D_eq_trace_pow' G R hβ 1 Ms, pow_one] at h1
    linarith
  have hdefect : polyAxis0Defect G R β K N Ms =
      2 * Real.log ((gramSlice G Ms R β (K := K)) ^ N).trace -
        Real.log ((gramSlice G Ms R β (K := K)) ^ (2 * N)).trace := by
    unfold polyAxis0Defect
    rw [hZN, hZ2N]
  have hexp : Real.exp (polyAxis0Defect G R β K N Ms) =
      ((gramSlice G Ms R β (K := K)) ^ N).trace ^ 2 /
        ((gramSlice G Ms R β (K := K)) ^ (2 * N)).trace := by
    rw [hdefect, Real.exp_sub, Real.exp_log hb2, two_mul, Real.exp_add, Real.exp_log ha, sq]
  have hdef : ((gramSlice G Ms R β (K := K)) ^ N).trace ^ 2 ≤
      (1 + (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) *
        ((gramSlice G Ms R β (K := K)) ^ (2 * N)).trace := by
    have e1 : (1 + (Real.exp (polyAxis0Defect G R β K N Ms) - 1)) =
        Real.exp (polyAxis0Defect G R β K N Ms) := by ring
    rw [e1, hexp, div_mul_cancel₀ _ hb2.ne']
  have hη0 : 0 ≤ Real.exp (polyAxis0Defect G R β K N Ms) - 1 := by
    have h := (polyAxis0Defect_bounds G R hβ K N (NeZero.pos N) Ms).1
    have h2 := Real.add_one_le_exp (polyAxis0Defect G R β K N Ms)
    linarith
  -- the lists of insertions with their constants
  have hfst : ∀ ℓ : List (SliceObs G Ms),
      (ℓ.map fun o ↦ (insOf G Ms R β (K := K) o, o.B)).map Prod.fst =
        ℓ.map (insOf G Ms R β (K := K)) := by
    intro ℓ
    simp [List.map_map, Function.comp_def]
  have hsnd : ∀ ℓ : List (SliceObs G Ms),
      ((ℓ.map fun o ↦ (insOf G Ms R β (K := K) o, o.B)).map Prod.snd).prod = slabC ℓ := by
    intro ℓ
    simp [slabC, List.map_map, Function.comp_def]
  have hbnd : ∀ ℓ : List (SliceObs G Ms),
      ∀ q ∈ ℓ.map (fun o ↦ (insOf G Ms R β (K := K) o, o.B)),
        GBound (gramSlice G Ms R β (K := K)) q.1 q.2 := by
    intro ℓ q hq
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hq
    exact insGram_GBound G Ms R β o.cont o.B_nonneg o.bound
  have hmain := transfer_cluster_bound (gramSlice G Ms R β (K := K))
    (gramSlice_isHermitian G Ms R β) (gramSlice_eigenvalues_nonneg G Ms R β) htr (NeZero.pos N)
    hη0 hη1 hdef
    (ℓ₁.map fun o ↦ (insOf G Ms R β (K := K) o, o.B))
    (ℓ₂.map fun o ↦ (insOf G Ms R β (K := K) o, o.B))
    (by simpa using hne₁) (by simpa using hne₂) (hbnd ℓ₁) (hbnd ℓ₂) g g' hg'
  rw [hfst, hfst, hsnd, hsnd, List.length_map, List.length_map, hL] at hmain
  -- the three expectations as ratios of traces
  have hE : ∀ (q : ZMod L) (ℓ : List (SliceObs G Ms)), ℓ.length = L →
      polyExpect G R β K (cons4 L Ms) (slabFn q ℓ) =
        ((ℓ.map (insOf G Ms R β (K := K))).prod).trace /
          ((gramSlice G Ms R β (K := K)) ^ L).trace := by
    intro q ℓ hlen
    unfold polyExpect
    rw [poly_slab_trace G R hβ L Ms q ℓ hlen, hZ]
  have hfun12 : (fun U : Link4D (cons4 L Ms) → G ↦
      slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) =
      slabFn p (ℓ₁ ++ List.replicate g 1 ++ ℓ₂ ++ List.replicate g' 1) := by
    funext U
    simp only [slabFn_append, slabFn_replicate_one, mul_one, List.length_append,
      List.length_replicate]
  have hfun1 : slabFn p ℓ₁ =
      (slabFn p (ℓ₁ ++ List.replicate (g + ℓ₂.length + g') 1) :
        (Link4D (cons4 L Ms) → G) → ℝ) := by
    funext U
    rw [slabFn_append, slabFn_replicate_one, mul_one]
  have hfun2 : slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ =
      (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L))
        (ℓ₂ ++ List.replicate (ℓ₁.length + g + g') 1) : (Link4D (cons4 L Ms) → G) → ℝ) := by
    funext U
    rw [slabFn_append, slabFn_replicate_one, mul_one]
  have hE12 : polyExpect G R β K (cons4 L Ms)
      (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) =
      ((ℓ₁.map (insOf G Ms R β (K := K))).prod * (gramSlice G Ms R β (K := K)) ^ g *
        (ℓ₂.map (insOf G Ms R β (K := K))).prod * (gramSlice G Ms R β (K := K)) ^ g').trace /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
    rw [hfun12, hE p _ (by
      simp only [List.length_append, List.length_replicate]
      exact hL)]
    simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      insOf_one]
  have hE1 : polyExpect G R β K (cons4 L Ms) (slabFn p ℓ₁) =
      ((ℓ₁.map (insOf G Ms R β (K := K))).prod *
        (gramSlice G Ms R β (K := K)) ^ (g + ℓ₂.length + g')).trace /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
    rw [hfun1, hE p _ (by
      simp only [List.length_append, List.length_replicate]
      omega)]
    simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      insOf_one]
  have hE2 : polyExpect G R β K (cons4 L Ms)
      (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂) =
      ((ℓ₂.map (insOf G Ms R β (K := K))).prod *
        (gramSlice G Ms R β (K := K)) ^ (ℓ₁.length + g + g')).trace /
        ((gramSlice G Ms R β (K := K)) ^ L).trace := by
    rw [hfun2, hE _ _ (by
      simp only [List.length_append, List.length_replicate]
      omega)]
    simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      insOf_one]
  rw [hE12, hE1, hE2]
  exact hmain

/-- **THE WILSON EXPECTATION CLUSTERS BETWEEN TWO SLABS OF TIME SLICES AT THE RATE OF THE AXIS-0
SWAP DEFECT.** -/
theorem wilson_two_slab_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G Ms)) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ []) (g g' : ℕ)
    (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms)
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) -
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) (slabFn p ℓ₁) *
        ymExpect4D G (charPlaq G R) β (cons4 L Ms)
          (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂)| ≤
      slabC ℓ₁ * slabC ℓ₂ *
        ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
          6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N)) := by
  have hc1 := continuous_slabFn (L := L) ℓ₁ p
  have hc2 := continuous_slabFn (L := L) ℓ₂ (p + ((ℓ₁.length + g : ℕ) : ZMod L))
  have hb1 : ∀ U : Link4D (cons4 L Ms) → G, |slabFn p ℓ₁ U| ≤ slabC ℓ₁ :=
    fun U ↦ abs_slabFn_le ℓ₁ U p
  have hb2 : ∀ U : Link4D (cons4 L Ms) → G,
      |slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U| ≤ slabC ℓ₂ :=
    fun U ↦ abs_slabFn_le ℓ₂ U _
  have hb12 : ∀ U : Link4D (cons4 L Ms) → G,
      |slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U| ≤
        slabC ℓ₁ * slabC ℓ₂ := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hb1 U) (hb2 U) (abs_nonneg _) (slabC_nonneg ℓ₁)
  have t12 := tendsto_polyExpect G R hβ (cons4 L Ms) (hc1.mul hc2) hb12
  have t1 := tendsto_polyExpect G R hβ (cons4 L Ms) hc1 hb1
  have t2 := tendsto_polyExpect G R hβ (cons4 L Ms) hc2 hb2
  have tL := (t12.sub (t1.mul t2)).abs
  have tη : Tendsto (fun K : ℕ ↦ Real.exp (polyAxis0Defect G R β K N Ms) - 1) atTop
      (𝓝 (Real.exp (exactAxis0Defect G R β N Ms) - 1)) :=
    ((Real.continuous_exp.tendsto _).comp (tendsto_polyAxis0Defect G R hβ N Ms)).sub_const 1
  have hη_lt : Real.exp (exactAxis0Defect G R β N Ms) - 1 < 1 := by
    have h := Real.exp_lt_exp.mpr hA
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have hev : ∀ᶠ K : ℕ in atTop, Real.exp (polyAxis0Defect G R β K N Ms) - 1 ≤ 1 :=
    ((tendsto_order.1 tη).2 1 hη_lt).mono fun K hK ↦ hK.le
  have hcontR : Continuous (fun x : ℝ ↦ slabC ℓ₁ * slabC ℓ₂ *
      (x ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) + 6 * x ^ ((g' + 1) / N))) :=
    continuous_const.mul
      ((Real.continuous_rpow_const (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).add
        (continuous_const.mul (continuous_pow _)))
  have tR := (hcontR.tendsto _).comp tη
  refine le_of_tendsto_of_tendsto tL tR (hev.mono fun K hK ↦ ?_)
  exact poly_two_slab_cluster G R hβ Ms N L hK p ℓ₁ ℓ₂ hne₁ hne₂ g g' hL hg'

/-- **THE CLUSTER BOUND FOR COMBINATIONS OF SLABS.** -/
theorem wilson_slabSum_cluster {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (N : ℕ) [NeZero N] (L : ℕ) [NeZero L]
    (hA : exactAxis0Defect G R β N Ms < Real.log 2)
    (p : ZMod L) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (g g' : ℕ)
    (hL : s₁ + g + s₂ + g' = L) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ} {F₁ F₂ : (Link4D (cons4 L Ms) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁) (h₂ : IsSlabSum (p + ((s₁ + g : ℕ) : ZMod L)) s₂ W₂ F₂) :
    |ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * F₂ U) -
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₂| ≤
      W₁ * W₂ *
        ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
          6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N)) := by
  have hs := continuous_charPlaq G R
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G R β N Ms) - 1 := by
    have h := (exactAxis0Defect_bounds G R hβ N (NeZero.pos N) Ms).1
    have h2 := Real.add_one_le_exp (exactAxis0Defect G R β N Ms)
    linarith
  have hbd0 : 0 ≤ (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
      6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N) :=
    add_nonneg (Real.rpow_nonneg hη0 _) (mul_nonneg (by norm_num) (pow_nonneg hη0 _))
  -- the connected function is linear in each argument
  have hadd : ∀ {S F F' : (Link4D (cons4 L Ms) → G) → ℝ}, Continuous S → Continuous F →
      Continuous F' →
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ (F U + F' U) * S U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F U + F' U) *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) S =
      (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F U * S U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) S) +
      (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F' U * S U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F' *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) S) := by
    intro S F F' hS hF hF'
    have e : (fun U : Link4D (cons4 L Ms) → G ↦ (F U + F' U) * S U) =
        fun U ↦ F U * S U + F' U * S U := by
      funext U
      ring
    rw [e, ymExpect4D_add G hs β _ (F := fun U ↦ F U * S U) (F' := fun U ↦ F' U * S U)
      (hF.mul hS) (hF'.mul hS), ymExpect4D_add G hs β _ hF hF']
    ring
  have hsmul : ∀ (c : ℝ) {S F : (Link4D (cons4 L Ms) → G) → ℝ},
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ (c * F U) * S U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ c * F U) *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) S =
      c * (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F U * S U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) S) := by
    intro c S F
    have e : (fun U : Link4D (cons4 L Ms) → G ↦ (c * F U) * S U) =
        fun U ↦ c * (F U * S U) := by
      funext U
      ring
    rw [e, ymExpect4D_const_mul G _ β _ c (fun U ↦ F U * S U),
      ymExpect4D_const_mul G _ β _ c F]
    ring
  -- stage A: the second factor a slab
  have stageA : ∀ ℓ₂ : List (SliceObs G Ms), ℓ₂.length = s₂ →
      |ymExpect4D G (charPlaq G R) β (cons4 L Ms)
          (fun U ↦ F₁ U * slabFn (p + ((s₁ + g : ℕ) : ZMod L)) ℓ₂ U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms)
            (slabFn (p + ((s₁ + g : ℕ) : ZMod L)) ℓ₂)| ≤
        W₁ * (slabC ℓ₂ *
          ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
            6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N))) := by
    intro ℓ₂ hlen₂
    have hne₂ : ℓ₂ ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hlen₂
      omega
    have hS := continuous_slabFn (L := L) ℓ₂ (p + ((s₁ + g : ℕ) : ZMod L))
    refine IsSlabSum.bound_of_linear
      (Φ := fun F ↦ ymExpect4D G (charPlaq G R) β (cons4 L Ms)
          (fun U ↦ F U * slabFn (p + ((s₁ + g : ℕ) : ZMod L)) ℓ₂ U) -
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F *
          ymExpect4D G (charPlaq G R) β (cons4 L Ms)
            (slabFn (p + ((s₁ + g : ℕ) : ZMod L)) ℓ₂))
      (fun hF hF' ↦ hadd hS hF hF') (fun c _ _ ↦ hsmul c)
      (mul_nonneg (slabC_nonneg ℓ₂) hbd0) ?_ h₁
    intro ℓ₁ hlen₁
    have hne₁ : ℓ₁ ≠ [] := by
      intro h0
      rw [h0, List.length_nil] at hlen₁
      omega
    have h := wilson_two_slab_cluster G R hβ Ms N L hA p ℓ₁ ℓ₂ hne₁ hne₂ g g'
      (by rw [hlen₁, hlen₂]; exact hL) hg'
    rw [hlen₁] at h
    rw [← mul_assoc]
    exact h
  -- stage B: the second factor a combination
  have hcomm : ∀ F : (Link4D (cons4 L Ms) → G) → ℝ,
      (fun U : Link4D (cons4 L Ms) → G ↦ F₁ U * F U) = fun U ↦ F U * F₁ U := by
    intro F
    funext U
    ring
  have hF₁ := h₁.continuous
  have hfin := IsSlabSum.bound_of_linear
    (Φ := fun F ↦ ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * F U) -
      ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
        ymExpect4D G (charPlaq G R) β (cons4 L Ms) F)
    (fun {F F'} hF hF' ↦ by
      show ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * (F U + F' U)) -
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F U + F' U) =
        (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * F U) -
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) F) +
        (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * F' U) -
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) F')
      have h := hadd hF₁ hF hF'
      rw [hcomm (fun U ↦ F U + F' U), hcomm F, hcomm F']
      linarith)
    (fun c {F} hF ↦ by
      show ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * (c * F U)) -
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ c * F U) =
        c * (ymExpect4D G (charPlaq G R) β (cons4 L Ms) (fun U ↦ F₁ U * F U) -
          ymExpect4D G (charPlaq G R) β (cons4 L Ms) F₁ *
            ymExpect4D G (charPlaq G R) β (cons4 L Ms) F)
      have h := hsmul c (S := F₁) (F := F)
      rw [hcomm (fun U ↦ c * F U), hcomm F]
      linarith)
    (mul_nonneg h₁.weight_nonneg hbd0)
    (fun ℓ₂ hlen₂ ↦ by
      have h := stageA ℓ₂ hlen₂
      calc _ ≤ W₁ * (slabC ℓ₂ *
          ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
            6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N))) := h
        _ = slabC ℓ₂ * (W₁ *
          ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
            6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N))) := by ring)
    h₂
  calc _ ≤ W₂ * (W₁ *
        ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
          6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N))) := hfin
    _ = W₁ * W₂ *
        ((Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ (((g + 1 : ℕ) : ℝ) / (N : ℝ)) +
          6 * (Real.exp (exactAxis0Defect G R β N Ms) - 1) ^ ((g' + 1) / N)) := by ring

end Poly

end

#print axioms Aperanton.WilsonSlabCluster4D.poly_slab_trace
#print axioms Aperanton.WilsonSlabCluster4D.tendsto_polyExpect
#print axioms Aperanton.WilsonSlabCluster4D.wilson_two_slab_cluster
#print axioms Aperanton.WilsonSlabCluster4D.wilson_slabSum_cluster
#print axioms Aperanton.WilsonSlabCluster4D.IsSlabSum.mul

end Aperanton.WilsonSlabCluster4D
