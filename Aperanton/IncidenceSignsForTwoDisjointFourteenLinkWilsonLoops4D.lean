import Aperanton.MinimalFillingsOfTwoDisjointFourteenLinkWilsonLoops4D
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transverse link signs and actual sets of plaquettes

There are 30 transverse faces and 48 longitudinal faces. A transverse face
belongs to one of the five cubical slices. A longitudinal face joins the same
edge on two successive slices. A sign is negative exactly at a transverse
edge incident to the given face. No longitudinal edge parity is imposed.
-/

set_option autoImplicit false

namespace WilsonLoopFillings4D

abbrev Face := (Fin 5 × Fin 6) ⊕ (Fin 4 × Fin 12)
abbrev Edge := Fin 5 × Fin 12

theorem card_face : Fintype.card Face = 78 := by simp [Face]
theorem card_edge : Fintype.card Edge = 60 := by simp [Edge]

def transverse (f : Filling) : Fin 5 → Mask := ![f.a, f.b, f.c, f.d, f.e]

def slabs (t : Target) (f : Filling) : Fin 4 → Nat :=
  ![slab0 t f, slab1 t f, slab2 t f, slab3 t f]

def inSlice (t : Target) : Fin 5 → Nat := ![t.left, 0, t.middle, 0, t.right]

abbrev chosen (f : Filling) (l : Fin 4 → Nat) : Face → Bool
  | .inl (i,j) => (transverse f i).val.testBit j.val
  | .inr (i,j) => (l i).testBit j.val

def faceSet (f : Filling) (l : Fin 4 → Nat) : Finset Face :=
  Finset.univ.filter fun p ↦ chosen f l p = true

def stripFacesX : Finset Face := faceSet stripX (slabs joint stripX)
def stripFacesY : Finset Face := faceSet stripY (slabs joint stripY)

private theorem pack_bits (n : Nat) (p : Fin n → Bool) :
    ∃ m : Fin (2^n), ∀ i : Fin n, m.val.testBit i.val = p i := by
  induction n with
  | zero => exact ⟨⟨0,by decide⟩, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih fun i ↦ p i.succ
    refine ⟨⟨Nat.bit (p 0) m.val, Nat.bit_lt_two_pow_succ_iff.mpr m.isLt⟩, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (hm j)

theorem encode_faces (s : Finset Face) :
    ∃ (f : Filling) (l : Fin 4 → Nat), (∀ i, l i < 2 ^ 12) ∧ s = faceSet f l := by
  choose u hu using fun i : Fin 5 ↦ pack_bits 6 fun j ↦ decide (Sum.inl (i,j) ∈ s)
  choose v hv using fun i : Fin 4 ↦ pack_bits 12 fun j ↦ decide (Sum.inr (i,j) ∈ s)
  let f : Filling := ⟨u 0,u 1,u 2,u 3,u 4⟩
  have h : transverse f = u := by
    funext i
    fin_cases i <;> rfl
  refine ⟨f,fun i ↦ (v i).val,fun i ↦ (v i).isLt,?_⟩
  ext p
  rcases p with ⟨i,j⟩ | ⟨i,j⟩
  · simp [faceSet, chosen, h, hu]
  · simp [faceSet, chosen, hv]

private theorem weight_sum (n v : Nat) :
    (∑ i : Fin n, if v.testBit i.val then 1 else (0 : Nat)) = weight n v := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, weight]
    change (∑ i : Fin n, if v.testBit i.val then 1 else (0 : Nat)) +
      (if v.testBit n then 1 else 0) = _
    rw [ih]
    cases v.testBit n <;> rfl

theorem card_faceSet (f : Filling) (l : Fin 4 → Nat) :
    (faceSet f l).card =
    weight 6 f.a + weight 6 f.b + weight 6 f.c + weight 6 f.d + weight 6 f.e +
    weight 12 (l 0) + weight 12 (l 1) + weight 12 (l 2) + weight 12 (l 3) := by
  rw [faceSet, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [chosen, weight_sum]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  simp only [Nat.add_assoc]
  rfl

theorem card_slabs (t : Target) (f : Filling) : (faceSet f (slabs t f)).card = area t f := by
  rw [card_faceSet]
  rfl

noncomputable section

def bitSign (m : Nat) (j : Fin 12) : ℝ := if m.testBit j.val then -1 else 1

def target (t : Target) (e : Edge) : ℝ := bitSign (inSlice t e.1) e.2

def targetX : Edge → ℝ := target loopX
def targetY : Edge → ℝ := target loopY

/-- Incidence masks in the local cube edge order. -/
def sideMask : Fin 6 → Nat := ![43,3840,277,2272,582,1176]

def incident (x : Fin 5) (i : Fin 4) : Prop := i.castSucc = x ∨ i.succ = x

instance (x : Fin 5) (i : Fin 4) : Decidable (incident x i) := by
  unfold incident
  infer_instance

def signs (e : Edge) : Face → ℝ
  | .inl (i,j) => if e.1 = i then bitSign (sideMask j) e.2 else 1
  | .inr (i,j) => if e.2 = j then (if incident e.1 i then -1 else 1) else 1

theorem signs_pm (e : Edge) (p : Face) : signs e p = 1 ∨ signs e p = -1 := by
  rcases p with ⟨i,j⟩ | ⟨i,j⟩ <;> simp only [signs, bitSign] <;> split_ifs <;> simp

theorem target_pm (t : Target) (e : Edge) : target t e = 1 ∨ target t e = -1 := by
  simp only [target,bitSign]
  split_ifs <;> simp

private theorem bitSign_xor (m n : Nat) (j : Fin 12) :
    bitSign (m ^^^ n) j = bitSign m j * bitSign n j := by
  unfold bitSign
  rw [Nat.testBit_xor]
  cases m.testBit j.val <;> cases n.testBit j.val <;> simp

private theorem bitSign_cond (p : Bool) (a : Nat) (j : Fin 12) :
    bitSign (if p then a else 0) j = if p then bitSign a j else 1 := by
  cases p <;> simp [bitSign]

private theorem boundary_sign (m : Mask) (j : Fin 12) :
    (∏ k : Fin 6, if m.val.testBit k.val then bitSign (sideMask k) j else 1) =
    bitSign (boundary m) j := by
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    boundary, bitSign_xor, bitSign_cond, mul_assoc]
  rfl

private theorem transverse_prod (e : Edge) (f : Filling) :
    (∏ i : Fin 5, ∏ k : Fin 6,
      if (transverse f i).val.testBit k.val then signs e (.inl (i,k)) else 1) =
    bitSign (boundary (transverse f e.1)) e.2 := by
  rw [Finset.prod_eq_single e.1]
  · simp only [signs, ite_true]
    exact boundary_sign _ _
  · intro b _ h
    simp [signs, Ne.symm h]
  · simp

private theorem one_slab_prod (e : Edge) (l : Fin 4 → Nat) (i : Fin 4) :
    (∏ k : Fin 12, if (l i).testBit k.val then signs e (.inr (i,k)) else 1) =
    bitSign (if incident e.1 i then l i else 0) e.2 := by
  rw [Finset.prod_eq_single e.2]
  · by_cases h : incident e.1 i <;> simp [signs, h, bitSign]
  · intro b _ h
    simp [signs, Ne.symm h]
  · simp

def joined (l : Fin 4 → Nat) : Fin 5 → Nat :=
  ![l 0, l 0 ^^^ l 1, l 1 ^^^ l 2, l 2 ^^^ l 3, l 3]

private theorem slab_prod (e : Edge) (l : Fin 4 → Nat) :
    (∏ i : Fin 4, ∏ k : Fin 12, if (l i).testBit k.val then signs e (.inr (i,k)) else 1) =
    bitSign (joined l e.1) e.2 := by
  simp only [one_slab_prod]
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, ← bitSign_xor]
  congr 1
  rcases e with ⟨x,j⟩
  fin_cases x <;> simp [incident, joined, Fin.ext_iff]

theorem product_signs (f : Filling) (l : Fin 4 → Nat) (e : Edge) :
    (∏ p ∈ faceSet f l, signs e p) =
    bitSign (boundary (transverse f e.1) ^^^ joined l e.1) e.2 := by
  rw [faceSet, Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_prod_type, bitSign_xor]
  exact congrArg₂ (· * ·) (transverse_prod e f) (slab_prod e l)

theorem target_joint (e : Edge) : target joint e = targetX e * targetY e := by
  unfold targetX targetY target
  rw [← bitSign_xor]
  congr 1
  have h : ∀ i : Fin 5, inSlice joint i = inSlice loopX i ^^^ inSlice loopY i := by decide +kernel
  exact h e.1

private theorem bitSign_pair {m n : Nat} (hm : m < 2 ^ 12) (hn : n < 2 ^ 12) :
    (∀ j, bitSign m j * bitSign n j = 1) ↔ m = n := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 12
    · specialize h ⟨i,hi⟩
      unfold bitSign at h
      change (if m.testBit i then (-1:ℝ) else 1) *
        (if n.testBit i then (-1:ℝ) else 1) = 1 at h
      cases a : m.testBit i <;> cases b : n.testBit i <;> first | rfl | norm_num [a,b] at h
    · have hb : 2 ^ 12 ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hb),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hb)]
  · rintro rfl j
    unfold bitSign
    split <;> simp

private theorem cancel (u v : Nat) : u ^^^ (u ^^^ v) = v := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem boundary_lt : ∀ u : Mask, boundary u < 2 ^ 12 := by decide +kernel

private theorem joined_lt {l : Fin 4 → Nat} (hl : ∀ i, l i < 2 ^ 12) (i : Fin 5) :
    joined l i < 2 ^ 12 := by
  fin_cases i
  · exact hl 0
  · exact Nat.xor_lt_two_pow (hl 0) (hl 1)
  · exact Nat.xor_lt_two_pow (hl 1) (hl 2)
  · exact Nat.xor_lt_two_pow (hl 2) (hl 3)
  · exact hl 3

def Matches (t : Target) (s : Finset Face) : Prop :=
  ∀ e : Edge, target t e * (∏ p ∈ s, signs e p) = 1

private theorem equations (t : Target) (f : Filling) (l : Fin 4 → Nat)
    (ht : ∀ i, inSlice t i < 2 ^ 12) (hl : ∀ i, l i < 2 ^ 12) :
    Matches t (faceSet f l) ↔
      ∀ i, joined l i = inSlice t i ^^^ boundary (transverse f i) := by
  have h (i : Fin 5) (j : Fin 12) :
      target t (i,j) * (∏ p ∈ faceSet f l, signs (i,j) p) =
      bitSign (inSlice t i ^^^ boundary (transverse f i)) j * bitSign (joined l i) j := by
    rw [product_signs, target, bitSign_xor, bitSign_xor, mul_assoc]
  have h' (i : Fin 5) := bitSign_pair (Nat.xor_lt_two_pow (ht i) (boundary_lt (transverse f i)))
    (joined_lt hl i)
  constructor
  · intro hs i
    exact ((h' i).mp fun j ↦ (h i j).symm.trans (hs (i,j))).symm
  · rintro hs ⟨i,j⟩
    exact (h i j).trans ((h' i).mpr (hs i).symm j)

private theorem solve (t : Target) (f : Filling) (l : Fin 4 → Nat) :
    (∀ i, joined l i = inSlice t i ^^^ boundary (transverse f i)) ↔
    l = slabs t f ∧ Closes t f := by
  constructor
  · intro h
    have a : l 0 = slab0 t f := h 0
    have b : l 0 ^^^ l 1 = 0 ^^^ boundary f.b := h 1
    have c : l 1 ^^^ l 2 = t.middle ^^^ boundary f.c := h 2
    have d : l 2 ^^^ l 3 = 0 ^^^ boundary f.d := h 3
    have e : l 3 = slab3 t f := h 4
    have b' : l 1 = slab1 t f := by
      rw [slab1, ← a, ← Nat.zero_xor (boundary f.b), ← b, cancel]
    have d' : l 2 = slab2 t f := by
      rw [slab2, ← e, ← Nat.zero_xor (boundary f.d), ← d, Nat.xor_comm (l 2), cancel]
    refine ⟨?_, by rw [Closes, ← b', ← d', c]⟩
    funext i
    fin_cases i
    · exact a
    · exact b'
    · exact d'
    · exact e
  · rintro ⟨rfl, hc⟩ i
    fin_cases i
    · rfl
    · change slab0 t f ^^^ (slab0 t f ^^^ boundary f.b) = 0 ^^^ boundary f.b
      rw [cancel, Nat.zero_xor]
    · exact hc
    · change slab3 t f ^^^ boundary f.d ^^^ slab3 t f = 0 ^^^ boundary f.d
      rw [Nat.xor_comm _ (slab3 t f), cancel, Nat.zero_xor]
    · rfl

private theorem from_matches {s : Finset Face} {t : Target}
    (ht : ∀ i, inSlice t i < 2 ^ 12) (hs : Matches t s) :
    ∃ f : Filling, Closes t f ∧ s = faceSet f (slabs t f) ∧ s.card = area t f := by
  obtain ⟨f,l,hl,rfl⟩ := encode_faces s
  obtain ⟨rfl,hc⟩ := (solve t f l).mp ((equations t f l ht hl).mp hs)
  exact ⟨f,hc,rfl,card_slabs t f⟩

private theorem joint_matches (s : Finset Face) :
    (∀ e : Edge, (targetX e * targetY e) * (∏ p ∈ s, signs e p) = 1) ↔ Matches joint s := by
  simp only [Matches, target_joint]

/-- The two single-loop obstructions require at least eight distinct plaquettes each. -/
theorem singleX_card (s : Finset Face)
    (h : ∀ e : Edge, targetX e * (∏ p ∈ s, signs e p) = 1) : 8 ≤ s.card := by
  obtain ⟨f,_,_,ha⟩ := from_matches (t := loopX) (by decide +kernel) h
  exact ha.symm ▸ loopX_lower_bound f

theorem singleY_card (s : Finset Face)
    (h : ∀ e : Edge, targetY e * (∏ p ∈ s, signs e p) = 1) : 8 ≤ s.card := by
  obtain ⟨f,_,_,ha⟩ := from_matches (t := loopY) (by decide +kernel) h
  exact ha.symm ▸ loopY_lower_bound f

theorem joint_card (s : Finset Face)
    (h : ∀ e : Edge, (targetX e * targetY e) * (∏ p ∈ s, signs e p) = 1) :
    15 ≤ s.card := by
  obtain ⟨f,hc,_,ha⟩ := from_matches (t := joint) (by decide +kernel) ((joint_matches s).mp h)
  exact ha.symm ▸ joint_lower_bound f hc

theorem stripFaces_distinct : stripFacesX ≠ stripFacesY := by
  intro he
  let p : Face := Sum.inl (2,2)
  have hx : p ∈ stripFacesX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hy : chosen stripY (slabs joint stripY) p ≠ true := by decide +kernel
  rw [he] at hx
  exact hy (Finset.mem_filter.mp hx).2

theorem stripFacesX_valid : Matches joint stripFacesX ∧ stripFacesX.card = 15 := by
  refine ⟨?_, (card_slabs joint stripX).trans stripX_valid.2⟩
  apply (equations joint stripX (slabs joint stripX) (by decide +kernel)
    (by decide +kernel)).mpr
  exact (solve joint stripX _).mpr ⟨rfl,stripX_valid.1⟩

theorem stripFacesY_valid : Matches joint stripFacesY ∧ stripFacesY.card = 15 := by
  refine ⟨?_, (card_slabs joint stripY).trans stripY_valid.2⟩
  apply (equations joint stripY (slabs joint stripY) (by decide +kernel)
    (by decide +kernel)).mpr
  exact (solve joint stripY _).mpr ⟨rfl,stripY_valid.1⟩

/-- The only two fifteen-face sets passing the joint sign test. -/
theorem joint_strips_iff (s : Finset Face) :
    s ∈ ({stripFacesX,stripFacesY} : Finset (Finset Face)) ↔
    (∀ e : Edge, (targetX e * targetY e) * (∏ p ∈ s, signs e p) = 1) ∧ s.card = 15 := by
  rw [joint_matches, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact stripFacesX_valid
    · exact stripFacesY_valid
  · rintro ⟨h,hk⟩
    obtain ⟨f,hc,hs,ha⟩ := from_matches (t := joint) (by decide +kernel) h
    rcases (joint_minimum_iff f).mp ⟨hc, by omega⟩ with rfl | rfl
    · exact Or.inl hs
    · exact Or.inr hs
end

end WilsonLoopFillings4D
