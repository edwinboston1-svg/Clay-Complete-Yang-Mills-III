import Std

/-!
# Minimal fillings of two disjoint fourteen-link Wilson loops in four dimensions

The lattice has coordinates `0 ≤ x ≤ 4`, `y,z,t ∈ {0,1}`. A filling is encoded
by the six transverse face bits on each slice. Transverse parity determines
the 12 longitudinal bits of each slab. The central slice closes the two halves.
Only the transverse constraints are needed for the bounds and rigidity.

The transverse vertices are numbered `4y + 2z + t`. Undirected edges, ordered
lexicographically by the sorted pair of endpoints, have numbers 0 through 11.
In order the endpoint pairs are
`01 02 04 13 15 23 26 37 45 46 57 67`.
Faces numbered 0 through 5 hold respectively
`y=0, y=1, z=0, z=1, t=0, t=1`.
-/

set_option autoImplicit false

namespace WilsonLoopFillings4D

abbrev Mask := Fin 64

/-- The number of ones among the low `n` bits of `a`. -/
def weight : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => weight n a + (a.testBit n).toNat

/-- Boundary of a face set in the transverse cube, by the six edge masks. -/
def boundary (a : Mask) : Nat :=
  (if a.val.testBit 0 then 43 else 0) ^^^ (if a.val.testBit 1 then 3840 else 0) ^^^
  (if a.val.testBit 2 then 277 else 0) ^^^ (if a.val.testBit 3 then 2272 else 0) ^^^
  (if a.val.testBit 4 then 582 else 0) ^^^ (if a.val.testBit 5 then 1176 else 0)

/-- Transverse edges of the prescribed boundary at x = 0, 2, 4.
At x = 1, 3 there are none. -/
structure Target where
  left : Nat
  middle : Nat
  right : Nat
  deriving DecidableEq

def loopX : Target := ⟨516, 68, 6⟩
def loopY : Target := ⟨1040, 1032, 24⟩
def joint : Target := ⟨1556, 1100, 30⟩

/-- The transverse face sets in increasing x order. -/
structure Filling where
  a : Mask
  b : Mask
  c : Mask
  d : Mask
  e : Mask
  deriving DecidableEq

def stripX : Filling := ⟨6, 0, 44, 0, 5⟩
def stripY : Filling := ⟨6, 0, 19, 0, 5⟩

def slab0 (t : Target) (f : Filling) : Nat := t.left ^^^ boundary f.a
def slab1 (t : Target) (f : Filling) : Nat := slab0 t f ^^^ boundary f.b
def slab3 (t : Target) (f : Filling) : Nat := t.right ^^^ boundary f.e
def slab2 (t : Target) (f : Filling) : Nat := slab3 t f ^^^ boundary f.d

def Closes (t : Target) (f : Filling) : Prop :=
  slab1 t f ^^^ slab2 t f = t.middle ^^^ boundary f.c

instance (t : Target) (f : Filling) : Decidable (Closes t f) := by
  unfold Closes
  infer_instance

def area (t : Target) (f : Filling) : Nat :=
  weight 6 f.a + weight 6 f.b + weight 6 f.c + weight 6 f.d + weight 6 f.e +
  weight 12 (slab0 t f) + weight 12 (slab1 t f) + weight 12 (slab2 t f) + weight 12 (slab3 t f)

private theorem onBit_xor (x y : Bool) (z : Nat) :
    (if x ^^ y then z else 0) = (if x then z else 0) ^^^ (if y then z else 0) := by
  cases x <;> cases y <;> simp

theorem boundary_xor (a b : Mask) :
    boundary (a ^^^ b) = boundary a ^^^ boundary b := by
  have h : a.val ^^^ b.val < 64 := Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt
  unfold boundary
  simp only [Fin.xor_val, Nat.mod_eq_of_lt h, Nat.testBit_xor, onBit_xor]
  ac_rfl

theorem weight_zero (a : Mask) (hz : weight 6 a = 0) : a = 0 := by
  have h : ∀ b : Mask, weight 6 b = 0 → b = 0 := by decide +kernel
  exact h a hz

/-- The two one-sided estimates use only the 64 possible face masks. -/
private def stepBound (E U : Nat) (A a : Mask) : Prop :=
  let Q := E ^^^ boundary a
  let w := weight 12 Q
  2 ≤ w ∧ (Q ≠ U → 4 ≤ w) ∧ 4 ≤ weight 6 a + w ∧
    (weight 6 a + w ≤ 4 → a = 0 ∨ a = A)

private instance stepBoundDec (E U : Nat) (A a : Mask) : Decidable (stepBound E U A a) := by
  unfold stepBound
  dsimp only
  infer_instance

private theorem left_step : ∀ a : Mask, stepBound 1556 2049 6 a := by decide +kernel
private theorem right_step : ∀ a : Mask, stepBound 30 288 5 a := by decide +kernel

private def halfCost (a b : Mask) (Q P : Nat) : Nat :=
  weight 6 a + weight 6 b + weight 12 Q + weight 12 P

/-- The cost of an end and its two slabs. At six there is one minimizer.
If the inner edge set is nonstandard then the cost is at least eight, with
equality forcing the incoming pair of turns to pass unchanged. -/
private theorem half_bound (E U : Nat) (A a b : Mask)
    (h : ∀ u : Mask, stepBound E U A u)
    (hd : E ≠ U) (ha : E ^^^ boundary A = U) :
    let Q := E ^^^ boundary a
    let P := Q ^^^ boundary b
    let k := halfCost a b Q P
    6 ≤ k ∧ (k ≤ 6 → a = A ∧ b = 0) ∧
      (P ≠ U → 8 ≤ k) ∧ (P ≠ U → k ≤ 8 → P = E) ∧
      4 + weight 12 P ≤ k := by
  dsimp only [halfCost]
  have h₁ := h a
  have h₂ := h (a ^^^ b)
  dsimp only [stepBound] at h₁ h₂
  rw [boundary_xor, ← Nat.xor_assoc] at h₂
  obtain ⟨_, _, hk, heq⟩ := h₁
  obtain ⟨hw, hne, _, _⟩ := h₂
  refine ⟨by omega, ?_, fun hp ↦ by have := hne hp; omega, ?_, by omega⟩
  · intro hc
    have hb : b = 0 := weight_zero b (by omega)
    refine ⟨?_, hb⟩
    rcases heq (by omega) with rfl | hA
    · exfalso
      subst b
      have hbad := hne (by simpa [show boundary 0 = 0 from rfl] using hd)
      omega
    · exact hA
  · intro hp hc
    have := hne hp
    have hb : b = 0 := weight_zero b (by omega)
    rw [hb, show boundary 0 = 0 from rfl, Nat.xor_zero] at hp ⊢
    rcases heq (by omega) with rfl | hA
    · rw [show boundary 0 = 0 from rfl, Nat.xor_zero]
    · exact False.elim (hp (by rw [hA, ha]))

/-- If one side is standard, a nonstandard other side cannot close within budget.
Zero middle cost would require a six-edge set, and one middle face is insufficient
when the other half passes its two turns unchanged. -/
private theorem force_standard (U E Q : Nat) (c : Mask) (k : Nat)
    (hw : weight 12 (U ^^^ 1100) = 6)
    (hbad : ∀ d : Mask, weight 6 d ≤ 1 → U ^^^ E ≠ 1100 ^^^ boundary d)
    (hk : 8 ≤ k) (hc : k + weight 6 c ≤ 9)
    (hp : k ≤ 8 → Q = E) (hq : 4 + weight 12 Q ≤ k)
    (hclose : U ^^^ Q = 1100 ^^^ boundary c) : False := by
  by_cases hz : weight 6 c = 0
  · have hQ : Q = U ^^^ 1100 := by
      rw [weight_zero c hz, show boundary 0 = 0 from rfl, Nat.xor_zero] at hclose
      rw [← hclose, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [hQ, hw] at hq
    omega
  · rw [hp (by omega)] at hclose
    exact hbad c (by omega) hclose

private theorem left_bad : ∀ c : Mask, weight 6 c ≤ 1 →
    (2049 : Nat) ^^^ 30 ≠ 1100 ^^^ boundary c := by decide +kernel

private theorem right_bad : ∀ c : Mask, weight 6 c ≤ 1 →
    (288 : Nat) ^^^ 1556 ≠ 1100 ^^^ boundary c := by decide +kernel

private theorem middle_only : ∀ c : Mask, (2049 : Nat) ^^^ 288 = 1100 ^^^ boundary c →
    weight 6 c = 3 ∧ (c = 44 ∨ c = 19) := by decide +kernel

private theorem joint_rigidity (a b c d e : Mask)
    (hclose : Closes joint ⟨a,b,c,d,e⟩) (hh : area joint ⟨a,b,c,d,e⟩ ≤ 15) :
    a = 6 ∧ b = 0 ∧ (c = 44 ∨ c = 19) ∧ d = 0 ∧ e = 5 := by
  have hl := half_bound 1556 2049 6 a b left_step (by decide) (by decide)
  have hr := half_bound 30 288 5 e d right_step (by decide) (by decide)
  dsimp only [halfCost] at hl hr
  dsimp only [Closes, area, slab0, slab1, slab2, slab3, joint] at hclose hh
  obtain ⟨kl, el, nl, pl, wl⟩ := hl
  obtain ⟨kr, er, nr, pr, wr⟩ := hr
  have l : 1556 ^^^ boundary a ^^^ boundary b = 2049 := by
    by_cases h : 1556 ^^^ boundary a ^^^ boundary b = 2049
    · exact h
    have hn := nl h
    by_cases h' : 30 ^^^ boundary e ^^^ boundary d = 288
    · rw [h', Nat.xor_comm] at hclose
      exact False.elim (force_standard 288 1556 _ c _ (by decide) right_bad hn
        (by omega) (pl h) wl hclose)
    · have := nr h'
      omega
  rw [l] at hclose
  have r : 30 ^^^ boundary e ^^^ boundary d = 288 := by
    by_cases h : 30 ^^^ boundary e ^^^ boundary d = 288
    · exact h
    · exact False.elim (force_standard 2049 30 _ c _ (by decide) left_bad (nr h)
        (by omega) (pr h) wr hclose)
  rw [r] at hclose
  obtain ⟨wc, hmid⟩ := middle_only c hclose
  obtain ⟨ha,hb⟩ := el (by omega)
  obtain ⟨he,hd⟩ := er (by omega)
  exact ⟨ha,hb,hmid,hd,he⟩

theorem stripX_valid : Closes joint stripX ∧ area joint stripX = 15 := by decide +kernel

theorem stripY_valid : Closes joint stripY ∧ area joint stripY = 15 := by decide +kernel

theorem strips_distinct : stripX ≠ stripY := by decide +kernel

/-- Exactly the two strips close with at most fifteen plaquettes. -/
theorem joint_minimum_iff (f : Filling) :
    Closes joint f ∧ area joint f ≤ 15 ↔ f = stripX ∨ f = stripY := by
  constructor
  · rcases f with ⟨a,b,c,d,e⟩
    rintro ⟨hc,ha⟩
    rcases joint_rigidity a b c d e hc ha with ⟨rfl,rfl,h,rfl,rfl⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨stripX_valid.1, Nat.le_of_eq stripX_valid.2⟩
    · exact ⟨stripY_valid.1, Nat.le_of_eq stripY_valid.2⟩

theorem joint_lower_bound (f : Filling) (h : Closes joint f) : 15 ≤ area joint f := by
  by_cases hh : area joint f ≤ 15
  · rcases (joint_minimum_iff f).mp ⟨h,hh⟩ with rfl | rfl
    · exact Nat.le_of_eq stripX_valid.2.symm
    · exact Nat.le_of_eq stripY_valid.2.symm
  · omega

/-! ## Individual bounds -/
private theorem single_slab : ∀ a : Mask,
    2 ≤ weight 12 (516 ^^^ boundary a) ∧ 2 ≤ weight 12 (6 ^^^ boundary a) ∧
    2 ≤ weight 12 (1040 ^^^ boundary a) ∧ 2 ≤ weight 12 (24 ^^^ boundary a) := by
  decide +kernel

private theorem two_slabs (E : Nat) (h : ∀ a : Mask, 2 ≤ weight 12 (E ^^^ boundary a))
    (a b : Mask) :
    4 ≤ weight 12 (E ^^^ boundary a) + weight 12 (E ^^^ boundary a ^^^ boundary b) := by
  have h₀ := h a
  have h₁ := h (a ^^^ b)
  rw [boundary_xor, ← Nat.xor_assoc] at h₁
  omega

theorem loopX_lower_bound (f : Filling) : 8 ≤ area loopX f := by
  have hl := two_slabs 516 (fun a ↦ (single_slab a).1) f.a f.b
  have hr := two_slabs 6 (fun a ↦ (single_slab a).2.1) f.e f.d
  dsimp only [area, slab1, slab0, slab2, slab3, loopX]
  omega

theorem loopY_lower_bound (f : Filling) : 8 ≤ area loopY f := by
  have hl := two_slabs 1040 (fun a ↦ (single_slab a).2.2.1) f.a f.b
  have hr := two_slabs 24 (fun a ↦ (single_slab a).2.2.2) f.e f.d
  dsimp only [area, slab1, slab0, slab2, slab3, loopY]
  omega

end WilsonLoopFillings4D
