/-!
# ΑΝΑΚΛΑΣΙΣ — THE 4-TORUS KNOWN ANSWER BY THE ROW TRANSFER MATRIX, IN THE KERNEL

The engine `STDLIB/build/anaklasis/ising_torus.awk` reads the Ising measure on the `4 × 4` torus at `t = ½` (the integer bond
weight `2 + s s'`: `3` on an agreeing bond, `1` on a disagreeing one) by two roads sharing no line and agrees on
`Z = 4804281924386816`, `Σ w·s₀₀s₁₁ = 4393991261388800`, `Σ w·s₀₀s₂₂ = 4369138319360000`.  The kernel re-derives the three
integers here by the ROW TRANSFER MATRIX: a row is a number `r < 16` whose bit `c` is the spin at column `c`; `T s t` carries the four
horizontal bonds of the destination row `t` and the four vertical bonds between `s` and `t`, so `Z = Tr T⁴` over the 32 bonds of the
torus; a correlator's two sides are traces with the diagonal projector onto a row's bit inserted after the transfer whose destination
is that row (`plus` the two bits equal, `minus` unequal, `plus = minus + G`).  Core Lean only: no import, every quantity a natural
number, every matrix a function `ℕ → ℕ → ℕ` read at literal arguments, every sum over `0 … 15` written out, `decide +kernel` the only
proof term.  Nothing about the `6`-torus is proved here: that reading is the engine's, under its gate, with this file as its known
answer.
-/

namespace Anaklasis

/-- bit `c` of the row `r`, as `0` or `1` -/
def bit (r c : Nat) : Nat := r / 2 ^ c % 2

/-- the bond weight: `3` when the two spins agree, `1` otherwise -/
def w (a b : Nat) : Nat := if a = b then 3 else 1

/-- the transfer: the horizontal bonds of the destination row `t`, then the vertical bonds from `s` to `t` -/
def T (s t : Nat) : Nat :=
  w (bit t 0) (bit t 1) * w (bit t 1) (bit t 2) * w (bit t 2) (bit t 3) * w (bit t 3) (bit t 0) *
  (w (bit s 0) (bit t 0) * w (bit s 1) (bit t 1) * w (bit s 2) (bit t 2) * w (bit s 3) (bit t 3))

/-- `f 0 + f 1 + … + f 15` -/
def sum16 (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

/-- the matrix product -/
def mul (a b : Nat → Nat → Nat) (i j : Nat) : Nat := sum16 (fun k => a i k * b k j)

/-- `m` followed by the diagonal projector onto the rows whose bit `c` is `v` -/
def proj (m : Nat → Nat → Nat) (c v : Nat) (i j : Nat) : Nat := if bit j c = v then m i j else 0

/-- the trace -/
def tr (m : Nat → Nat → Nat) : Nat := sum16 (fun i => m i i)

/-- the partition function `Tr T⁴` -/
def Z4 : Nat := tr (mul (mul T T) (mul T T))

/-- the `(0,0)`–`(1,1)` correlator's sides: rows `0` and `1`, columns `0` and `1` -/
def M11 (a b : Nat) : Nat → Nat → Nat := mul (mul (proj T 0 a) (proj T 1 b)) (mul T T)
def plus11 : Nat := tr (M11 0 0) + tr (M11 1 1)
def minus11 : Nat := tr (M11 0 1) + tr (M11 1 0)

/-- the `(0,0)`–`(2,2)` correlator's sides: rows `0` and `2`, columns `0` and `2` -/
def M22 (a b : Nat) : Nat → Nat → Nat := mul (mul (proj T 0 a) T) (mul (proj T 2 b) T)
def plus22 : Nat := tr (M22 0 0) + tr (M22 1 1)
def minus22 : Nat := tr (M22 0 1) + tr (M22 1 0)

theorem z4 : Z4 = 4804281924386816 := by decide +kernel

theorem g11_4 : plus11 = minus11 + 4393991261388800 := by decide +kernel

theorem g22_4 : plus22 = minus22 + 4369138319360000 := by decide +kernel

#print axioms z4
#print axioms g11_4
#print axioms g22_4

end Anaklasis
