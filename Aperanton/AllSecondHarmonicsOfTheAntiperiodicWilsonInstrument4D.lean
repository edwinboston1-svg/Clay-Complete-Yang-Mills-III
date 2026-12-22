/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

/-!
# Second order at two independent antiperiodic momenta

Evaluate the same quadratic symbol at the two plane waves before any momentum is identified.
The three channels add, including on boxes where distinct shifts have the same residue.
-/
namespace Aperanton.AllSecondHarmonicsOfTheAntiperiodicWilsonInstrument4D

open Finset Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

set_option autoImplicit false
noncomputable section

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

def harmonic (a b d w z : F) (mid : Bool) : F :=
  if mid then a + a + b + b + (w + z) * d else a + w ^ 2 * b + w * d

theorem quadratic_channels (a b d x y w z : F) (hx : x * y = 1) (hw : w * z = 1) :
    (x + y) * (x + y) * a + (x + y) * (x * w + y * z) * d +
        (x * w + y * z) * (x * w + y * z) * b =
      harmonic a b d w z true + harmonic a b d w z false * (x * x) +
        harmonic a b d z w false * (y * y) := by
  simp only [harmonic, Bool.false_eq_true, ↓reduceIte]
  linear_combination (2 * a + (w + z) * d + 2 * w * z * b) * hx + (2 * b) * hw

def relative (D : Phases F) (q p x : ℕ) :=
  D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * p + 1) * x)

theorem shifts (L : D.Law N) (q p x : ℕ) :
    relative D q (p + 2) x = relative D q p x * (D.e (2 * x) * D.e (2 * x)) ∧
    relative D (q + 2) p x = relative D q p x *
      (D.cj (D.e (2 * x)) * D.cj (D.e (2 * x))) := by
  have h (i : ℕ) : D.e ((2 * (i + 2) + 1) * x) =
      D.e ((2 * i + 1) * x) * (D.e (2 * x) * D.e (2 * x)) := by
    rw [← L.e_add, ← L.e_add]
    congr 1
    ring
  unfold relative
  rw [h q, h p, map_mul, map_mul]
  constructor <;> ring

def channel (D : Phases F) (g : F → F → Jet2 F) (w : F) (mid : Bool) : F :=
  harmonic (g 1 0).c2 (g 0 1).c2 ((g 1 1).c2 - (g 1 0).c2 - (g 0 1).c2) w (D.cj w) mid

theorem local_second (L : D.Law N) (q p x : ℕ) {g : F → F → Jet2 F} (hg : IsQuad D g) :
    (Jet2.C (relative D q p x) * g (cos2 D x) (cos2 D (x + 1))).c2 =
      channel D g (D.e 2) true * relative D q p x +
      channel D g (D.e 2) false * relative D q (p + 2) x +
      channel D g (D.cj (D.e 2)) false * relative D (q + 2) p x := by
  rw [Jet2.mul_c2, Jet2.C_c0, Jet2.C_c1, Jet2.C_c2,
    hg.h2 _ _ (L.cos2_real x) (L.cos2_real (x + 1)),
    (shifts L q p x).1, (shifts L q p x).2]
  have hc : cos2 D (x + 1) = D.e (2 * x) * D.e 2 + D.cj (D.e (2 * x)) * D.cj (D.e 2) := by
    rw [cos2, show 2 * (x + 1) = 2 * x + 2 by ring, L.e_add, map_mul]
  rw [hc, cos2, quadratic_channels _ _ _ _ _ _ _ (L.e_cj _) (L.e_cj _)]
  unfold channel
  rw [L.cj_cj]
  ring

def channels (D : Phases F) (N q p : ℕ) (g : F → F → Jet2 F) :=
  (if p % N = q % N then channel D g (D.e 2) true else 0) +
  (if (p + 2) % N = q % N then channel D g (D.e 2) false else 0) +
  (if p % N = (q + 2) % N then channel D g (D.cj (D.e 2)) false else 0)

theorem pair_second {K : ℕ} (L : D.Law N) (hN : 0 < N) (hK : 0 < K)
    (T : F → F → List (Term K F))
    (q p : ℕ) (u v : Fin K → F)
    (hq : IsQuad D fun a b ↦ symK D (T a b) q u p v) :
    (pair D (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1)))
        (pw D q u) (pw D p v)).c2 =
      (N : F) * channels D N q p (fun a b ↦ symK D (T a b) q u p v) := by
  rw [L.pair_pw hN hK, Jet2.list_sum_c2]
  change ((List.range N).map fun x ↦ (Jet2.C (relative D q p x) *
    symK D (T (cos2 D x) (cos2 D (x + 1))) q u p v).c2).sum = _
  simp only [local_second L q p _ hq, List.sum_map_add, List.sum_map_mul_left]
  have hs (i j : ℕ) : ((List.range N).map (relative D i j)).sum =
      if j % N = i % N then (N : F) else 0 := L.sum_chi hN i j
  rw [hs q p, hs q (p + 2), hs (q + 2) p]
  unfold channels
  split_ifs <;> ring

end
end Aperanton.AllSecondHarmonicsOfTheAntiperiodicWilsonInstrument4D
