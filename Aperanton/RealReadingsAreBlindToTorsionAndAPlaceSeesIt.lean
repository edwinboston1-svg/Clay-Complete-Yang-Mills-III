/-
  Aperanton.RealReadingsAreBlindToTorsionAndAPlaceSeesIt
  An exact link is an integrality condition on an integral object, and a strength is what is
  read at the real place. A reading with real values cannot see torsion: every additive map
  from a finite cyclic group to the real numbers is zero. The reading at the place that divides
  the order sees it.

  Source: DOCS/III-ARTIOTES-THE-INTEGRALITY.md and STDLIB/iii/aether/adelon.iii.

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# Real readings are blind to torsion, and a place sees it

* `real_blind_to_torsion`: for `n ≥ 1`, every additive map `Z/n → ℝ` is zero.
* `real_blind_to_torsion_hom`: stated as an equality of maps.
* `place_sees_torsion`: there is an additive map `Z/2 → Z/2` that is not zero at `1`.
* `nsmul_real_injective`: on the real numbers multiplication by a positive integer is
  injective: the real place has no torsion of its own, which is why it cannot hold any.

A quantity that an instrument with real values reports is therefore a function of the free
part of the object alone. The cyclic summands, which carry the centre of a gauge group and the
2-adic data of a state, are read at the finite places and nowhere else.
-/

namespace Aperanton.RealReadingsAreBlindToTorsionAndAPlaceSeesIt

/-- **Blindness.** Every additive map from `Z/n` to the real numbers is zero. -/
theorem real_blind_to_torsion (n : ℕ) [NeZero n] (f : ZMod n →+ ℝ) (x : ZMod n) : f x = 0 := by
  have h2 : n • x = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h1 : f (n • x) = n • f x := map_nsmul f n x
  rw [h2, map_zero, nsmul_eq_mul] at h1
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact (mul_eq_zero.mp h1.symm).resolve_left hn

/-- The same, as an equality of maps. -/
theorem real_blind_to_torsion_hom (n : ℕ) [NeZero n] (f : ZMod n →+ ℝ) : f = 0 :=
  AddMonoidHom.ext fun x => by
    rw [real_blind_to_torsion n f x]
    rfl

/-- **Sight.** The place 2 sees the torsion of `Z/2`. -/
theorem place_sees_torsion : ∃ f : ZMod 2 →+ ZMod 2, f 1 ≠ 0 :=
  ⟨AddMonoidHom.id (ZMod 2), by decide⟩

/-- Multiplication by a positive integer is injective on the real numbers. -/
theorem nsmul_real_injective (n : ℕ) (hn : n ≠ 0) (x y : ℝ) (h : n • x = n • y) : x = y := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) h

end Aperanton.RealReadingsAreBlindToTorsionAndAPlaceSeesIt
