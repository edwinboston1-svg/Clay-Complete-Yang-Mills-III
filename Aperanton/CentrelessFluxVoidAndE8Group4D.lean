/-
  CentrelessFluxVoidAndE8Group4D.lean

  What this file holds.
    For a compact group with trivial centre, every family of twists whose three components of
    space lie in the centre has flux sum zero on every periodic lattice, and the swap defect is
    the defect of the sector of the trivial character alone. Applied to `E8CompactGroup`, whose
    centre is trivial by `e8CompactGroup_center_eq_bot`.

  Its strength.
    Nothing here is about `SU(2)`: its centre is not trivial and its flux sum is not zero. The
    statements are elementary: a group with no centre has no twist to insert, and its swap defect
    is the defect of the sector of the trivial character.

  ON FILE AT: `CentreFluxSwapSplit4D.fluxSum_eq_zero_of_blind` and
    `swapDefect4D_eq_neutral_of_blind` (the same conclusion from a plaquette function that does
    not see the twists, at all four components). This file states it from the centre alone, at
    the three components that `timeTwist` reads.
-/
import Aperanton.ColdBoxCompanionSpecs4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

set_option linter.style.header false
set_option linter.style.longLine false

open Filter Topology MeasureTheory Matrix


/-!
## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/e8flux1`,
file `CentrelessFluxVoidAndE8Group4D.lean`.
-/

namespace Aperanton.CentrelessFluxVoidAndE8Group4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D

/-- A time twist whose three components of space are `1` is `1` on every plaquette: `timeTwist`
reads the component `z b` only at a plaquette `(0, b)`, and there `b ≠ 0`. -/
lemma timeTwist_eq_one_of_space_eq_one {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (t : ZMod (N 0)) (z : Fin 4 → G) (hz : ∀ b : Fin 3, z (Fin.succ b) = 1)
    (p : Plaquette4D N) : timeTwist t z p = 1 := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  rw [timeTwist_apply]
  split_ifs with h
  · obtain ⟨ha, -, -⟩ := h
    subst ha
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    rcases Fin.eq_zero_or_eq_succ b with h0 | ⟨j, hj⟩
    · exact absurd h0 hb0
    · rw [hj]
      exact hz j
  · rfl

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Type*} [AddCommGroup A] [Fintype A]

omit [T2Space G] [SecondCountableTopology G] in
/-- With the three components of space equal to `1`, the twisted partition function is the
partition function. -/
theorem Zt_eq_of_space_eq_one (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) (hz : ∀ b : Fin 3, z (Fin.succ b) = 1) :
    Zt G s β N z = wilsonPartition4D G s β N := by
  have h : (timeTwist 0 z : Plaquette4D N → G) = 1 := by
    funext p
    exact timeTwist_eq_one_of_space_eq_one 0 z hz p
  unfold Zt
  rw [h, twPartition_one]

omit [T2Space G] [SecondCountableTopology G] in
/-- With every twist trivial in space, every sector but the one of the trivial character is
zero. -/
theorem sector_eq_zero_of_space_eq_one (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ : ∀ a (b : Fin 3), τ a (Fin.succ b) = 1)
    {ψ : AddChar A ℂ} (hψ : ψ ≠ 0) : sector G s β N τ ψ = 0 := by
  classical
  have hZ : ∀ a, Zt G s β N (τ a) = wilsonPartition4D G s β N :=
    fun a ↦ Zt_eq_of_space_eq_one G s β N (τ a) (hτ a)
  have h := congrArg Complex.re (AddChar.sum_eq_ite ψ)
  rw [Complex.re_sum, ite_eq_right hψ, Complex.zero_re] at h
  unfold sector
  simp only [hZ, ← Finset.sum_mul]
  rw [h, zero_mul, mul_zero]

open Classical in
omit [T2Space G] [SecondCountableTopology G] in
/-- With every twist trivial in space, the flux sum is zero. -/
theorem fluxSum_eq_zero_of_space_eq_one (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ : ∀ a (b : Fin 3), τ a (Fin.succ b) = 1) :
    fluxSum G s β N τ = 0 := by
  unfold fluxSum
  refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
  rw [sector_eq_zero_of_space_eq_one G s β N τ hτ (Finset.ne_of_mem_erase hψ), zero_div]

open Classical in
omit [T2Space G] [SecondCountableTopology G] in
/-- **A group with trivial centre has no flux half**: every family of twists that is central in
the three directions of space has flux sum zero, at every coupling and on every lattice. -/
theorem fluxSum_eq_zero_of_center_eq_bot (hc : Subgroup.center G = ⊥) (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G) :
    fluxSum G s β N τ = 0 := by
  refine fluxSum_eq_zero_of_space_eq_one G s β N τ fun a b ↦ ?_
  have h := hτc a b
  rw [hc, Subgroup.mem_bot] at h
  exact h

open Classical in
omit [T2Space G] [SecondCountableTopology G] in
/-- The same for the kernel's record of twists `SignTwists`. -/
theorem fluxSum_signTwists_eq_zero_of_center_eq_bot {d : ℕ} (R : ContUnitaryRep G d)
    (hc : Subgroup.center G = ⊥) (T : SignTwists G R A) (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : fluxSum G s β N T.τ = 0 :=
  fluxSum_eq_zero_of_center_eq_bot G hc s β N T.τ T.hτc

/-- For a group with trivial centre the swap defect is the defect of the sector of the trivial
character alone. -/
theorem swapDefect4D_eq_neutral_of_center_eq_bot (hc : Subgroup.center G = ⊥)
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G) :
    swapDefect4D G s β L =
      2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
        Real.log (sector G s β (boxFull4D L) τ 0) := by
  rw [swapDefect4D_eq_neutral_add_flux G hs hβ L τ hτ0,
    fluxSum_eq_zero_of_center_eq_bot G hc s β (boxHalf4D L) τ hτc,
    fluxSum_eq_zero_of_center_eq_bot G hc s β (boxFull4D L) τ hτc]
  simp

/-! ## The group `E_8` -/

open Aperanton.SimpleLieSharpRateAndE8Group4D

/-- **`E_8` has no flux half.** For the compact group `E8CompactGroup`, every family of twists
that is central in space has flux sum zero, at every coupling and on every lattice. -/
theorem e8_fluxSum_eq_zero (s : E8CompactGroup → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → E8CompactGroup)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center E8CompactGroup) :
    fluxSum E8CompactGroup s β N τ = 0 :=
  fluxSum_eq_zero_of_center_eq_bot E8CompactGroup e8CompactGroup_center_eq_bot s β N τ hτc

/-- For `E_8` the swap defect is the defect of the sector of the trivial character alone. -/
theorem e8_swapDefect4D_eq_neutral {s : E8CompactGroup → ℝ} (hs : Continuous s) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (τ : A → Fin 4 → E8CompactGroup) (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center E8CompactGroup) :
    swapDefect4D E8CompactGroup s β L =
      2 * Real.log (sector E8CompactGroup s β (boxHalf4D L) τ 0) -
        Real.log (sector E8CompactGroup s β (boxFull4D L) τ 0) :=
  swapDefect4D_eq_neutral_of_center_eq_bot E8CompactGroup e8CompactGroup_center_eq_bot
    hs hβ L τ hτ0 hτc

end Aperanton.CentrelessFluxVoidAndE8Group4D

#print axioms Aperanton.CentrelessFluxVoidAndE8Group4D.fluxSum_eq_zero_of_center_eq_bot
#print axioms Aperanton.CentrelessFluxVoidAndE8Group4D.swapDefect4D_eq_neutral_of_center_eq_bot
#print axioms Aperanton.CentrelessFluxVoidAndE8Group4D.e8_fluxSum_eq_zero
#print axioms Aperanton.CentrelessFluxVoidAndE8Group4D.e8_swapDefect4D_eq_neutral
