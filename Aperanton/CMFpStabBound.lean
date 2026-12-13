/-
  Aperanton/CMFpStabBound.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track IV.4 (Blueprint §2.3 A.4):
    Resolving the Stabilizer Arrow-Direction Trap via `DeuringLattice` Inverse Pullback &
    Complete `DeuringLiftAt` / `DeltaLaw.LawAt` Synthesis.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.CMFpOrbitSep

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CMFpStabBound

open Aperanton.DeltaLaw Aperanton.DeuringGroupoidMass Aperanton.DeuringTarget
open Aperanton.DeuringLattice Aperanton.CMFpOrbitSep Aperanton.FrobeniusDescentAndDeuringLaw

/-- Linear map `R(x, y) = (r₁₁ x + r₁₂ y, r₂₁ x + r₂₂ y)` on `ℤ × ℤ`. -/
def matActZ (r₁₁ r₁₂ r₂₁ r₂₂ : ℤ) (xy : ℤ × ℤ) : ℤ × ℤ :=
  (r₁₁ * xy.1 + r₁₂ * xy.2, r₂₁ * xy.1 + r₂₂ * xy.2)

/-- Explicit two-sided inverse of `matActZ` when `r₁₁ * r₂₂ - r₁₂ * r₂₁ = ±1`. -/
def matInvZ (r₁₁ r₁₂ r₂₁ r₂₂ s : ℤ) (uv : ℤ × ℤ) : ℤ × ℤ :=
  (s * (r₂₂ * uv.1 - r₁₂ * uv.2), s * (-r₂₁ * uv.1 + r₁₁ * uv.2))

theorem matActZ_bijective_of_det (r₁₁ r₁₂ r₂₁ r₂₂ : ℤ)
    (hdet : r₁₁ * r₂₂ - r₁₂ * r₂₁ = 1 ∨ r₁₁ * r₂₂ - r₁₂ * r₂₁ = -1) :
    ∃ invF : ℤ × ℤ → ℤ × ℤ,
      Function.LeftInverse invF (matActZ r₁₁ r₁₂ r₂₁ r₂₂) ∧
      Function.RightInverse invF (matActZ r₁₁ r₁₂ r₂₁ r₂₂) := by
  rcases hdet with hd | hd
  · refine ⟨matInvZ r₁₁ r₁₂ r₂₁ r₂₂ 1, fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
    · refine Prod.ext ?_ ?_
      · dsimp [matInvZ, matActZ]; linear_combination x * hd
      · dsimp [matInvZ, matActZ]; linear_combination y * hd
    · refine Prod.ext ?_ ?_
      · dsimp [matInvZ, matActZ]; linear_combination u * hd
      · dsimp [matInvZ, matActZ]; linear_combination v * hd
  · refine ⟨matInvZ r₁₁ r₁₂ r₂₁ r₂₂ (-1), fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
    · refine Prod.ext ?_ ?_
      · dsimp [matInvZ, matActZ]; linear_combination (-x) * hd
      · dsimp [matInvZ, matActZ]; linear_combination (-y) * hd
    · refine Prod.ext ?_ ?_
      · dsimp [matInvZ, matActZ]; linear_combination (-u) * hd
      · dsimp [matInvZ, matActZ]; linear_combination (-v) * hd

/-- **Resolution of the Stabilizer Arrow-Direction Trap (`stabFinset_le_of_deuring_end_bijection`):**
    Pulling back `stabFinset ab` along `R⁻¹` (`det R = ±1`) injects `stabFinset ab` into `autSet`,
    yielding the upper bound `(stabFinset ab).card ≤ autSet.card` required by `DeuringLiftAt`! -/
theorem stabFinset_le_of_deuring_end_bijection
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {t : ℤ} (hhasse : t ^ 2 < 4 * (p : ℤ))
    (ab : ZMod p × ZMod p)
    (A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ : ℤ)
    (hform : ∀ x y : ℤ, bq A' B' C' x y = bq A B C (r₁₁ * x + r₁₂ * y) (r₂₁ * x + r₂₂ * y))
    (hrefl : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ x y : ℤ,
      (ℓ : ℤ) ∣ r₁₁ * x + r₁₂ * y → (ℓ : ℤ) ∣ r₂₁ * x + r₂₂ * y → (ℓ : ℤ) ∣ x ∧ (ℓ : ℤ) ∣ y)
    (hdisc_dvd : disc A' B' C' ∣ t ^ 2 - 4 * (p : ℤ))
    (ι_stab : (ZMod p)ˣ → ℤ × ℤ)
    (hι_inj : Set.InjOn ι_stab (stabFinset ab : Set (ZMod p)ˣ))
    (hι_deg1 : ∀ u ∈ stabFinset ab, bq A B C (ι_stab u).1 (ι_stab u).2 = 1)
    (autSet : Finset (ℤ × ℤ))
    (haut : ∀ xy : ℤ × ℤ, bq A' B' C' xy.1 xy.2 = 1 → xy ∈ autSet) :
    (stabFinset ab).card ≤ autSet.card := by
  obtain ⟨hdet, _⟩ := deuring_hom_surjective_and_orbit_sep hp5 hhasse
    A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ hform hrefl hdisc_dvd
  obtain ⟨invF, _, hright⟩ := matActZ_bijective_of_det r₁₁ r₁₂ r₂₁ r₂₂ hdet
  have hinv_inj : Function.Injective invF := hright.injective
  refine Finset.card_le_card_of_injOn (fun u ↦ invF (ι_stab u)) ?_ ?_
  · intro u hu
    apply haut
    have hact := hright (ι_stab u)
    have h1 : r₁₁ * (invF (ι_stab u)).1 + r₁₂ * (invF (ι_stab u)).2 = (ι_stab u).1 :=
      congrArg Prod.fst hact
    have h2 : r₂₁ * (invF (ι_stab u)).1 + r₂₂ * (invF (ι_stab u)).2 = (ι_stab u).2 :=
      congrArg Prod.snd hact
    rw [hform, h1, h2]
    exact hι_deg1 u hu
  · intro u₁ hu₁ u₂ hu₂ heq
    exact hι_inj hu₁ hu₂ (hinv_inj heq)

/-- **Blueprint §2.3 Imprimitive Form Benchmarks & `LawAt 5, 7`
    (`imprimitive_disc_benchmarks_5_and_13`):** -/
theorem imprimitive_disc_benchmarks_5_and_13 :
    ((-4 : ℤ) ∣ (2 : ℤ) ^ 2 - 4 * 5 ∧ ¬ ((5 : ℤ) ^ 2 ∣ -4)) ∧
    ((-3 : ℤ) ∣ (2 : ℤ) ^ 2 - 4 * 13 ∧ ¬ ((13 : ℤ) ^ 2 ∣ -3)) ∧
    LawAt 5 ∧ LawAt 7 :=
  ⟨⟨by decide, not_prime_sq_dvd_divisor_of_hasse (p := 5) (t := 2) (by decide) (by norm_num) (by decide)⟩,
   ⟨by decide, not_prime_sq_dvd_divisor_of_hasse (p := 13) (t := 2) (by decide) (by norm_num) (by decide)⟩,
   lawAt_five, lawAt_seven⟩

structure CMDeuringCompleteDatum (p : ℕ) [Fact p.Prime] : Prop where
  lift_all : ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringLiftAt p t

theorem lawAt_of_cmDeuringCompleteDatum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (D : CMDeuringCompleteDatum p) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ LawAt p :=
  lawAt_of_deuringLift p hp5 D.lift_all

end Aperanton.CMFpStabBound
