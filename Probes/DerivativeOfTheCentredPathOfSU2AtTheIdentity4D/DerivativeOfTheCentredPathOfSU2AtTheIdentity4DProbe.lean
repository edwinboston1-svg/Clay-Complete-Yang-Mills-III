/-
  Known answers of the module DerivativeOfTheCentredPathOfSU2AtTheIdentity4D.
  KA1: at the unit field the mean of the 192 centred paths is the unit plus the linear centred
       reading, with the remainder zero.
  KA2: the product rule at the unit left factor.
  KA3: with the unit map in the place of the block centres the action of a coarse link is the
       sum over its 192 stapled paths.
  KA4: the deviation of the block centre is at most four times the bound of the deviations.
  KA5: the mean of a constant over the 384 transports of a cell is the constant.
-/
import Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.CovariantStapledHessianWeld4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D

namespace Aperanton.DerivativeOfTheCentredPathProbe

variable {Nc Nf : Fin 4 → ℕ}

/-- KA1. -/
theorem ka1 (ℓ : Link4D Nc) :
    frobNorm (centredPathMean (fun _ : Link4D Nf ↦ (1 : SU2Group)) ℓ - 1
      - centredLin (dev su2FundRep (fun _ : Link4D Nf ↦ (1 : SU2Group))) ℓ) ≤ 0 := by
  have h0 : ∀ e : Link4D Nf,
      frobNorm (dev su2FundRep (fun _ : Link4D Nf ↦ (1 : SU2Group)) e) ≤ 0 := by
    intro e
    simp [dev, su2FundRep.ρ_one]
  have h := centredPathMean_lin (le_refl (0 : ℝ)) h0 ℓ
  simpa using h

/-- KA2. -/
theorem ka2 {d : ℕ} (v a b : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (1 * v - 1 - (a + b))
      ≤ frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1 - a) + frobNorm (v - 1 - b)
        + frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) * frobNorm b :=
  lin_mul_le (one_mem _) v a b

/-- KA3. -/
theorem ka3 {G : Type*} [Group G] (s : G → ℝ) (hs : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a U ℓ (1 * v * (1 : G)⁻¹)
      = (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s (((1 : G)⁻¹ * stapledPathHolonomy U ℓ η σ * 1)⁻¹ * v) :=
  stapledLinkAct_centred s hs a U (fun _ ↦ 1) ℓ v

/-- KA4. -/
theorem ka4 {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (y : Site4D Nc) :
    frobNorm (su2FundRep.ρ (blockCentre U y) - 1) ≤ 4 * m :=
  (blockCentre_lin hm0 hm y).2

/-- KA5. -/
theorem ka5 {d : ℕ} (c : Matrix (Fin d) (Fin d) ℂ) :
    pathAvg Finset.univ 384 (fun _ _ ↦ c) = c :=
  pathAvg_const _ card_ends (by norm_num) c

end Aperanton.DerivativeOfTheCentredPathProbe

#print axioms Aperanton.DerivativeOfTheCentredPathProbe.ka1
#print axioms Aperanton.DerivativeOfTheCentredPathProbe.ka2
#print axioms Aperanton.DerivativeOfTheCentredPathProbe.ka3
#print axioms Aperanton.DerivativeOfTheCentredPathProbe.ka4
#print axioms Aperanton.DerivativeOfTheCentredPathProbe.ka5
