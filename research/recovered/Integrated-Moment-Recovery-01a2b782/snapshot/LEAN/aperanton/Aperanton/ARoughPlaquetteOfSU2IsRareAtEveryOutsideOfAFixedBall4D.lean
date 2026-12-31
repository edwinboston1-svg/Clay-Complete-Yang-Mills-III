/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D
import Aperanton.AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D
import Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
/-!
# A rough plaquette of SU(2) is rare at every outside of a fixed ball

Namespace `Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D`.

## What it binds

`exists_chance_le_of_canSave`, `CanSave`, `exists_level_of_growth` (the module
`AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D`): the chance of an event at every outside
from a saving of its fields on `ℤ⁴`; `exists_filling_of_box` (root 2911): a field of unit
quaternions is refilled in a box at the cost `C min (D, D ^ (4/5))` of its shell; `quat`, the
unit quaternion of an element of SU(2); `wilsonBoltzmann4D`, `charPlaq`, `su2FundRep`: Wilson's
weight `exp (β ∑ Re tr U_p)`.

## What it proves

1. `charPlaq_eq_two_sub`, `norm_quat_fieldPlaq`, `boxSum_charPlaq_sub`: for SU(2)
   `2 - Re tr U_p = ‖q_p - 1‖ ^ 2`, so the sum of the traces over a box falls by what the sum of the
   squares of the defects of the quaternions rises.
2. `exists_canSave_of_filling`: EVERY FIELD WITH A ROUGH PLAQUETTE CAN SAVE. For every `r > 0` there
   is a radius `R` such that every field of SU(2) on `ℤ⁴` with `‖q_p - 1‖ ≥ r` at the origin can be
   changed inside a box of half side at most `R` so that its energy falls by `r ^ 2 / 2`.
3. `su2_rough_chance_le`: A ROUGH PLAQUETTE OF SU(2) IS RARE AT EVERY OUTSIDE OF A FIXED BALL. For
   every `δ > 0` there are `R` and `C`, functions of `δ` alone, such that on every torus with sides
   above `2 R`, for every plaquette, every set of free links that holds the ball of radius `R` round
   it, EVERY VALUE of the other links, every coupling `β ≥ 0` and every positive continuous factor
   that moves by at most `exp b` over the ball: `2 - Re tr U_p ≥ δ` has a chance of at most
   `C exp (b - β δ / 4)` under Wilson's weight times the factor.

## The proof

Suppose a field with a rough plaquette can save less than `r ^ 2 / 2` in every box of half side
`8 ^ i`. The refilling of the box of half side `8 ^ (i + 1)` then shows that the energy `a i` of the
box of half side `8 ^ i`, less `r ^ 2 / 2`, is at most `C D` and at most `C D ^ (4/5)`, `D` its gap
to the next one. The first bound makes the energy grow by a fixed factor from box to box, the second
one by any factor as soon as it is large; the energy of a box is at most `1944 · 4096 ^ i`, and at
a length that reads `C` and `r` alone the two contradict each other.

## The row

Roots 448 and 859 bound the chance of rough plaquettes under Wilson's law of a whole torus, by
reflections; root 2860 gives the healing of a block step at every outside for a coarse field near
the unit. Here the links off a fixed ball are held at any value, also at one that no field with
small plaquettes extends, and the bound stands for the finest law itself, with no coarse field.

## The constants at the values the hypotheses force

`C₀` the number of the refilling. The radius is `R = 8 ^ n` with `n` about `13` times
`C₀ log (9 · 10 ^ 15 · C₀ ^ 5 / r ^ 2)` (`qm_const.cjs` in the working folder: `n = 799` for
`C₀ = 1`, `r = 1 / 10`). AGAINST THE QUANTITY IT STANDS BESIDE: the torus has to be larger than the
ball and `β δ / 4` larger than the logarithm of `C`, a number times `R ^ 4`. Both `R` and `C` are
fixed before the torus, `β` and the outside, and the schedule has tori and couplings that grow
without bound.

## The controls

`δ > 4`: the event is empty. `R` reads `δ`: outside a ball of a fixed radius a field of constant
small curvature forces plaquettes of its own size at the centre, so one radius for every `δ` is
false. The forged claim lets every link be held; the plaquette of the outside refutes it.

## The field it works towards

The statement F at the finest level (sections 3 and 8 of the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`),
the first step of the induction over the levels of a ladder of block steps, for the orders of the
annulus means (root 2371) in the second hypothesis of the end theorem of SU(2) (root 2908).

## The names it supplies

`exists_quat_eq`; `quat_inv`; `charPlaq_eq_two_sub`; `norm_mul_inv_inv_sub_one`;
`norm_quat_fieldPlaq`; `boxEnergy`; `boxSum_charPlaq_sub`; `boxEnergy_term_nonneg`;
`boxEnergy_mono`; `boxEnergy_le`; `sq_defect_le_boxEnergy`; `exists_canSave_of_filling`;
`sum_planes_eq`; `meshEnergy_eq`; `exists_filling_inner`; `su2_rough_chance_le`.

## The domain of the statements

SU(2) with Wilson's weight in its fundamental representation, times any positive continuous factor;
every torus of four dimensions with sides above `2 R`, every `β ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs (su2OfPair su2OfPair_val)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (coordinate coordinate_pair)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (pairDeficit pairDeficit_one_left)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat norm_sub_one_sq chi_entry)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (UnitField defect next defect_nonneg
  defect_le_two)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D renaming boxEnergy → meshEnergy,
  InnerLink → MeshInner
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (exists_filling_of_box)

/-! ## Section 1. The plaquettes of SU(2) as defects of a field of unit quaternions -/

section Quaternions

/-- Every unit quaternion is the quaternion of an element of SU(2). -/
theorem exists_quat_eq {q : ℍ} (hq : ‖q‖ = 1) : ∃ g : SU2Group, quat g = q := by
  have h : Complex.normSq ⟨q.re, -q.imK⟩ + Complex.normSq ⟨q.imJ, -q.imI⟩ = 1 := by
    have h1 := Quaternion.normSq_eq_norm_mul_self q
    rw [hq, mul_one, Quaternion.normSq_def'] at h1
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination h1
  obtain ⟨h0, h1, h2⟩ := coordinate_pair ⟨q.re, -q.imK⟩ ⟨q.imJ, -q.imI⟩ h
  refine ⟨su2OfPair ⟨q.re, -q.imK⟩ ⟨q.imJ, -q.imI⟩ h, ?_⟩
  apply Quaternion.ext
  · change charPlaq SU2Group su2FundRep (su2OfPair ⟨q.re, -q.imK⟩ ⟨q.imJ, -q.imI⟩ h) / 2 = q.re
    rw [chi_entry, su2OfPair_val]
    change 2 * q.re / 2 = q.re
    ring
  · change -(coordinate 0 (su2OfPair ⟨q.re, -q.imK⟩ ⟨q.imJ, -q.imI⟩ h) / 2) = q.imI
    rw [h0]
    change -(2 * -q.imI / 2) = q.imI
    ring
  · change -(coordinate 1 (su2OfPair ⟨q.re, -q.imK⟩ ⟨q.imJ, -q.imI⟩ h) / 2) = q.imJ
    rw [h1]
    change -(-2 * q.imJ / 2) = q.imJ
    ring
  · change -(coordinate 2 (su2OfPair ⟨q.re, -q.imK⟩ ⟨q.imJ, -q.imI⟩ h) / 2) = q.imK
    rw [h2]
    change -(2 * -q.imK / 2) = q.imK
    ring

theorem quat_inv (g : SU2Group) : quat g⁻¹ = (quat g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← quat_mul, inv_mul_cancel, quat_one]

/-- The trace of an element of SU(2) by the distance of its quaternion from one. -/
theorem charPlaq_eq_two_sub (g : SU2Group) :
    charPlaq SU2Group su2FundRep g = 2 - ‖quat g - 1‖ ^ 2 := by
  rw [norm_sub_one_sq, pairDeficit_one_left]
  push_cast
  ring

/-- The distance from one of a product with two inverse factors of norm one. -/
theorem norm_mul_inv_inv_sub_one {p r t : ℍ} (hr : ‖r‖ = 1) (ht : ‖t‖ = 1) :
    ‖p * r⁻¹ * t⁻¹ - 1‖ = ‖p - t * r‖ := by
  have hr0 : r ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hr
    exact zero_ne_one hr
  have ht0 : t ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at ht
    exact zero_ne_one ht
  have e : p - t * r = (p * r⁻¹ * t⁻¹ - 1) * (t * r) := by
    rw [sub_mul, one_mul, mul_assoc (p * r⁻¹), inv_mul_cancel_left₀ ht0, mul_assoc p,
      inv_mul_cancel₀ hr0, mul_one]
  rw [e, norm_mul, norm_mul, hr, ht, mul_one, mul_one]

/-- **THE PLAQUETTE OF A FIELD OF SU(2) IS THE DEFECT OF ITS FIELD OF QUATERNIONS.** -/
theorem norm_quat_fieldPlaq (b : (Fin 4 → ℤ) → Fin 4 → SU2Group) (x : Fin 4 → ℤ) (μ ν : Fin 4) :
    ‖quat (fieldPlaq b x μ ν) - 1‖ = defect (fun y i ↦ quat (b y i)) x μ ν := by
  unfold fieldPlaq defect next
  rw [quat_mul, quat_mul, quat_mul, quat_inv, quat_inv]
  exact norm_mul_inv_inv_sub_one (norm_quat _) (norm_quat _)

/-- **THE ENERGY OF THE BOX `[-R, R]^4`**: the sum of the squares of the defects of its
    plaquettes. -/
def boxEnergy (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (R : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R,
    ∑ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      if x pl.1.1 < R ∧ x pl.1.2 < R then defect b x pl.1.1 pl.1.2 ^ 2 else 0

/-- The sum of the traces over the box falls by what the energy rises. -/
theorem boxSum_charPlaq_sub (u b : (Fin 4 → ℤ) → Fin 4 → SU2Group) (R : ℕ) :
    boxSum (charPlaq SU2Group su2FundRep) u R - boxSum (charPlaq SU2Group su2FundRep) b R =
      boxEnergy (fun y i ↦ quat (b y i)) R - boxEnergy (fun y i ↦ quat (u y i)) R := by
  unfold boxSum boxEnergy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pl _ ↦ ?_
  split_ifs with h
  · rw [charPlaq_eq_two_sub, charPlaq_eq_two_sub, norm_quat_fieldPlaq, norm_quat_fieldPlaq]
    ring
  · ring

theorem boxEnergy_term_nonneg (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (R : ℕ) (x : Fin 4 → ℤ)
    (pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    0 ≤ if x pl.1.1 < R ∧ x pl.1.2 < R then defect b x pl.1.1 pl.1.2 ^ 2 else 0 := by
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The energy grows with the box. -/
theorem boxEnergy_mono (b : (Fin 4 → ℤ) → Fin 4 → ℍ) {R R' : ℕ} (hR : R ≤ R') :
    boxEnergy b R ≤ boxEnergy b R' := by
  have hR' : (R : ℤ) ≤ R' := by exact_mod_cast hR
  unfold boxEnergy
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun pl _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦
      Finset.sum_nonneg fun pl _ ↦ boxEnergy_term_nonneg b R' x pl)
  · split_ifs with h h' h'
    · exact le_rfl
    · exact absurd ⟨lt_of_lt_of_le h.1 hR', lt_of_lt_of_le h.2 hR'⟩ h'
    · exact sq_nonneg _
    · exact le_rfl
  · refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    exact Finset.mem_Icc.mpr ⟨by linarith [h.1], h.2.trans hR'⟩

/-- The energy of a box is at most a number times the fourth power of its side. -/
theorem boxEnergy_le {b : (Fin 4 → ℤ) → Fin 4 → ℍ} (hb : UnitField b) {R : ℕ} (hR : 1 ≤ R) :
    boxEnergy b R ≤ 1944 * (R : ℝ) ^ 4 := by
  have h1 : ∀ x ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(R : ℤ)) R,
      (∑ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        if x pl.1.1 < R ∧ x pl.1.2 < R then defect b x pl.1.1 pl.1.2 ^ 2 else 0) ≤ 24 := by
    intro x _
    refine (Finset.sum_le_card_nsmul _ _ (4 : ℝ) fun pl _ ↦ ?_).trans (le_of_eq ?_)
    · split_ifs
      · have h2 := defect_le_two hb x pl.1.1 pl.1.2
        have h3 := defect_nonneg b x pl.1.1 pl.1.2
        nlinarith
      · norm_num
    · rw [Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
      norm_num
  refine (Finset.sum_le_card_nsmul _ _ (24 : ℝ) h1).trans ?_
  have h4 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, h4, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h5 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h6 : (2 * (R : ℝ) + 1) ^ 4 ≤ (3 * (R : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h7 : (3 * (R : ℝ)) ^ 4 = 81 * (R : ℝ) ^ 4 := by ring
  push_cast
  linarith

/-- The energy of the unit box holds each plaquette at the origin. -/
theorem sq_defect_le_boxEnergy (b : (Fin 4 → ℤ) → Fin 4 → ℍ)
    (pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    defect b 0 pl.1.1 pl.1.2 ^ 2 ≤ boxEnergy b 1 := by
  unfold boxEnergy
  have h0 : (0 : Fin 4 → ℤ) ∈
      Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) :=
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨by simp, by simp⟩
  refine le_trans ?_ (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun pl _ ↦
    boxEnergy_term_nonneg b 1 x pl) h0)
  refine le_trans ?_ (Finset.single_le_sum (fun pl _ ↦ boxEnergy_term_nonneg b 1 0 pl)
    (Finset.mem_univ pl))
  simp

end Quaternions

/-! ## Section 2. Every field with a rough plaquette can save -/

section Saving

/-- **(2) `exists_canSave_of_filling`.** If the energy of every box can be cut off at a cost
    `C min (D, D ^ (4/5))`, `D` the energy between the box and the one eight times as large, then
    for every `r > 0` there is a radius `R` such that every field of SU(2) with
    `|U_p - 1| ≥ r` at a plaquette can save `r ^ 2 / 2` in a box of half side at most `R` round
    it. -/
theorem exists_canSave_of_filling {C : ℝ} (hC : 0 < C)
    (hfill : ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ), UnitField b →
      ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
        (∀ x μ, ¬ InnerOf (2 ^ (k + 3)) x μ → u x μ = b x μ) ∧
          boxEnergy u (2 ^ (k + 3)) ≤ boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) +
            C * min (boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k))
              ((boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k)) ^ (4 / 5 : ℝ)))
    {r : ℝ} (hr : 0 < r) :
    ∃ R : ℕ, CanSave (charPlaq SU2Group su2FundRep) {g : SU2Group | r ≤ ‖quat g - 1‖}
      (r ^ 2 / 2) R := by
  classical
  obtain ⟨n, hn⟩ := exists_level_of_growth (C := C) (K := 1944) (B := 4096) (η := r ^ 2 / 2) hC
    (by norm_num) (by positivity)
  refine ⟨8 ^ n, fun b pl hp ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin 4 → ℤ) → Fin 4 → ℍ, q = fun y i ↦ quat (b y i) := ⟨_, rfl⟩
  have hqu : UnitField q := fun y i ↦ by
    rw [hq]
    exact norm_quat _
  have hp' : r ≤ defect q 0 pl.1.1 pl.1.2 := by
    rw [hq, ← norm_quat_fieldPlaq]
    exact hp
  obtain ⟨i, hi, hno⟩ := hn (fun i ↦ boxEnergy q (8 ^ i) - r ^ 2 / 2)
    (by
      have h1 := sq_defect_le_boxEnergy q pl
      have h2 : r ^ 2 ≤ defect q 0 pl.1.1 pl.1.2 ^ 2 := pow_le_pow_left₀ hr.le hp' 2
      rw [pow_zero]
      linarith)
    (fun i _ ↦ by
      have h1 := boxEnergy_le hqu (Nat.one_le_pow i 8 (by norm_num))
      have h2 : (((8 ^ i : ℕ) : ℝ)) ^ 4 = 4096 ^ i := by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h2] at h1
      have h3 := sq_nonneg r
      linarith)
  have e1 : (2 : ℕ) ^ (3 * i) = 8 ^ i := by
    rw [pow_mul]
    norm_num
  have e2 : (2 : ℕ) ^ (3 * i + 3) = 8 ^ (i + 1) := by
    rw [pow_add, pow_mul, pow_succ 8 i]
    norm_num
  obtain ⟨u, huu, huo, hue⟩ := hfill q (3 * i) hqu
  rw [e1, e2] at hue
  rw [e2] at huo
  obtain ⟨D, hD⟩ : ∃ D, D = boxEnergy q (8 ^ (i + 1)) - boxEnergy q (8 ^ i) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    have h1 := boxEnergy_mono q (Nat.pow_le_pow_right (by norm_num : 0 < 8) (Nat.le_succ i))
    rw [hD]
    exact sub_nonneg.mpr h1
  rw [← hD] at hue
  have hcost : C * min D (D ^ (4 / 5 : ℝ)) < boxEnergy q (8 ^ i) - r ^ 2 / 2 := by
    have eD : boxEnergy q (8 ^ (i + 1)) - r ^ 2 / 2 - (boxEnergy q (8 ^ i) - r ^ 2 / 2) = D := by
      rw [hD]
      ring
    rw [eD] at hno
    by_contra hcon
    refine hno ⟨(not_lt.mp hcon).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le), ?_⟩
    have h1 := (not_lt.mp hcon).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    have h2 : (C * D ^ (4 / 5 : ℝ)) ^ 5 = C ^ 5 * D ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (D ^ (4 / 5 : ℝ)) 5, ← Real.rpow_mul hD0]
      norm_num
    rw [← h2]
    exact (Odd.strictMono_pow (by decide : Odd 5)).monotone h1
  -- the new field, read in the group
  have hch : ∀ y μ, ∃ g : SU2Group, quat g = u y μ := fun y μ ↦ exists_quat_eq (huu y μ)
  choose w hw using hch
  refine ⟨8 ^ (i + 1), Nat.pow_le_pow_right (by norm_num) hi,
    fun y μ ↦ if InnerOf (8 ^ (i + 1)) y μ then w y μ else b y μ, fun y μ h ↦ ?_, ?_⟩
  · exact ite_eq_right h
  · have h1 := boxSum_charPlaq_sub (fun y μ ↦ if InnerOf (8 ^ (i + 1)) y μ then w y μ else b y μ) b
      (8 ^ (i + 1))
    have h2 : (fun (y : Fin 4 → ℤ) (μ : Fin 4) ↦
        quat (if InnerOf (8 ^ (i + 1)) y μ then w y μ else b y μ)) = u := by
      funext y μ
      by_cases h : InnerOf (8 ^ (i + 1)) y μ
      · rw [ite_eq_left h, hw]
      · rw [ite_eq_right h, huo y μ h, hq]
    rw [h2, ← hq] at h1
    linarith

end Saving

/-! ## Section 3. The chance of a rough plaquette of SU(2) at every outside -/

section Chance

/-- A sum over the ordered pairs of axes in two ways of writing it. -/
theorem sum_planes_eq (A : Fin 4 → Fin 4 → Prop) [∀ μ ν, Decidable (A μ ν)]
    (f : Fin 4 → Fin 4 → ℝ) :
    ∑ μ, ∑ ν, (if μ < ν ∧ A μ ν then f μ ν else 0) =
      ∑ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        if A pl.1.1 pl.1.2 then f pl.1.1 pl.1.2 else 0 := by
  have h1 : ∑ pq ∈ Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2),
        (if A pq.1 pq.2 then f pq.1 pq.2 else 0) =
      ∑ pl : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        if A pl.1.1 pl.1.2 then f pl.1.1 pl.1.2 else 0 :=
    Finset.sum_subtype (p := fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2)
      (Finset.univ.filter fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2)
      (fun pq ↦ ⟨fun h ↦ (Finset.mem_filter.1 h).2,
        fun h ↦ Finset.mem_filter.2 ⟨Finset.mem_univ pq, h⟩⟩)
      fun pq : Fin 4 × Fin 4 ↦ if A pq.1 pq.2 then f pq.1 pq.2 else 0
  rw [← h1, Finset.sum_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  by_cases h : pq.1 < pq.2
  · simp [h]
  · simp [h]

/-- The energy of the box as the mesh theorem writes it. -/
theorem meshEnergy_eq (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (R : ℕ) :
    meshEnergy b R = boxEnergy b R :=
  Finset.sum_congr rfl fun x _ ↦
    sum_planes_eq (fun μ ν ↦ x μ < R ∧ x ν < R) fun μ ν ↦ defect b x μ ν ^ 2

/-- The filling of a box at the cost of its shell, for the energy and the inner links of this
    module. -/
theorem exists_filling_inner :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : (Fin 4 → ℤ) → Fin 4 → ℍ) (k : ℕ), UnitField b →
      ∃ u : (Fin 4 → ℤ) → Fin 4 → ℍ, UnitField u ∧
        (∀ x μ, ¬ InnerOf (2 ^ (k + 3)) x μ → u x μ = b x μ) ∧
          boxEnergy u (2 ^ (k + 3)) ≤ boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k) +
            C * min (boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k))
              ((boxEnergy b (2 ^ (k + 3)) - boxEnergy b (2 ^ k)) ^ (4 / 5 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_filling_of_box
  refine ⟨C, hC, fun b k hb ↦ ?_⟩
  obtain ⟨u, h1, h2, h3⟩ := h b k hb
  simp only [meshEnergy_eq] at h3
  exact ⟨u, h1, h2, h3⟩

/-- **(3) `su2_rough_chance_le`.** A ROUGH PLAQUETTE OF SU(2) IS RARE AT EVERY OUTSIDE OF A FIXED
    BALL. For every `δ > 0` there are a radius `R` and a number `C`, functions of `δ` alone, such
    that for every torus with sides above `2 R`, every plaquette `p`, every set `T` of links that
    holds the ball of radius `R` round `p`, EVERY VALUE of the links off `T`, every coupling
    `β ≥ 0` and every continuous positive factor `h` that moves by at most `exp b` when the links
    of the ball are changed: the mean over the links of `T`, under Wilson's weight times `h`, of
    the event `2 - Re tr U_p ≥ δ` is at most `C exp (b - β δ / 4)`. -/
theorem su2_rough_chance_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T]
      (h : (Link4D Nf → SU2Group) → ℝ) (β b : ℝ) (Vc : Link4D Nc → SU2Group)
      (U : Link4D Nf → SU2Group),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → Continuous h → (∀ U', 0 < h U') →
      0 ≤ β → (∀ U₁ U₂ : Link4D Nf → SU2Group, (∀ e, ¬ BallLink p.1 R e → U₁ e = U₂ e) →
        h U₁ ≤ Real.exp b * h U₂) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U' * h U') T
        (fun U' ↦ {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g}.indicator
          (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) Vc U ≤
          C * Real.exp (b - β * (δ / 4)) := by
  obtain ⟨C₀, hC₀, hfill⟩ := exists_filling_inner
  obtain ⟨R, hR⟩ := exists_canSave_of_filling hC₀ hfill (Real.sqrt_pos.mpr hδ)
  have hE : {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g} =
      {g : SU2Group | Real.sqrt δ ≤ ‖quat g - 1‖} := by
    ext g
    change δ ≤ 2 - charPlaq SU2Group su2FundRep g ↔ Real.sqrt δ ≤ ‖quat g - 1‖
    rw [charPlaq_eq_two_sub, sub_sub_cancel, Real.sqrt_le_left (norm_nonneg _)]
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  have hEm : MeasurableSet {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g} :=
    (isClosed_le continuous_const (continuous_const.sub hs)).measurableSet
  rw [← hE] at hR
  obtain ⟨C, hC, hall⟩ := exists_chance_le_of_canSave hs hEm
    (by rw [Real.sq_sqrt hδ.le]; positivity) hR
  refine ⟨R, C, hC, ?_⟩
  intro Nf Nc _ _ p T _ h β b Vc U hN hT hh hpos hβ hb
  refine (hall Nf Nc p T h β b Vc U hN hT hh hpos hβ hb).trans (le_of_eq ?_)
  rw [Real.sq_sqrt hδ.le]
  congr 2
  ring

end Chance

end

end Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
