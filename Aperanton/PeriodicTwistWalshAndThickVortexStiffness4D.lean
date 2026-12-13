/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxCompanionSpecs4D
import Aperanton.UnboundedColdCouplings4D

/-!
# The twist ratios of a periodic box and its flux sum are one quantity, and what the kernel's
  consumer needs of them (`Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D`)

The plan: iii_bolstered_clay_completion_master_plan.md, Task 1 (Wall II, the flux half), executed
on the operator's order of 2026-11-25.  Its ledger:
STDLIB/build/aperanton/readlog_2026-11-22/sieve/EXECUTION_LEDGER_MASTER_PLAN.md.

For every compact group `G`, every continuous plaquette function `s`, every coupling, every
periodic lattice and every finite commutative group `A` of twists `τ` with `τ 0 = 1`:

PTWV1  `sector_zero_eq_avg`, `walsh_hadamard_vacuum_sector_weight_eq`: the sector of the trivial
       character is the mean of the twisted partition functions; divided by the partition
       function it is `(card A)⁻¹ (1 + Σ_{a ≠ 0} Z_a / Z)` (the plan's item 1).
PTWV2  `fluxSum_le_of_twistRatio_ge`: if every twist ratio is at least `1 - y`, the kernel's
       `fluxSum` is at most `y / (1 - y)`.
       `twistRatio_ge_of_fluxSum_le`: conversely, where no twist raises the partition function,
       `fluxSum ≤ η` gives every twist ratio at least `1 - card A · η / (1 + η)`.
       `fluxSum_tendsto_zero_of_twistRatio_tendsto_one`: along the half boxes, twist ratios that
       tend to one give a flux sum that tends to zero (the plan's item 2, with no hypothesis on
       the defect).
PTWV3  `swapDefect4D_le_of_neutralCold_of_twistRatio_ge`: the kernel's consumer
       `ColdBoxCompanionSpecs4D.swapDefect4D_le_of_neutralCold_of_fluxSum_le` in the coin of the
       twist ratios: the neutral sector cold at `ε` and every twist ratio at least `1 - y` give
       a swap defect of at most `ε - 2 log (1 - y)`.
PTWV4  `three_fifths_lt_weight_zero_of_defect_le_half`: a defect of at most `1/2` forces the
       weight of the trivial sector above `3/5`.  The plan's item 4 asked `w₀ > 1/2`, which the
       consumer cannot use; this is why PTWV3 is stated with `y`.
PTWV5  `su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge`,
       `su2_unboundedCold_of_neutralCold_and_twistRatio`: SU(2) with its eight twists, and the
       form of `(UNB)` in these two inputs.

## What this file does not prove

* It does not prove that the twist ratios of Wilson's SU(2) measure tend to one in the side at
  any coupling (the plan's item 3, the statement (H1) of the ledger).  Every theorem here that
  concludes a bound on the swap defect takes the two inputs as hypotheses by name:
  `hB` (the sector of the trivial character cold) and `hrat` (the twist ratios).
* `(UNB)` is not proved.  The four-dimensional mass gap is not proved.
-/

open Filter Topology MeasureTheory Matrix

namespace Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D

noncomputable section

section Kernel

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-! ## PTWV1. The sector of the trivial character is the mean of the twisted partition functions -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **PTWV1**: the sector of the trivial character is the mean over the twists of the twisted
partition functions. -/
theorem sector_zero_eq_avg (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) :
    sector G s β N τ 0 = (Fintype.card A : ℝ)⁻¹ * ∑ a : A, Zt G s β N (τ a) := by
  unfold sector
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [AddChar.zero_apply, Complex.one_re, one_mul]

open Classical in
/-- **PTWV1, the Walsh–Hadamard form (the plan's item 1)**: the weight of the trivial sector is
`(card A)⁻¹ (1 + Σ_{a ≠ 0} Z_a / Z)`. -/
theorem walsh_hadamard_vacuum_sector_weight_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    sector G s β N τ 0 / wilsonPartition4D G s β N =
      (Fintype.card A : ℝ)⁻¹ *
        (1 + ∑ a ∈ (Finset.univ : Finset A).erase 0,
          Zt G s β N (τ a) / wilsonPartition4D G s β N) := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have h0 : Zt G s β N (τ 0) / wilsonPartition4D G s β N = 1 := by
    rw [hτ0, Zt_one, div_self hZ.ne']
  rw [sector_zero_eq_avg, mul_div_assoc, Finset.sum_div,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : A)), h0]

omit [T2Space G] [SecondCountableTopology G] in
/-- If every twisted partition function is at least `c`, so is the sector of the trivial
character. -/
theorem sector_zero_ge_of_Zt_ge {s : G → ℝ} (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) {c : ℝ} (hrat : ∀ a : A, c ≤ Zt G s β N (τ a)) :
    c ≤ sector G s β N τ 0 := by
  rw [sector_zero_eq_avg]
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card A : ℝ) * c ≤ ∑ a : A, Zt G s β N (τ a) := by
    have h := Finset.card_nsmul_le_sum (Finset.univ : Finset A)
      (fun a ↦ Zt G s β N (τ a)) c (fun a _ ↦ hrat a)
    rw [Finset.card_univ, nsmul_eq_mul] at h
    exact h
  calc c = (Fintype.card A : ℝ)⁻¹ * ((Fintype.card A : ℝ) * c) :=
        (inv_mul_cancel_left₀ hcard.ne' c).symm
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A, Zt G s β N (τ a) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)

/-! ## PTWV2. The twist ratios and the flux sum -/

/-- **PTWV2**: if every twist ratio is at least `1 - y` with `y < 1`, the flux sum is at most
`y / (1 - y)`. -/
theorem fluxSum_le_of_twistRatio_ge {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) {y : ℝ} (hy1 : y < 1)
    (hrat : ∀ a : A, (1 - y) * wilsonPartition4D G s β N ≤ Zt G s β N (τ a)) :
    fluxSum G s β N τ ≤ y / (1 - y) := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have h1y : 0 < 1 - y := by linarith
  have hs0 := sector_zero_ge_of_Zt_ge G β N τ hrat
  have hmul := wilsonPartition4D_eq_sector_mul G hs β N τ hτ0
  have hpos := one_add_fluxSum_pos G hs β N τ hτ0
  have h2 : (1 - y) * wilsonPartition4D G s β N * (1 + fluxSum G s β N τ) ≤
      wilsonPartition4D G s β N := by
    calc (1 - y) * wilsonPartition4D G s β N * (1 + fluxSum G s β N τ)
        ≤ sector G s β N τ 0 * (1 + fluxSum G s β N τ) :=
          mul_le_mul_of_nonneg_right hs0 hpos.le
      _ = wilsonPartition4D G s β N := hmul.symm
  have h3 : (1 - y) * (1 + fluxSum G s β N τ) ≤ 1 := by
    have h4 : wilsonPartition4D G s β N * ((1 - y) * (1 + fluxSum G s β N τ)) ≤
        wilsonPartition4D G s β N * 1 := by
      have e : wilsonPartition4D G s β N * ((1 - y) * (1 + fluxSum G s β N τ)) =
          (1 - y) * wilsonPartition4D G s β N * (1 + fluxSum G s β N τ) := by ring
      rw [e, mul_one]
      exact h2
    exact le_of_mul_le_mul_left h4 hZ
  rw [le_div_iff₀ h1y]
  nlinarith [h3]

/-- **PTWV2, the converse**: where no twist raises the partition function, a flux sum of at most
`η` gives every twist ratio at least `1 - card A · η / (1 + η)`. -/
theorem twistRatio_ge_of_fluxSum_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) {η : ℝ} (hη : 0 ≤ η)
    (hle : ∀ a : A, Zt G s β N (τ a) ≤ wilsonPartition4D G s β N)
    (hF : fluxSum G s β N τ ≤ η) (a : A) :
    (1 - (Fintype.card A : ℝ) * η / (1 + η)) * wilsonPartition4D G s β N ≤
      Zt G s β N (τ a) := by
  classical
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hcardpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have h1η : 0 < 1 + η := by linarith
  have hne : (1 + η) ≠ 0 := h1η.ne'
  have hs0pos := sector_zero_pos G hs β N τ
  have hmul := wilsonPartition4D_eq_sector_mul G hs β N τ hτ0
  have h1 : wilsonPartition4D G s β N ≤ sector G s β N τ 0 * (1 + η) := by
    calc wilsonPartition4D G s β N = sector G s β N τ 0 * (1 + fluxSum G s β N τ) := hmul
      _ ≤ sector G s β N τ 0 * (1 + η) :=
          mul_le_mul_of_nonneg_left (by linarith) hs0pos.le
  have h2 : (Fintype.card A : ℝ) * sector G s β N τ 0 = ∑ b : A, Zt G s β N (τ b) := by
    rw [sector_zero_eq_avg, ← mul_assoc, mul_inv_cancel₀ hcardpos.ne', one_mul]
  have h3 : ∑ b : A, Zt G s β N (τ b) ≤
      Zt G s β N (τ a) + ((Fintype.card A : ℝ) - 1) * wilsonPartition4D G s β N := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have h4 := Finset.sum_le_card_nsmul ((Finset.univ : Finset A).erase a)
      (fun b ↦ Zt G s β N (τ b)) (wilsonPartition4D G s β N) (fun b _ ↦ hle b)
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h4
    linarith
  have h5 : (Fintype.card A : ℝ) * wilsonPartition4D G s β N ≤
      (Zt G s β N (τ a) + ((Fintype.card A : ℝ) - 1) * wilsonPartition4D G s β N) * (1 + η) := by
    calc (Fintype.card A : ℝ) * wilsonPartition4D G s β N
        ≤ (Fintype.card A : ℝ) * (sector G s β N τ 0 * (1 + η)) :=
          mul_le_mul_of_nonneg_left h1 hcardpos.le
      _ = ((Fintype.card A : ℝ) * sector G s β N τ 0) * (1 + η) := by ring
      _ = (∑ b : A, Zt G s β N (τ b)) * (1 + η) := by rw [h2]
      _ ≤ (Zt G s β N (τ a) + ((Fintype.card A : ℝ) - 1) * wilsonPartition4D G s β N) *
            (1 + η) := mul_le_mul_of_nonneg_right h3 h1η.le
  have e1 : (Fintype.card A : ℝ) * η / (1 + η) * (1 + η) = (Fintype.card A : ℝ) * η :=
    div_mul_cancel₀ _ hne
  have e : (1 - (Fintype.card A : ℝ) * η / (1 + η)) * wilsonPartition4D G s β N * (1 + η) =
      (1 + η - (Fintype.card A : ℝ) * η) * wilsonPartition4D G s β N := by
    have e2 : (1 - (Fintype.card A : ℝ) * η / (1 + η)) * wilsonPartition4D G s β N * (1 + η) =
        (1 * (1 + η) - (Fintype.card A : ℝ) * η / (1 + η) * (1 + η)) *
          wilsonPartition4D G s β N := by ring
    rw [e2, e1]
    ring
  have hgoal : (1 - (Fintype.card A : ℝ) * η / (1 + η)) * wilsonPartition4D G s β N * (1 + η) ≤
      Zt G s β N (τ a) * (1 + η) := by
    rw [e]
    nlinarith [h5]
  exact le_of_mul_le_mul_right hgoal h1η

/-- **PTWV2, the limit (the plan's item 2)**: along the half boxes, if every twist ratio tends to
one then the flux sum tends to zero. -/
theorem fluxSum_tendsto_zero_of_twistRatio_tendsto_one {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hlim : ∀ a : A, Tendsto (fun L : ℕ ↦ Zt G s β (boxHalf4D (L + 1)) (τ a) /
        wilsonPartition4D G s β (boxHalf4D (L + 1))) atTop (𝓝 1)) :
    Tendsto (fun L : ℕ ↦ fluxSum G s β (boxHalf4D (L + 1)) τ) atTop (𝓝 0) := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∀ L : ℕ, sector G s β (boxHalf4D (L + 1)) τ 0 /
      wilsonPartition4D G s β (boxHalf4D (L + 1)) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, Zt G s β (boxHalf4D (L + 1)) (τ a) /
        wilsonPartition4D G s β (boxHalf4D (L + 1)) := by
    intro L
    rw [sector_zero_eq_avg, mul_div_assoc, Finset.sum_div]
  have hsum : Tendsto (fun L : ℕ ↦ ∑ a : A, Zt G s β (boxHalf4D (L + 1)) (τ a) /
      wilsonPartition4D G s β (boxHalf4D (L + 1))) atTop (𝓝 (∑ _a : A, (1 : ℝ))) :=
    tendsto_finsetSum _ fun a _ ↦ hlim a
  have hw1 : Tendsto (fun L : ℕ ↦ sector G s β (boxHalf4D (L + 1)) τ 0 /
      wilsonPartition4D G s β (boxHalf4D (L + 1))) atTop (𝓝 1) := by
    have h := hsum.const_mul ((Fintype.card A : ℝ)⁻¹)
    have h1 : (Fintype.card A : ℝ)⁻¹ * ∑ _a : A, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard]
    rw [h1] at h
    exact h.congr fun L ↦ (hw L).symm
  have hF : ∀ L : ℕ, fluxSum G s β (boxHalf4D (L + 1)) τ =
      (sector G s β (boxHalf4D (L + 1)) τ 0 /
        wilsonPartition4D G s β (boxHalf4D (L + 1)))⁻¹ - 1 := by
    intro L
    have hs0 := sector_zero_pos G hs β (boxHalf4D (L + 1)) τ
    have hmul := wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D (L + 1)) τ hτ0
    have h1 : wilsonPartition4D G s β (boxHalf4D (L + 1)) /
        sector G s β (boxHalf4D (L + 1)) τ 0 =
        1 + fluxSum G s β (boxHalf4D (L + 1)) τ := by
      rw [hmul, mul_div_cancel_left₀ _ hs0.ne']
    rw [inv_div, h1]
    ring
  have hinv := (hw1.inv₀ one_ne_zero).sub_const 1
  rw [inv_one, sub_self] at hinv
  exact hinv.congr fun L ↦ (hF L).symm

/-! ## PTWV3. The kernel's consumer in the coin of the twist ratios -/

/-- **PTWV3**: the sector of the trivial character cold at `ε` and every twist ratio at least
`1 - y` give a swap defect of at most `ε - 2 log (1 - y)`. -/
theorem swapDefect4D_le_of_neutralCold_of_twistRatio_ge {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A) {ε y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hB : SectorCold (secH G R β L T.τ) (secF G R β L T.τ) 0 ε)
    (hrat : ∀ a : A, (1 - y) * wilsonPartition4D G (charPlaq G R) β (boxHalf4D L) ≤
      Zt G (charPlaq G R) β (boxHalf4D L) (T.τ a)) :
    swapDefect4D G (charPlaq G R) β L ≤ ε - 2 * Real.log (1 - y) := by
  have h1y : 0 < 1 - y := by linarith
  have hne : (1 - y) ≠ 0 := h1y.ne'
  have hη : 0 ≤ y / (1 - y) := div_nonneg hy0 h1y.le
  have hD := fluxSum_le_of_twistRatio_ge G (continuous_charPlaq G R) β (boxHalf4D L) T.τ T.hτ0
    hy1 hrat
  have h := swapDefect4D_le_of_neutralCold_of_fluxSum_le G R hβ L T hη hB hD
  have hinv : 1 + y / (1 - y) = (1 - y)⁻¹ := by
    rw [inv_eq_one_div, eq_div_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne]
    ring
  rw [hinv, Real.log_inv] at h
  linarith

/-! ## PTWV4. Why the weight of the trivial sector must be asked above `3/5`, not above `1/2` -/

/-- `3/5 < exp (-1/2)`. -/
theorem three_fifths_lt_exp_neg_half : (3 / 5 : ℝ) < Real.exp (-(1 / 2)) := by
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlt : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
    by_contra hcon
    push Not at hcon
    have h := mul_le_mul hcon hcon (by norm_num : (0 : ℝ) ≤ 5 / 3) hpos.le
    rw [hsq] at h
    norm_num at h
    linarith
  have h53 : ((3 : ℝ) / 5)⁻¹ = 5 / 3 := by norm_num
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 5) hpos, h53]
  exact hlt

/-- **PTWV4**: a swap defect of at most `1/2` forces the weight of the trivial sector above
`3/5`. -/
theorem three_fifths_lt_weight_zero_of_defect_le_half {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (T : SignTwists G R A)
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ 1 / 2) :
    (3 / 5 : ℝ) < weight (secH G R β L T.τ) 0 :=
  lt_of_lt_of_le three_fifths_lt_exp_neg_half (weight_zero_ge_of_cold G R hβ L T hcold)

end Kernel

/-! ## PTWV5. SU(2) with its eight twists -/

section SU2

/-- **PTWV5**: PTWV3 for SU(2) with its eight temporal centre twists. -/
theorem su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge {β : ℝ} (hβ : 0 ≤ β) (L : ℕ)
    [NeZero L] {ε y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 ε)
    (hrat : ∀ a : SU2Twists,
      (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) ≤
        Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a)) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ ε - 2 * Real.log (1 - y) :=
  swapDefect4D_le_of_neutralCold_of_twistRatio_ge SU2Group su2FundRep hβ L su2SignTwists
    hy0 hy1 hB hrat

/-- **PTWV5, the form of `(UNB)` in the two inputs**: if at couplings as large as asked some half
box has its neutral sector cold at `ε` and every twist ratio at least `1 - y`, with
`ε - 2 log (1 - y) ≤ 1/80`, then `(UNB)` holds for SU(2). -/
theorem su2_unboundedCold_of_neutralCold_and_twistRatio
    (h : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ (L : ℕ) (ε y : ℝ), 0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤ 1 / 80 ∧
      SectorCold (secH SU2Group su2FundRep β (L + 1) su2Twist)
        (secF SU2Group su2FundRep β (L + 1) su2Twist) 0 ε ∧
      ∀ a : SU2Twists,
        (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
            (boxHalf4D (L + 1)) ≤
          Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) (su2Twist a)) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) := by
  intro B
  obtain ⟨β, hB, hβ, L, ε, y, hy0, hy1, hbar, hcold, hrat⟩ := h B
  exact ⟨β, hB, L + 1, Nat.succ_pos L,
    (su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge hβ (L + 1) hy0 hy1 hcold hrat).trans
      hbar⟩

end SU2

end

end Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D
