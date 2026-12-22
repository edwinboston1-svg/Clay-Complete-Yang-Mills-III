/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AtMostFourSquaresHoldALinkOfTheSlice4D
import Aperanton.PlaquetteSliceCumulant4D

/-!
# The level of SU(2) rises with the tilt, and the bound of a word at the level of four couplings

## What it binds
`probHaar` of `Aperanton.CompactHaarPeterWeyl`; `charPlaq SU2Group su2FundRep` and
`su2_haar_char` (the Haar integral of the character of SU(2) is zero); `su2Level` of root 1981;
`su2_norm_integral_wordProd_le_four` of root 1983; `spatW`, `sliceHaar3D` (the law of the
slice).

## The statement it supplies
The fact (B1) of `hand_20261210b/d2_1221/PROOF.md` (section 0) for the spin one half, and with
it Lemma F (b) (section 2) for SU(2) with no hypothesis on numbers: the level
`su2Level κ` is real, not negative for `κ ≥ 0` and rises with `κ`, so on `0 ≤ κ ≤ 4 β` it is at
most the level at `4 β`. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `tiltZ`, `tiltN`, `tiltZ_pos`, `tiltN_mul_tiltZ_le`: for a compact group and a continuous
  `s`, the mean of `s` under the weight `exp (κ s)` rises with `κ`, in the form without a
  division.
* `su2_char_eq`, `su2Level_eq`: the character of SU(2) is real, and the level is half the mean
  of the character under the tilt.
* `su2_tiltN_zero`, `su2_tiltN_nonneg`, `su2Level_norm_le`: the level is not negative and
  rises on `κ ≥ 0`.
* `su2_norm_integral_wordProd_le_level`: the bound of a word of SU(2) at Wilson's weight with
  the level at `4 β`.

## From which hypotheses
`s` is continuous; for the bound: the sides of the slice are even, `β ≥ 0`, and the hypotheses
of root 1979 on the word.

## The domain of the theorems
Every compact group for the tilt; SU(2) with the defining representation on every slice of
even sides for the bound.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.LevelOfSU2Rises4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.LinkOfSU2OnTheSlice4D
open Aperanton.FourSquaresOfALink4D
open Aperanton.MeanOfATiltedLink4D (tiltLevel)
open Aperanton.Su2OneLinkSharpRow4D (qShape_rho)
open Aperanton.PlaquetteSliceCumulant4D (su2_haar_char)

noncomputable section

/-! ## Section 1. The mean under a tilt rises with the tilt -/

section Tilt

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The total of the tilt `exp (κ s)`. -/
def tiltZ (s : G → ℝ) (κ : ℝ) : ℝ :=
  ∫ g, Real.exp (κ * s g) ∂(probHaar G)

/-- The first moment of `s` under the tilt `exp (κ s)`, not normalised. -/
def tiltN (s : G → ℝ) (κ : ℝ) : ℝ :=
  ∫ g, s g * Real.exp (κ * s g) ∂(probHaar G)

theorem tiltZ_pos {s : G → ℝ} (hs : Continuous s) (κ : ℝ) : 0 < tiltZ s κ := by
  unfold tiltZ
  have hc : Continuous fun g : G ↦ Real.exp (κ * s g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  refine (integral_pos_iff_support_of_nonneg (fun g ↦ (Real.exp_pos _).le)
    (continuous_integrable_probHaar hc)).mpr ?_
  have hsupp : Function.support (fun g : G ↦ Real.exp (κ * s g)) = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]
  exact one_pos

/-- **The mean under a tilt rises with the tilt**, in the form without a division: for
`a ≤ b`, `N(a) Z(b) ≤ N(b) Z(a)`. -/
theorem tiltN_mul_tiltZ_le {s : G → ℝ} (hs : Continuous s) {a b : ℝ} (hab : a ≤ b) :
    tiltN s a * tiltZ s b ≤ tiltN s b * tiltZ s a := by
  have hZa := tiltZ_pos hs a
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = tiltN s a / tiltZ s a := ⟨_, rfl⟩
  have hcA : Continuous fun g : G ↦ Real.exp (a * s g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hcB : Continuous fun g : G ↦ Real.exp (b * s g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hf1 : Integrable (fun g : G ↦ s g * Real.exp (b * s g)) (probHaar G) :=
    continuous_integrable_probHaar (hs.mul hcB)
  have hf2 : Integrable (fun g : G ↦ c * Real.exp (b * s g)) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul hcB)
  have hf3 : Integrable (fun g : G ↦ s g * Real.exp (a * s g)) (probHaar G) :=
    continuous_integrable_probHaar (hs.mul hcA)
  have hf4 : Integrable (fun g : G ↦ c * Real.exp (a * s g)) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul hcA)
  have hf12 : Integrable
      (fun g : G ↦ s g * Real.exp (b * s g) - c * Real.exp (b * s g)) (probHaar G) :=
    hf1.sub hf2
  have hf34 : Integrable (fun g : G ↦ Real.exp ((b - a) * c) *
      (s g * Real.exp (a * s g) - c * Real.exp (a * s g))) (probHaar G) :=
    (hf3.sub hf4).const_mul _
  have hpt : ∀ g : G, 0 ≤ (s g * Real.exp (b * s g) - c * Real.exp (b * s g)) -
      Real.exp ((b - a) * c) * (s g * Real.exp (a * s g) - c * Real.exp (a * s g)) := by
    intro g
    have he : Real.exp ((b - a) * s g) * Real.exp (a * s g) = Real.exp (b * s g) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hd : 0 ≤ b - a := sub_nonneg.mpr hab
    have h0 : 0 ≤ (s g - c) * (Real.exp ((b - a) * s g) - Real.exp ((b - a) * c)) := by
      rcases le_total (s g) c with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hd)))
      · exact mul_nonneg (sub_nonneg.mpr h)
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hd)))
    have h1 := mul_nonneg h0 (Real.exp_pos (a * s g)).le
    have h2 : (s g - c) * (Real.exp ((b - a) * s g) - Real.exp ((b - a) * c)) *
        Real.exp (a * s g) =
        (s g * Real.exp (b * s g) - c * Real.exp (b * s g)) -
          Real.exp ((b - a) * c) * (s g * Real.exp (a * s g) - c * Real.exp (a * s g)) := by
      linear_combination (s g - c) * he
    rw [← h2]
    exact h1
  have hint : 0 ≤ ∫ g, ((s g * Real.exp (b * s g) - c * Real.exp (b * s g)) -
      Real.exp ((b - a) * c) * (s g * Real.exp (a * s g) - c * Real.exp (a * s g)))
      ∂(probHaar G) := integral_nonneg fun g ↦ hpt g
  have e1 : ∫ g, (s g * Real.exp (b * s g) - c * Real.exp (b * s g)) ∂(probHaar G) =
      tiltN s b - c * tiltZ s b := by
    rw [integral_sub hf1 hf2, integral_const_mul]
    rfl
  have e2 : ∫ g, Real.exp ((b - a) * c) *
      (s g * Real.exp (a * s g) - c * Real.exp (a * s g)) ∂(probHaar G) =
      Real.exp ((b - a) * c) * (tiltN s a - c * tiltZ s a) := by
    rw [integral_const_mul, integral_sub hf3 hf4, integral_const_mul]
    rfl
  have e3 : tiltN s a - c * tiltZ s a = 0 := by
    rw [hc, div_mul_cancel₀ _ hZa.ne', sub_self]
  rw [integral_sub hf12 hf34, e1, e2, e3, mul_zero, sub_zero] at hint
  have h5 : c * tiltZ s b ≤ tiltN s b := by linarith
  rw [hc, div_mul_eq_mul_div, div_le_iff₀ hZa] at h5
  exact h5

end Tilt

/-! ## Section 2. The level of SU(2) -/

section SU2

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The character of the defining representation of SU(2) is real. -/
theorem su2_char_eq (g : SU2Group) : su2FundRep.char g = ((χ g : ℝ) : ℂ) := by
  have hq := qShape_rho g
  have h : su2FundRep.char g = su2FundRep.ρ g 0 0 + su2FundRep.ρ g 1 1 := by
    unfold ContUnitaryRep.char
    rw [Matrix.trace_fin_two]
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [h, hq.1, Complex.ofReal_im, Complex.add_im, Complex.conj_im, add_neg_cancel]

/-- **The level of SU(2) is real:** half the mean of the character under the tilt. -/
theorem su2Level_eq (κ : ℝ) :
    su2Level κ = ((tiltN χ κ / (2 * tiltZ χ κ) : ℝ) : ℂ) := by
  have h1 : ∫ g, ((Real.exp (κ * χ g) : ℝ) : ℂ) * su2FundRep.char g ∂(probHaar SU2Group) =
      ((tiltN χ κ : ℝ) : ℂ) := by
    unfold tiltN
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change ((Real.exp (κ * χ g) : ℝ) : ℂ) * su2FundRep.char g =
      ((χ g * Real.exp (κ * χ g) : ℝ) : ℂ)
    rw [su2_char_eq, Complex.ofReal_mul, mul_comm]
  unfold su2Level tiltLevel
  beta_reduce
  rw [h1]
  change ((tiltN χ κ : ℝ) : ℂ) / (((2 : ℕ) : ℂ) * ((tiltZ χ κ : ℝ) : ℂ)) =
    ((tiltN χ κ / (2 * tiltZ χ κ) : ℝ) : ℂ)
  simp only [Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem su2_tiltN_zero : tiltN χ 0 = 0 := by
  unfold tiltN
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact su2_haar_char

/-- The mean of the character under the tilt is not negative for `κ ≥ 0`. -/
theorem su2_tiltN_nonneg {κ : ℝ} (h0 : 0 ≤ κ) : 0 ≤ tiltN χ κ := by
  have hχ : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have h := tiltN_mul_tiltZ_le hχ h0
  rw [su2_tiltN_zero, zero_mul] at h
  exact (mul_nonneg_iff_of_pos_right (tiltZ_pos hχ 0)).mp h

/-- **The level of SU(2) rises with the tilt** on `κ ≥ 0`. -/
theorem su2Level_norm_le {κ K : ℝ} (h0 : 0 ≤ κ) (hK : κ ≤ K) :
    ‖su2Level κ‖ ≤ ‖su2Level K‖ := by
  have hχ : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hZκ : 0 < 2 * tiltZ χ κ := mul_pos two_pos (tiltZ_pos hχ κ)
  have hZK : 0 < 2 * tiltZ χ K := mul_pos two_pos (tiltZ_pos hχ K)
  have hNκ := su2_tiltN_nonneg h0
  have hNK := su2_tiltN_nonneg (le_trans h0 hK)
  have hmono := tiltN_mul_tiltZ_le hχ hK
  rw [su2Level_eq, su2Level_eq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hNκ hZκ.le), Real.norm_of_nonneg (div_nonneg hNK hZK.le),
    div_le_div_iff₀ hZκ hZK]
  nlinarith [hmono]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **Lemma F (b) for SU(2).** On a slice of even sides at Wilson's weight with `β ≥ 0`: for a
word of `r` different links of a mutually free set `T`, each slot the defining representation
or its conjugate transpose, with `A` and the matrices between the links unitary and, with
`Φ`, free of the links of `T`, the integral of `tr (A word) Φ` against the weight of the slice
is at most `‖su2Level (4 β)‖ ^ r 2` times the integral of `‖Φ‖` against the weight. -/
theorem su2_norm_integral_wordProd_le_level (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {Φ : (Link3D M → SU2Group) → ℂ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V)
    (l : List (Slot SU2Group M 2)) (hnd : (l.map Prod.fst).Nodup)
    (hl : SlotsOver SU2Group T l)
    (hρ : ∀ s ∈ l, s.2.1 = su2FundRep.ρ ∨ s.2.1 = fun g ↦ (su2FundRep.ρ g)ᴴ)
    {A : (Link3D M → SU2Group) → Matrix (Fin 2) (Fin 2) ℂ} (hA : MatCont A)
    (hAf : MatFree T A) (hAu : ∀ V : Link3D M → SU2Group, A V * (A V)ᴴ = 1)
    (hW : ∀ s ∈ l, ∀ V : Link3D M → SU2Group, s.2.2 V * (s.2.2 V)ᴴ = 1) :
    ‖∫ V, (A V * wordProd SU2Group l V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      ‖su2Level (4 * β)‖ ^ l.length * ((2 : ℕ) : ℝ) *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  su2_norm_integral_wordProd_le_four hM hβ hT hΦc hΦ l hnd hl hρ hA hAf hAu hW
    (fun _ h0 h1 ↦ su2Level_norm_le h0 h1)

end SU2

end

end Aperanton.LevelOfSU2Rises4D
