/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-!
# The two covariant difference fields on the periodic SU(2) Wilson measure

The electric face occurs in both terms. Each term pairs it with one spatial face,
so charging the union of the three faces twice suffices even on a short period.
The centering uses the ordinary expectation at the origin. The exponential scale
here is proportional to the coupling and supplies no power of the ball radius.
-/

set_option autoImplicit false

namespace Aperanton.WilsonContactHead

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
  (orientedPlaqHolonomy4D orientedPlaqHolonomy4D_swap_inv latticeCurvQuadRaw)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (icnrCurvQuadCovDerivRem icnrCurvQuadParTrans icnrParTransSpatialPlaq)
open Aperanton.QuotientCoverAndUVEquiv4D (continuous_orientedPlaqHolonomy4D)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear curvBilinear_inv_right)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (curvBilinear_charPlaq_trace_and_deficit_le)
open Aperanton.ClaySpecLatticeVariance4D (fieldMean)
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul)
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D (ymExpect4D_exp_ge_exp_ymExpect4D)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
  (charge deficit charge_mono charge_cont siteCost siteCost_pos joint_moment)

variable {N : Fin 4 → ℕ} {t : ℝ}

/-- The raw fields F112 and F123 have spatial pairs (1,2) and (2,3), respectively. -/
def raw (k l : Fin 4) (z : Site4D N) (U : Link4D N → SU2Group) : ℝ :=
  icnrCurvQuadCovDerivRem su2FundRep 1 k l z U

theorem skew_trace (A B : SU2Group) :
    -(((su2FundRep.ρ A - su2FundRep.ρ A⁻¹) *
       (su2FundRep.ρ B - su2FundRep.ρ B⁻¹)).trace).re =
      2 * curvBilinear chi A B := by
  have h := curvBilinear_inv_right chi (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) A B
  simp only [curvBilinear, chi, charPlaq, ContUnitaryRep.char, su2FundRep.ρ_mul,
    mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re] at h ⊢
  linarith only [h]

theorem raw_eq (k l : Fin 4) (z : Site4D N) (U : Link4D N → SU2Group) :
    raw k l z U =
      2 * curvBilinear chi (orientedPlaqHolonomy4D U z 0 1)
        (icnrParTransSpatialPlaq U z k l) -
      2 * curvBilinear chi (orientedPlaqHolonomy4D U z 0 1)
        (orientedPlaqHolonomy4D U z k l) := by
  have hi : icnrParTransSpatialPlaq U z l k = (icnrParTransSpatialPlaq U z k l)⁻¹ := by
    unfold icnrParTransSpatialPlaq
    rw [orientedPlaqHolonomy4D_swap_inv U (shiftSite4D z 0) k l]
    group
  rw [raw, icnrCurvQuadCovDerivRem, icnrCurvQuadParTrans, latticeCurvQuadRaw,
    orientedPlaqHolonomy4D_swap_inv U z 0 1, orientedPlaqHolonomy4D_swap_inv U z k l,
    hi, skew_trace, skew_trace]

theorem raw_cont (k l : Fin 4) (z : Site4D N) : Continuous (raw k l z) := by
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hp (x : Site4D N) (i j : Fin 4) :
      Continuous (fun U : Link4D N → SU2Group ↦ orientedPlaqHolonomy4D U x i j) :=
    continuous_orientedPlaqHolonomy4D x i j
  have ht : Continuous (fun U : Link4D N → SU2Group ↦ icnrParTransSpatialPlaq U z k l) :=
    ((continuous_apply (z, 0)).mul (hp (shiftSite4D z 0) k l)).mul
      (continuous_apply (z, 0)).inv
  have hb {f : (Link4D N → SU2Group) → SU2Group} (hf : Continuous f) :
      Continuous (fun U ↦ 2 * curvBilinear chi (orientedPlaqHolonomy4D U z 0 1) (f U)) :=
    continuous_const.mul ((hc.comp ((hp z 0 1).inv.mul hf)).sub (hc.comp ((hp z 0 1).mul hf)))
  rw [show raw k l z = _ from funext (raw_eq k l z)]
  exact (hb ht).sub (hb (hp z k l))

def electric (z : Site4D N) : Plaquette4D N := (z, ⟨(0, 1), by decide⟩)

def magnetic {k l : Fin 4} (hkl : k < l) (z : Site4D N) : Plaquette4D N :=
  (z, ⟨(k, l), hkl⟩)

def headFaces {k l : Fin 4} (hkl : k < l) (z : Site4D N) : Finset (Plaquette4D N) :=
  {electric z, magnetic hkl z, magnetic hkl (shiftSite4D z 0)}

theorem headFaces_card {k l : Fin 4} (hkl : k < l) (z : Site4D N) :
    (headFaces hkl z).card ≤ 3 := by
  unfold headFaces
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- Each of the two pairings costs at most four times the charge on the same set. -/
theorem raw_charge {k l : Fin 4} (hk : 0 < k) (hkl : k < l) (z : Site4D N)
    (U : Link4D N → SU2Group) :
    |raw k l z U| ≤ 8 * charge (headFaces hkl z) U := by
  have pair (x : Site4D N) (hx : magnetic hkl x ∈ headFaces hkl z) :
      (2 - chi (orientedPlaqHolonomy4D U z 0 1)) +
        (2 - chi (orientedPlaqHolonomy4D U x k l)) ≤ charge (headFaces hkl z) U := by
    have hne : electric z ≠ magnetic hkl x := fun h ↦
      hk.ne (congrArg (fun p : Plaquette4D N ↦ p.2.val.1) h)
    have hs : ({electric z, magnetic hkl x} : Finset (Plaquette4D N)) ⊆ headFaces hkl z :=
      Finset.insert_subset (by simp [headFaces]) (Finset.singleton_subset_iff.mpr hx)
    have h := charge_mono hs U
    rw [charge, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
      Finset.sum_singleton] at h
    exact h
  have bound (A B : SU2Group) :
      |curvBilinear chi A B| ≤ 2 * ((2 - chi A) + (2 - chi B)) := by
    simpa only [Nat.cast_ofNat] using
      (curvBilinear_charPlaq_trace_and_deficit_le su2FundRep A B).2
  have htop := bound (orientedPlaqHolonomy4D U z 0 1) (icnrParTransSpatialPlaq U z k l)
  have hc : chi (icnrParTransSpatialPlaq U z k l) =
      chi (orientedPlaqHolonomy4D U (shiftSite4D z 0) k l) :=
    charPlaq_conj SU2Group su2FundRep (U (z, 0)) _
  rw [hc] at htop
  have hbase := bound (orientedPlaqHolonomy4D U z 0 1) (orientedPlaqHolonomy4D U z k l)
  rw [raw_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [htop, hbase, pair z (by simp [headFaces]),
    pair (shiftSite4D z 0) (by simp [headFaces])]

variable [∀ i, NeZero (N i)]

theorem raw_mgf (n : Fin 4 → ℕ) (hN : ∀ i, N i = 2 * n i) [∀ i, NeZero (n i)]
    (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i) (ht : 0 ≤ t) (hside : ∀ i, t ≤ N i)
    {k l : Fin 4} (hk : 0 < k) (hkl : k < l) (z : Site4D N) :
    ymExpect4D SU2Group chi t N (fun U ↦ Real.exp (t / 384 * |raw k l z U|)) ≤
      Real.exp (siteCost / 6) ^ 3 := by
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hm := joint_moment n hN n' hn' ht hside (headFaces hkl z)
  have hp : 1 ≤ Real.exp (siteCost / 6) :=
    Real.one_le_exp_iff.mpr (div_nonneg siteCost_pos.le (by norm_num))
  refine le_trans ?_ (hm.trans (pow_le_pow_right₀ hp (headFaces_card hkl z)))
  refine ymExpect4D_mono SU2Group hc t N
    (Real.continuous_exp.comp (continuous_const.mul (raw_cont k l z).abs))
    (Real.continuous_exp.comp (continuous_const.mul (charge_cont (headFaces hkl z)))) ?_
  intro U
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left (raw_charge hk hkl z U)
    (by positivity : 0 ≤ t / 384)).trans_eq (by ring)

/-- Centering by the ordinary Wilson mean costs one further three-face bound. -/
theorem centered_mgf (n : Fin 4 → ℕ) (hN : ∀ i, N i = 2 * n i) [∀ i, NeZero (n i)]
    (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i) (ht : 0 ≤ t) (hside : ∀ i, t ≤ N i)
    {k l : Fin 4} (hk : 0 < k) (hkl : k < l) (z : Site4D N) :
    ymExpect4D SU2Group chi t N
      (fun U ↦ Real.exp (t / 384 * |raw k l z U - fieldMean chi t N (raw k l)|)) ≤
      Real.exp (siteCost / 6) ^ 6 := by
  let a := t / 384
  let m := fieldMean chi t N (raw k l)
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  have hf := raw_cont k l (0 : Site4D N)
  have hmean : |m| ≤ ymExpect4D SU2Group chi t N (fun U ↦ |raw k l 0 U|) :=
    Aperanton.Peristrophe.abs_ymExpect4D_le hc t (raw k l 0) hf.abs (fun _ ↦ le_rfl)
  have h0 : Real.exp (a * |m|) ≤ Real.exp (siteCost / 6) ^ 3 := by
    have hj := ymExpect4D_exp_ge_exp_ymExpect4D SU2Group hc t N
      (F := fun U ↦ a * |raw k l 0 U|) (continuous_const.mul hf.abs)
    rw [ymExpect4D_const_mul SU2Group chi t N a (fun U ↦ |raw k l 0 U|)] at hj
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean ha)).trans
      (hj.trans (raw_mgf n hN n' hn' ht hside hk hkl 0))
  have hz := raw_mgf n hN n' hn' ht hside hk hkl z
  calc
    _ ≤ ymExpect4D SU2Group chi t N
        (fun U ↦ Real.exp (a * |m|) * Real.exp (a * |raw k l z U|)) := by
      refine ymExpect4D_mono SU2Group hc t N
        (Real.continuous_exp.comp (continuous_const.mul
          ((raw_cont k l z).sub continuous_const).abs))
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (raw_cont k l z).abs))) ?_
      intro U
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← mul_add, add_comm |m|]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) ha
    _ = Real.exp (a * |m|) * ymExpect4D SU2Group chi t N
        (fun U ↦ Real.exp (a * |raw k l z U|)) :=
      ymExpect4D_const_mul SU2Group chi t N _ _
    _ ≤ Real.exp (siteCost / 6) ^ 3 * Real.exp (siteCost / 6) ^ 3 :=
      mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le |>.trans
        (mul_le_mul_of_nonneg_right h0 (by positivity))
    _ = _ := (pow_add _ 3 3).symm

end

end Aperanton.WilsonContactHead
