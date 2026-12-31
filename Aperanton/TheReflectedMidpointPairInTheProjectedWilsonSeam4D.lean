/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
import Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
import Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D

/-!
# A reflected midpoint pair for the projected Wilson seam

Reflect through the two cuts of the short circle. Both boundary fields
are fixed. The reflected closed slab misses the open slab, including
the orientation change of every temporal link. Projecting twice turns
the second moment of the conditional mean into the ordinary two-point
function of the original Wilson law. Keep the second doubling loss in
the bound on the full signed magnetic sum.
-/

namespace Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SlabTwoSliceReduction4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
  (reflAtConf reflAtConf_same reflAtConf_of_ne)
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
  (ymExpect4D_reflAtConf)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (reading moved_cuts axisLoss axisLoss_nonneg midpoint_local slope_second_moment)
open Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
  (spread blocks slope_split)
open Aperanton.PlaquetteSliceCumulant4D (continuous_ymExpect4D_param)
open Aperanton.Klitys (defectSlope)
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "C" => su2GaugeCarrier
local notation "E" => ymExpect4D G χ

section Geometry

variable {L : ℕ} {M : Fin 3 → ℕ}
local notation "P" => cons4 L M
local notation "Ω" => (Link4D P → G)

private theorem no_wrap {j : ℕ} (hj : 0 < j) (hl : j < L) :
    (j : ZMod L) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hl.not_ge (Nat.le_of_dvd hj h)

private theorem interior_misses {r : ℕ} (hL : L = r + r) (a : ZMod L) :
    ¬inSeg (a+1) (r-1) a ∧ ¬inSeg (a+1) (r-1) (a+(r : ZMod L)) := by
  constructor
  · rintro ⟨j,hj,he⟩
    apply no_wrap (L := L) (j := 1+j) (by omega) (by omega)
    push_cast
    linear_combination -he
  · rintro ⟨j,hj,he⟩
    have e : (r : ZMod L) = ((1+j : ℕ) : ZMod L) := by
      push_cast
      linear_combination he
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : r < L),
      ZMod.val_natCast_of_lt (by omega : 1+j < L)] at h
    omega

def mirror (a : ZMod L) (U : Ω) : Ω := reflAtConf 0 a U

private def coord (x : Site4D P) : ZMod L := x 0

private def stamp (x : Site4D P) (b : ZMod L) : Site4D P := Function.update x 0 b

private theorem stamp_zero (x : Site4D P) (b : ZMod L) :
    coord (stamp x b) = b := by
  exact Function.update_self 0 b x

private theorem mirror_time (a : ZMod L) (U : Ω) (x : Site4D P) :
    mirror a U (x,0) = (U (stamp x (2*a-coord x-1),0))⁻¹ := by
  unfold mirror reflAtConf stamp coord
  simp only [ite_true]
  rfl

private theorem mirror_space (a : ZMod L) (U : Ω) (x : Site4D P) {i : Fin 4} (hi : i ≠ 0) :
    mirror a U (x,i) = U (stamp x (2*a-coord x),i) := by
  unfold mirror reflAtConf stamp coord
  simp only [ite_eq_right hi]
  rfl

private theorem reflected_exterior {r : ℕ} (hL : L = r + r) (a : ZMod L)
    {f : Ω → ℝ} (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed a r e → U e = V e) →
      f U = f V) (U V : Ω) (he : ∀ e : Link4D P, ¬ slabInterior a r e → U e = V e) :
    f (mirror a U) = f (mirror a V) := by
  apply hl
  rintro ⟨x,i⟩ h
  rcases h with ⟨hi,j,hj,ht⟩ | ⟨hi,j,hj,ht⟩
  · change i = 0 at hi
    subst i
    rw [mirror_time,mirror_time]
    congr 1
    apply he
    rintro (⟨_,k,hk,heq⟩ | ⟨hne,_⟩)
    · change coord x = a + (j : ZMod L) at ht
      change coord (stamp x (2*a-coord x-1)) = a + (k : ZMod L) at heq
      rw [stamp_zero,ht] at heq
      apply no_wrap (L := L) (j := j+1+k) (by omega) (by omega)
      push_cast
      linear_combination -heq
    · exact hne rfl
  · change i ≠ 0 at hi
    rw [mirror_space _ _ _ hi,mirror_space _ _ _ hi]
    apply he
    rintro (⟨h0,_⟩ | ⟨_,k,hk,heq⟩)
    · exact hi h0
    · change coord x = a + (j : ZMod L) at ht
      change coord (stamp x (2*a-coord x)) = a + 1 + (k : ZMod L) at heq
      rw [stamp_zero,ht] at heq
      apply no_wrap (L := L) (j := j+1+k) (by omega) (by omega)
      push_cast
      linear_combination -heq

private theorem cuts_fixed {r : ℕ} (hL : L = r + r) (a : ZMod L) (U : Ω) :
    sliceAt a (mirror a U) = sliceAt a U ∧
      sliceAt (a+(r : ZMod L)) (mirror a U) = sliceAt (a+(r : ZMod L)) U := by
  have h (s : ZMod L) (hs : 2*a-s = s) :
      sliceAt s (mirror a U) = sliceAt s U := by
    funext ⟨x,i⟩
    unfold sliceAt
    rw [mirror_space _ _ _ (Fin.succ_ne_zero i)]
    change U (stamp (consSite4D s x) (2*a-s), i.succ) = U (consSite4D s x, i.succ)
    rw [hs]
    have hu : stamp (consSite4D s x : Site4D P) s = consSite4D s x := by
      exact Function.update_eq_self _ _
    rw [hu]
  have hz : (r : ZMod L) + r = 0 := by
    rw [← Nat.cast_add,← hL]
    exact ZMod.natCast_self _
  exact ⟨h _ (by ring),h _ (by linear_combination -hz)⟩

private theorem mirror_cont (a : ZMod L) :
    Continuous (mirror (M := M) a) := by
  refine continuous_pi fun ⟨x,i⟩ ↦ ?_
  by_cases hi : i = 0
  · subst i
    simp only [mirror_time]
    exact (continuous_apply (stamp x (2*a-coord x-1),(0 : Fin 4))).inv
  · simp only [mirror_space _ _ _ hi]
    exact continuous_apply (stamp x (2*a-coord x),i)

end Geometry

variable {m : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S
local notation "Ω" => (Link4D P → G)


private theorem center_product (t : ℝ) (a : ZMod (m + 1)) (r : ℕ)
    (f g : Ω → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hR : ∀ U : Ω, g (mirror a U) = g U)
    (he : ∀ U V : Ω, (∀ e : Link4D P, ¬ slabInterior a r e → U e = V e) → g U = g V)
    (he' : ∀ U V : Ω, (∀ e : Link4D P, ¬ slabInterior a r e → U e = V e) →
      f (mirror a U) = f (mirror a V))
    (ht : ∀ H : Ω → ℝ, Continuous H →
      (∀ U V : Ω, (∀ e : Link4D P, ¬ slabInterior a r e → U e = V e) → H U = H V) →
        E t P (fun U ↦ H U * f U) = E t P (fun U ↦ H U * g U)) (c : ℝ) :
    E t P (fun U ↦ (g U - c)^2) = E t P (fun U ↦ (f (mirror a U) - c) * (f U - c)) := by
  let b := a
  let R : Ω → Ω := mirror (M := S) b
  have hc := continuous_charPlaq G su2FundRep
  have hp (H : Ω → ℝ) (hcH : Continuous H)
      (heH : ∀ U V : Ω, (∀ e : Link4D P, ¬ slabInterior b r e → U e = V e) → H U = H V) :
      E t P (fun U ↦ H U * (f U - c)) = E t P (fun U ↦ H U * (g U - c)) := by
    simp_rw [mul_sub]
    have hd : Continuous (fun U ↦ H U * c) := hcH.mul continuous_const
    have hF : Continuous (fun U ↦ H U * f U) := hcH.mul hf
    have hG : Continuous (fun U ↦ H U * g U) := hcH.mul hg
    rw [ymExpect4D_sub G hc t P hF hd,
      ymExpect4D_sub G hc t P hG hd,
      ht H hcH heH]
  have h₁ := hp (fun U ↦ g U - c) (hg.sub continuous_const)
    (fun U V hh ↦ congrArg (· - c) (he U V hh))
  have h₂ := hp (fun U ↦ f (R U) - c) ((hf.comp (mirror_cont (M := S) b)).sub continuous_const)
    (fun U V hh ↦ congrArg (· - c) (he' U V hh))
  have h₃ := ymExpect4D_reflAtConf (N := P) (s := χ) 0 b
    (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) t (fun U ↦ (g U - c) * (f U - c))
  change E t P (fun U ↦ (g (R U) - c) * (f (R U) - c)) =
    E t P (fun U ↦ (g U - c) * (f U - c)) at h₃
  have heq (U : Ω) : (g (R U) - c) * (f (R U) - c) = (f (R U) - c) * (g U - c) := by
    unfold R b
    rw [hR,mul_comm]
  simp_rw [heq] at h₃
  simp_rw [sq]
  exact h₁.symm.trans (h₃.symm.trans h₂.symm)

private theorem moved_projection (t : ℝ) (a n : ℕ) (f : Ω → ℝ) (U : Ω) :
    reading t a n f (shift0Conf (a : ℤ) U) =
      slabTwoSliceFn G χ t a (n+1) f (sliceAt a U)
        (sliceAt ((a : ZMod (m+1)) + ((n+1 : ℕ) : ZMod (m+1))) U) := by
  rw [reading,moved_cuts,Nat.cast_add a (n+1)]


local notation "X" => (Link3D S → G)

private theorem cut_pair (t : ℝ) (b : ZMod (m + 1)) (r : ℕ) (hL : m + 1 = r + r)
    (f : Ω → ℝ) (hf : Continuous f)
    (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed b r e → U e = V e) → f U = f V)
    (φ : X × X → ℝ) (hφ : Continuous φ)
    (ht : ∀ H : Ω → ℝ, Continuous H →
      (∀ U V : Ω, (∀ e : Link4D P, ¬ slabInterior b r e → U e = V e) → H U = H V) →
        E t P (fun U ↦ H U * f U) =
          E t P (fun U ↦ H U * φ (sliceAt b U,sliceAt (b+(r : ZMod (m+1))) U))) (c : ℝ) :
    E t P (fun U ↦ (φ (sliceAt b U,sliceAt (b+(r : ZMod (m+1))) U) - c)^2) =
      E t P (fun U ↦ (f (mirror b U) - c) * (f U - c)) := by
  let R : Ω → Ω := mirror (M := S) b
  let g : Ω → ℝ := fun U ↦ φ (sliceAt b U,sliceAt (b+(r : ZMod (m+1))) U)
  have hg : Continuous g := hφ.comp
    ((continuous_sliceAt b).prodMk (continuous_sliceAt (b+(r : ZMod (m+1)))))
  have hR (U : Ω) : g (R U) = g U := by
    obtain ⟨h₁,h₂⟩ := cuts_fixed hL b U
    unfold g R
    rw [h₁,h₂]
  have he (U V : Ω) (hh : ∀ e : Link4D P, ¬ slabInterior b r e → U e = V e) :
      g U = g V := by
    have h (s : ZMod (m+1)) (hs : ¬inSeg (b+1) (r-1) s) : sliceAt s U = sliceAt s V := by
      funext ⟨x,i⟩
      apply hh
      exact fun h' ↦ hs ((slabInterior_spatial b r s x i).mp h')
    unfold g
    rw [h b (interior_misses hL b).1,h (b+(r : ZMod (m+1))) (interior_misses hL b).2]
  exact center_product t b r f g hf hg hR he (reflected_exterior hL b hl) ht c

theorem projected_square (t : ℝ) (a n : ℕ) (hm : m = n + n + 1)
    {f : Ω → ℝ} (hf : Continuous f)
    (hl : ∀ U V : Ω, (∀ e : Link4D P, slabClosed (a : ZMod (m+1)) (n+1) e → U e = V e) →
      f U = f V) (c : ℝ) :
    E t P (fun U ↦ (reading t a n f U - c)^2) =
      E t P (fun U ↦ (f (mirror (a : ZMod (m+1)) U) - c) * (f U - c)) := by
  have hc := continuous_charPlaq G su2FundRep
  let φ : X × X → ℝ := fun p ↦ slabTwoSliceFn G χ t a (n+1) f p.1 p.2
  have ht (H : Ω → ℝ) (hh : Continuous H)
      (he : ∀ U V : Ω, (∀ e : Link4D P, ¬ slabInterior (a : ZMod (m+1)) (n+1) e →
        U e = V e) → H U = H V) :=
    ymExpect4D_mul_slab_eq G hc t (a : ZMod (m+1)) (w := n+1) (by omega) (by omega)
      hh hf he hl
  have hp := cut_pair t (a : ZMod (m+1)) (n+1) (by omega) f hf hl φ
    (continuous_slabTwoSliceFn G hc t (a : ZMod (m+1)) (n+1) hf) ht c
  refine (ymExpect4D_shift0Conf G χ t P a (fun U ↦ (reading t a n f U - c)^2)).symm.trans ?_
  refine Eq.trans ?_ hp
  exact congrArg (E t P) (funext fun U ↦ congrArg (fun x : ℝ ↦ (x - c)^2)
    (moved_projection t a n f U))

local notation "F" => midpointPlaqSum G χ m
local notation "V" => (16 * ((m+1 : ℕ) : ℝ) ^ 4)

def reflectedPair (hp : 0 < m) (a : ℕ) (t : ℝ) :=
  let c := E t P (F hp)
  E t P (fun U ↦ (F hp (mirror a U) - c) * (F hp U - c))

theorem reflectedPair_cont (hp : 0 < m) (a : ℕ) : Continuous (reflectedPair hp a) := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (F hp) := continuous_sitePlaqSum G hc _
  have h := continuous_ymExpect4D_param hc P (fun _ ↦ F hp) (hf.comp continuous_snd)
  have hr : Continuous (fun U : Ω ↦ F hp (mirror a U)) :=
    hf.comp (mirror_cont (M := S) (a : ZMod (m+1)))
  exact continuous_ymExpect4D_param hc P (fun t U ↦
    (F hp (mirror a U) - E t P (F hp)) * (F hp U - E t P (F hp)))
    (((hr.comp continuous_snd).sub (h.comp continuous_fst)).mul
      ((hf.comp continuous_snd).sub (h.comp continuous_fst)))

theorem reflectedPair_eq {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a)
    (ha' : a ≤ n) (t : ℝ) :
    reflectedPair hp a t =
      E t P (fun U ↦ (reading t a n (F hp) U - E t P (F hp))^2) :=
  (projected_square t a n hm (continuous_sitePlaqSum G (continuous_charPlaq G su2FundRep) _)
    (midpoint_local hm hp ha ha') _).symm

theorem reflectedPair_nn {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a)
    (ha' : a ≤ n) (t : ℝ) : 0 ≤ reflectedPair hp a t := by
  rw [reflectedPair_eq hm hp ha ha']
  exact ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t P fun _ ↦ sq_nonneg _

theorem slope_pair {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a)
    (ha' : a ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    defectSlope χ t (m+1) ^ 2 ≤ V ^ 2 *
      ((Real.exp ((swapDefect4D G χ t (m+1) - axisLoss C t S (2*(m+1))) / 2) - 1) *
        reflectedPair hp a t) := by
  rw [reflectedPair_eq hm hp ha ha']
  exact slope_second_moment ht hm hp ha ha' _

theorem magnetic_square {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a)
    (ha' : a ≤ n) {t : ℝ} (ht : 0 < t) (i j k l : ℕ) :
    (spread (m+1) t i j k l + (E t (boxFull4D (m+1)) (blocks k l) -
      2 * E t (boxHalf4D (m+1)) (blocks i j))) ^ 2 ≤
        ((1 + 1/(8*t)) * V)^2 *
          ((Real.exp ((swapDefect4D G χ t (m+1) - axisLoss C t S (2*(m+1))) / 2) - 1) *
            reflectedPair hp a t) := by
  rw [← slope_split (by omega : 2 ≤ m+1) ht i j k l,mul_pow,mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (slope_pair hm hp ha ha' ht.le) (sq_nonneg _)

open Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D
  (wilsonAngle angle_sub_le_integral)
open Aperanton.Klitys (hasDerivAt_swapDefect4D)

def arc (u : ℝ) := 4 * wilsonAngle (u / 2)

theorem arc_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : arc x < arc y := by
  have hy : Real.exp (-(y/2)/2) < Real.exp (-(x/2)/2) :=
    Real.exp_lt_exp.mpr (by linarith)
  unfold arc wilsonAngle
  exact mul_lt_mul_of_pos_left (Real.arccos_lt_arccos
    (by linarith only [Real.exp_pos (-(y/2)/2)]) hy
    (Real.exp_le_one_iff.mpr (by linarith))) (by norm_num)

local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

def density (hp : 0 < m) (a : ℕ) (t : ℝ) :=
  V * Real.sqrt (reflectedPair hp a t)

theorem density_cont (hp : 0 < m) (a : ℕ) : Continuous (density hp a) :=
  continuous_const.mul (reflectedPair_cont hp a).sqrt

/-- Integrated on the entire interval. No monotonicity of the defect or
positive lower bound on the defect is needed. -/
theorem arc_rise {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : 0 < a)
    (ha' : a ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    arc (A y (m+1)) - arc (A x (m+1)) ≤ ∫ t in x..y, density hp a t := by
  have hc (t : ℝ) (_ : t ∈ Set.Icc x y) : 0 ≤ A t (m+1) / 2 :=
    div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) (by norm_num)
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt (fun s ↦ A s (m+1) / 2) (defectSlope χ t (m+1) / 2) t :=
    (hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq (hx.trans_le ht.1)
      (Nat.succ_pos m)).div_const 2
  have hu : ContinuousOn (fun t ↦ density hp a t / 4) (Set.Icc x y) :=
    ((density_cont hp a).div_const 4).continuousOn
  have h : wilsonAngle (A y (m+1) / 2) - wilsonAngle (A x (m+1) / 2) ≤
      ∫ t in x..y, density hp a t / 4 := by
    refine angle_sub_le_integral («A» := fun t ↦ A t (m+1) / 2)
      (p := fun t ↦ defectSlope χ t (m+1) / 2)
      (φ := fun t ↦ density hp a t / 4) hx hxy 1 hc hd hu ?_
    intro t ht
    have ht' := hx.trans ht.1
    have hr := reflectedPair_nn hm hp ha ha' t
    have hl := axisLoss_nonneg C t S m (2*(m+1)) (by omega)
    have hs : defectSlope χ t (m+1) ^ 2 ≤
        V ^ 2 * ((Real.exp (A t (m+1)/2) - 1) * reflectedPair hp a t) := by
      refine (slope_pair hm hp ha ha' ht'.le).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (sub_le_sub (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (sub_le_self _ hl) (by norm_num))) le_rfl) hr) (sq_nonneg _))
    refine ⟨(t * V / 8)^2 * reflectedPair hp a t,by positivity,?_,?_⟩
    · rw [Nat.cast_one]
      linear_combination t^2 / 4 * hs
    · rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),Nat.cast_one]
      unfold density
      exact le_of_eq (by field_simp; ring)
  rw [intervalIntegral.integral_div] at h
  unfold arc
  linarith only [h]

end
end Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D
