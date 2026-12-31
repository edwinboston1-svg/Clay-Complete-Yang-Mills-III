/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D
import Aperanton.TheConditionalAngularMomentOfTheUnnormalizedWilsonSlope4D

/-!
# Magnetic differences in the signed angular pairing

Split the energy in each Wilson box by exact orthogonal sums. Each average
of two parallel transports removes one quarter of the squared difference.
Project out the mean of the three transverse forces at each link.
The integrated contact gives a common extensive term and a negative
multiple of the action. The extensive term cancels between boxes.
The three tangential directions are followed by the reflected normal pairs.
Apply reflection positivity within each box. In the signed comparison the
two final energies have opposite signs, so the upper estimate pays for
the full box alone. Its shortest period admits an extra level.
-/

namespace Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (identity)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face face_anti)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (loadAt load_cont)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
  (force force_cont magnetic squareQ loop)
open Aperanton.OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D
  (piece stress stress_sum contact collect_fits)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods even_lower)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (fourthPart loss_identity)
open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D
open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D renaming moment → avgMass
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (Axes axes_of)
open Aperanton.VolumeDecayOfTheMagneticFieldAveragedOnFourDimensionalWilsonBoxes4D
open Aperanton.AUniformBoundForTheMagneticGreenSumOfTheInteractingWilsonField4D
  (half_field half_decrease)
open Aperanton.Klitys (plaqSum meanActionHalf_of_pos meanActionFull_of_pos defectSlope)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ

section Differences

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Ω" => (Link4D N → G)
local notation "F" => ((Link4D N → G) → Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

def detail (X Y : F) (U : Ω) := mass (X U - Y U) / 4

theorem split_equal (X Y : F) (U : Ω) (h : mass (Y U) = mass (X U)) :
    mass (X U) = detail X Y U + mass (mid X Y U) := by
  have he := mid_mass X Y U
  have hd : mass (X U - Y U) = mass (X U) + mass (Y U) - 2 * pairing (Y U) (X U) := by
    rw [← identity, pairing_sub_right, pairing_symm, pairing_sub_right,
      pairing_symm (_ - _), pairing_sub_right, identity, identity, pairing_symm (X U)]
    ring
  unfold detail
  linarith only [hd,he,h]

def tangential (A : Axes) (s : ℕ) (X : F) (U : Ω) :=
  let r := 2 * 2^s
  let Y := sample A s X
  let Z := halfShift A.a r Y
  let W := halfShift A.b r Z
  detail Y (forwardN A.a r Y) U + detail Z (forwardN A.b r Z) U +
    detail W (forwardN A.c r W) U

theorem tangential_step (A : Axes) (s : ℕ) (X : F) (U : Ω) :
    mass (sample A s X U) = tangential A s X U + mass (sample A (s+1) X U) := by
  let r := 2 * 2^s
  let Y := sample A s X
  let Z := halfShift A.a r Y
  let W := halfShift A.b r Z
  have aux (d : Fin 4) (P : F) :
      mass (P U) = detail P (forwardN d r P) U + mass (halfShift d r P U) :=
    split_equal _ _ U (forward_mass d r P U)
  rw [sample_next]
  change mass (Y U) = (detail Y (forwardN A.a r Y) U + detail Z (forwardN A.b r Z) U +
    detail W (forwardN A.c r W) U) + mass (halfShift A.c r W U)
  rw [aux A.a Y, show mass (halfShift A.a r Y U) = _ from aux A.b Z,
    show mass (halfShift A.b r Z U) = _ from aux A.c W]
  ring

def normal (i : Fin 4) (s : ℕ) (X : F) (U : Ω) :=
  let Y := expandLine i X s
  detail (forwardN i (2^s) Y) (backwardN i (2^s) Y) U

theorem normal_step (i : Fin 4) (s : ℕ) (X : F) (U : Ω) :
    mass (expandLine i X s U) = normal i s X U + mass (expandLine i X (s+1) U) := by
  let Y := expandLine i X s
  have h := split_equal (forwardN i (2^s) Y) (backwardN i (2^s) Y) U
    ((backward_mass _ _ _ _).trans (forward_mass _ _ _ _).symm)
  rw [forward_mass] at h
  exact h

private theorem telescope (x y : ℕ → ℝ) (h : ∀ s, x s = y s + x (s + 1)) (k : ℕ) :
    x 0 = (∑ s ∈ range k, y s) + x k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,add_assoc,← h k,← ih]

def orient (i : Fin 4) : Axes := (axes_of i).choose

theorem orient_axis (i : Fin 4) : (orient i).r = i := (axes_of i).choose_spec

def uncentred (i j : Fin 4) (k r : ℕ) (U : Ω) :=
  let X := raw (N := N) i j
  let Y := centre i X
  fourthPart i j U + detail X (rear i X) U +
    (∑ s ∈ range k, tangential (orient i) s Y U) +
    ∑ s ∈ range r, normal i s (sample (orient i) k Y) U

theorem plane_split (i j : Fin 4) (k r : ℕ) (U : Ω) :
    mass (face U i j) = uncentred i j k r U + mass (blockField (orient i) j k r U) := by
  let X := raw (N := N) i j
  let Y := centre i X
  let Z := sample (orient i) k Y
  have ha : mass (X U) = detail X (rear i X) U + mass (Y U) :=
    split_equal _ _ U (rear_mass i X U)
  have hb := telescope (fun s ↦ mass (sample (orient i) s Y U))
    (fun s ↦ tangential (orient i) s Y U) (fun s ↦ tangential_step _ s _ _) k
  rw [sample_zero] at hb
  have hc := telescope (fun s ↦ mass (expandLine i Z s U))
    (fun s ↦ normal i s Z U) (fun s ↦ normal_step i s _ _) r
  rw [expandLine] at hc
  rw [loss_identity,blockField,orient_axis]
  change mass (X U) + fourthPart i j U =
    (fourthPart i j U + detail X (rear i X) U +
      (∑ s ∈ range k, tangential (orient i) s Y U) +
      ∑ s ∈ range r, normal i s Z U) + mass (expandLine i Z r U)
  rw [ha,hb,show mass (sample (orient i) k Y U) = _ from hc]
  ring

omit [∀ i, NeZero (N i)] in
private theorem off_piece (j : Fin 4) (U : Ω) :
    (∑ i ∈ univ.erase j, piece i j U) = stress j U := by
  have he : magnetic U j j = 0 := by
    funext x
    rw [magnetic,squareQ,loop,mul_inv_cancel,quat_one]
    rfl
  have hz : piece j j U = 0 := by
    simp only [piece,Pi.sub_apply,rear,raw,he,map_zero,sub_zero]
  rw [stress_sum,Finset.sum_apply,← add_sum_erase _ _ (mem_univ j),hz,zero_add]

private theorem split_stress (j : Fin 4) (U : Ω) :
    (∑ i ∈ univ.erase j, detail (raw i j) (rear i (raw i j)) U) =
    (∑ i ∈ univ.erase j, mass (piece i j U - (1/3 : ℝ) • stress j U) / 4) +
      mass (stress j U) / 12 := by
  let Z := stress j U
  have hx (i : Fin 4) : detail (raw i j) (rear i (raw i j)) U =
      mass (piece i j U - (1/3 : ℝ) • Z) / 4 +
        pairing Z (piece i j U) / 6 - mass Z / 36 := by
    have h₁ : detail (raw i j) (rear i (raw i j)) U = mass (piece i j U) / 4 := by
      simp only [detail,piece,Pi.sub_apply,mass,norm_sub_rev (raw i j U _)]
    rw [h₁,← identity (piece i j U),← identity (_ - _),pairing_sub_right,
      pairing_symm (_ - _) (piece i j U),pairing_sub_right,pairing_smul,
      pairing_symm (_ - _) (_ • Z),pairing_sub_right,pairing_smul,
      pairing_symm (piece i j U) Z,pairing_symm (_ • Z) (piece i j U),pairing_smul,
      pairing_symm (_ • Z) Z,pairing_smul,identity Z,pairing_symm (piece i j U) Z]
    ring
  simp_rw [hx]
  rw [sum_sub_distrib,sum_add_distrib,← sum_div _ _ 6,← pairing_sum,off_piece,sum_const,
    show (univ.erase j).card = 3 by simp]
  change _ + pairing Z Z / 6 - _ = _ + mass Z / 12
  rw [identity]
  norm_num
  ring

private theorem face_sum (U : Ω) :
    (∑ j, ∑ i ∈ univ.erase j, mass (face U i j)) = 2 * (12 * V - plaqSum χ U) := by
  let f (i j : Fin 4) := mass (face U i j)
  have hh (i j : Fin 4) : f i j = f j i := by
    unfold f
    rw [face_anti]
    simp only [mass,Pi.neg_apply,norm_neg]
  have ha (j : Fin 4) : (∑ i ∈ univ.erase j, f i j) =
      (∑ i : Fin 4, f i j) - f j j := by
    rw [← add_sum_erase _ _ (mem_univ j),add_sub_cancel_left]
  rw [← sum_faces]
  change (∑ j, ∑ i ∈ univ.erase j, f i j) = 2 * (∑ p : Plane, f p.val.1 p.val.2)
  simp_rw [ha]
  simp only [Fin.sum_univ_four,sum_planes]
  rw [hh 1 0,hh 2 0,hh 3 0,hh 2 1,hh 3 1,hh 3 2]
  ring

def forceEnergy (U : Ω) := ∑ j, mass (stress j U)

theorem force_contact (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t) :
    t * E t N forceEnergy + 3 * (12 * V - E t N (plaqSum χ)) = 36 * V := by
  let g (j : Fin 4) (U : Ω) := ∑ x, loadAt U j x
  have hg (j : Fin 4) (_ : j ∈ univ) : Continuous (g j) :=
    continuous_finsetSum _ fun x _ ↦ load_cont j x
  have hl (U : Ω) : ∑ j, g j U = 2 * (12 * V - plaqSum χ U) := by
    rw [← face_sum]
    exact sum_congr rfl fun j _ ↦ lap_pairing U j (u U j)
  have hs := continuous_charPlaq G su2FundRep
  have ha (j : Fin 4) : t * E t N (fun U ↦ mass (stress j U)) +
      3/2 * E t N (g j) = 9 * V := by
    unfold g mass
    rw [Peristrophe.ymExpect4D_sum hs t univ (fun x U ↦ ‖stress j U x‖^2)
      (fun x _ ↦ (force_cont j x).norm.pow 2),
      Peristrophe.ymExpect4D_sum hs t univ (fun x U ↦ loadAt U j x) (fun x _ ↦ load_cont _ _),
      mul_sum,mul_sum,← sum_add_distrib]
    simp_rw [contact hN j _ ht]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  have hb := congrArg (E t N) (funext hl)
  rw [Peristrophe.ymExpect4D_sum hs t univ g hg,ymExpect4D_const_mul,
      ymExpect4D_sub G hs t N continuous_const (Klitys.continuous_plaqSum hs),
      ymExpect4D_const G hs] at hb
  have hc := sum_congr (s₁ := univ) rfl (fun j _ ↦ ha j)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,hb] at hc
  unfold forceEnergy
  rw [Peristrophe.ymExpect4D_sum hs t univ (fun j U ↦ mass (stress j U))
    (fun j _ ↦ mass_cont (X := stress j) (force_cont j))]
  norm_num at hc
  linarith only [hc]

def fine (i j : Fin 4) (k r : ℕ) (U : Ω) :=
  let Y := centre i (raw (N := N) i j)
  fourthPart i j U + mass (piece i j U - (1/3 : ℝ) • stress j U) / 4 +
    (∑ s ∈ range k, tangential (orient i) s Y U) +
    ∑ s ∈ range r, normal i s (sample (orient i) k Y) U

def differences (k r : ℕ) (U : Ω) := (∑ j, ∑ i ∈ univ.erase j, fine i j k r U) / 2

def blocks (k r : ℕ) (U : Ω) :=
  (∑ j, ∑ i ∈ univ.erase j, mass (blockField (orient i) j k r U)) / 2

theorem action_split (k r : ℕ) (U : Ω) :
    12 * V - plaqSum χ U = differences k r U + blocks k r U + forceEnergy U / 24 := by
  have h (j : Fin 4) : (∑ i ∈ univ.erase j, mass (face U i j)) =
      (∑ i ∈ univ.erase j, fine i j k r U) +
        (∑ i ∈ univ.erase j, mass (blockField (orient i) j k r U)) + mass (stress j U) / 12 := by
    simp_rw [fun i ↦ plane_split i j k r U]
    unfold uncentred fine
    simp only [sum_add_distrib]
    rw [split_stress]
    ring
  have hs := face_sum U
  simp_rw [h] at hs
  rw [sum_add_distrib,sum_add_distrib,← sum_div] at hs
  unfold differences blocks forceEnergy
  linarith only [hs]

theorem blocks_cont (k r : ℕ) : Continuous (blocks (N := N) k r) :=
  (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦
    mass_cont (X := blockField (orient i) j k r) (block_regular _ _ _ _).cont).div_const 2

theorem forceEnergy_cont : Continuous (forceEnergy (N := N)) :=
  continuous_finsetSum _ fun j _ ↦ mass_cont (X := stress j) (force_cont j)

theorem differences_cont (k r : ℕ) : Continuous (differences (N := N) k r) := by
  have he : differences (N := N) k r =
      fun U ↦ 12 * V - plaqSum χ U - forceEnergy U / 24 - blocks k r U := by
    funext U
    rw [action_split,add_sub_cancel_right,add_sub_cancel_right]
  rw [he]
  exact ((continuous_const.sub (Klitys.continuous_plaqSum
    (continuous_charPlaq G su2FundRep))).sub
    (forceEnergy_cont.div_const 24)).sub (blocks_cont _ _)

theorem action_mean (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t) (k r : ℕ) :
    (1 + 1/(8*t)) * (12 * V - E t N (plaqSum χ)) =
      E t N (differences k r) + E t N (blocks k r) + 3 * V / (2*t) := by
  have hs := continuous_charPlaq G su2FundRep
  have h := congrArg (E t N) (funext (action_split (N := N) k r))
  simp only [div_eq_mul_inv, mul_comm (forceEnergy _) (24:ℝ)⁻¹] at h
  have h₁ : Continuous (fun U : Ω ↦ differences k r U + blocks k r U) :=
    (differences_cont k r).add (blocks_cont k r)
  have h₂ : Continuous (fun U : Ω ↦ (24:ℝ)⁻¹ * forceEnergy U) :=
    continuous_const.mul forceEnergy_cont
  rw [ymExpect4D_sub G hs t N continuous_const (Klitys.continuous_plaqSum hs),
    ymExpect4D_const G hs, ymExpect4D_add G hs t N h₁ h₂,
    ymExpect4D_add G hs t N (differences_cont _ _) (blocks_cont _ _),ymExpect4D_const_mul] at h
  apply mul_left_cancel₀ ht.ne'
  rw [← mul_assoc, mul_add t, mul_one, show t * (1/(8*t)) = 1/8 by field_simp,
    mul_add t (_ + _) _, show t * (3 * V / (2*t)) = 3 * V / 2 by field_simp]
  linarith only [congrArg (t * ·) h, force_contact hN ht]

theorem blocks_nonneg (t : ℝ) (k r : ℕ) : 0 ≤ E t N (blocks k r) :=
  ymExpect4D_nonneg G (continuous_charPlaq G su2FundRep) t N fun _ ↦
    div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mass_nn _) (by norm_num)

theorem sample_antitone (A : Axes) {X : F} (hx : Regular X) (t : ℝ) :
    Antitone (fun k ↦ avgMass t (sample A k X)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := sample_field A k hx
  have h₁ := half_field h A.a (2*2^k)
  have h₂ := half_field h₁ A.b (2*2^k)
  change avgMass t (sample A (k+1) X) ≤ avgMass t (sample A k X)
  rw [sample_next]
  exact (half_decrease h₂ t A.c _).trans
    ((half_decrease h₁ t A.b _).trans (half_decrease h t A.a _))

/-- The tangential shifts may wind after the last separated frame.
Contraction preserves the entire gain already earned at that frame. -/
theorem wound_bound (A : Axes) (he : EvenPeriods N) {t : ℝ} (ht : 0 < t)
    {j : Fin 4} (h : A.r ≠ j) {k l : ℕ} (hk : ∀ i, 2 * 2 ^ k ≤ N i) (hl : k ≤ l) :
    4 * t * 16^k * avgMass (N := N) t (blockField A j l k) ≤ 9 * V := by
  obtain ⟨m,hn,_⟩ := he A.r
  let X := centre A.r (raw (N := N) A.r j)
  let w := fun _ : (frame A l).Index ↦ (8^l : ℝ)⁻¹
  have hx : Regular X := centre_field (raw_field _ _) _
  have ho := collect_odd (N := N) (odd_centre A.r (mirror_raw h)) (frame_normal A l) w
  have hf := collect_fits (fits_centre hn (raw_fits h hn)) (frame_normal A l) w
  have h₁ : 2^k * avgMass t (blockField A j l k) ≤ avgMass t (sample A l X) :=
    expand_mass hn (sample_field A l hx) ho hf t (k := k) (by have := hk A.r; omega)
  have h₂ := h₁.trans (sample_antitone A hx t hl)
  have h₃ := spatial A (even_lower he) ht h hn hk
  rw [show (16:ℝ)^k = 8^k * 2^k by rw [← mul_pow]; norm_num,
    ← mul_assoc (4*t),mul_assoc (4*t*8^k)]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃

theorem blocks_upper (he : EvenPeriods N) {t : ℝ} (ht : 0 < t) {k : ℕ}
    (hk : ∀ i, 2 * 2 ^ k ≤ N i) {l : ℕ} (hl : k ≤ l) :
    t * 16^k * E t N (blocks l k) ≤ 27/2 * V := by
  let f (i j : Fin 4) (U : Ω) := mass (blockField (orient i) j l k U)
  have hc (i j : Fin 4) : Continuous (f i j) :=
    mass_cont (X := blockField (orient i) j l k) (block_regular _ _ _ _).cont
  have hs := continuous_charPlaq G su2FundRep
  have hj (j : Fin 4) (_ : j ∈ univ) : Continuous (fun U ↦ ∑ i ∈ univ.erase j, f i j U) :=
    continuous_finsetSum _ fun i _ ↦ hc i j
  have h (j : Fin 4) : t * 16^k * E t N (fun U ↦ ∑ i ∈ univ.erase j, f i j U) ≤
      3 * (9/4 * V) := by
    rw [Peristrophe.ymExpect4D_sum hs t _ (fun i ↦ f i j) (fun i _ ↦ hc i j),mul_sum]
    have hx (i : Fin 4) (hi : i ∈ univ.erase j) : t * 16^k * E t N (f i j) ≤ 9/4 * V := by
      have hh : (orient i).r ≠ j := by rw [orient_axis]; exact (mem_erase.mp hi).1
      have hw := wound_bound (orient i) he ht hh hk hl
      change 4 * t * 16 ^ k * E t N (f i j) ≤ 9 * V at hw
      linarith only [hw]
    refine (sum_le_sum hx).trans_eq ?_
    rw [sum_const,show (univ.erase j).card = 3 by simp]
    norm_num
  have hh := sum_le_sum (s := univ) fun j _ ↦ h j
  rw [← mul_sum,← Peristrophe.ymExpect4D_sum hs t univ _ hj,
    sum_const,card_univ,Fintype.card_fin] at hh
  have hm : blocks (N := N) l k =
      fun U ↦ (2 : ℝ)⁻¹ * ∑ j, ∑ i ∈ univ.erase j, f i j U := by
    funext U
    rw [blocks,div_eq_inv_mul]
  rw [hm,ymExpect4D_const_mul]
  rw [nsmul_eq_mul,Nat.cast_ofNat] at hh
  linarith only [hh]

end Differences

section Signed

/-- The half box may stop at a different pair of levels from the full box. -/
def spread (L : ℕ) [NeZero L] (t : ℝ) (a b k r : ℕ) :=
  E t (boxFull4D L) (differences k r) - 2 * E t (boxHalf4D L) (differences a b)

/-- The common force cancels with the signed action with coefficient 1/(8t). -/
theorem slope_split {L : ℕ} [NeZero L] (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t)
    (a b k r : ℕ) :
    (1 + 1/(8*t)) * defectSlope χ t L =
      spread L t a b k r + (E t (boxFull4D L) (blocks k r) -
        2 * E t (boxHalf4D L) (blocks a b)) := by
  have hh (i : Fin 4) : 2 ≤ boxHalf4D L i := by
    fin_cases i <;> simp [boxHalf4D] <;> omega
  have hf (i : Fin 4) : 2 ≤ boxFull4D L i := by
    fin_cases i <;> simp [boxFull4D] <;> omega
  have hx := action_mean hh ht a b
  have hy := action_mean hf ht k r
  rw [card_site4D_half] at hx
  rw [card_site4D_full] at hy
  push_cast at hx hy
  rw [defectSlope,spread,meanActionHalf_of_pos χ t (NeZero.pos L),
    meanActionFull_of_pos χ t (NeZero.pos L)]
  linear_combination hy - 2 * hx

theorem slope_upper {L : ℕ} [NeZero L] (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t)
    (a b : ℕ) {k l : ℕ} (hk : 2 ^ k ≤ L) (hl : k ≤ l) :
    (1 + 1/(8*t)) * defectSlope χ t L ≤
      spread L t a b l k + 216 * (L:ℝ)^4 / (t * 16^k) := by
  have he : EvenPeriods (boxFull4D L) := by
    intro i
    exact ⟨L, by fin_cases i <;> rfl, hL⟩
  have hp (i : Fin 4) : 2 * 2^k ≤ boxFull4D L i := by
    fin_cases i <;> exact Nat.mul_le_mul_left 2 hk
  have hu := blocks_upper he ht hp hl
  rw [card_site4D_full] at hu
  push_cast at hu
  rw [slope_split hL ht a b l k]
  refine add_le_add le_rfl ((sub_le_self _ (mul_nonneg (by norm_num)
    (blocks_nonneg t a b))).trans ?_)
  rw [le_div_iff₀ (by positivity),mul_comm]
  linarith only [hu]

end Signed

section Angular

open Filter
open Aperanton.TheConditionalAngularMomentOfTheUnnormalizedWilsonSlope4D
  (test projected_balance projected_terminal)
open Aperanton.TheUnnormalizedWilsonSeamAfterRadialCancellationOnEveryPlane4D
  (degree eventually_inside_collar allowance)
open Aperanton.RadialCancellationAtTheWilsonPlaquetteWithEveryExteriorTest4D
  (damping damping_lower angularSum terminalSum)
open Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
  (mid runLength)
open Aperanton.LocalShiftUnwrapping4D (spaceSides)
open Aperanton.BondMoveDecimation4D
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (volume_le)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (radius)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (depth)

variable {m : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S

def signedAngular (hp : 0 < m) (a n j : ℕ) (t : ℝ) :=
  64 * ((m+1 : ℕ) : ℝ)^4 / damping t (degree j) 0 *
    E t P (fun U ↦ test m a n t U * angularSum
      (Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D.mid m hp)
      (runLength j t) (degree j) t U)

theorem signed_angular_error {n a : ℕ} (hm : m = n + n + 1) (hp : 0 < m) (ha : a ≤ n)
    {j B : ℕ} (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 0 < t) (hj : t ≤ j)
    (hn : 3 * depth j t + 2 * radius j < min a (n - a)) :
    |signedAngular hp a n j t - defectSlope χ t (m+1)| ≤ allowance B j := by
  have hr : runLength j t < min a (n - a) := by unfold runLength; omega
  have hd : 1/2 ≤ damping t (degree j) 0 :=
    (le_add_of_nonneg_left (by positivity)).trans (damping_lower ht.le _ _)
  have hp' : 0 < damping t (degree j) 0 := lt_of_lt_of_le (by norm_num) hd
  have hV : 16 * ((m+1 : ℕ) : ℝ)^4 ≤ (B:ℝ)^4 * Real.exp (3*j) := by
    have h := volume_le (N := boxFull4D (m+1)) (j := j) (B := B)
      (fun i ↦ by fin_cases i <;> exact hv)
    rw [card_site4D_full,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h
    exact h
  have hu : 64 * ((m+1 : ℕ) : ℝ)^4 / damping t (degree j) 0 ≤ 16 * ((B:ℝ)^4 * Real.exp (3*j)) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hd).trans ?_
    linarith only [hV, show 0 ≤ ((m+1 : ℕ) : ℝ)^4 by positivity]
  rw [signedAngular,projected_balance hm hp ha hr (degree j) ht,mul_add,
    abs_sub_comm,add_sub_cancel_left,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ 64 * ((m+1 : ℕ) : ℝ)^4 / damping t (degree j) 0)]
  refine (mul_le_mul hu (projected_terminal hm hp ha hk hv ht.le hj hn)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold allowance
  rw [show (j:ℝ)*(-19) = 3*j + -22*j by ring, Real.exp_add]
  ring

/-- The signed comparison permits independent choices of the two cutoffs.
The retained energy of the half box enters with a nonpositive sign. -/
theorem signed_angular_blocks (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (m n : ℕ) (hp : 0 < m), m = n + n + 1 →
      2 ^ (j + 1) ≤ m + 1 → 2 * (m + 1) ≤ 2 ^ j * B → ∀ t : ℝ, 0 < t → t ≤ j →
      ∀ a b k l : ℕ, 2 ^ k ≤ m + 1 → k ≤ l →
        signedAngular hp (n/2) n j t ≤
          (8*t)/(8*t+1) * spread (m+1) t a b l k +
          1728 * ((m+1 : ℕ) : ℝ)^4 / ((8*t+1) * 16^k) + allowance B j := by
  filter_upwards [eventually_inside_collar] with j h
  intro m n hp hm hL hv t ht hj a b k l hk hl
  rw [pow_succ] at hL
  obtain ⟨hr,hd⟩ := h n (by omega) t hj
  have hs := signed_angular_error hm hp (by omega : n/2 ≤ n)
    (by omega : radius j ≤ m+1) hv ht hj (by omega)
  have hu := mul_le_mul_of_nonneg_left (slope_upper (by omega : 2 ≤ m+1) ht a b hk hl)
    (by positivity : 0 ≤ 8*t/(8*t+1))
  rw [← mul_assoc,show 8*t/(8*t+1) * (1+1/(8*t)) = 1 by field_simp,
    one_mul,mul_add,show 8*t/(8*t+1) * (216 * ((m+1 : ℕ) : ℝ)^4 / (t * 16^k)) =
      1728 * ((m+1 : ℕ) : ℝ)^4 / ((8*t+1) * 16^k) by field_simp; ring] at hu
  linarith only [hu,(abs_le.mp hs).2]

end Angular

end
end Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
