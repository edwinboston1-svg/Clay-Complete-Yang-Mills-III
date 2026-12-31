/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D
import Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D

/-!
# The two covariant difference fields on the periodic SU(2) Wilson measure

The electric face occurs in both terms. Each term pairs it with one spatial face,
so charging the union of the three faces twice suffices even on a short period.
The centering uses the ordinary expectation at the origin. The exponential scale
here is proportional to the coupling and supplies no power of the ball radius.
The last section controls the total cost of tests supported on small six-staple
radii at arbitrary links, projected onto separately specified ball exteriors.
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

namespace Aperanton.WilsonContactHead

open Aperanton LatticeGaugeModel4D Klitys ClayYangMillsDefs ContinuumRungBridge4D
open Peristrophe ClaySpecLatticeVariance4D UVCompositeOperatorLocalization4D
open RescaledScheduleGroundedBridge4D TwoLoopRescaledSchedule4D
open WilsonTimeSymmetries4D BallConditionalJensenAndAllOrderMoments4D
open NestedBallConditionalTowerLaw4D NestedBallMartingaleMGFAndShellVariance4D
open LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
open Aperanton.SU2StapledNormalizer4D (chi)
local notation "G" => SU2Group

variable {M : ℕ} [NeZero M] {β : ℝ}

private theorem projection_bound (r : ℕ) (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ymExpect4D G chi β (cube4 M)
        (fun U ↦ Real.exp (a * |ballCondExpect G chi β M r z Φ U - c|)) ≤
      ymExpect4D G chi β (cube4 M) (fun U ↦ Real.exp (a * |Φ U - c|)) := by
  have hs : Continuous chi := continuous_charPlaq G su2FundRep
  let h : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Φ U - c
  have hh : Continuous h := hΦ.sub continuous_const
  have hcond := (continuous_ballCondExpect G hs β M r z hΦ).2
  have hL : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |ballCondExpect G chi β M r z Φ U - c|)) :=
    Real.continuous_exp.comp (continuous_const.mul (hcond.sub continuous_const).abs)
  have hF : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (a * |h U|)) :=
    Real.continuous_exp.comp (continuous_const.mul hh.abs)
  have hR := (continuous_ballCondExpect G hs β M r z hF).2
  refine (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M) hL hR ?_).trans_eq
    (ymExpect4D_ballCondExpect_eq G hs β z hF)
  intro U
  have he : ballCondExpect G chi β M r z h U = ballCondExpect G chi β M r z Φ U - c := by
    have eq : h = fun V ↦ -c + 1 * Φ V := by funext V; dsimp [h]; ring
    rw [eq, ballCondExpect_affine G hs β z hΦ (-c) 1 U]
    ring
  rw [← he]
  exact ballCondExpect_exp_abs_le G hs β z hh ha U

/-- Any contact face set, with its *ordinary* projected total deficit.
The exponent is independent of its size. The expense is per distinct face. -/
theorem projected_charge (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i)
    (P : Finset (Plaquette4D (cube4 M))) (r : ℕ) (z : Site4D (cube4 M)) :
    ymExpect4D G chi β (cube4 M) (fun U ↦
      Real.exp (β / 48 * ballCondExpect G chi β M r z (charge P) U)) ≤
      Real.exp (siteCost / 6) ^ P.card := by
  have hs : Continuous chi := continuous_charPlaq G su2FundRep
  have h := ymExpect4D_exp_ballCondExpect_sub_const_le G hs β (R := r) z
    (charge_cont P) 0 (β / 48)
  simp only [sub_zero] at h
  exact h.trans (joint_moment n hN n' hn' ht hside P)

/-- In particular (1,2) and (2,3). The centering is at the original
torus mean at zero. There is no division of the exponent by the radius. -/
theorem projected_head (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i) {k l : Fin 4}
    (hk : 0 < k) (hkl : k < l) (r : ℕ) (z : Site4D (cube4 M)) :
    ymExpect4D G chi β (cube4 M) (fun U ↦ Real.exp (β / 384 *
      |ballCondExpect G chi β M r z (raw k l z) U - fieldMean chi β (cube4 M) (raw k l)|)) ≤
      Real.exp (siteCost / 6) ^ 6 :=
  (projection_bound (β := β) (a := β / 384) r z (raw_cont k l z)
    (fieldMean chi β (cube4 M) (raw k l)) (by positivity)).trans
    (centered_mgf n hN n' hn' ht hside hk hkl z)

/-- The same estimate for the actual centered annulus observable. -/
theorem annulus_head (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i) {k l : Fin 4}
    (hk : 0 < k) (hkl : k < l) {r : ℕ} (hr : 1 ≤ r) (z : Site4D (cube4 M)) :
    ymExpect4D G chi β (cube4 M) (fun U ↦ Real.exp (β / 384 *
      |annulusCondCentred G chi β M r (raw k l) z U|)) ≤
      Real.exp (siteCost / 6) ^ 6 := by
  have hs : Continuous chi := continuous_charPlaq G su2FundRep
  exact (ymExpect4D_exp_abs_annulusCondCentred_le G hs β hr (ψ := raw k l) z
    (raw_cont k l z) (a := β / 384) (by positivity)).trans
      (projected_head n hN n' hn' ht hside hk hkl r z)

end Aperanton.WilsonContactHead

namespace Aperanton.WilsonContactHead

open Aperanton.LatticeGaugeModel4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D (spin)
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D (via)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (pull patch_to_box)
open Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D
  (box mass weight weight_cont full_box_moment)
open Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D (core_inside)
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul)

noncomputable section

/-- The joint length of the six actual transports for a link in any direction.
The other three directions are ordered by the remaining entries of σ. -/
def six {N : Fin 4 → ℕ} (x : Site4D N) (σ : Equiv.Perm (Fin 4))
    (U : Link4D N → SU2Group) : ℝ :=
  ‖∑ i, spin (via (pull x σ U) 0 i)‖


section Octahedron

open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (Frame spin_unit act)
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D (twice swivel face_comparison)
open Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D (patch eval_patch)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (cost pull_time pull_space)

/-- Retain the radius in the estimate before specializing its threshold. -/
private theorem shell_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Arm → E) (hu : ∀ i, ‖u i‖ = 1)
    (x : Arm → Arm → E) (hx : ∀ i j, ‖x i j‖ = 1) (y : Arm → Arm → E) (z : Arm → ℝ)
    (hy : ∀ i, ∃ A : E →ₗ[ℝ] E, (∀ v, ‖A v‖ = ‖v‖) ∧
      (∀ v, ‖motion A v‖ ≤ z i * ‖v‖) ∧ ∀ j, y i j = A (x i j))
    {v : E} (hv : ‖v‖ = 1) {s : ℝ} (h : ‖∑ i, u i‖ ≤ s) :
    1089 / 50 - 2 * s - 26 / 25 * s ^ 2 ≤ ∑ i, ‖u i - v‖ ^ 2 + shell u x y z := by
  have he : ∑ i, ‖u i - v‖ ^ 2 = 12 - 2 * inner ℝ (∑ i, u i) v := by
    simp only [norm_sub_sq_real, hu, hv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, arm_count, nsmul_eq_mul, Nat.cast_ofNat,
      ← Finset.mul_sum, sum_inner]
    ring
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (∑ i, u i) v)
  rw [hv, mul_one] at hh
  have hi := edges u hu x hx y
  rw [floor_sum] at hi
  have hn : 0 ≤ ∑ i, ‖rim u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [he]
  unfold shell
  linarith only [hi, rows u hu x y z hy, rim_pair u, hn, sq_nonneg ‖∑ i, u i‖, hh,
    h, pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem six_energy (v : SU2Group) (u d : Arm → SU2Group)
    (x : Arm → Arm → SU2Group) (a : Arm → Frame)
    {s : ℝ} (h : ‖∑ i, spin (u i)‖ ≤ s) :
    1089 / 50 - 2 * s - 26 / 25 * s ^ 2 ≤ energy v u d x a := by
  let y := fun i j ↦ spin (act (a i) (x i j))
  have he := shell_radius (fun i ↦ spin (u i)) (fun _ ↦ spin_unit _)
    (fun i j ↦ spin (x i j)) (fun _ _ ↦ spin_unit _) y
    (fun i ↦ displacement (a i)) (fun i ↦ frame_shift (a i) (x i)) (spin_unit v) h
  refine he.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact Finset.sum_le_sum fun i _ ↦ row_le (u i) (d i) (x i) (a i) i

/-- Every link, including ones outside the decimation cover. The cost is
21.215 at radius 1/4 and exceeds the four-volume exponent at radius 1/10. -/
theorem six_charge {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, 5 ≤ N i)
    (x : Site4D N) (σ : Equiv.Perm (Fin 4)) (U : Link4D N → SU2Group)
    {s : ℝ} (hs : six x σ U ≤ s) :
    1089 / 50 - 2 * s - 26 / 25 * s ^ 2 ≤ mass Finset.univ x U := by
  have he : 1089 / 50 - 2 * s - 26 / 25 * s ^ 2 ≤ ∑ q ∈ patch, cost x σ U q := by
    rw [eval_patch, ← pull_time, ← pull_space]
    let P := pull x σ U
    exact (six_energy (P.t 0 0) (via P 0) (fun i ↦ twice P 0 i i) (twice P 0)
      (swivel P) hs).trans (face_comparison P)
  exact he.trans (patch_to_box x σ hN U (box Finset.univ x) (core_inside x))

end Octahedron

/-- A signed, possibly field-dependent test supported at small joint radius.
The price is local even when the volume is much larger than the contact.
The law in this conclusion is the ordinary periodic law. -/
theorem six_test {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (q : Fin 4 → ℕ),
      (∀ i, N i = 16 * q i) → ∀ (β s : ℝ), 0 ≤ β → ∀ (x : Site4D N)
      (σ : Equiv.Perm (Fin 4)) (f : (Link4D N → SU2Group) → ℝ), Continuous f →
      (∀ U, |f U| ≤ 1) → (∀ U, s < six x σ U → f U = 0) →
      ymExpect4D SU2Group chi β N (fun U ↦ |f U|) ≤
        Real.exp (C - ((1089 / 50 - 2 * s - 26 / 25 * s ^ 2) - δ) * β) := by
  obtain ⟨C,hC⟩ := full_box_moment hδ
  refine ⟨C,?_⟩
  intro N _ q hq β s hβ x σ f hf hb hz
  have hN (i) : 5 ≤ N i := by have := NeZero.pos (N i); have := hq i; omega
  have hc : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  refine le_trans (b := Real.exp (-((1089 / 50 - 2 * s - 26 / 25 * s ^ 2)) * β) *
    ymExpect4D SU2Group chi β N (weight Finset.univ x β)) ?_ ?_
  · rw [← ymExpect4D_const_mul]
    refine ymExpect4D_mono SU2Group hc β N hf.abs
      (continuous_const.mul (weight_cont _ _ _)) ?_
    intro U
    rcases le_or_gt (six x σ U) s with h|h
    · refine (hb U).trans ?_
      rw [weight, ← Real.exp_add, Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left (six_charge hN x σ U h) hβ]
    · rw [hz U h, abs_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  · refine (mul_le_mul_of_nonneg_left (hC N q hq x β hβ) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))

open Aperanton LatticeGaugeModel4D Klitys ClayYangMillsDefs ContinuumRungBridge4D
open Peristrophe ClaySpecLatticeVariance4D UVCompositeOperatorLocalization4D
open RescaledScheduleGroundedBridge4D TwoLoopRescaledSchedule4D
open BallConditionalJensenAndAllOrderMoments4D NestedBallConditionalTowerLaw4D
local notation "G" => SU2Group

/-- Different radii, centers and signed probes on the same ordinary field.
The extensive factor counts the requested rows only, with repetitions. -/
theorem six_projected_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (M : ℕ) [NeZero M] (q : Fin 4 → ℕ),
      (∀ i, cube4 M i = 16 * q i) → ∀ (β s : ℝ), 0 ≤ β → ∀ (n : ℕ)
      (x z : Fin n → Site4D (cube4 M)) (σ : Fin n → Equiv.Perm (Fin 4))
      (r : Fin n → ℕ) (f : Fin n → (Link4D (cube4 M) → G) → ℝ),
      (∀ i, Continuous (f i)) → (∀ i U, |f i U| ≤ 1) →
      (∀ i U, s < six (x i) (σ i) U → f i U = 0) →
      ymExpect4D G chi β (cube4 M) (fun U ↦
        ∑ i, |ballCondExpect G chi β M (r i) (z i) (f i) U|) ≤
        n * Real.exp (C - ((1089 / 50 - 2 * s - 26 / 25 * s ^ 2) - δ) * β) := by
  obtain ⟨C,hC⟩ := six_test hδ
  refine ⟨C,?_⟩
  intro M _ q hq β s hβ n x z σ r f hf hb hz
  have hc : Continuous chi := continuous_charPlaq G su2FundRep
  let F (i : Fin n) (U : Link4D (cube4 M) → G) :=
    |ballCondExpect G chi β M (r i) (z i) (f i) U|
  have hF (i) : Continuous (F i) :=
    (continuous_ballCondExpect G hc β M (r i) (z i) (hf i)).2.abs
  have he (i) : ymExpect4D G chi β (cube4 M) (F i) ≤
      Real.exp (C - ((1089 / 50 - 2 * s - 26 / 25 * s ^ 2) - δ) * β) := by
    refine le_trans ?_ (hC (cube4 M) q hq β s hβ (x i) (σ i) (f i) (hf i) (hb i) (hz i))
    exact (ymExpect4D_mono G hc β (cube4 M) (hF i)
      (continuous_ballCondExpect G hc β M (r i) (z i) (hf i).abs).2
      (abs_ballCondExpect_le_ballCondExpect_abs G hc β (z i) (hf i))).trans_eq
      (ymExpect4D_ballCondExpect_eq G hc β (z i) (hf i).abs)
  change ymExpect4D G chi β (cube4 M) (fun U ↦ ∑ i, F i U) ≤ _
  rw [Peristrophe.ymExpect4D_sum hc β Finset.univ F (fun i _ ↦ hF i)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end Aperanton.WilsonContactHead
