/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
import Aperanton.GaugeCurvatureDualAndStress4D
import Aperanton.UVCompositeOperatorLocalization4D
import Aperanton.CarrierSmallBallRate4D

/-!
# Exterior comparison of the twenty-four Wilson faces in a unit cube

At each corner reflect the axes that point backwards. This places
the six incident plaquettes at one site in the new coordinates.
The sum of their principal terms is constant up to the diagonal
heat return. Sum over corners with multiplicity four per face.
-/

namespace Aperanton.TheFourLocalInteractionTermsOfTheWilsonCubeAgainstItsExterior4D

open Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe
open Aperanton.LatticeGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep loss)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (Plane as_loss)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face_norm)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (lossAt)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
  (traceError depth)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (radius)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (moved)
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.CarrierSmallBallRate4D (charPlaq_one_dim)
open Aperanton.ClayCompleteJaffeWittenTarget4D (shiftSite4D_eq_add_single)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ
variable {M : ℕ} [NeZero M]
local notation "Λ" => Site4D (cube4 M)
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "I₄" => (Fin 4 → Bool)
def turn (ε : I₄) (U : Ω) : Ω := actConfIso G (signElem ε) U

def undo (ε : I₄) (U : Ω) : Ω := actConfIso G (signElem ε)⁻¹ U

def start (ε : I₄) : Λ := actCellIso (signElem ε) 0

omit [NeZero M] in
theorem turn_undo (ε : I₄) (U : Ω) : turn ε (undo ε U) = U := by
  unfold turn undo
  erw [← actConfIso_mul,mul_inv_cancel,actConfIso_one]

omit [NeZero M] in
theorem undo_turn (ε : I₄) (U : Ω) : undo ε (turn ε U) = U := by
  unfold turn undo
  erw [← actConfIso_mul,inv_mul_cancel,actConfIso_one]

omit [NeZero M] in
theorem turn_cont (ε : I₄) : Continuous (turn (M := M) ε) :=
  continuous_actConf G _ (isoCompat M (signElem ε))

omit [NeZero M] in
theorem undo_cont (ε : I₄) : Continuous (undo (M := M) ε) :=
  continuous_actConf G _ (isoCompat M (signElem ε)⁻¹)

theorem mean_turn (ε : I₄) (t : ℝ) (f : Ω → ℝ) :
    E t (cube4 M) (fun U ↦ f (turn ε U)) = E t (cube4 M) f :=
  ymExpect4D_actConfIso G (L := M) _ (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) t f

theorem mean_undo (ε : I₄) (t : ℝ) (f : Ω → ℝ) :
    E t (cube4 M) (fun U ↦ f (undo ε U)) = E t (cube4 M) f :=
  ymExpect4D_actConfIso G (L := M) _ (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) t f

def corner (ε : I₄) (p : Plane) (U : Ω) :=
  χ (orientedCornerPlaq U 0 ε p.val.1 p.val.2)

omit [NeZero M] in
theorem zero_corner (x : Λ) (p : Plane) (U : Ω) :
    χ (orientedCornerPlaq U x (fun _ ↦ false) p.val.1 p.val.2) =
      χ (plaquetteHolonomy4D U (x,p)) := by
  have hf (i : Fin 4) : Function.update (fun _ : Fin 4 ↦ false) i false =
      (fun _ ↦ false) := by funext k; by_cases h : k = i <;> simp [h]
  have hs : cubeShiftSite x (fun _ ↦ false) = x := by
    funext k
    simp [cubeShiftSite_apply]
  rw [s_orientedCornerPlaq_eq_plaquetteHolonomy4D χ (charPlaq_conj G su2FundRep)
    U x _ p.property,hf,hf,hs]

omit [NeZero M] in
theorem corner_eq (ε : I₄) (p : Plane) (U : Ω) :
    χ (plaquetteHolonomy4D (turn ε U) (start ε,p)) = corner ε p U := by
  have he : actCorner (signElem ε) ε = fun _ ↦ false := by
    funext k
    change (ε k).xor (ε k) = false
    cases ε k <;> rfl
  rw [← zero_corner,← he]
  unfold turn actConfIso start actCellIso
  erw [orientedCornerPlaq_actConf (signElem ε) (cube4Compat M (signElem ε)) U 0 ε]
  split
  · rw [charPlaq_inv]
    rfl
  rfl

omit [NeZero M] in
theorem loss_corner (ε : I₄) (p : Plane) (U : Ω) :
    lossAt (turn ε U) p.val.1 p.val.2 (start ε) = 2 - corner ε p U := by
  rw [lossAt,face_norm,← as_loss (turn ε U) p.property,loss]
  rw [← corner_eq]

omit [NeZero M] in
theorem plane_cube (U : Ω) :
    ∑ p : Plane, cubePlanePlaqAvg χ 0 U p.val.1 p.val.2 = 6 * plaqCubeCellField χ 0 U := by
  have hh := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField χ
    (charPlaq_conj G su2FundRep) (charPlaq_inv G su2FundRep) 0 U
  have he := cubePlanePlaqAvg_symm χ (charPlaq_inv G su2FundRep) 0 U
  simp only [Fin.sum_univ_four,cubePlanePlaqAvg_diag] at hh
  rw [sum_planes]
  linarith only [hh,he 0 1,he 0 2,he 0 3,he 1 2,he 1 3,he 2 3]

omit [NeZero M] in
theorem corner_sum (U : Ω) (p : Plane) :
    ∑ ε : I₄, corner ε p U = 32 * cubePlanePlaqAvg χ 0 U p.val.1 p.val.2 := by
  have hu : χ 1 = 2 := by simpa using charPlaq_one_dim su2FundRep
  rw [cubePlanePlaqAvg,ite_eq_right p.property.ne,hu]
  unfold corner
  ring

omit [NeZero M] in
theorem cube_identity (U : Ω) :
    (∑ ε : I₄, sumLoss (start ε) (turn ε U)) = 192 * (1 - plaqCubeCellField χ 0 U) := by
  unfold sumLoss
  rw [sum_comm]
  simp_rw [loss_corner,sum_sub_distrib,corner_sum]
  have hc : Fintype.card I₄ = 16 := by decide
  rw [← mul_sum,plane_cube]
  rw [sum_planes]
  simp [hc]
  ring

def rad (x : Λ) := torusInfDist M 0 x

theorem radial : Radius (rad (M := M)) := by
  have he (x : Λ) (i : Fin 4) : torusInfDist M x (x + unitStep i) ≤ 1 := by
    simpa only [shiftSite4D_eq_add_single,unitStep] using torusInfDist_shiftSite4D_le_one x i
  constructor
  · intro x i
    refine (torusInfDist_triangle 0 (x + unitStep i) x).trans (add_le_add le_rfl ?_)
    rw [torusInfDist_symm]
    exact he x i
  intro x i
  refine (torusInfDist_triangle 0 (x - unitStep i) x).trans (add_le_add le_rfl ?_)
  have hh := he (x - unitStep i) i
  rw [show x - unitStep i + unitStep i = x by exact sub_add_cancel _ _] at hh
  exact hh

omit [NeZero M] in
theorem start_close (ε : I₄) : rad (start (M := M) ε) ≤ 1 := by
  unfold rad torusInfDist
  refine Finset.sup_le fun i _ ↦ ?_
  change torusCoordDist M 0 (if ε i then - (0 : ZMod M) - 1 else 0) ≤ 1
  unfold torusCoordDist
  apply min_le_of_left_le
  cases ε i
  · simp
  simpa only [ite_true,neg_zero,zero_sub,neg_neg,ZMod.val_one_eq_one_mod] using
    Nat.mod_le 1 M

omit [NeZero M] in
theorem reflected_distance (ε : I₄) (x : Λ) :
    rad (actSite (signElem ε) (signElemCompat ε (cube4 M)) x) = rad x := by
  unfold rad torusInfDist
  refine sup_congr rfl fun i _ ↦ ?_
  change torusCoordDist M 0 (if ε i then -(x i) else x i) = torusCoordDist M 0 (x i)
  have h (u : ZMod M) : torusCoordDist M 0 (-u) = torusCoordDist M 0 u := by
    simp [torusCoordDist,min_comm]
  cases ε i
  · rfl
  exact h (x i)

theorem pull_dist (ε : I₄) (e : Link4D (cube4 M)) :
    rad e.1 ≤ rad (pullLink (signElem ε)⁻¹ (cube4Compat M (signElem ε)⁻¹) e).1 + 1 := by
  let g := (signElem ε)⁻¹
  let y := actSite g⁻¹ (invCompat (N := cube4 M) (N' := cube4 M) (cube4Compat M g)) e.1
  have he : rad y = rad e.1 := by
    have hy : y = actSite (signElem ε) (signElemCompat ε (cube4 M)) e.1 :=
      actSite_congr_elem (inv_inv (signElem ε)) _ _ _
    rw [hy,reflected_distance]
  rw [← he]
  unfold pullLink
  dsimp only
  split
  · let d := g.perm e.2
    change rad y ≤ rad (backSite y d) + 1
    have hh : backSite y d = y - unitStep d := by
      have hs := shiftSite4D_backSite y d
      rw [shiftSite4D_eq_add_single] at hs
      exact eq_sub_of_add_eq hs
    rw [hh]
    exact (radial (M := M)).neg y d
  exact Nat.le_succ _

def ExteriorTo (R : ℕ) (H : Ω → ℝ) :=
  ∀ U W : Ω, (∀ e, ¬ ballLinkPred M R 0 e → U e = W e) → H U = H W

theorem exterior_corner (ε : I₄) {H : Ω → ℝ} {n R : ℕ}
    (hh : ExteriorTo R H) (hn : n + 2 ≤ R) :
    Beyond rad (rad (start (M := M) ε) + n) (fun U ↦ H (undo ε U)) := by
  intro j x hx a s U
  refine hh _ _ fun e he ↦ ?_
  have hq : ¬rad e.1 ≤ R := he
  have hp : pullLink (signElem ε)⁻¹ (cube4Compat M (signElem ε)⁻¹) e ≠ (x,j) := by
    intro h
    have hl := pull_dist ε e
    rw [h] at hl
    have hs := start_close (M := M) ε
    change rad e.1 ≤ rad x + 1 at hl
    omega
  unfold undo actConfIso actConf moved linkRightMul
  erw [Function.update_of_ne hp]
  rfl

def value (ε : I₄) (U : Ω) := sumLoss (start ε) (turn ε U)
def localRead (ε : I₄) (n : ℕ) (t : ℝ) (U : Ω) := sumRead (start ε) n t (turn ε U)
def localHigh (ε : I₄) (n : ℕ) (t : ℝ) (U : Ω) := interaction (start ε) n t (turn ε U)
def localTail (ε : I₄) (n : ℕ) (t : ℝ) (U : Ω) := remnant (start ε) n t (turn ε U)

theorem pull_mean (ε : I₄) (t : ℝ) (H f : Ω → ℝ) :
    E t (cube4 M) (fun U ↦ H U * f (turn ε U)) =
      E t (cube4 M) (fun U ↦ H (undo ε U) * f U) := by
  have he := mean_turn ε t (fun U ↦ H (undo ε U) * f U)
  simpa only [undo_turn] using he

theorem one_corner (ε : I₄) (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t)
    {H : Ω → ℝ} {n R : ℕ} (hc : Continuous H) (hh : ExteriorTo R H) (hn : n + 2 ≤ R) :
    E t (cube4 M) (fun U ↦ H U * value ε U) =
      E t (cube4 M) (fun U ↦ H U * localRead ε n t U) := by
  unfold value localRead
  rw [pull_mean ε t H (sumLoss (start ε)),pull_mean ε t H (sumRead (start ε) n t)]
  exact against_exterior _ (fun _ ↦ hM) ht n radial (hc.comp (undo_cont ε))
    (exterior_corner ε hh hn)

def cubeHigh (n : ℕ) (t : ℝ) (U : Ω) := (192:ℝ)⁻¹ * ∑ ε, localHigh ε n t U
def cubeTail (n : ℕ) (t : ℝ) (U : Ω) := (192:ℝ)⁻¹ * ∑ ε, localTail ε n t U
def cubeReading (n : ℕ) (t : ℝ) (U : Ω) := 1 - (192:ℝ)⁻¹ * ∑ ε, localRead ε n t U

theorem cubeHigh_cont (n : ℕ) (t : ℝ) : Continuous (cubeHigh (M := M) n t) := by
  refine continuous_const.mul (continuous_finsetSum _ fun ε _ ↦ ?_)
  exact (interaction_cont (start ε) n t).comp (turn_cont ε)

theorem cubeTail_cont (n : ℕ) (t : ℝ) : Continuous (cubeTail (M := M) n t) := by
  refine continuous_const.mul (continuous_finsetSum _ fun ε _ ↦ ?_)
  exact (remnant_cont (start ε) n t).comp (turn_cont ε)

theorem cubeReading_cont (n : ℕ) (t : ℝ) : Continuous (cubeReading (M := M) n t) := by
  refine continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun ε _ ↦ ?_))
  exact (sumRead_cont (start ε) n t).comp (turn_cont ε)

theorem reading_form (n : ℕ) (t : ℝ) (U : Ω) :
    cubeReading n t U = 1 - 3/4 * (2*t)⁻¹ - cubeHigh n t U - cubeTail n t U := by
  have hc : Fintype.card I₄ = 16 := by decide
  unfold cubeReading cubeHigh cubeTail localRead localHigh localTail
  simp_rw [site_split]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,nsmul_eq_mul]
  push_cast
  ring

theorem expectation_over_corners (t : ℝ) {H : Ω → ℝ} (hc : Continuous H)
    (f : I₄ → Ω → ℝ) (hf : ∀ ε, Continuous (f ε)) :
    E t (cube4 M) (fun U ↦ H U * (1 - (192:ℝ)⁻¹ * ∑ ε, f ε U)) =
      E t (cube4 M) H - (192:ℝ)⁻¹ * ∑ ε, E t (cube4 M) (fun U ↦ H U * f ε U) := by
  have hχ := continuous_charPlaq G su2FundRep
  let g (ε : I₄) (U : Ω) := H U * f ε U
  have hg (ε : I₄) (_ : ε ∈ univ) : Continuous (g ε) := hc.mul (hf ε)
  have hb : Continuous (fun U ↦ (192:ℝ)⁻¹ * ∑ ε, g ε U) :=
    continuous_const.mul (continuous_finsetSum _ hg)
  have he (U : Ω) : H U * (1 - (192:ℝ)⁻¹ * ∑ ε, f ε U) =
      H U - (192:ℝ)⁻¹ * ∑ ε, g ε U := by
    unfold g
    rw [← mul_sum]
    ring
  simp_rw [he]
  rw [ymExpect4D_sub G hχ t (cube4 M) hc hb,ymExpect4D_const_mul,ymExpect4D_sum hχ t univ g hg]

theorem exterior_cube (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) {H : Ω → ℝ} {n R : ℕ}
    (hc : Continuous H) (hh : ExteriorTo R H) (hn : n + 2 ≤ R) :
    E t (cube4 M) (fun U ↦ H U * plaqCubeCellField χ 0 U) =
      E t (cube4 M) (fun U ↦ H U * cubeReading n t U) := by
  have he (U : Ω) : plaqCubeCellField χ 0 U = 1 - (192:ℝ)⁻¹ * ∑ ε, value ε U := by
    unfold value
    rw [cube_identity]
    ring
  have hv (ε : I₄) : Continuous (value (M := M) ε) :=
    (sumLoss_cont (start ε)).comp (turn_cont ε)
  have hr (ε : I₄) : Continuous (localRead (M := M) ε n t) :=
    (sumRead_cont (start ε) n t).comp (turn_cont ε)
  simp_rw [he,cubeReading]
  rw [expectation_over_corners t hc value hv,
    expectation_over_corners t hc (fun ε ↦ localRead ε n t) hr]
  exact congrArg (fun x ↦ E t (cube4 M) H - (192:ℝ)⁻¹ * x)
    (sum_congr rfl fun ε _ ↦ one_corner ε hM ht hc hh hn)

theorem tail_estimate (hM : 2 ≤ M) {j B : ℕ} (hk : radius j ≤ M)
    (hv : M ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 2 ≤ t) :
    E t (cube4 M) (fun U ↦ |cubeTail (depth j t + depth j t) t U|) ≤
      11/4 * traceError B j := by
  let n := depth j t + depth j t
  let f (ε : I₄) (U : Ω) := |localTail ε n t U|
  have he (ε : I₄) (_ : ε ∈ univ) : Continuous (f ε) :=
    ((remnant_cont (start ε) n t).comp (turn_cont ε)).abs
  have hh (ε : I₄) : E t (cube4 M) (f ε) ≤ 33 * traceError B j := by
    refine le_trans (le_of_eq ?_) (remnant_mean (N := cube4 M) (start ε)
      (fun _ ↦ hM) (fun _ ↦ hk) (fun _ ↦ hv) ht)
    exact mean_turn ε t (fun U : Ω ↦ |remnant (start ε) n t U|)
  have ha : Continuous (fun U ↦ (192:ℝ)⁻¹ * ∑ ε, f ε U) :=
    continuous_const.mul (continuous_finsetSum _ he)
  have hd (U : Ω) : |cubeTail n t U| ≤ (192:ℝ)⁻¹ * ∑ ε, f ε U := by
    rw [cubeTail,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (192:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  have hχ := continuous_charPlaq G su2FundRep
  refine (ymExpect4D_mono G hχ t (cube4 M) (cubeTail_cont n t).abs ha hd).trans ?_
  rw [ymExpect4D_const_mul,ymExpect4D_sum hχ t univ f he]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun ε _ ↦ hh ε)) (by positivity :
    0 ≤ (192:ℝ)⁻¹)).trans_eq ?_
  rw [sum_const,card_univ,show Fintype.card I₄ = 16 by decide,nsmul_eq_mul]
  push_cast
  ring

end
end Aperanton.TheFourLocalInteractionTermsOfTheWilsonCubeAgainstItsExterior4D
