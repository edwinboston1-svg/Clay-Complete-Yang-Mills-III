/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LogSquaredControlOfTheInteractingMagneticGreenSum4D

/-!
# Orthogonality after transport and a magnetic estimate on a whole slice

Two forward paths may intersect, use the same edges and have
arbitrary transverse lengths. For a force in direction j choose
the endpoint farther along j. Before either path winds in j, the
outgoing link there occurs in neither transport. Integration by
parts therefore kills the cross term at separated endpoints.

Reflect the normal plaquette about the slice of its base. The
other plaquettes in the same link force lie on the slice.
Reflection positivity compares the sum of the two normal magnetic
readings with the full force. The comparison holds after any
linear combination of transports in the slice.
-/

namespace Aperanton.OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep unit_val)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D
  (u_cont Plane quat_cont square)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (Traceless)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.LatticeGroup4D
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (terminalPart residue)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (terminal_cont)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D
  (same_step field_mean mass_green fall_green after_green green_pos)
open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (potential potential_cont)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (cauchy)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.AnAllTimeBoundForTheTangentTraceOfTheWilsonCurvature4D (identity)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
  (sum_add_right_eq)
open Aperanton.Peristrophe (shiftConfig shiftConfig_apply ymExpect4D_shiftConfig)

open Aperanton.AreaDecayOfMagneticAveragesOnDyadicWilsonSquares4D renaming moment → avgMass

open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (nat_eq)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (part_value)
open Aperanton.NonpositiveMagneticCorrelationsAlongEveryWilsonLine4D
  (reflected_vector reversed_transverse reflect_other)
open Aperanton.TheExactWilsonResponseAtEveryCovariantHeatTime4D (link_varies changeLink)
open Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
  (Test one divAt tangent_length)
open Aperanton.TheWilsonResponseOfTheAdjointMagneticFieldThroughEveryHeatStep4D
  (pure_orthogonal)
set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "D" => inner ℝ
local notation "E" => ymExpect4D G χ
variable {N : Fin 4 → ℕ}
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)
local notation "F" => ((Link4D N → G) → Site4D N → ℍ)
local notation "V" => (Fintype.card (Site4D N) : ℝ)

variable [∀ a, NeZero (N a)]

def stress (j : Fin 4) (U : Ω) := force U j

omit [∀ a, NeZero (N a)] in
theorem stress_pure (j : Fin 4) (U : Ω) : Traceless (stress j U) :=
  fun _ ↦ Quaternion.re_im _

def fixedPart (j : Fin 4) (x : Λ) (U : Ω) :=
  current U j x - (6:ℝ) • u U j x

omit [∀ a, NeZero (N a)] in
theorem off_part (hN : ∀ i, 2 ≤ N i) (j : Fin 4) (x : Λ) :
    Fixed j x (fixedPart j x) := by
  have hg (U : Ω) : fixedPart j x U =
      ∑ i ∈ univ.erase j, (-fw U j i (u U j) x - bw U j i (u U j) x) := by
    unfold fixedPart current
    rw [lap_val]
    have h (i : Fin 4) : part U j i (u U j) x = (2:ℝ) • u U j x +
        (-fw U j i (u U j) x - bw U j i (u U j) x) := by rw [part,two_smul]; abel
    simp_rw [h]
    rw [sum_add_distrib,sum_const,show (univ.erase j).card = 3 by simp,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  intro a s U
  rw [hg,hg]
  refine sum_congr rfl fun i hi ↦ ?_
  have hh := (mem_erase.mp hi).1
  have hf : x + unitStep i ≠ x := fun h ↦ unit_not_zero hN i (add_eq_left.mp h)
  have hb : x - unitStep i ≠ x := fun h ↦ unit_not_zero hN i (sub_eq_self.mp h)
  rw [fw,fw,bw,bw,unchanged j hf,unchanged j hb]
  simp only [u,← off_move j x a s U _ i hh]

omit [∀ a, NeZero (N a)] in
theorem load_nonneg (U : Ω) (j : Fin 4) (x : Λ) : 0 ≤ loadAt U j x := by
  simp only [loadAt,current,lap_val,inner_sum]
  refine sum_nonneg fun i _ ↦ ?_
  have hh := part_value U j i x
  unfold square at hh
  linarith only [hh,sq_nonneg (‖grad U (unitStep j) i (u U j) x‖),
    sq_nonneg (‖grad U (unitStep j) i (u U j) (x-unitStep i)‖)]

omit [∀ a, NeZero (N a)] in
theorem force_square (U : Ω) (j : Fin 4) (x : Λ) :
    ‖current U j x‖^2 = loadAt U j x ^ 2 + ‖stress j U x‖^2 := by
  have hh := norm_split (current U j x * (u U j x)⁻¹)
  rw [norm_mul,norm_inv,length_u,inv_one,mul_one] at hh
  have hl : loadAt U j x = (current U j x * (u U j x)⁻¹).re := by
    rw [loadAt,real_inner_comm,Quaternion.inner_def,unit_star (length_u _ _ _)]
  rw [hl,stress,force]
  exact hh

omit [∀ a, NeZero (N a)] in
theorem contact_value (U : Ω) (j : Fin 4) (x : Λ) (t : ℝ) :
    D (noise t U j x) (fixedPart j x U) =
      ‖stress j U x‖^2 + (3/(2*t)) * (loadAt U j x - 6) := by
  rw [fixedPart,inner_sub_right,real_inner_smul_right,noise_on_spin,
    noise,Pi.sub_apply,drift,inner_sub_left,real_inner_self_eq_norm_sq,force_square,
    real_inner_smul_left]
  unfold loadAt
  ring

theorem contact (hN : ∀ i, 2 ≤ N i) (j : Fin 4) (x : Λ) {t : ℝ} (ht : 0 < t) :
    t * E t N (fun U ↦ ‖stress j U x‖^2) + 3/2 * E t N (fun U ↦ loadAt U j x) = 9 := by
  have hc := continuous_charPlaq G su2FundRep
  have hf : Continuous (fixedPart (N := N) j x) :=
    (current_cont _ _).sub ((u_cont j x).const_smul (6:ℝ))
  have hg : Continuous (fun U : Ω ↦ 3/(2*t) * (loadAt U j x - 6)) :=
    continuous_const.mul ((load_cont _ _).sub continuous_const)
  have hh := zero_against_fixed hN hf (off_part hN j x) ht
  simp_rw [contact_value] at hh
  have hm : Continuous (fun U : Ω ↦ ‖stress j U x‖^2) := (force_cont j x).norm.pow 2
  rw [ymExpect4D_add G hc t N hm hg,ymExpect4D_const_mul,
    ymExpect4D_sub G hc t N (load_cont j x) continuous_const,ymExpect4D_const G hc] at hh
  field_simp at hh
  linarith only [hh]

theorem force_mean (hN : ∀ i, 2 ≤ N i) (j : Fin 4) (x : Λ) {t : ℝ} (ht : 0 < t) :
    t * E t N (fun U ↦ ‖stress j U x‖^2) ≤ 9 := by
  have hc := continuous_charPlaq G su2FundRep
  have hh := ymExpect4D_mono G hc t N continuous_const (load_cont j x)
    (fun U ↦ load_nonneg U j x)
  rw [ymExpect4D_const G hc] at hh
  linarith only [contact hN j x ht,hh]

theorem vanishing (hN : ∀ i, 2 ≤ N i) {j : Fin 4} {x : Λ} {H : Ω → ℍ}
    (hc : Continuous H) (hp : ∀ U, (H U).re = 0) (hf : Fixed j x H)
    {t : ℝ} (ht : 0 < t) :
    E t N (fun U ↦ D (stress j U x) (H U)) = 0 := by
  let g (a : Fin 3) (U : Ω) := H U * rotationTangent j x a U
  have hg : Test j x (fun U ↦ H U * u U j x) g := by
    refine ⟨hc.mul (u_cont _ _),fun a ↦ hc.mul (tangent_cont j x a),?_⟩
    intro a s U
    dsimp only [g]
    simp_rw [hf a _ U]
    have hd := ((link_varies j x j).deriv a s U x).const_mul (H U)
    refine hd.congr_deriv ?_
    simp only [changeLink,ite_true,
      WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D.source,spike_at]
  have hz : divAt j x g = fun _ ↦ 0 := by
    funext U
    exact sum_eq_zero fun a _ ↦ pure_orthogonal (tangent_length j x a U) (hp U)
  have he (U : Ω) : D (noise t U j x) (H U * u U j x) = D (stress j U x) (H U) :=
    adjoint_noise U t j (X := fun _ ↦ H U) (fun _ ↦ hp U) x
  have hh := hg.ward hN ht
  simp_rw [he,hz,ymExpect4D_const G (continuous_charPlaq G su2FundRep)] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

omit [∀ a, NeZero (N a)] in
theorem stress_fixed {j : Fin 4} {x y : Λ} (h : ¬Reach j 1 y x) :
    Fixed j x (fun U ↦ stress j U y) := by
  intro a s U
  have hy : y ≠ x := fun he ↦ h (Or.inl he)
  have hh : current (moved j x a s U) j y = current U j y := current_fixed h a s U
  dsimp only [stress,force]
  rw [hh,unchanged j hy]

abbrev Route := List (Fin 4)

def endpoint (p : Route) : Λ := fun i ↦ (p.count i : ZMod (N i))

omit [∀ a, NeZero (N a)] in
theorem endpoint_nil : endpoint (N := N) [] = 0 := by
  funext i
  simp [endpoint]

omit [∀ a, NeZero (N a)] in
theorem endpoint_cons (i : Fin 4) (p : Route) :
    endpoint (N := N) (i::p) = unitStep i + endpoint p := by
  funext j
  by_cases h : i = j
  · subst j
    simp [endpoint,unit_val,add_comm]
  simp [endpoint,unit_val,h,Ne.symm h]

def rotor (U : Ω) (x : Λ) : Route → ℍ
  | [] => 1
  | i::p => u U i x * rotor U (x+unitStep i) p

omit [∀ a, NeZero (N a)] in
theorem rotor_unit (U : Ω) (x : Λ) (p : Route) : ‖rotor U x p‖ = 1 := by
  induction p generalizing x with
  | nil => simp [rotor]
  | cons i p ih => rw [rotor,norm_mul,length_u,ih,one_mul]

omit [∀ a, NeZero (N a)] in
theorem rotor_cont (x : Λ) (p : Route) : Continuous (fun U : Ω ↦ rotor U x p) := by
  induction p generalizing x with
  | nil => exact continuous_const
  | cons i p ih => exact (u_cont i x).mul (ih _)

omit [∀ a, NeZero (N a)] in
theorem rotor_inv_cont (x : Λ) (p : Route) :
    Continuous (fun U : Ω ↦ (rotor U x p)⁻¹) := by
  simp_rw [unit_star (rotor_unit _ _ _)]
  exact (rotor_cont x p).star

theorem rotor_fixed {j : Fin 4} {z x : Λ} {p : Route} {k : ℕ}
    (hx : z j = x j + (k : ZMod (N j))) (hk : k < N j) (hp : p.count j ≤ k) :
    Fixed j z (fun U ↦ rotor U x p) := by
  induction p generalizing x k with
  | nil => intro a s U; rfl
  | cons i p ih =>
    intro a s U
    dsimp only [rotor]
    by_cases h : i = j
    · subst i
      rw [List.count_cons_self] at hp
      obtain ⟨u',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have he : x ≠ z := by
        intro he
        subst z
        have hg := (add_eq_left.mp hx.symm)
        have hh := nat_eq (le_refl (N j)) hk (by omega : 0 < N j)
          (by simpa using hg)
        omega
      have hy : z j = (x+unitStep j : Λ) j + (u' : ZMod (N j)) := by
        rw [hx,Pi.add_apply,unit_val,ite_eq_left rfl,Nat.cast_succ]
        abel
      rw [unchanged j he,show rotor (moved j z a s U) (x+unitStep j) p =
        rotor U (x+unitStep j) p from ih hy (by omega) (by omega) a s U]
    · have hy : z j = (x+unitStep i : Λ) j + (k : ZMod (N j)) := by
        simp [hx,unit_val,Ne.symm h]
      have hg : p.count j ≤ k := by simpa [h] using hp
      have he : u (moved j z a s U) i x = u U i x := by
        rw [u,u,← off_move j z a s U x i h]
      rw [he,show rotor (moved j z a s U) (x+unitStep i) p =
        rotor U (x+unitStep i) p from ih hy hk hg a s U]

def relay : Route → F → F
  | [], X => X
  | i::p, X => front i (relay p X)

omit [∀ a, NeZero (N a)] in
theorem relay_val (p : Route) (X : F) (U : Ω) (x : Λ) :
    relay p X U x = rotate (rotor U x p) (X U (x + endpoint p)) := by
  induction p generalizing x with
  | nil => simp [relay,endpoint_nil,rotor,rotate_val]
  | cons i p ih =>
    rw [relay,front,advance_at,ih,rotor,endpoint_cons,← add_assoc,rotate_val,
      rotate_val,rotate_val,mul_inv_rev]
    simp only [mul_assoc]

omit [∀ a, NeZero (N a)] in
theorem relay_length (p : Route) (X : F) (U : Ω) (x : Λ) :
    ‖relay p X U x‖ = ‖X U (x + endpoint p)‖ := by
  rw [relay_val,rotate_unit (rotor_unit _ _ _)]

omit [∀ a, NeZero (N a)] in
theorem relay_regular {X : F} (h : Regular X) (p : Route) : Regular (relay p X) := by
  induction p with
  | nil => exact h
  | cons i p ih => exact front_field ih i

omit [∀ a, NeZero (N a)] in
theorem relay_cont {X : F} (h : ∀ x, Continuous (fun U ↦ X U x)) (p : Route) (x : Λ) :
    Continuous (fun U ↦ relay p X U x) := by
  simp_rw [relay_val,rotate_val]
  exact ((rotor_cont _ _).mul (h _)).mul (rotor_inv_cont _ _)

theorem before (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (j : Fin 4) (x : Λ) {p q : Route} (h : p.count j ≤ q.count j) (hk : q.count j < N j)
    (hr : ¬Reach j 1 (x+endpoint p) (x+endpoint q)) :
    E t N (fun U ↦ D (relay q (stress j) U x) (relay p (stress j) U x)) = 0 := by
  let z : Λ := x + endpoint q
  let H (U : Ω) := rotate (rotor U x q)⁻¹ (relay p (stress j) U x)
  have hc : Continuous H := by
    unfold H
    simp_rw [rotate_val,inv_inv]
    exact ((rotor_inv_cont x q).mul
      (relay_cont (X := stress j) (force_cont j) p x)).mul (rotor_cont x q)
  have hp (U : Ω) : (H U).re = 0 := by
    have hu (r : Route) : rotor U x r ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [rotor_unit]; norm_num)
    unfold H
    rw [rotate_re (inv_ne_zero (hu q)),relay_val,
      rotate_re (hu p),stress_pure j U _]
  have hf : Fixed j z H := by
    intro a s U
    have hx : z j = x j + (q.count j : ZMod (N j)) := rfl
    have hq : rotor (moved j z a s U) x q = rotor U x q := rotor_fixed hx hk le_rfl a s U
    have hg : rotor (moved j z a s U) x p = rotor U x p := rotor_fixed hx hk h a s U
    have hs : stress j (moved j z a s U) (x + endpoint p) = stress j U (x + endpoint p) :=
      stress_fixed hr a s U
    unfold H
    rw [relay_val,relay_val,hq,hg,hs]
  simp_rw [relay_val q,rotate_dual (rotor_unit _ _ _)]
  exact vanishing hN hc hp hf ht

theorem orthogonal (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (j : Fin 4) (x : Λ) {p q : Route} (hp : p.count j < N j) (hq : q.count j < N j)
    (ha : ¬Reach j 1 (x+endpoint p) (x+endpoint q))
    (hb : ¬Reach j 1 (x+endpoint q) (x+endpoint p)) :
    E t N (fun U ↦ D (relay p (stress j) U x) (relay q (stress j) U x)) = 0 := by
  rcases le_total (q.count j) (p.count j) with h|h
  · exact before hN ht j x h hp hb
  refine Eq.trans ?_ (before hN ht j x h hq ha)
  exact congrArg (E t N) (funext fun _ ↦ real_inner_comm _ _)

variable {I : Type} [Fintype I]

def collect (p : I → Route) (w : I → ℝ) (X : F) (U : Ω) (x : Λ) :=
  ∑ a, w a • relay (p a) X U x

omit [∀ a, NeZero (N a)] in
theorem collect_cont {X : F} (h : ∀ x, Continuous (fun U ↦ X U x))
    (p : I → Route) (w : I → ℝ) (x : Λ) :
    Continuous (fun U ↦ collect p w X U x) :=
  continuous_finsetSum univ fun a _ ↦ (relay_cont h (p a) x).const_smul (w a)

omit [∀ a, NeZero (N a)] in
theorem collect_regular {X : F} (h : Regular X)
    (p : I → Route) (w : I → ℝ) : Regular (collect p w X) where
  cont := collect_cont h.cont p w
  pure U x := by
    have hp := pure_sum (f := fun a ↦ w a • relay (p a) X U) univ
      (fun a ↦ pure_smul ((relay_regular h (p a)).pure U) (w a)) x
    rw [Finset.sum_apply] at hp
    exact hp
  shift U x v := sum_congr rfl fun a _ ↦
    congrArg (fun q : ℍ ↦ w a • q) ((relay_regular h (p a)).shift U x v)

def Separated (j : Fin 4) (p : I → Route) :=
  ∀ (x : Λ) (a b : I), a ≠ b → ¬Reach j 1 (x+endpoint (p a)) (x+endpoint (p b))

omit [∀ a, NeZero (N a)] in
theorem norm_collect (p : I → Route) (w : I → ℝ) (X : F) (U : Ω) (x : Λ) :
    ‖collect p w X U x‖^2 = ∑ a, ∑ b, w a * (w b *
      D (relay (p a) X U x) (relay (p b) X U x)) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [collect,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [real_inner_comm]

theorem force_variance (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (j : Fin 4) (x : Λ) {p : I → Route} (hp : ∀ a, (p a).count j < N j)
    (hd : Separated (N := N) j p) (w : I → ℝ) :
    E t N (fun U ↦ ‖collect p w (stress j) U x‖^2) =
      ∑ a, w a ^ 2 * E t N (fun U ↦ ‖stress j U (x+endpoint (p a))‖^2) := by
  classical
  let f (a b : I) (U : Ω) :=
    w a * (w b * D (relay (p a) (stress j) U x) (relay (p b) (stress j) U x))
  have hs := continuous_charPlaq G su2FundRep
  have hc (a b : I) (_ : b ∈ univ) : Continuous (f a b) := by
    have h := fun q ↦ relay_cont (N := N) (X := stress j) (force_cont j) q x
    exact continuous_const.mul (continuous_const.mul ((h _).inner (h _)))
  have hg (a : I) (_ : a ∈ univ) : Continuous (fun U ↦ ∑ b, f a b U) :=
    continuous_finsetSum _ (hc a)
  simp_rw [norm_collect]
  rw [Peristrophe.ymExpect4D_sum hs t univ _ hg]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Peristrophe.ymExpect4D_sum hs t univ (f a) (hc a),sum_eq_single a]
  · unfold f
    rw [ymExpect4D_const_mul,ymExpect4D_const_mul]
    simp only [real_inner_self_eq_norm_sq,relay_length,sq,mul_assoc]
  · intro b _ hb
    unfold f
    rw [ymExpect4D_const_mul,ymExpect4D_const_mul,
      orthogonal hN ht j x (hp a) (hp b) (hd x a b hb.symm) (hd x b a hb),mul_zero,mul_zero]
  · simp

theorem force_weighted (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    (j : Fin 4) (x : Λ) {p : I → Route} (hp : ∀ a, (p a).count j < N j)
    (hd : Separated (N := N) j p) (w : I → ℝ) :
    t * E t N (fun U ↦ ‖collect p w (stress j) U x‖^2) ≤ 9 * ∑ a, w a ^ 2 := by
  rw [force_variance hN ht j x hp hd w,mul_sum,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [mul_left_comm,mul_comm (9:ℝ)]
  exact mul_le_mul_of_nonneg_left (force_mean hN j _ ht) (sq_nonneg _)

section
omit [∀ a, NeZero (N a)]

theorem transverse_raw {i j d : Fin 4} (hj : i ≠ j) (hd : i ≠ d) :
    mirror (N := N) i (raw d j) = raw d j := by
  funext U x
  simp only [mirror,raw,magnetic,square_formula,reversed_transverse U hj,
    reversed_transverse U hd,reflect_other hd,reflect_other hj,reflSiteAxis_involutive]

theorem transverse_fits {i j d : Fin 4} (hj : i ≠ j) (hd : i ≠ d) (m : ℕ) :
    Fits (N := N) i m 0 0 (raw d j) := by
  intro U W he x _ hx
  have hr (k : Fin 4) (hk : i ≠ k) (y : Λ) (hy : y i = x i) : u U k y = u W k y := by
    have hs : ¬isNegHalfLinkAxis i m (y,k) := by
      simp only [isNegHalfLinkAxis,ite_eq_right hk.symm,hy,not_lt]
      omega
    rw [u,u,he _ hs]
  simp only [raw,magnetic,square_formula,hr j hj x rfl,hr d hd x rfl,
    hr j hj (x+unitStep d) (by simp [unit_val,hd]),
    hr d hd (x+unitStep j) (by simp [unit_val,hj])]

def piece (d j : Fin 4) : F := rear d (raw d j) - raw d j

def signal (i j : Fin 4) : F := stress j - (2:ℝ) • centre i (raw i j)

theorem stress_sum (j : Fin 4) : stress (N := N) j = ∑ d, piece d j := by
  funext U
  rw [stress,force_div,Finset.sum_apply]
  rfl

theorem piece_mirror {i j : Fin 4} (h : i ≠ j) (d : Fin 4) :
    mirror (N := N) i (piece d j) = piece d j := by
  have hs (X Z : F) : mirror i (X-Z) = mirror i X - mirror i Z := rfl
  by_cases hd : i = d
  · subst d
    rw [piece,hs,mirror_rear,mirror_raw h,front_neg,front_rear]
    abel
  rw [piece,hs,other_rear hd,transverse_raw h hd]

theorem stress_mirror {i j : Fin 4} (h : i ≠ j) :
    mirror (N := N) i (stress j) = stress j := by
  rw [stress_sum]
  funext U x
  simp only [mirror,Finset.sum_apply]
  exact sum_congr rfl fun d _ ↦ congrFun (congrFun (piece_mirror h d) U) x

theorem signal_mirror {i j : Fin 4} (h : i ≠ j) :
    mirror (N := N) i (signal i j) = stress j + (2:ℝ) • centre i (raw i j) := by
  change mirror i (stress j) - (2:ℝ) • mirror i (centre i (raw i j)) = _
  rw [stress_mirror h,odd_centre i (mirror_raw h),smul_neg,sub_neg_eq_add]

theorem signal_form (i j : Fin 4) :
    signal (N := N) i j =
      (∑ d ∈ univ.erase i, piece d j) - (2:ℝ) • raw i j := by
  have hh (X : F) : (2:ℝ) • centre i X = X + rear i X := by
    funext U
    simp only [Pi.smul_apply,centre,mid,Pi.add_apply,smul_smul]
    norm_num
  rw [signal,stress_sum,← add_sum_erase _ _ (mem_univ i),hh,two_smul,piece]
  abel

end

theorem signal_fits {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N i = 2 * m) :
    Fits (N := N) i m 0 1 (signal i j) := by
  rw [signal_form]
  intro U W he x hl hr
  simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,raw_fits h hn U W he x hl hr]
  congr 1
  refine sum_congr rfl fun d hd ↦ ?_
  have hi := ((mem_erase.mp hd).1).symm
  have hf := transverse_fits (N := N) h hi m
  simp only [piece,Pi.sub_apply,hf U W he x hl (by omega),
    (fits_across hi hf).2 U W he x hl (by omega)]

section
omit [∀ a, NeZero (N a)]

theorem stress_regular (j : Fin 4) : Regular (N := N) (stress j) where
  cont := force_cont j
  pure := stress_pure j
  shift U x v := by
    rw [stress_sum]
    simp only [Finset.sum_apply]
    refine sum_congr rfl fun d _ ↦ ?_
    simp only [piece,Pi.sub_apply,(raw_field d j).shift,(rear_field (raw_field d j) d).shift]

theorem signal_regular (i j : Fin 4) : Regular (N := N) (signal i j) where
  cont x := (force_cont _ _).sub
    (((centre_field (raw_field i j) i).cont x).const_smul (2:ℝ))
  pure U := pure_sub (stress_pure _ _) (pure_smul ((centre_field (raw_field _ _) _).pure U) _)
  shift U x v := by
    simp only [signal,Pi.sub_apply,Pi.smul_apply,(stress_regular j).shift,
      (centre_field (raw_field i j) i).shift]

theorem relay_fits {i : Fin 4} {m a b : ℕ} {X : F} (hs : Fits i m a b X)
    {p : Route} (hp : i ∉ p) : Fits i m a b (relay p X) := by
  induction p with
  | nil => exact hs
  | cons j p ih =>
    have h : i ≠ j ∧ i ∉ p := by simpa only [List.mem_cons,not_or] using hp
    exact (fits_across h.1 (ih h.2)).1

theorem collect_fits {i : Fin 4} {m a b : ℕ} {X : F} (hs : Fits i m a b X)
    {p : I → Route} (hp : ∀ u, i ∉ p u) (w : I → ℝ) :
    Fits i m a b (collect p w X) := by
  intro U W he x hl hr
  exact sum_congr rfl fun u _ ↦ congrArg (fun v : ℍ ↦ w u • v)
    (relay_fits hs (hp u) U W he x hl hr)

theorem relay_mirror {i : Fin 4} (X : F) {p : Route} (hp : i ∉ p) :
    mirror i (relay p X) = relay p (mirror i X) := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    have h : i ≠ j ∧ i ∉ p := by simpa only [List.mem_cons,not_or] using hp
    rw [relay,other_front h.1,ih h.2,relay]

theorem collect_mirror {i : Fin 4} (X : F) {p : I → Route}
    (hp : ∀ u, i ∉ p u) (w : I → ℝ) :
    mirror i (collect p w X) = collect p w (mirror i X) := by
  funext U x
  exact sum_congr rfl fun u _ ↦ congrArg (fun v : ℍ ↦ w u • v)
    (congrFun (congrFun (relay_mirror X (hp u)) U) x)

omit [∀ a, NeZero (N a)] in
theorem collect_sub (p : I → Route) (w : I → ℝ) (X Z : F) (c : ℝ) :
    collect p w (X - c • Z) = collect p w X - c • collect p w Z := by
  funext U x
  simp only [collect,relay_val,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,smul_sub,
    smul_sum,smul_comm c (w _),sum_sub_distrib]

omit [∀ a, NeZero (N a)] in
theorem collect_add (p : I → Route) (w : I → ℝ) (X Z : F) (c : ℝ) :
    collect p w (X + c • Z) = collect p w X + c • collect p w Z := by
  funext U x
  simp only [collect,relay_val,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_add,
    smul_sum,smul_comm c (w _),sum_add_distrib]

theorem split_pair (u v : ℍ) :
    D (u + (2:ℝ) • v) (u - (2:ℝ) • v) = ‖u‖^2 - 4 * ‖v‖^2 := by
  simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem reflected_pair {i j : Fin 4} (h : i ≠ j)
    {p : I → Route} (hp : ∀ u, i ∉ p u) (w : I → ℝ) (U : Ω) :
    D (collect p w (signal i j) (reflLinkConfigAxis i U) 0) (collect p w (signal i j) U 0) =
      ‖collect p w (stress j) U 0‖^2 -
        4 * ‖collect p w (centre i (raw i j)) U 0‖^2 := by
  have hh := collect_mirror (N := N) (signal i j) hp w
  rw [signal_mirror h,collect_add] at hh
  have he := congrFun (congrFun hh U) (0 : Λ)
  rw [mirror,show reflSiteAxis i (0 : Λ) = 0 by simp [reflSiteAxis]] at he
  rw [he,signal,collect_sub]
  exact split_pair _ _

end

theorem comparison_at_zero {i j : Fin 4} (h : i ≠ j)
    {m : ℕ} (hn : N i = 2 * m) {p : I → Route} (hp : ∀ u, i ∉ p u)
    (w : I → ℝ) (t : ℝ) :
    4 * E t N (fun U ↦ ‖collect p w (centre i (raw i j)) U 0‖^2) ≤
      E t N (fun U ↦ ‖collect p w (stress j) U 0‖^2) := by
  have hm : 0 < m := by have := NeZero.pos (N i); omega
  have hs := collect_regular (N := N) (signal_regular i j) p w
  have hf := collect_fits (signal_fits h hn) hp w
  have hv := reflected_vector hn hm («F» := fun U ↦ collect p w (signal i j) U 0)
    (hs.cont 0) (fun U ↦ hs.pure U 0)
    (fun U W he ↦ hf U W he 0 (by simp) (by simp; omega)) t
  simp_rw [reflected_pair h hp] at hv
  have hx : Continuous (fun U : Ω ↦ ‖collect p w (stress j) U 0‖^2) :=
    ((collect_regular (stress_regular j) p w).cont 0).norm.pow 2
  have hy : Continuous (fun U : Ω ↦ 4 * ‖collect p w (centre i (raw i j)) U 0‖^2) :=
    continuous_const.mul
      (((collect_regular (centre_field (raw_field i j) i) p w).cont 0).norm.pow 2)
  rw [ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N hx hy,ymExpect4D_const_mul] at hv
  exact sub_nonneg.mp hv

theorem magnetic_slice (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N i = 2 * m)
    {p : I → Route} (hs : ∀ u, i ∉ p u) (hp : ∀ a, (p a).count j < N j)
    (hd : Separated (N := N) j p) (w : I → ℝ) :
    4 * t * avgMass (N := N) t (collect p w (centre i (raw i j))) ≤
      9 * V * ∑ a, w a ^ 2 := by
  have hh := (mul_le_mul_of_nonneg_left (comparison_at_zero h hn hs w t) ht.le).trans
    (force_weighted hN ht j 0 hp hd w)
  rw [at_site (collect_regular (centre_field (raw_field i j) i) p w) 0 t]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ V)]

theorem magnetic_slice_local (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t)
    {i j : Fin 4} (h : i ≠ j) {m : ℕ} (hn : N i = 2 * m)
    {p : I → Route} (hs : ∀ u, i ∉ p u) (hp : ∀ a, (p a).count j < N j)
    (hd : Separated (N := N) j p) (w : I → ℝ) (x : Λ) :
    4 * t * E t N (fun U ↦ ‖collect p w (centre i (raw i j)) U x‖^2) ≤ 9 * ∑ a, w a ^ 2 := by
  have hh := magnetic_slice hN ht h hn hs hp hd w
  rw [at_site (collect_regular (centre_field (raw_field i j) i) p w) x t] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < V)
  linarith only [hh]

end
end Aperanton.OrthogonalityOfTransportedWilsonForcesAndTheReflectedMagneticSlice4D
