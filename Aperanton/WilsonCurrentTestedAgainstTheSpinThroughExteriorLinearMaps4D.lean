/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D

/-!
# Exact response of Wilson spins to a transverse linear map

Test the centered Wilson current against a differentiable vector.
Haar integration along the three Pauli circles leaves only the
derivatives of the test vector projected onto the tangent space.

For an exterior linear map applied to the entire spin field, only
its diagonal blocks survive in the expectation. This identifies
the short-time term in the mean square of the reconstructed
current. For the difference between a Green sum and its translate
by the walk the trace per site has a bound independent of the
volume up to the diffusive scale.
-/

namespace Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D

open MeasureTheory Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (u_cont)
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D
  (cutoff transient size flow_size spike_size compose)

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
local notation "ΛV" => (Fintype.card (Site4D N) : ℝ)

structure Test (r : Fin 4) (x : Λ) (F : Ω → ℍ) (dF : Fin 3 → Ω → ℍ) : Prop where
  cont : Continuous F
  deriv_cont : ∀ a, Continuous (dF a)
  deriv : ∀ a s U, HasDerivAt (fun z ↦ F (moved r x a z U)) (dF a (moved r x a s U)) s

def one (r : Fin 4) (x : Λ) (a : Fin 3) (dF : Fin 3 → Ω → ℍ) (U : Ω) :=
  D (rotationTangent r x a U) (dF a U)

def divAt (r : Fin 4) (x : Λ) (dF : Fin 3 → Ω → ℍ) (U : Ω) :=
  ∑ a, one r x a dF U

variable {r : Fin 4} {x : Site4D N} {F : (Link4D N → SU2Group) → ℍ}
variable {dF : Fin 3 → (Link4D N → SU2Group) → ℍ}

theorem Test.one_cont (h : Test r x F dF) (a : Fin 3) : Continuous (one r x a dF) :=
  (tangent_cont r x a).inner (h.deriv_cont a)

theorem Test.div_cont (h : Test r x F dF) : Continuous (divAt r x dF) :=
  continuous_finsetSum _ fun a _ ↦ h.one_cont a

theorem Test.test_derivative (h : Test r x F dF) (a : Fin 3) (s : ℝ) (U : Ω) :
    HasDerivAt (fun z ↦ D (rotationTangent r x a (moved r x a z U)) (F (moved r x a z U)))
      (one r x a dF (moved r x a s U) -
        D (u (moved r x a s U) r x) (F (moved r x a s U))) s := by
  have he := HasDerivAt.inner ℝ ((move_deriv r x a s U).mul_const (basis a)) (h.deriv a s U)
  simpa only [one,rotationTangent,mul_assoc,basis_sq,mul_neg_one,inner_neg_left,
    sub_eq_add_neg] using he

variable [∀ i, NeZero (N i)]

theorem Test.axis (h : Test r x F dF) (hN : ∀ i, 2 ≤ N i) (a : Fin 3) (t : ℝ) :
    E t N (fragment r x a t F) = E t N (one r x a dF) := by
  let w := (wilsonBoltzmann4D χ t : Ω → ℝ)
  let f (U : Ω) := D (rotationTangent r x a U) (F U)
  let e (U : Ω) := one r x a dF U - D (u U r x) (F U)
  let df (s : ℝ) (U : Ω) := e (moved r x a s U)
  have hw : Continuous w := continuous_wilsonBoltzmann4D G
    (continuous_charPlaq G su2FundRep) t
  have hf : Continuous f := (tangent_cont r x a).inner h.cont
  have he : Continuous e := (h.one_cont a).sub ((u_cont r x).inner h.cont)
  have hd : Continuous (Function.uncurry df) := he.comp (move_cont r x a)
  have hi := (linkHaar4D_oneParam_right_ibp G (x,r) (su2PauliRot a)
    (continuous_su2PauliRot a) (su2PauliRot_zero a)
    w f (fun _ ↦ 1) (dotWeight r x a t) df (fun _ _ ↦ 0)
    hw hf continuous_const (dotWeight_cont r x a t) hd continuous_const
    (fun s U ↦ derivative_wilson hN U r x a s t) (h.test_derivative a)
    (fun s _ ↦ hasDerivAt_const s 1)).1
  rw [← sub_eq_zero,← ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N
    (fragment_cont r x a t h.cont) (h.one_cont a)]
  unfold ymExpect4D
  rw [← zero_div (wilsonPartition4D G χ t N)]
  congr 1
  rw [← neg_zero,← hi,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  simp only [w,f,df,e,dotWeight,move_zero,rate_zero,fragment,wilsonBoltzmann4D]
  ring

theorem Test.ward (h : Test r x F dF) (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t) :
    (2*t) * E t N (fun U ↦ D (noise t U r x) (F U)) = E t N (divAt r x dF) := by
  have hc := continuous_charPlaq G su2FundRep
  rw [← ymExpect4D_const_mul]
  simp_rw [expand ht]
  unfold divAt
  rw [Peristrophe.ymExpect4D_sum hc t univ
      (fun a ↦ fragment r x a t F) (fun a _ ↦ fragment_cont r x a t h.cont),
    Peristrophe.ymExpect4D_sum hc t univ (fun a ↦ one r x a dF) (fun a _ ↦ h.one_cont a)]
  exact sum_congr rfl fun a _ ↦ h.axis hN a t

structure Exterior (r : Fin 4) (K : Ω → Module.End ℝ Y) : Prop where
  off : ∀ U W, Off r U W → K U = K W
  cont : ∀ X : Ω → Y, (∀ x, Continuous (fun U ↦ X U x)) →
    ∀ x, Continuous (fun U ↦ K U (X U) x)

variable {K L : (Link4D N → SU2Group) → Module.End ℝ (Site4D N → ℍ)}

omit [∀ i, NeZero (N i)] in
theorem Exterior.sub (h : Exterior r K) (g : Exterior r L) :
    Exterior r (fun U ↦ K U - L U) where
  off U W he := by rw [h.off U W he,g.off U W he]
  cont X hX x := (h.cont X hX x).sub (g.cont X hX x)

omit [∀ i, NeZero (N i)] in
theorem Exterior.comp (h : Exterior r K) (g : Exterior r L) :
    Exterior r (fun U ↦ (K U).comp (L U)) where
  off U W he := by rw [h.off U W he,g.off U W he]
  cont X hX := h.cont (fun U ↦ L U (X U)) (g.cont X hX)

omit [∀ i, NeZero (N i)] in
theorem exterior_green (r : Fin 4) (n : ℕ) : Exterior r (fun U : Ω ↦ green U r n) where
  off _ _ h := green_off h n
  cont _ hX := green_cont r hX n

omit [∀ i, NeZero (N i)] in
theorem exterior_flow (r : Fin 4) (n : ℕ) : Exterior r (fun U : Ω ↦ flow U r n) where
  off _ _ h := by unfold flow walk; rw [lap_off h]
  cont _ hX := flow_cont r hX n

def source (r : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) : Y :=
  spike x (rotationTangent r x a U)

omit [∀ i, NeZero (N i)] in
theorem source_cont (r : Fin 4) (x : Λ) (a : Fin 3) (y : Λ) :
    Continuous (fun U : Ω ↦ source r x a U y) := by
  by_cases hy : y = x
  · subst y
    simp only [source,spike_at]
    exact tangent_cont _ _ _
  · simp only [source,spike,ite_eq_right hy]
    exact continuous_const

omit [∀ i, NeZero (N i)] in
theorem derive_field (r : Fin 4) (x : Λ) (a : Fin 3) (s : ℝ) (U : Ω) :
    HasDerivAt (fun z ↦ u (moved r x a z U) r)
      (source r x a (moved r x a s U)) s := by
  apply hasDerivAt_pi.mpr
  intro y
  by_cases hy : y = x
  · subst y
    rw [source,spike_at]
    exact move_deriv _ _ _ _ _
  · simp only [source,spike,ite_eq_right hy,unchanged r hy]
    exact hasDerivAt_const _ _

def column (r : Fin 4) (K : Ω → Module.End ℝ Y) (x : Λ) (a : Fin 3) (U : Ω) :=
  K U (source r x a U) x

theorem Exterior.test (h : Exterior r K) (x : Λ) :
    Test r x (fun U ↦ K U (u U r) x) (column r K x) where
  cont := h.cont (fun U ↦ u U r) (u_cont r) x
  deriv_cont a := h.cont (source r x a) (source_cont r x a) x
  deriv a s U := by
    let L := LinearMap.toContinuousLinearMap (K U)
    have he (z : ℝ) : K (moved r x a z U) = K U := (h.off _ _ (off_move r x a z U)).symm
    simp only [column,he]
    have hd := (L.hasFDerivAt (x := u (moved r x a s U) r)).comp_hasDerivAt s
      (derive_field r x a s U)
    exact hasDerivAt_pi.mp hd x

def traceAt (r : Fin 4) (K : Ω → Module.End ℝ Y) (U : Ω) :=
  ∑ x, divAt r x (column r K x) U

def response (r : Fin 4) (K : Ω → Module.End ℝ Y) (t : ℝ) (U : Ω) :=
  pairing (noise t U r) (K U (u U r))

theorem Exterior.trace_cont (h : Exterior r K) : Continuous (traceAt r K) :=
  continuous_finsetSum _ fun x _ ↦ (h.test x).div_cont

theorem Exterior.response_cont (h : Exterior r K) (t : ℝ) : Continuous (response r K t) :=
  pairing_cont (X := fun U ↦ noise t U r) (Z := fun U ↦ K U (u U r))
    (noise_cont t r) (h.cont (fun U ↦ u U r) (u_cont r))

theorem Exterior.ward (h : Exterior r K) (hN : ∀ i, 2 ≤ N i) {t : ℝ} (ht : 0 < t) :
    (2*t) * E t N (response r K t) = E t N (traceAt r K) := by
  have hc := continuous_charPlaq G su2FundRep
  let f (x : Λ) (U : Ω) := D (noise t U r x) (K U (u U r) x)
  have hf (x : Λ) (_ : x ∈ univ) : Continuous (f x) :=
    (noise_cont t r x).inner (h.cont (fun U ↦ u U r) (u_cont r) x)
  unfold response pairing traceAt
  rw [Peristrophe.ymExpect4D_sum hc t univ f hf,mul_sum,
    Peristrophe.ymExpect4D_sum hc t univ (fun x ↦ divAt r x (column r K x))
      (fun x _ ↦ (h.test x).div_cont)]
  exact sum_congr rfl fun x _ ↦ (h.test x).ward hN ht

theorem basis_length (a : Fin 3) : ‖basis a‖ = 1 := by
  have h := congrArg norm (basis_sq a)
  rw [norm_mul,norm_neg,norm_one] at h
  nlinarith [norm_nonneg (basis a)]

omit [∀ i, NeZero (N i)] in
theorem tangent_length (r : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) :
    ‖rotationTangent r x a U‖ = 1 := by
  rw [rotationTangent,norm_mul,length_u,basis_length,one_mul]

theorem unit_source (r : Fin 4) (x : Λ) (a : Fin 3) (U : Ω) : size (source r x a U) = 1 := by
  rw [source,spike_size,tangent_length]

theorem trace_le {U : Ω} {C : ℝ} (h : ∀ (X : Y) (x : Λ), ‖K U X x‖ ≤ C * size X)
    (r : Fin 4) : |traceAt r K U| ≤ ΛV * (3 * C) := by
  have he (x : Λ) (a : Fin 3) : |one r x a (column r K x) U| ≤ C := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [tangent_length,one_mul,column]
    exact (h (source r x a U) x).trans_eq (by rw [unit_source,mul_one])
  have hd (x : Λ) : |divAt r x (column r K x) U| ≤ 3 * C := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ ↦ he x a).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦ hd x).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem Exterior.estimate (h : Exterior r K) (hN : ∀ i, 2 ≤ N i)
    {t : ℝ} (ht : 0 < t) {C : ℝ} (hk : ∀ (U : Ω) (X : Y) (x : Λ), ‖K U X x‖ ≤ C * size X) :
    (2*t) * |E t N (response r K t)| ≤ ΛV * (3 * C) := by
  have hc := continuous_charPlaq G su2FundRep
  rw [← abs_of_pos (show 0 < 2 * t by positivity),← abs_mul,h.ward hN ht]
  have hb : Continuous (fun _ : Ω ↦ ΛV * (3 * C)) := continuous_const
  rw [← ymExpect4D_const G hc t N (ΛV * (3 * C))]
  apply abs_le.mpr
  refine ⟨?_,ymExpect4D_mono G hc t N h.trace_cont hb
    (fun U ↦ (abs_le.mp (trace_le (K := K) (U := U) (hk U) r)).2)⟩
  rw [← ymExpect4D_neg]
  exact ymExpect4D_mono G hc t N hb.neg h.trace_cont
    (fun U ↦ (abs_le.mp (trace_le (K := K) (U := U) (hk U) r)).1)

theorem heat_response (hN : ∀ i, 2 ≤ N i) (r : Fin 4)
    {j n : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (hn : cutoff j ≤ n) {t : ℝ} (ht : 0 < t) :
    t * |E t N (response r (fun U ↦ flow U r n) t)| ≤ ΛV * (3 / (2 ^ j : ℝ)^3) := by
  have h (U : Ω) (X : Y) (x : Λ) : ‖flow U r n X x‖ ≤ (2 / (2 ^ j : ℝ)^3) * size X :=
    (HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D.kernel U r X x hk hn).trans_eq
      (by ring)
  have he := (exterior_flow r n).estimate hN ht h
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

def difference (r : Fin 4) (n : ℕ) (U : Ω) :=
  green U r n - (green U r n).comp (flow U r n)

omit [∀ i, NeZero (N i)] in
theorem difference_exterior (r : Fin 4) (n : ℕ) :
    Exterior r (difference (N := N) r n) :=
  (exterior_green r n).sub ((exterior_green r n).comp (exterior_flow r n))

theorem difference_norm (U : Ω) (r : Fin 4) (X : Y) (x : Λ) {j n : ℕ}
    (hk : ∀ i, 2 ^ j ≤ N i) (hn : n ≤ cutoff j) :
    ‖difference r n U X x‖ ≤ 5600 * size X := by
  rw [difference,LinearMap.sub_apply,LinearMap.comp_apply,Pi.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith only [transient U r X x hk hn,transient U r (flow U r n X) x hk hn,
    flow_size U r n X]

theorem difference_response (hN : ∀ i, 2 ≤ N i) (r : Fin 4)
    {j n : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (hn : n ≤ cutoff j) {t : ℝ} (ht : 0 < t) :
    t * |E t N (response r (difference r n) t)| ≤ 8400 * ΛV := by
  have h := (difference_exterior (N := N) r n).estimate hN ht (C := 5600)
    (fun U X x ↦ difference_norm U r X x hk hn)
  linarith only [h]

def twice (r : Fin 4) (n : ℕ) (U : Ω) := (green U r n).comp (green U r n)

omit [∀ i, NeZero (N i)] in
theorem twice_exterior (r : Fin 4) (n : ℕ) :
    Exterior r (twice (N := N) r n) := (exterior_green r n).comp (exterior_green r n)

def interaction (r : Fin 4) (n : ℕ) (t : ℝ) (U : Ω) :=
  pairing (noise t U r) (twice r n U (drift t U r))

def spread (r : Fin 4) (n : ℕ) (t : ℝ) (U : Ω) := mass (green U r n (noise t U r))

theorem interaction_cont (r : Fin 4) (n : ℕ) (t : ℝ) :
    Continuous (interaction (N := N) r n t) :=
  pairing_cont (X := fun U ↦ noise t U r) (Z := fun U ↦ twice r n U (drift t U r))
    (noise_cont t r) ((twice_exterior r n).cont (fun U ↦ drift t U r) (drift_cont t r))

theorem spread_cont (r : Fin 4) (n : ℕ) (t : ℝ) : Continuous (spread (N := N) r n t) :=
  mass_cont (X := fun U ↦ green U r n (noise t U r))
    ((exterior_green r n).cont (fun U ↦ noise t U r) (noise_cont t r))

theorem spread_eq (r : Fin 4) (n : ℕ) (t : ℝ) (U : Ω) :
    spread r n t U = response r (difference r n) t U - interaction r n t U := by
  have he : twice r n U (noise t U r) =
      difference r n U (u U r) - twice r n U (drift t U r) := by
    rw [noise,map_sub,current,twice,LinearMap.comp_apply,green_lap,map_sub,
      difference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  rw [response,interaction,← pairing_sub_right,← he,twice,LinearMap.comp_apply,green_symm]
  simp only [spread,mass,pairing,real_inner_self_eq_norm_sq]

theorem mean_spread (r : Fin 4) (n : ℕ) (t : ℝ) :
    E t N (spread r n t) = E t N (response r (difference r n) t) -
      E t N (interaction r n t) := by
  rw [show spread (N := N) r n t = _ from funext (spread_eq r n t)]
  exact ymExpect4D_sub G (continuous_charPlaq G su2FundRep) t N
    ((difference_exterior r n).response_cont t) (interaction_cont r n t)

theorem spread_response (hN : ∀ i, 2 ≤ N i) (r : Fin 4)
    {j n : ℕ} (hk : ∀ i, 2 ^ j ≤ N i) (hn : n ≤ cutoff j) {t : ℝ} (ht : 0 < t) :
    t * |E t N (spread r n t) + E t N (interaction r n t)| ≤ 8400 * ΛV := by
  rw [mean_spread,sub_add_cancel]
  exact difference_response hN r hk hn ht

end
end Aperanton.WilsonCurrentTestedAgainstTheSpinThroughExteriorLinearMaps4D
