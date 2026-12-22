/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ConditionalExponentialSquareOfWilsonLinkForces4D
import Aperanton.ConditionalVarianceShellDecomposition4D
import Aperanton.WeightedGramBlocks

/-!
# A quadratic force test for dissipation in a Wilson shell

Let F be the vector of diagonal link forces. For a matrix A consider
β times the pairing of AF with F, less the divergence of AF. The
integral of its square equals the sum of a Hessian term and the trace
of the square of the derivative of AF. Double integration by parts
cancels the third derivatives. Each term costs at most 48² times the
sum of the squared entries of A.

If the rows of A are inside a ball, this test is orthogonal to the
corresponding shell. Test the earlier shell against every such pair
of forces. The sum of the squared responses, divided by 4608, is a
lower bound for the energy lost between the two radii. Telescoping
and the plaquette estimate give a uniform sum at all dyadic radii.

For relative increments we also use the exact variance of the joint
test. This gives an upper bound for each positive relative increment
in terms of the earlier shell and its force responses.
-/

namespace Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalExponentialSquareOfWilsonLinkForces4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous shell_eq raw raw_full successive)
open Aperanton.NestedBallConditionalTowerLaw4D Aperanton.ConditionalVarianceShellDecomposition4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N

/-! ## Differentiation in the diagonal link circles -/

def Along (e : L) (f df : Ω → ℝ) :=
  ∀ U t, HasDerivAt (fun τ ↦ f (turn e τ U)) (df (turn e t U)) t

omit [NeZero M] in
theorem Along.mul {e : L} {f df g dg : Ω → ℝ} (h : Along e f df) (h' : Along e g dg) :
    Along e (fun U ↦ f U * g U) (fun U ↦ df U * g U + f U * dg U) :=
  fun U t ↦ (h U t).mul (h' U t)

omit [NeZero M] in
theorem Along.sub {e : L} {f df g dg : Ω → ℝ} (h : Along e f df) (h' : Along e g dg) :
    Along e (fun U ↦ f U - g U) (fun U ↦ df U - dg U) :=
  fun U t ↦ (h U t).sub (h' U t)

omit [NeZero M] in
theorem Along.const_mul {e : L} {f df : Ω → ℝ} (h : Along e f df) (c : ℝ) :
    Along e (fun U ↦ c * f U) (fun U ↦ c * df U) :=
  fun U t ↦ (h U t).const_mul c

def thirdTerm (e f k : L) (p : P) (U : Ω) :=
  if p ∈ linkStaplePlaquettes N f then
    if p ∈ linkStaplePlaquettes N e then
      pulse e p (turn f (Real.pi / 2) (turn k (Real.pi / 2) U))
    else 0
  else 0

theorem thirdTerm_cont (e f k : L) (p : P) : Continuous (thirdTerm e f k p) := by
  unfold thirdTerm
  split_ifs
  · exact (continuous_pulse _ _).comp ((continuous_turn _ _).comp (continuous_turn _ _))
  · exact continuous_const
  exact continuous_const

theorem thirdTerm_symm (e f k : L) (p : P) (U : Ω) :
    thirdTerm e f k p U = thirdTerm f e k p U := by
  unfold thirdTerm
  split_ifs
  · unfold pulse
    rw [turns e f]
  all_goals rfl

theorem thirdTerm_deriv (hm : 2 ≤ M) (e f k : L) (p : P) :
    Along e (mixed f k p) (thirdTerm e f k p) := by
  intro U t
  unfold mixed thirdTerm
  by_cases hf : p ∈ linkStaplePlaquettes N f
  · simp only [ite_eq_left hf]
    have h := mixed_deriv hm e f p (turn k (Real.pi / 2) U) t
    have he (τ : ℝ) : turn k (Real.pi / 2) (turn e τ U) =
        turn e τ (turn k (Real.pi / 2) U) := turns _ _ _ _ _
    simp_rw [he]
    exact h
  simp only [ite_eq_right hf]
  exact hasDerivAt_const t _

def third (e f k : L) (U : Ω) :=
  ∑ p ∈ linkStaplePlaquettes N k, thirdTerm e f k p U

theorem third_cont (e f k : L) : Continuous (third e f k) :=
  continuous_finsetSum _ fun p _ ↦ thirdTerm_cont e f k p

theorem third_symm (e f k : L) (U : Ω) : third e f k U = third f e k U :=
  Finset.sum_congr rfl fun p _ ↦ thirdTerm_symm e f k p U

theorem third_deriv (hm : 2 ≤ M) (e f k : L) : Along e (entry f k) (third e f k) :=
  fun U t ↦ HasDerivAt.fun_sum (u := linkStaplePlaquettes N k) fun p _ ↦
    thirdTerm_deriv hm e f k p U t

def second (w : L → ℝ) (e f : L) (U : Ω) := ∑ k, w k * third e f k U

theorem second_cont (w : L → ℝ) (e f : L) : Continuous (second w e f) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (third_cont e f k)

theorem second_along (hm : 2 ≤ M) (w : L → ℝ) (e f : L) :
    Along e (gradient w f) (second w e f) :=
  fun U t ↦ HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (third_deriv hm e f k U t).const_mul (w k)

theorem second_symm (w : L → ℝ) (e f : L) : second w e f = second w f e :=
  funext fun U ↦ Finset.sum_congr rfl fun k _ ↦ by rw [third_symm e f]

/-! ## Two integrations by parts -/

/-- The full Wilson measure in the realization of a covering ball. -/
def law (M : ℕ) [NeZero M] (β : ℝ) :=
  ballCondGibbsMeasure G₂ χ β M M 0 1

instance law_probability (β : ℝ) : IsProbabilityMeasure (law M β) :=
  (ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M M 0 1).1

theorem full (β : ℝ) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, f U ∂law M β) = ymExpect4D G₂ χ β N f := by
  have hc := continuous_charPlaq G₂ su2FundRep
  exact ((ballCondExpect_eq_integral_gibbs G₂ hc β M M 0 1).2 f hf).trans
    (ballCondExpect_eq_ymExpect4D_of_side_le G₂ hc β le_rfl 0 hf 1)

theorem integrable (β : ℝ) {f : Ω → ℝ} (hf : Continuous f) : Integrable f (law M β) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem by_parts (hm : 2 ≤ M) (β : ℝ) {e : L} {f df : Ω → ℝ}
    (hf : Continuous f) (hd : Continuous df) (h : Along e f df) :
    ∫ U, df U - β * f U * linkForce e U ∂law M β = 0 := by
  have hc := continuous_charPlaq G₂ su2FundRep
  have h₁ : Continuous (fun U ↦ df U - β * f U * linkForce e U) :=
    hd.sub ((continuous_const.mul hf).mul (continuous_linkForce e))
  have he : ballLinkPred M M 0 e := torusInfDist_le_side 0 e.1
  exact ((ballCondExpect_eq_integral_gibbs G₂ hc β M M 0 1).2 _ h₁).trans
    (interior_ward hm β 0 he 1 hf hd h)

def rowTest (β : ℝ) (e : L) (a : L → ℝ) (U : Ω) :=
  β * value a U * linkForce e U - gradient a e U

theorem rowTest_cont (β : ℝ) (e : L) (a : L → ℝ) : Continuous (rowTest β e a) :=
  ((continuous_const.mul (value_cont a)).mul (continuous_linkForce e)).sub (gradient_cont a e)

def rowDeriv (β : ℝ) (e f : L) (b : L → ℝ) (U : Ω) :=
  β * (gradient b e U * linkForce f U + value b U * entry e f U) - second b e f U

theorem rowDeriv_cont (β : ℝ) (e f : L) (b : L → ℝ) : Continuous (rowDeriv β e f b) :=
  (continuous_const.mul (((gradient_cont b e).mul (continuous_linkForce f)).add
    ((value_cont b).mul (entry_cont e f)))).sub (second_cont b e f)

theorem rowTest_deriv (hm : 2 ≤ M) (β : ℝ) (e f : L) (b : L → ℝ) :
    Along e (rowTest β f b) (rowDeriv β e f b) := by
  have hv : Along e (value b) (gradient b e) := value_deriv hm b e
  have hf : Along e (linkForce f) (entry e f) := force_deriv hm e f
  intro U t
  have h := (((hv.mul hf).const_mul β).sub (second_along hm b e f)) U t
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  dsimp only [rowTest]
  ring

def pairTerm (β : ℝ) (e f : L) (a b : L → ℝ) (U : Ω) :=
  β * value a U * (value b U * entry e f U) + gradient a f U * gradient b e U

theorem pairTerm_cont (β : ℝ) (e f : L) (a b : L → ℝ) :
    Continuous (pairTerm β e f a b) :=
  ((continuous_const.mul (value_cont a)).mul ((value_cont b).mul (entry_cont e f))).add
    ((gradient_cont a f).mul (gradient_cont b e))

theorem pair_identity (hm : 2 ≤ M) (β : ℝ) (e f : L) (a b : L → ℝ) :
    (∫ U, rowTest β e a U * rowTest β f b U ∂law M β) =
      ∫ U, pairTerm β e f a b U ∂law M β := by
  let X (U : Ω) := value a U * rowTest β f b U
  let dX (U : Ω) := gradient a e U * rowTest β f b U + value a U * rowDeriv β e f b U
  let Y (U : Ω) := value a U * gradient b e U
  let dY (U : Ω) := gradient a f U * gradient b e U + value a U * second b f e U
  have hx : Continuous X := (value_cont a).mul (rowTest_cont β f b)
  have hdx : Continuous dX :=
    ((gradient_cont a e).mul (rowTest_cont β f b)).add
      ((value_cont a).mul (rowDeriv_cont β e f b))
  have hy : Continuous Y := (value_cont a).mul (gradient_cont b e)
  have hdy : Continuous dY :=
    ((gradient_cont a f).mul (gradient_cont b e)).add
      ((value_cont a).mul (second_cont b f e))
  have h₁ : Along e (value a) (gradient a e) := value_deriv hm a e
  have h₂ : Along f (value a) (gradient a f) := value_deriv hm a f
  have hi := by_parts hm β hx hdx (h₁.mul (rowTest_deriv hm β e f b))
  have hj := by_parts hm β hy hdy (h₂.mul (second_along hm b f e))
  have ic {i : L} {v dv : Ω → ℝ} (hv : Continuous v) (hdv : Continuous dv) :
      Integrable (fun U ↦ dv U - β * v U * linkForce i U) (law M β) :=
    integrable β (hdv.sub ((continuous_const.mul hv).mul (continuous_linkForce i)))
  have h₃ := integrable β (pairTerm_cont β e f a b)
  have h₄ : Integrable (fun U ↦ rowTest β e a U * rowTest β f b U) (law M β) :=
    integrable β ((rowTest_cont β e a).mul (rowTest_cont β f b))
  symm
  apply sub_eq_zero.mp
  rw [← integral_sub h₃ h₄]
  have heq : (fun U ↦ pairTerm β e f a b U - rowTest β e a U * rowTest β f b U) =
      fun U ↦ (dX U - β * X U * linkForce e U) + (dY U - β * Y U * linkForce f U) := by
    funext U
    unfold pairTerm dX dY X Y rowTest rowDeriv
    rw [second_symm b f e]
    ring
  rw [heq,integral_add (ic hx hdx) (ic hy hdy),hi,hj,zero_add]

/-! ## The norm of the quadratic test -/

def test (β : ℝ) (A : L → L → ℝ) (U : Ω) := ∑ e, rowTest β e (A e) U

theorem test_cont (β : ℝ) (A : L → L → ℝ) : Continuous (test β A) :=
  continuous_finsetSum _ fun _ _ ↦ rowTest_cont _ _ _

theorem test_identity (hm : 2 ≤ M) (β : ℝ) (A : L → L → ℝ) :
    (∫ U, test β A U ^ 2 ∂law M β) =
      ∫ U, ∑ e, ∑ f, pairTerm β e f (A e) (A f) U ∂law M β := by
  let Q (e f : L) (U : Ω) := rowTest β e (A e) U * rowTest β f (A f) U
  let R (e f : L) := pairTerm β e f (A e) (A f)
  have hQ (e f) : Continuous (Q e f) :=
    (rowTest_cont _ _ _).mul (rowTest_cont _ _ _)
  have hR (e f) : Continuous (R e f) := pairTerm_cont _ _ _ _ _
  have hs {B : L → L → Ω → ℝ} (hb : ∀ e f, Continuous (B e f)) :
      (∫ U, ∑ e, ∑ f, B e f U ∂law M β) =
        ∑ e, ∑ f, ∫ U, B e f U ∂law M β := by
    rw [integral_finsetSum _ (fun e _ ↦
      integrable β (continuous_finsetSum _ (fun f _ ↦ hb e f)))]
    exact Finset.sum_congr rfl fun e _ ↦
      integral_finsetSum _ (fun f _ ↦ integrable β (hb e f))
  have heq : (fun U ↦ test β A U ^ 2) = (fun U ↦ ∑ e, ∑ f, Q e f U) := by
    funext U
    unfold test Q
    rw [sq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.mul_sum _ _ _
  change _ = ∫ U, ∑ e, ∑ f, R e f U ∂law M β
  rw [heq,hs hQ,hs hR]
  exact Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun f _ ↦ pair_identity hm β e f (A e) (A f)

theorem gradient_square (hm : 2 ≤ M) (w : L → ℝ) (U : Ω) :
    ∑ e, gradient w e U ^ 2 ≤ 48 ^ 2 * ∑ f, w f ^ 2 := by
  let q (e : L) := gradient w e U
  have hc (e f) :
      48 * q e * (w f * entry e f U) ≤
        q e ^ 2 * overlap e f + 48 ^ 2 * w f ^ 2 * overlap e f := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 48)]
    have hb := mul_le_mul_of_nonneg_left (abs_entry e f U)
      (mul_nonneg (abs_nonneg (q e)) (abs_nonneg (w f)))
    have hs := sq_nonneg (|q e| - 48 * |w f|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hs
    linarith only [hb,mul_nonneg hs (overlap_nonneg e f)]
  have h₁ : ∑ e, ∑ f, q e ^ 2 * overlap e f = 24 * ∑ e, q e ^ 2 := by
    simp_rw [← Finset.mul_sum,overlap_row hm,← Finset.sum_mul]
    ring
  have h₂ : ∑ e, ∑ f, 48 ^ 2 * w f ^ 2 * overlap e f =
      24 * (48 ^ 2 * ∑ f, w f ^ 2) := by
    rw [Finset.sum_comm]
    have he (f : L) : ∑ e, overlap e f = 24 := by
      simp_rw [fun e ↦ overlap_symm e f]
      exact overlap_row hm f
    simp_rw [← Finset.mul_sum,he,← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  have h₃ : 48 * ∑ e, q e ^ 2 ≤
      ∑ e, ∑ f, (q e ^ 2 * overlap e f + 48 ^ 2 * w f ^ 2 * overlap e f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [sq,← mul_assoc]
    exact (Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum fun f _ ↦ by
      simpa only [sq] using hc e f)
  simp_rw [Finset.sum_add_distrib] at h₃
  rw [h₁,h₂] at h₃
  change ∑ e, q e ^ 2 ≤ _
  linarith only [h₃]

theorem trace_square {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) :
    ∑ e, ∑ f, A e f * A f e ≤ ∑ e, ∑ f, A e f ^ 2 := by
  have h : ∑ e, ∑ f, 2 * (A e f * A f e) ≤
      ∑ e, ∑ f, (A e f ^ 2 + A f e ^ 2) :=
    Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun f _ ↦ by
      linarith only [sq_nonneg (A e f - A f e)]
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  have h' : ∑ e, ∑ f, A f e ^ 2 = ∑ e, ∑ f, A e f ^ 2 := Finset.sum_comm
  linarith only [h,h']

def size (A : L → L → ℝ) := ∑ e, ∑ f, A e f ^ 2

theorem pair_sum (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (A : L → L → ℝ) (U : Ω) :
    ∑ e, ∑ f, pairTerm β e f (A e) (A f) U ≤
      48 * (∑ e, β * value (A e) U ^ 2) + 48 ^ 2 * size A := by
  let v (e : L) := value (A e) U
  let B (e f : L) := gradient (A e) f U
  have h₁ : ∑ e, ∑ f, β * v e * (v f * entry e f U) ≤
      48 * (∑ e, β * v e ^ 2) := by
    have he : (∑ e, ∑ f, β * v e * (v f * entry e f U)) = β * form v U := by
      unfold form ConditionalExponentialSquareOfWilsonLinkForces4D.gradient
      simp_rw [Finset.mul_sum,mul_assoc]
    rw [he,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (form_bound hm v U)) hb).trans_eq
      (by ring)
  have h₂ : ∑ e, ∑ f, B e f * B f e ≤ 48 ^ 2 * size A := by
    refine (trace_square B).trans ?_
    unfold size
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ gradient_square hm (A e) U
  unfold pairTerm
  simp_rw [Finset.sum_add_distrib]
  exact add_le_add h₁ h₂

theorem full_square (hm : 2 ≤ M) (β : ℝ) (a : L → ℝ) :
    (∫ U, β * value a U ^ 2 ∂law M β) ≤ 48 * ∑ f, a f ^ 2 := by
  have hx := mean_square hm β (0 : Site4D N) 1 a (r := M)
    (fun e h ↦ (h (torusInfDist_le_side 0 e.1)).elim)
  have hv : Continuous (fun U ↦ value a U ^ 2) := (value_cont a).pow 2
  rw [integral_const_mul]
  rw [← (ballCondExpect_eq_integral_gibbs G₂
    (continuous_charPlaq G₂ su2FundRep) β M M 0 1).2 _ hv] at hx
  exact hx

/-- The squared norm of the centered quadratic test has a bound proportional
to the sum of squared coefficients. There is no factor counting the links. -/
theorem test_bound (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (A : L → L → ℝ) :
    (∫ U, test β A U ^ 2 ∂law M β) ≤ 4608 * size A := by
  let B (e : L) (U : Ω) := β * value (A e) U ^ 2
  let H (U : Ω) := ∑ e, B e U
  let Y (U : Ω) := ∑ e, ∑ f, pairTerm β e f (A e) (A f) U
  have hy : Continuous Y := continuous_finsetSum _ fun e _ ↦
    continuous_finsetSum _ fun f _ ↦ pairTerm_cont _ e f _ _
  have hc (e) : Continuous (B e) := continuous_const.mul ((value_cont (A e)).pow 2)
  have hh : Continuous H := continuous_finsetSum _ fun e _ ↦ hc e
  have hu : (∫ U, H U ∂law M β) ≤ 48 * size A := by
    unfold H size
    rw [integral_finsetSum _ (fun e _ ↦ integrable β (hc e)),Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ full_square hm β (A e)
  have hi := (integrable β hh).const_mul (48 : ℝ)
  have hj : Integrable (fun _ : Ω ↦ 48 ^ 2 * size A) (law M β) := integrable_const _
  have h : (∫ U, Y U ∂law M β) ≤
      ∫ U, 48 * H U + 48 ^ 2 * size A ∂law M β :=
    integral_mono (integrable β hy) (hi.add hj) (pair_sum hm hb A)
  rw [integral_add hi hj,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  rw [test_identity hm]
  change (∫ U, Y U ∂law M β) ≤ _
  linarith only [hu,h]

/-! ## Pairing against the part of a shell lost at the next radius -/

theorem shell_turn (β : ℝ) {e : L} (he : ballLinkPred M r 0 e) (U : Ω) (t : ℝ) :
    shell M β r (turn e t U) = shell M β r U := by
  rw [shell_eq,shell_eq]
  refine congrArg (fun x : ℝ ↦ x - _) (ballCondExpect_congr_exterior G₂ χ β 0 _ ?_)
  intro f hf
  have hn : f ≠ e := fun h ↦ hf (h.symm ▸ he)
  simp [turn,linkMul,hn]

theorem row_orthogonal (hm : 2 ≤ M) (β : ℝ) {e : L} (he : ballLinkPred M r 0 e)
    (a : L → ℝ) :
    ∫ U, shell M β r U * rowTest β e a U ∂law M β = 0 := by
  have hs := shell_continuous M β r
  have hd : Along e (fun U ↦ shell M β r U * value a U)
      (fun U ↦ shell M β r U * gradient a e U) := by
    intro U t
    simp_rw [shell_turn β he]
    exact (value_deriv hm a e U t).const_mul _
  have h := by_parts hm β (hs.mul (value_cont a)) (hs.mul (gradient_cont a e)) hd
  refine Eq.trans ?_ ((integral_neg _).trans ((congrArg Neg.neg h).trans neg_zero))
  exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only [rowTest,Pi.mul_apply]; ring)

theorem test_orthogonal (hm : 2 ≤ M) (β : ℝ) {A : L → L → ℝ}
    (ha : ∀ e, ¬ballLinkPred M r 0 e → ∀ f, A e f = 0) :
    ∫ U, shell M β r U * test β A U ∂law M β = 0 := by
  have hs := shell_continuous M β r
  unfold test
  simp_rw [Finset.mul_sum]
  have hi (e) : Integrable (fun U ↦ shell M β r U * rowTest β e (A e) U) (law M β) :=
    integrable β (hs.mul (rowTest_cont β e (A e)))
  rw [integral_finsetSum _ (fun e _ ↦ hi e)]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases h : ballLinkPred M r 0 e
  · exact row_orthogonal hm β h _
  simp [rowTest,value,ConditionalExponentialSquareOfWilsonLinkForces4D.gradient,ha e h]

theorem shell_drop (β : ℝ) {R : ℕ} (hr : r ≤ R) :
    (∫ U, (shell M β r U - shell M β R U) ^ 2 ∂law M β) =
      raw β (Set.univ : Set Ω) r - raw β (Set.univ : Set Ω) R := by
  let f := shell M β r
  let g := shell M β R
  have hf : Continuous f := shell_continuous _ _ _
  have hg : Continuous g := shell_continuous _ _ _
  have h₁ : Continuous (fun U ↦ f U ^ 2) := hf.pow 2
  have h₂ : Continuous (fun U ↦ g U ^ 2) := hg.pow 2
  have h₃ : Continuous (fun U ↦ f U * g U) := hf.mul hg
  have hr' := (full β h₁).trans (raw_full M β r)
  have hR' := (full β h₂).trans (raw_full M β R)
  have hp := (full β h₃).trans (successive M β hr)
  have heq : (fun U ↦ (shell M β r U - shell M β R U) ^ 2) =
      fun U ↦ (f U ^ 2 + g U ^ 2) - 2 * (f U * g U) := by
    funext U
    unfold f g
    ring
  have hi : Integrable (fun U ↦ f U ^ 2 + g U ^ 2) (law M β) :=
    (integrable β h₁).add (integrable β h₂)
  rw [heq,integral_sub hi
    ((integrable β h₃).const_mul _),integral_add (integrable β h₁) (integrable β h₂),
    integral_const_mul,hr',hR',hp]
  ring


/-! ## Lower bounds for the dissipated energy -/

def probe (β : ℝ) (e f : L) (U : Ω) :=
  β * linkForce f U * linkForce e U - entry e f U

theorem probe_cont (β : ℝ) (e f : L) : Continuous (probe β e f) :=
  ((continuous_const.mul (continuous_linkForce f)).mul (continuous_linkForce e)).sub
    (entry_cont e f)

theorem row_linear (β : ℝ) (e : L) (a : L → ℝ) (U : Ω) :
    rowTest β e a U = ∑ f, a f * probe β e f U := by
  unfold rowTest value ConditionalExponentialSquareOfWilsonLinkForces4D.gradient
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  unfold probe
  ring

def coefficient (β : ℝ) (r : ℕ) (e f : L) :=
  ∫ U, shell M β r U * probe β e f U ∂law M β

theorem row_pair (β : ℝ) (r : ℕ) (e : L) (a : L → ℝ) :
    (∫ U, shell M β r U * rowTest β e a U ∂law M β) =
      ∑ f, a f * coefficient β r e f := by
  have hs := shell_continuous M β r
  simp_rw [row_linear,Finset.mul_sum]
  have hi (f) : Integrable (fun U ↦ shell M β r U * (a f * probe β e f U)) (law M β) :=
    integrable β (hs.mul (continuous_const.mul (probe_cont β e f)))
  rw [integral_finsetSum _ (fun f _ ↦ hi f)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  unfold coefficient
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U ↦ mul_left_comm _ _ _)

def pairing (β : ℝ) (r : ℕ) (A : L → L → ℝ) :=
  ∑ e, ∑ f, A e f * coefficient β r e f

theorem lost_pair (hm : 2 ≤ M) (β : ℝ) (r : ℕ) {R : ℕ} {A : L → L → ℝ}
    (ha : ∀ e, ¬ballLinkPred M R 0 e → ∀ f, A e f = 0) :
    (∫ U, (shell M β r U - shell M β R U) * test β A U ∂law M β) =
      pairing β r A := by
  have hc (s : ℕ) : Integrable (fun U ↦ shell M β s U * test β A U) (law M β) :=
    integrable β ((shell_continuous M β s).mul (test_cont β A))
  simp_rw [sub_mul]
  rw [integral_sub (hc r) (hc R),test_orthogonal hm β ha,sub_zero]
  unfold test pairing
  simp_rw [Finset.mul_sum]
  have hi (e) : Integrable (fun U ↦ shell M β r U * rowTest β e (A e) U) (law M β) :=
    integrable β ((shell_continuous M β r).mul (rowTest_cont β e (A e)))
  rw [integral_finsetSum _ (fun e _ ↦ hi e)]
  exact Finset.sum_congr rfl fun e _ ↦ row_pair β r e (A e)

/-- Any multiple of the lost signal can be tested against an arbitrary
matrix supported on interior rows. The variance term is evaluated by
`test_identity`. -/
theorem residual (hm : 2 ≤ M) (β c : ℝ) {R : ℕ} (hr : r ≤ R) {A : L → L → ℝ}
    (ha : ∀ e, ¬ballLinkPred M R 0 e → ∀ f, A e f = 0) :
    c ^ 2 * (raw β (Set.univ : Set Ω) r - raw β (Set.univ : Set Ω) R)
      - 2 * c * pairing β r A + (∫ U, test β A U ^ 2 ∂law M β) =
    ∫ U, (c * (shell M β r U - shell M β R U) - test β A U) ^ 2 ∂law M β := by
  let d (U : Ω) := shell M β r U - shell M β R U
  let t := test β A
  have hd : Continuous d := (shell_continuous _ _ _).sub (shell_continuous _ _ _)
  have ht : Continuous t := test_cont β A
  have h₁ : Integrable (fun U ↦ d U ^ 2) (law M β) := integrable β (hd.pow 2)
  have h₂ : Integrable (fun U ↦ d U * t U) (law M β) := integrable β (hd.mul ht)
  have h₃ : Integrable (fun U ↦ t U ^ 2) (law M β) := integrable β (ht.pow 2)
  rw [← shell_drop β hr,← lost_pair hm β r ha,← integral_const_mul,
    ← integral_const_mul,← integral_sub (h₁.const_mul _) (h₂.const_mul _),
    ← integral_add ((h₁.const_mul _).sub' (h₂.const_mul _)) h₃]
  apply integral_congr_ae
  filter_upwards with U
  dsimp only [d,t,Pi.sub_apply]
  ring

open Classical in
def detector (β : ℝ) (r R : ℕ) (e f : L) :=
  if ballLinkPred M R 0 e then coefficient β r e f else 0

theorem detector_support (β : ℝ) (r R : ℕ) :
    ∀ e : L, ¬ballLinkPred M R 0 e → ∀ f, detector β r R e f = 0 := by
  intro e he f
  exact ite_eq_right he

theorem detector_pairing (β : ℝ) (r R : ℕ) :
    pairing β r (detector (M := M) β r R) = size (detector (M := M) β r R) := by
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  unfold detector
  split_ifs <;> ring

/-- The loss of energy dominates the sum of the squared responses of
all force pairs whose first link is inside the larger ball. -/
theorem dissipation (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) {R : ℕ} (hr : r ≤ R) :
    size (detector (M := M) β r R) ≤
      4608 * (raw β (Set.univ : Set Ω) r - raw β (Set.univ : Set Ω) R) := by
  have h := residual hm β 4608 hr (detector_support β r R)
  rw [detector_pairing] at h
  have h' := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) h.ge
  linarith only [h',test_bound hm hb (detector (M := M) β r R)]

/-! ## A uniform square sum across all dyadic annuli -/

open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw_nonneg)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (energy_decreasing initial_second prob_univ)
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D

theorem dyadic (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (n : ℕ) :
    ∑ k ∈ Finset.range n, size (detector (M := M) β (2 ^ k) (2 ^ (k+1))) ≤
      4608 * (raw β (Set.univ : Set Ω) 1 - raw β (Set.univ : Set Ω) (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := dissipation hm hb (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.le_succ n))
    rw [Finset.sum_range_succ]
    exact (add_le_add ih h).trans_eq (by ring)

theorem initial {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hb : 0 < β) :
    β ^ 2 * raw β (Set.univ : Set Ω) 1 ≤ 16 / Real.exp 1 ^ 2 := by
  let f : Ω → ℝ := plaqCubeCellField F₂.wilsonPlaq 0
  have hc : Continuous F₂.wilsonPlaq := continuous_charPlaq G₂ su2FundRep
  have hu : Measurable f := (continuous_plaqCubeCellField hc 0).measurable
  have h := abs_wilsonPlaq_le_and_one_pos F₂
  have h₁ (U) : |f U| ≤ 1 := abs_plaqCubeCellField_le _ h.1 h.2 0 U
  have hS : MeasurableSet (Set.univ : Set Ω) := MeasurableSet.univ
  have hp := prob_univ (M := M) hc β
  have hi := initial_second he hm hb hS (by rw [hp]; exact zero_lt_one)
  dsimp only at hi
  rw [hp,mul_one] at hi
  have hd := energy_decreasing hc β 1 hS (centred_measurable _ _ _ hu)
    (centred_bound hc β hS hu h₁)
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg β)).trans hi

/-- No dependence on the number of shells, the side, or the positive
coupling remains after scaling the response matrix by the coupling. -/
theorem uniform {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) {β : ℝ} (hb : 0 < β) (n : ℕ) :
    β ^ 2 * (∑ k ∈ Finset.range n, size (detector (M := M) β (2 ^ k) (2 ^ (k+1)))) ≤
      73728 / Real.exp 1 ^ 2 := by
  have h := dyadic (M := M) (by omega) hb.le n
  have hn := raw_nonneg β (show MeasurableSet (Set.univ : Set Ω) from MeasurableSet.univ) (2 ^ n)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg β)).trans ?_
  refine le_trans (b := 4608 * (16 / Real.exp 1 ^ 2)) ?_ (by exact le_of_eq (by ring))
  linarith only [initial he hm hb,mul_nonneg (sq_nonneg β) hn]

/-! ## The fraction removed at a doubling -/

def detected (M : ℕ) [NeZero M] (β : ℝ) (r R : ℕ) :=
  let A := detector (M := M) β r R
  size A ^ 2 / (∫ U, test β A U ^ 2 ∂law M β)

/-- Use the exact variance of the joint test. The quotient is defined
also for a zero test, in which case the squared response vanishes. -/
theorem detected_bounds (hm : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) {R : ℕ} (hr : r ≤ R) :
    size (detector (M := M) β r R) / 4608 ≤ detected M β r R ∧
    detected M β r R ≤ raw β (Set.univ : Set Ω) r - raw β (Set.univ : Set Ω) R := by
  let A := detector (M := M) β r R
  let V := ∫ U, test β A U ^ 2 ∂law M β
  let D := raw β (Set.univ : Set Ω) r - raw β (Set.univ : Set Ω) R
  have hd : Continuous (fun U ↦ shell M β r U - shell M β R U) :=
    (shell_continuous _ _ _).sub (shell_continuous _ _ _)
  have hv : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hn : 0 ≤ D := (integral_nonneg fun _ ↦ sq_nonneg _).trans_eq (shell_drop β hr)
  have hp : size A ^ 2 ≤ D * V := by
    have h := Aperanton.WeightedGramBlocks.integral_mul_sq_le (law M β) hd (test_cont β A)
    simp only [← sq] at h
    rw [lost_pair hm β r (detector_support β r R),detector_pairing,shell_drop β hr] at h
    exact h
  change size A / 4608 ≤ size A ^ 2 / V ∧ size A ^ 2 / V ≤ D
  rcases hv.eq_or_lt with h|h
  · rw [← h,mul_zero] at hp
    have hh : size A = 0 := by nlinarith only [hp]
    simpa [hh] using hn
  have hs : 0 ≤ size A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr hp⟩
  exact (mul_le_mul_of_nonneg_left (test_bound hm hb A)
    (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 4608))).trans_eq (by ring)

open Aperanton.TwoLoopRescaledSchedule4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (signal_factor running loss cubeSource)
open Aperanton.ShellRowOfTheSparseEventFromTheLossOfTheFullWilsonLaw4D (fullRow)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (charge factor)

/-- The only change to a summand is to replace the next energy by the
current energy less the part removed by the joint test. -/
def upper (M : ℕ) [NeZero M] (b : ℕ → ℝ) (j k : ℕ) :=
  let x := raw (b j) (Set.univ : Set (Link4D (box M j) → G₂)) (2 ^ k)
  let d := detected (twoLoopTorusSide M (fun i ↦ i) j) (b j) (2 ^ k) (2 ^ (k+1))
  charge (factor b j k) x (x - d)

theorem one_loss (M : ℕ) [NeZero M] {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (j k : ℕ) :
    loss (fullRow M b j) k ≤ upper M b j k := by
  let m := twoLoopTorusSide M (fun i ↦ i) j
  have hm : 2 ≤ m := by
    change 2 ≤ 2 * (2 ^ j * dyadicConfBase M j)
    exact Nat.le_mul_of_pos_right _
      (Nat.mul_pos (by positivity) (dyadicConfBase_pos (NeZero.pos M) j))
  let S := (Set.univ : Set (Link4D (box M j) → G₂))
  let x := raw (b j) S (2 ^ k)
  let y := raw (b j) S (2 ^ (k+1))
  let d := detected m (b j) (2 ^ k) (2 ^ (k+1))
  have hd : d ≤ x - y := (detected_bounds hm (hb j).le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ k))).2
  have hx : 0 ≤ x := raw_nonneg _ MeasurableSet.univ _
  have hc : 0 ≤ factor b j k := by unfold factor; positivity
  have he : loss (fullRow M b j) k = charge (factor b j k) x y := by
    have h₀ (i : ℕ) : fullRow M b j i =
        b (j - i) ^ 2 * ((↑(2 ^ i : ℕ) : ℝ) ^ 8 * raw (b j) S (2 ^ i)) :=
      congrArg (b (j - i) ^ 2 * ·) (signal_factor
        (show Continuous F₂.wilsonPlaq from continuous_charPlaq G₂ su2FundRep)
        (b j) _ S (cubeSource M j))
    rw [loss,h₀,h₀,charge,factor]
    congr 1
    change (b (j - (k + 1)) ^ 2 * ((↑(2 ^ (k+1) : ℕ) : ℝ) ^ 8 * y) -
      b (j - k) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * x)) /
        (b (j - k) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * x)) =
      (256 * b (j - (k + 1)) ^ 2 / b (j - k) ^ 2 * y - x) / x
    by_cases hh : x = 0
    · simp [hh]
    push_cast
    rw [pow_succ]
    have h := (hb (j - k)).ne'
    field_simp
    ring
  rw [he]
  change max 0 _ ≤ max 0 ((factor b j k * (x - d) - x) / x)
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left (show y ≤ x - d by linarith only [hd]) hc) le_rfl) hx)

theorem sum_loss (M : ℕ) [NeZero M] {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (j n : ℕ) :
    ∑ k ∈ Finset.range n, loss (fullRow M b j) k ≤
      ∑ k ∈ Finset.range n, upper M b j k :=
  Finset.sum_le_sum fun k _ ↦ one_loss M hb j k
end
end Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D
