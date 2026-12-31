/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D

/-!
# The probability cost of flat faces of the original fine Wilson field

Rotating a designated link in both directions pays a uniform lower
cost in the very same law, with any nonnegative continuous weight
invariant under the two rotations. This tests the use of flat cubes
directly at the microscopic scale. It does not test least-action
extensions, a coarser field, or centered fluctuations around them.
-/

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.LinkForceSchwingerDyson4D
namespace Aperanton.OppositeLinkRotationsAndTheCostOfFlatWilsonCubes4D
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
local notation "Ω" => (Link4D N → G)

def price (β : ℝ) (p : Plaquette4D N) (U : Ω) : ℝ :=
  Real.exp (-(64 * (1 + β)) * (2 - χ (plaquetteHolonomy4D U p)))

omit [∀ μ, NeZero (N μ)] in
theorem price_nonneg (β : ℝ) (p : Plaquette4D N) (U : Ω) : 0 ≤ price β p U :=
  (Real.exp_pos _).le

omit [∀ μ, NeZero (N μ)] in
theorem price_le {β : ℝ} (hb : 0 ≤ β) (p : Plaquette4D N) (U : Ω) :
    price β p U ≤ 1 := by
  have h := (abs_le.mp (su2_abs_charPlaq_le_two (plaquetteHolonomy4D U p))).2
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr h))

omit [∀ μ, NeZero (N μ)] in
theorem price_cont (β : ℝ) (p : Plaquette4D N) : Continuous (price β p) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
    ((continuous_charPlaq G su2FundRep).comp (continuous_plaquetteHolonomy4D G p))))

def step (β : ℝ) : ℝ := 1 / (4 * (1 + β))
def angle (β : ℝ) : ℝ := Real.arccos (1 - step β)
def toll : ℝ := Real.exp (-3) / 4

theorem toll_pos : 0 < toll := by unfold toll; positivity

theorem toll_le : toll ≤ 1 / 4 :=
  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num)) (by norm_num)

theorem step_id {β : ℝ} (hb : 0 ≤ β) :
    0 < step β ∧ step β ≤ 1/4 ∧ 4 * (1 + β) * step β = 1 := by
  unfold step
  refine ⟨by positivity, ?_, mul_one_div_cancel (by positivity)⟩
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem angle_cos {β : ℝ} (hb : 0 ≤ β) : Real.cos (angle β) = 1 - step β := by
  obtain ⟨h, h', _⟩ := step_id hb
  exact Real.cos_arccos (by linarith) (by linarith)

omit [∀ μ, NeZero (N μ)] in
theorem price_small {β : ℝ} (hb : 0 ≤ β) {U : Ω} {p : Plaquette4D N}
    (h : step β / 16 ≤ 2 - χ (plaquetteHolonomy4D U p)) :
    price β p U ≤ 1 / 2 := by
  unfold price
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hn := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 64 * (1 + β))
  refine le_trans (b := Real.exp (-1)) (Real.exp_le_exp.mpr ?_) ?_
  · linarith only [hn, (step_id hb).2.2]
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he

/-- A flat face moves away for both rotations. The link-force component
is bounded jointly with the trace, so there is no square-root loss. -/
theorem escape (hN : ∀ i, 2 ≤ N i) (e : Link4D N) (U : Ω)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e) {β : ℝ} (hb : 0 ≤ β)
    (hf : 2 - χ (plaquetteHolonomy4D U p) ≤ step β / 16)
    (x : ℝ) (hx : Real.cos x = 1 - step β) :
    price β p (linkMul e (su2DiagRot x) U) ≤ 1 / 2 := by
  let a := χ (plaquetteHolonomy4D U p)
  let b := χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p)
  have ha : 2 - a ≤ step β / 16 := hf
  have ha2 : a ≤ 2 := (abs_le.mp (su2_abs_charPlaq_le_two _)).2
  have hab : a ^ 2 + b ^ 2 ≤ 4 := su2_plaq_sq_add_quarter_sq_le hN e U hp
  have hb2 : b ^ 2 ≤ step β / 4 := by linarith only [ha, hab, sq_nonneg (2-a)]
  have hsin : Real.sin x ^ 2 ≤ 2 * step β := by
    have h := Real.sin_sq_add_cos_sq x
    rw [hx] at h
    linarith only [h, sq_nonneg (step β)]
  have hs : Real.sin x * b ≤ step β := by
    linarith only [hb2, hsin, sq_nonneg (Real.sin x - 2*b), (step_id hb).1]
  apply price_small hb
  rw [su2_plaq_rotation hN e U hp, hx]
  change step β / 16 ≤ 2 - ((1 - step β)*a + Real.sin x * b)
  linarith only [hs, (step_id hb).1, mul_le_mul_of_nonneg_left ha2
    (by linarith [(step_id hb).2.1] : 0 ≤ 1 - step β)]

theorem paired_ratio (hN : ∀ i, 2 ≤ N i) (e : Link4D N) (U : Ω) {β : ℝ} (hb : 0 ≤ β) :
    2 * Real.exp (-3) ≤
      Real.exp (linkMulDeltaAction χ β e (su2DiagRot (angle β)) U) +
      Real.exp (linkMulDeltaAction χ β e (su2DiagRot (-(angle β))) U) := by
  let d := fun x ↦ linkMulDeltaAction χ β e (su2DiagRot x) U
  have hd : ∀ x, d x = β * (Real.cos x * stapleSum e U - Real.sin x * linkForce e U -
      stapleSum e U) := by
    intro x
    rw [← stapleSum_rot hN]
    unfold d linkMulDeltaAction stapleSum
    rw [Finset.sum_sub_distrib]
  obtain ⟨hs, _, he⟩ := step_id hb
  have h : -3 ≤ 1 / 2 * d (angle β) + 1 / 2 * d (-(angle β)) := by
    rw [hd, hd, Real.cos_neg, Real.sin_neg, angle_cos hb]
    linarith only [hs, he, mul_le_mul_of_nonneg_left
      (abs_le.mp (abs_stapleSum_le hN e U)).2 (mul_nonneg hb hs.le)]
  have hc := convexOn_exp.2 (Set.mem_univ (d (angle β))) (Set.mem_univ (d (-(angle β))))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  change _ ≤ Real.exp (d (angle β)) + Real.exp (d (-(angle β)))
  linarith only [(Real.exp_le_exp.mpr h).trans hc]

theorem one_flat (hN : ∀ i, 2 ≤ N i) (e : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e) {F : Ω → ℝ} (hF : Continuous F)
    (hn : ∀ U, 0 ≤ F U) (hi : ∀ g U, F (linkMul e g U) = F U) {β : ℝ} (hb : 0 ≤ β) :
    (1 + toll) * ymExpect4D G χ β N (fun U ↦ F U * price β p U) ≤
      ymExpect4D G χ β N F := by
  have hs : Continuous χ := continuous_charPlaq G su2FundRep
  let H := fun U ↦ F U - F U * price β p U
  have hc : Continuous H := hF.sub (hF.mul (price_cont β p))
  let A := fun x U ↦ H (linkMul e (su2DiagRot x) U) *
    Real.exp (linkMulDeltaAction χ β e (su2DiagRot x) U)
  have ha : ∀ x, Continuous (A x) := fun x ↦
    (hc.comp (continuous_linkMul_config e _)).mul
      (Real.continuous_exp.comp (continuous_linkMulDeltaAction_config hs β e _))
  have he : ∀ x, ymExpect4D G χ β N (A x) = ymExpect4D G χ β N H := fun x ↦
    (ymExpect4D_linkMul_schwingerDyson G hs β e (su2DiagRot x) hc).1
  have h0 : ∀ x U, 0 ≤ A x U := fun _ _ ↦ mul_nonneg
    (sub_nonneg.mpr (mul_le_of_le_one_right (hn _) (price_le hb p _))) (Real.exp_pos _).le
  let x := angle β
  have hh : ∀ U, 0 ≤ H U := fun U ↦ sub_nonneg.mpr
    (mul_le_of_le_one_right (hn U) (price_le hb p U))
  have hi' : ∀ U, 4 * toll * F U ≤ A x U + A (-x) U + 2 * H U := by
    intro U
    rcases le_total (step β / 16) (2 - χ (plaquetteHolonomy4D U p)) with h|h
    · have hh' := mul_le_mul_of_nonneg_left (price_small hb h) (hn U)
      have hw := mul_le_mul_of_nonneg_right toll_le (hn U)
      unfold H
      linarith only [hh', hw, h0 x U, h0 (-x) U]
    · have lower : ∀ t, Real.cos t = 1 - step β →
          F U / 2 * Real.exp (linkMulDeltaAction χ β e (su2DiagRot t) U) ≤ A t U := by
        intro t ht
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        unfold H
        rw [hi]
        linarith only [mul_le_mul_of_nonneg_left (escape hN e U hp hb h t ht) (hn U)]
      have h1 := lower x (angle_cos hb)
      have h2 := lower (-x) (by rw [Real.cos_neg]; exact angle_cos hb)
      have h3 := mul_le_mul_of_nonneg_left (paired_ratio hN e U hb) (hn U)
      unfold toll
      unfold x at h1 h2
      linarith only [h1, h2, h3, hh U]
  have heq := ymExpect4D_mono G hs β N
    (F := fun U ↦ 4 * toll * F U)
    (F' := fun U ↦ A x U + A (-x) U + 2 * H U)
    (continuous_const.mul hF) (((ha x).add (ha (-x))).add (continuous_const.mul hc)) hi'
  rw [ymExpect4D_const_mul G χ β N,
    ymExpect4D_add G hs β N (F := fun U ↦ A x U + A (-x) U) (F' := fun U ↦ 2 * H U)
      ((ha x).add (ha (-x))) (continuous_const.mul hc),
    ymExpect4D_add G hs β N (ha x) (ha (-x)), ymExpect4D_const_mul G χ β N, he, he] at heq
  have hH : 0 ≤ ymExpect4D G χ β N H := ymExpect4D_nonneg G hs β N hh
  have ht := mul_nonneg toll_pos.le hH
  unfold H at heq ht
  rw [ymExpect4D_sub G hs β N (F' := fun U ↦ F U * price β p U)
    hF (hF.mul (price_cont β p))] at heq ht
  linarith only [heq, ht]

set_option maxHeartbeats 800000 in
-- The induction carries the invariant weight through every finite product.
theorem many_flat {ι : Type*} (I : Finset ι) (hN : ∀ i, 2 ≤ N i)
    (e : ι → Link4D N) (p : ι → Plaquette4D N)
    (hp : ∀ i, p i ∈ linkStaplePlaquettes N (e i))
    (hpair : ∀ i j, i ≠ j → p j ∉ linkStaplePlaquettes N (e i))
    {F : Ω → ℝ} (hF : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hi : ∀ i g U, F (linkMul (e i) g U) = F U) {β : ℝ} (hb : 0 ≤ β) :
    (1 + toll) ^ I.card *
      ymExpect4D G χ β N (fun U ↦ F U * ∏ i ∈ I, price β (p i) U) ≤
        ymExpect4D G χ β N F := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hx ih =>
    let J := fun U ↦ F U * ∏ j ∈ I, price β (p j) U
    have hj : Continuous J := hF.mul (continuous_finsetProd _ fun j _ ↦ price_cont β (p j))
    have hjn : ∀ U, 0 ≤ J U := fun U ↦ mul_nonneg (hn U)
      (Finset.prod_nonneg (fun _ _ ↦ price_nonneg _ _ _))
    have hji : ∀ g U, J (linkMul (e i) g U) = J U := by
      intro g U
      unfold J
      rw [hi i g U]
      apply congrArg (fun x : ℝ ↦ F U * x)
      refine Finset.prod_congr rfl ?_
      intro j hj'
      unfold price
      rw [plaquetteHolonomy4D_linkMul_of_not_mem_staple (e i) g U
        (hpair i j (fun h ↦ hx (h.symm ▸ hj' : i ∈ I)))]
    have hstep := one_flat hN (e i) (hp i) hj hjn hji hb
    have hh : (fun U ↦ F U * ∏ j ∈ insert i I, price β (p j) U) =
        (fun U ↦ J U * price β (p i) U) := by
      funext U
      rw [Finset.prod_insert hx, mul_comm (price β (p i) U), ← mul_assoc]
    rw [hh, Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep
      (pow_nonneg (add_nonneg zero_le_one toll_pos.le) _)).trans ih

open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (pt quatHom cell_eq_plaq twoSided_quatHom sq_offOne_quatHom)
open Aperanton.LinkFieldsOnABox4D (Pt sites plaqs mem_sites mem_plaqs up up_self)
open Aperanton.LeastFramesOnABox4D (energy gap)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
  (cubeBox cubeBase boxField place_inj shift_place cell_place)
open MeasureTheory

variable {L : ℕ} {Nc : Fin 4 → ℕ}

def grid (j : Fin 4 → Fin L) : Pt := fun μ ↦ 2 * (j μ).val

theorem grid_mem (j : Fin 4 → Fin L) :
    grid j ∈ plaqs (cubeBox L) 1 0 := by
  have h : ∀ i, grid j i + 1 < cubeBox L i := by
    intro i
    unfold grid cubeBox
    have := (j i).isLt
    omega
  exact mem_plaqs.mpr ⟨mem_sites.mpr (fun i ↦ (Nat.lt_succ_self _).trans (h i)), h 1, h 0⟩

def face (y : Site4D Nc) (j : Fin 4 → Fin L) : Plaquette4D N :=
  (pt (cubeBase L y) (grid j), ⟨(0,1), by decide⟩)

def edge (y : Site4D Nc) (j : Fin 4 → Fin L) : Link4D N :=
  (pt (cubeBase L y) (grid j), 0)

theorem own_face (y : Site4D Nc) (j : Fin 4 → Fin L) :
    face y j ∈ linkStaplePlaquettes N (edge y j) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

theorem other_face (hL : 0 < L) (hf : ∀ μ, N μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (i j : Fin 4 → Fin L) (hne : i ≠ j) :
    face y j ∉ linkStaplePlaquettes N (edge y i) := by
  have hs : ∀ k : Fin 4 → Fin L, grid k ∈ sites (cubeBox L) :=
    fun k ↦ (mem_plaqs.mp (grid_mem k)).1
  have hu : up (grid j) 1 ∈ sites (cubeBox L) := by
    refine mem_sites.mpr (fun μ ↦ ?_)
    by_cases hμ : μ = 1
    · subst μ
      rw [up_self]
      exact (mem_plaqs.mp (grid_mem j)).2.1
    · rw [Aperanton.LinkFieldsOnABox4D.up_of_ne _ hμ]
      exact mem_sites.mp (hs j) μ
  intro h
  rcases (Finset.mem_filter.mp h).2 with h'|h'|h'|h'
  · have he := place_inj hL hf h4 (hs j) (hs i) (congrArg Prod.fst h')
    apply hne
    funext μ
    apply Fin.ext
    have he' := congrFun he μ
    unfold grid at he'
    omega
  · exact (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.snd h')
  · have he : shiftSite4D (pt (cubeBase L y) (grid j) : Site4D N) 1 =
        pt (cubeBase L y) (grid i) := congrArg Prod.fst h'
    rw [shift_place] at he
    have hc := congrFun (place_inj hL hf h4 hu (hs i) he) 1
    rw [up_self] at hc
    unfold grid at hc
    omega
  · exact (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.snd h')

omit [∀ μ, NeZero (N μ)] in
theorem sum_face_le_energy (L : ℕ) (y : Site4D Nc) (U : Ω) :
    (∑ j : Fin 4 → Fin L, (2 - χ (plaquetteHolonomy4D U (face y j)))) ≤
      energy (cubeBox L) (boxField L y U) := by
  classical
  have he : ∀ j : Fin 4 → Fin L, 2 - χ (plaquetteHolonomy4D U (face y j)) =
      ‖gap (boxField L y U) 1 0 (grid j)‖ ^ 2 := by
    intro j
    unfold face
    rw [← sq_offOne_quatHom, ← cell_eq_plaq twoSided_quatHom, cell_place]
  have hj : Function.Injective (@grid L) := by
    intro i j h
    funext μ
    apply Fin.ext
    have hh := congrFun h μ
    unfold grid at hh
    omega
  rw [Finset.sum_congr rfl (fun j _ ↦ he j)]
  unfold energy
  refine le_trans ?_ (Finset.single_le_sum (f := fun κ : Fin 4 ↦
    ∑ i, ∑ a ∈ plaqs (cubeBox L) κ i, ‖gap (boxField L y U) κ i a‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ 1))
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 4 ↦
    ∑ a ∈ plaqs (cubeBox L) 1 i, ‖gap (boxField L y U) 1 i a‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ 0))
  rw [← Finset.sum_image (f := fun a ↦ ‖gap (boxField L y U) 1 0 a‖ ^ 2)
    (s := Finset.univ) (g := grid) hj.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro a ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  exact grid_mem _

open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)

omit [∀ μ, NeZero (N μ)] in
theorem continuous_cube (L : ℕ) (y : Site4D Nc) :
    Continuous (fun U : Ω ↦ energy (cubeBox L) (boxField L y U)) := by
  have h : ∀ (μ : Fin 4) (a : Pt), Continuous (fun U : Ω ↦ boxField L y U μ a) :=
    fun _ _ ↦ continuous_quat.comp (continuous_apply _)
  unfold energy
  exact continuous_finsetSum _ fun κ _ ↦ continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun a _ ↦
      (((h κ a).mul (h i (up a κ))).sub ((h i a).mul (h κ (up a i)))).norm.pow 2


theorem laplace_cube (hL : 0 < L) (hf : ∀ μ, N μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    {F : Ω → ℝ} (hF : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hi : ∀ (i : Fin 4 → Fin L) g U, F (linkMul (edge y i) g U) = F U)
    {β : ℝ} (hb : 0 ≤ β) :
    (1 + toll) ^ (L ^ 4) * ymExpect4D G χ β N (fun U ↦
      F U * Real.exp (-(64 * (1 + β)) * energy (cubeBox L) (boxField L y U))) ≤
        ymExpect4D G χ β N F := by
  have hN : ∀ μ, 2 ≤ N μ := by
    intro μ
    rw [hf μ]
    have := Nat.mul_le_mul_left L (h4 μ)
    omega
  have h := many_flat (Finset.univ : Finset (Fin 4 → Fin L)) hN (edge y) (face y)
    (own_face y) (other_face hL hf h4 y) hF hn hi hb
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have ht := toll_pos
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  refine ymExpect4D_mono G (continuous_charPlaq G su2FundRep) β N
    (hF.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_cube L y))))
    (hF.mul (continuous_finsetProd _ fun _ _ ↦ price_cont _ _)) ?_
  intro U
  refine mul_le_mul_of_nonneg_left ?_ (hn U)
  unfold price
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sum_face_le_energy L y U)
    (neg_nonpos.mpr (by positivity)))

def rate : ℝ := Real.log (1 + toll) / 2

theorem rate_pos : 0 < rate := by
  exact div_pos (Real.log_pos (lt_add_of_pos_right _ toll_pos)) (by norm_num)

/-- A volume exponent for the lower tail. The same weight multiplies the
two integrals, with no cost in its size. Its values may depend on all links
other than the selected edges. -/
theorem flat_cube_price (hL : 0 < L) (hf : ∀ μ, N μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    {F : Ω → ℝ} (hF : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hi : ∀ (i : Fin 4 → Fin L) g U, F (linkMul (edge y i) g U) = F U)
    {β : ℝ} (hb : 0 ≤ β) (a : ℝ) (ha : 64 * (1 + β) * a ≤ rate * L ^ 4) :
    ymExpect4D G χ β N
      ({U : Ω | energy (cubeBox L) (boxField L y U) ≤ a}.indicator F) ≤
        Real.exp (-(rate * L ^ 4)) * ymExpect4D G χ β N F := by
  let E := {U : Ω | energy (cubeBox L) (boxField L y U) ≤ a}
  let A := rate * (L : ℝ) ^ 4
  let B := fun U : Ω ↦ Real.exp (-(64 * (1 + β)) * energy (cubeBox L) (boxField L y U))
  have hs : Continuous χ := continuous_charPlaq G su2FundRep
  have hm : MeasurableSet E := (isClosed_le (continuous_cube L y) continuous_const).measurableSet
  have hc : Continuous B :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_cube L y))
  have hl : ymExpect4D G χ β N (E.indicator F) ≤
      Real.exp A * ymExpect4D G χ β N (fun U ↦ F U * B U) := by
    rw [← ymExpect4D_const_mul G χ β N]
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β N).le
    have he : (fun U : Ω ↦ wilsonBoltzmann4D χ β U * E.indicator F U) =
        E.indicator (fun U ↦ wilsonBoltzmann4D χ β U * F U) := by
      funext U
      by_cases hU : U ∈ E <;> simp [hU]
    rw [he]
    have hi₁ := (integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs β).mul hF)).indicator hm
    have hi₂ := integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs β).mul
        ((continuous_const (y := Real.exp A)).mul (hF.mul hc)))
    refine integral_mono hi₁ hi₂ ?_
    intro U
    change E.indicator (fun V ↦ wilsonBoltzmann4D χ β V * F V) U ≤
      wilsonBoltzmann4D χ β U * (Real.exp A * (F U * B U))
    have hw := wilsonBoltzmann4D_pos χ β U
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, mul_left_comm (Real.exp A)]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hn U) ?_) hw.le
      unfold B
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h₀ := (mul_le_mul_of_nonneg_left (show energy (cubeBox L) (boxField L y U) ≤ a
        from hU) (by positivity : 0 ≤ 64 * (1 + β))).trans ha
      unfold A
      linarith only [h₀]
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg hw.le (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (hn U) (Real.exp_pos _).le))
  have heq : Real.exp A = Real.exp (-A) * (1 + toll) ^ (L ^ 4) := by
    have ht := toll_pos
    rw [← Real.exp_log (by positivity : 0 < 1 + toll), ← Real.exp_nat_mul, ← Real.exp_add,
      Nat.cast_pow]
    congr 1
    unfold A rate
    ring
  refine hl.trans ?_
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (laplace_cube hL hf h4 y hF hn hi hb) (Real.exp_pos _).le

/-- The exact field-energy hypothesis of regular_frame at a coarse site.
Here the underlying law is the original full-trace fine Wilson law. -/
theorem frame_input_price (hL : 0 < L) (hf : ∀ μ, N μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc) {β : ℝ} (hb : 0 ≤ β)
    (ha : 64 * (1 + β) * (1 / 200000000) ≤ rate * L ^ 4) :
    ymExpect4D G χ β N
      ({U : Ω | energy (cubeBox L) (boxField L y U) ≤ 1/200000000}.indicator
        (fun _ ↦ (1 : ℝ))) ≤ Real.exp (-(rate * L ^ 4)) := by
  have h := flat_cube_price hL hf h4 y (F := fun _ ↦ (1 : ℝ))
    continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) hb _ ha
  rw [ymExpect4D_const G (continuous_charPlaq G su2FundRep) β N, mul_one] at h
  exact h

open Aperanton.Peristrophe (cube4)
open Aperanton.WilsonContactHead (raw raw_cont)
open Aperanton.FineFibreGaussianShift4D (ymExpect4D_pos_of_pos)
open Aperanton.UVCompositeOperatorLocalization4D (ballLinkPred)
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
  (coreSum)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (sourceSum coreBoxAt torusInfDist_le_of_mem_coreBoxAt)
open Aperanton.TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D (raw_reads)

variable {J : Type*} [Fintype J] {M : ℕ} [NeZero M]

/-- Signed cores with the unaltered full denominator, including any
strictly positive continuous record weight missing the designated edges.
The number, signs and magnitudes of all coefficients are unrestricted. -/
theorem signed_cube (hL : 0 < L) (hf : ∀ μ, cube4 M μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (y : Site4D Nc)
    (R : ℕ) (z : J → Site4D (cube4 M)) (k l : J → Fin 4) (v : J → ℝ) (t : ℝ)
    (hmiss : ∀ i (j : Fin 4 → Fin L), ¬ ballLinkPred M (R / 2 + 2) (z i) (edge y j))
    {W : (Link4D (cube4 M) → G) → ℝ} (hw : Continuous W) (hp : ∀ U, 0 < W U)
    (hi : ∀ (i : Fin 4 → Fin L) g U, W (linkMul (edge y i) g U) = W U)
    {β : ℝ} (hb : 0 ≤ β) (a : ℝ) (ha : 64 * (1 + β) * a ≤ rate * L ^ 4) :
    let T := sourceSum (fun i ↦ coreSum (raw (k i) (l i)) (coreBoxAt M R (z i))) v
    let F := fun U ↦ W U * Real.exp (t * T U)
    0 < ymExpect4D G χ β (cube4 M) F ∧
    ymExpect4D G χ β (cube4 M) ({U | energy (cubeBox L) (boxField L y U) ≤ a}.indicator F) /
      ymExpect4D G χ β (cube4 M) F ≤ Real.exp (-(rate * L ^ 4)) := by
  intro T F
  have ht : Continuous T := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun x _ ↦ raw_cont _ _ x)
  have hc : Continuous F := hw.mul (Real.continuous_exp.comp (continuous_const.mul ht))
  have hn : ∀ U, 0 < F U := fun U ↦ mul_pos (hp U) (Real.exp_pos _)
  have hd := ymExpect4D_pos_of_pos (continuous_charPlaq G su2FundRep) β hc hn
  refine ⟨hd, (div_le_iff₀ hd).mpr (flat_cube_price hL hf h4 y hc (fun U ↦ (hn U).le)
    ?_ hb a ha)⟩
  intro j g U
  have he : T (linkMul (edge y j) g U) = T U := by
    unfold T sourceSum
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun d ↦ v i * d) ?_
    unfold coreSum
    refine Finset.sum_congr rfl fun x hx ↦ raw_reads (torusInfDist_le_of_mem_coreBoxAt hx) _ _ ?_
    intro e he
    have hne : e ≠ edge y j := fun h ↦ hmiss i j (h ▸ he)
    simp [linkMul, hne]
  unfold F
  rw [hi, he]

end
end Aperanton.OppositeLinkRotationsAndTheCostOfFlatWilsonCubes4D
