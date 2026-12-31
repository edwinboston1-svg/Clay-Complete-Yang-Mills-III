/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D
import Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D

/-!
# Annulus moments of the paired electric field at every radius

Pass from the signed Wilson comparison to factorial moments at
every order. For weights of squared mass at most R⁻⁴ this gives an
exponential moment for β R⁴ times the square of the transported
average. Carry the estimate through conditional integration and
centering on the original torus. The radius does not enter the
choice of coupling.
-/

namespace Aperanton.AnnulusMomentsOfThePairedWilsonElectricFieldAtEveryRadius4D


open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.ContinuumRungBridge4D
open Aperanton.SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D
open Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D
  (cosh_power scaled_factorial)
open Aperanton.ConditionalVarianceShellDecomposition4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ClaySpecLatticeVariance4D (fieldMean)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
private lemma hχ : Continuous chi := continuous_charPlaq G su2FundRep

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {L n j : ℕ} [NeZero L] {β : ℝ}
local notation "E" => Link3D M
local notation "T" => ZMod L
local notation "Nx" => cons4 L M
local notation "Ω" => (Link4D Nx → G)
local notation "av" => ymExpect4D G chi β Nx

def scale := 2 * Real.exp 1 * cost

theorem scale_pos : 0 < scale := mul_pos (by positivity) cost_pos

theorem power_nonneg (a : T → E → ℝ) : 0 ≤ power a :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

section Integral

variable {D : Fin 4 → ℕ} [∀ i, NeZero (D i)]
local notation "U₀" => (Link4D D → G)
local notation "avg" => ymExpect4D G chi β D

theorem cosh_bound {f : U₀ → ℝ} (hf : Continuous f) {r B : ℝ}
    (hp : avg (fun U ↦ Real.exp (r * f U)) ≤ B)
    (hn : avg (fun U ↦ Real.exp (-r * f U)) ≤ B) :
    avg (fun U ↦ Real.cosh (r * f U)) ≤ B := by
  have he : (fun U ↦ Real.cosh (r * f U)) =
      fun U ↦ (1 / 2 : ℝ) * (Real.exp (r * f U) + Real.exp (-r * f U)) := by
    funext U
    rw [Real.cosh_eq,neg_mul]
    ring
  rw [he,ymExpect4D_const_mul,ymExpect4D_add G hχ β D
    (F := fun U ↦ Real.exp (r * f U)) (F' := fun U ↦ Real.exp (-r * f U))
    (Real.continuous_exp.comp (continuous_const.mul hf))
    (Real.continuous_exp.comp (continuous_const.mul hf))]
  linarith only [hp,hn]

theorem factorial {f : U₀ → ℝ} (hf : Continuous f) {v : ℝ} (hv : 0 < v)
    (h : ∀ r : ℝ, avg (fun U ↦ Real.cosh (r * f U)) ≤
      Real.exp (cost * r ^ 2 / v + 1)) (k : ℕ) :
    avg (fun U ↦ (v * f U ^ 2) ^ k) ≤ 2 * Real.exp 1 * scale ^ k * k.factorial := by
  have hc := cost_pos
  let q := ((k : ℝ) / cost)
  let r := Real.sqrt (v * q)
  have hq : 0 ≤ q := div_nonneg (by positivity) hc.le
  have hr : r ^ 2 = v * q := Real.sq_sqrt (by positivity)
  have ha : Continuous (fun U ↦ q ^ k * (v * f U ^ 2) ^ k) :=
    continuous_const.mul ((continuous_const.mul (hf.pow 2)).pow k)
  have hb : Continuous (fun U ↦ 2 * ((k + k).factorial : ℝ) * Real.cosh (r * f U)) :=
    continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul hf))
  have hh := ymExpect4D_mono G hχ β D ha hb fun U ↦ by
    have hd := cosh_power (r * f U) k
    rw [mul_pow,hr] at hd
    rw [← mul_pow,show q * (v * f U ^ 2) = v * q * f U ^ 2 by ring]
    exact hd
  rw [ymExpect4D_const_mul,ymExpect4D_const_mul] at hh
  have hm := h r
  rw [hr,show cost * (v * q) / v = (k : ℝ) by unfold q; field_simp,
    Real.exp_add,← mul_one (k : ℝ),Real.exp_nat_mul] at hm
  have hk : 0 < q ^ k := by
    rcases k.eq_zero_or_pos with e|e
    · rw [e,pow_zero]
      norm_num
    · exact pow_pos (div_pos (by positivity) hc) _
  apply le_of_mul_le_mul_left _ hk
  refine hh.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scaled_factorial k k)
    (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans_eq ?_))
  unfold scale q
  rw [show (k : ℝ) + k = 2 * k by ring]
  simp only [mul_pow,div_pow]
  field_simp

theorem exponential {f : U₀ → ℝ} (hf : Continuous f) {v : ℝ} (hv : 0 < v)
    (h : ∀ r : ℝ, avg (fun U ↦ Real.cosh (r * f U)) ≤
      Real.exp (cost * r ^ 2 / v + 1)) :
    avg (fun U ↦ Real.exp ((2 * scale)⁻¹ * (v * f U ^ 2))) ≤ 4 * Real.exp 1 := by
  let X (U) := (2 * scale)⁻¹ * (v * f U ^ 2)
  have hc : Continuous X := continuous_const.mul (continuous_const.mul (hf.pow 2))
  have hs := scale_pos
  have hn (U) : 0 ≤ X U := by unfold X; positivity
  obtain ⟨V,_,hV⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hU (U) : X U ≤ X V := hV (Set.mem_univ _)
  have ht (k : ℕ) : avg (fun U ↦ X U ^ k) ≤
      2 * Real.exp 1 * (1 / 2) ^ k * k.factorial := by
    have he : (fun U ↦ X U ^ k) =
        fun U ↦ ((2 * scale)⁻¹) ^ k * (v * f U ^ 2) ^ k :=
      funext fun U ↦ mul_pow _ _ _
    rw [he,ymExpect4D_const_mul]
    refine (mul_le_mul_of_nonneg_left (factorial hf hv h k) (by positivity :
      (0 : ℝ) ≤ ((2 * scale)⁻¹) ^ k)).trans_eq ?_
    rw [inv_pow,mul_pow,div_pow,one_pow]
    field_simp
  have he := Aperanton.SpanningCutSetMomentCouplingRadii4D.ymExpect4D_exp_le_of_factorial_moments
    G hχ β D hc (hn V) hn hU (by positivity :
      0 ≤ 2 * Real.exp 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ht
  exact he.trans_eq (by ring)

end Integral

theorem cosh_all (hj : 30 ≤ j) (hl : 2 ^ j ≤ L)
    (he : L = 2 * n) (hN : ∀ i, 2 ≤ Nx i)
    (hcard : Fintype.card (Site3D M) ≤ 2 ^ (3 * (j + 1))) (hb : 0 < β) (ht : β ≤ j + 1)
    {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E → ℕ} (ho : Earlier H d) (a : T → E → ℝ)
    {v : ℝ} (hv : 0 < v) (ha : v * power a ≤ β) (r : ℝ) :
    av (fun U ↦ Real.cosh (r * readout H a U)) ≤ Real.exp (cost * r ^ 2 / v + 1) := by
  have h (t : ℝ) := box_laplace hj hl he hN hcard hb ht hc ho a t
  have hp : cost * r ^ 2 * power a / β ≤ cost * r ^ 2 / v := by
    rw [div_le_div_iff₀ hb hv]
    have hg := mul_le_mul_of_nonneg_left ha (mul_nonneg cost_pos.le (sq_nonneg r))
    linarith only [hg]
  have hq : (1 / 2 : ℝ) ^ (5 * (j + 1)) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine (cosh_bound (contReadout hc a) (h r) ?_).trans (Real.exp_le_exp.mpr (add_le_add hp hq))
  simpa only [neg_sq] using h (-r)

theorem exp_square (hj : 30 ≤ j) (hl : 2 ^ j ≤ L)
    (he : L = 2 * n) (hN : ∀ i, 2 ≤ Nx i)
    (hcard : Fintype.card (Site3D M) ≤ 2 ^ (3 * (j + 1))) (hb : 0 < β) (ht : β ≤ j + 1)
    {H : Frames L M} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E → ℕ} (ho : Earlier H d) (a : T → E → ℝ)
    {R : ℕ} (hr : 1 ≤ R) (ha : (R : ℝ) ^ 4 * power a ≤ 1) :
    av (fun U ↦ Real.exp ((2 * scale)⁻¹ * (β * (R : ℝ) ^ 4 * readout H a U ^ 2))) ≤
      4 * Real.exp 1 := by
  have hv : 0 < β * (R : ℝ) ^ 4 := by positivity
  apply exponential (contReadout hc a) hv
  apply cosh_all hj hl he hN hcard hb ht hc ho a hv
  rw [mul_assoc]
  exact mul_le_of_le_one_right hb.le ha

/-! ## The same average through an annulus -/

section Annulus

local notation "N₀" => cube4 L
local notation "W" => (Link4D N₀ → G)
local notation "ev" => ymExpect4D G chi β N₀

theorem exp_abs_center {R : ℕ} (hr : 1 ≤ R)
    {F : W → ℝ} (hf : Continuous F) (hn : ∀ U, 0 ≤ F U) (z : Site4D N₀)
    {a B : ℝ} (ha : 0 ≤ a) (hB : ev (fun U ↦ Real.exp (a * F U)) ≤ B) :
    ev (fun U ↦ Real.exp (a * |annulusCondCentred G chi β L R (fun _ ↦ F) z U|)) ≤
      2 * B := by
  let x (U : W) := annulusCondCentred G chi β L R (fun _ ↦ F) z U
  let c := ev F
  have hc : 0 ≤ c := by
    unfold c ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (hn U))
      (wilsonPartition4D_pos G hχ β N₀).le
  have hu : Real.exp (a * c) ≤ B := by
    have hm := ymExpect4D_exp_ballCondExpect_sub_const_le G hχ β (M := L) (R := L) z hf 0 a
    simp only [ballCondExpect_eq_ymExpect4D_of_side_le G hχ β le_rfl z hf,
      sub_zero,WilsonTimeSymmetries4D.ymExpect4D_const G hχ] at hm
    exact hm.trans hB
  have hx : Continuous x := continuous_annulusCondCentred G hχ β
    (ψ := fun _ ↦ F) (fun _ ↦ hf) z
  have h (t : ℝ) : ev (fun U ↦ Real.exp (t * x U)) ≤
      ev (fun U ↦ Real.exp (t * (F U - c))) :=
    (ymExpect4D_exp_annulusCondCentred_le G hχ β hr (ψ := fun _ ↦ F) z hf t).trans
      (ymExpect4D_exp_ballCondExpect_sub_const_le G hχ β z hf c t)
  have hi : ev (fun U ↦ Real.exp (a * x U)) ≤ B := by
    refine (h a).trans (le_trans ?_ hB)
    refine ymExpect4D_mono G hχ β N₀
      (Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const)))
      (Real.continuous_exp.comp (continuous_const.mul hf)) fun U ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hc) ha)
  have hj : ev (fun U ↦ Real.exp (-a * x U)) ≤ B := by
    refine (h (-a)).trans (le_trans ?_ hu)
    have he : ev (fun _ ↦ Real.exp (a * c)) = Real.exp (a * c) :=
      WilsonTimeSymmetries4D.ymExpect4D_const G hχ _ _ _
    rw [← he]
    refine ymExpect4D_mono G hχ β N₀
      (Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const)))
      continuous_const fun U ↦ ?_
    exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg ha (hn U)])
  have hp : Continuous (fun U ↦ Real.exp (a * x U)) :=
    Real.continuous_exp.comp (continuous_const.mul hx)
  have hq : Continuous (fun U ↦ Real.exp (-a * x U)) :=
    Real.continuous_exp.comp (continuous_const.mul hx)
  refine (ymExpect4D_mono G hχ β N₀
    (F := fun U ↦ Real.exp (a * |x U|))
    (F' := fun U ↦ Real.exp (a * x U) + Real.exp (-a * x U))
    (Real.continuous_exp.comp (continuous_const.mul hx.abs)) (hp.add hq) ?_).trans ?_
  · intro U
    rcases le_total 0 (x U) with e|e
    · rw [abs_of_nonneg e]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos e,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [ymExpect4D_add G hχ β N₀ hp hq,two_mul]
  exact add_le_add hi hj

end Annulus

/-! ## A common estimate for all tests on a cube -/

def castField {D D' : Fin 4 → ℕ} (e : D = D') (f : (Link4D D → G) → ℝ) :
    (Link4D D' → G) → ℝ := e ▸ f

theorem cast_field {D D' : Fin 4 → ℕ} [∀ i, NeZero (D i)] [∀ i, NeZero (D' i)]
    (e : D = D') {f : (Link4D D → G) → ℝ} (hf : Continuous f) (v : ℝ) (β : ℝ) :
    Continuous (castField e f) ∧
    ymExpect4D G chi β D' (fun U ↦ Real.exp (v * castField e f U ^ 2)) =
    ymExpect4D G chi β D (fun U ↦ Real.exp (v * f U ^ 2)) := by
  subst D'
  exact ⟨hf,rfl⟩

abbrev space (L : ℕ) : Fin 3 → ℕ := fun _ ↦ L
local notation "E₀" => Link3D (space L)
local notation "W" => (Link4D (cube4 L) → G)

theorem box_eq (L : ℕ) : cons4 L (space L) = cube4 L := by
  funext i
  fin_cases i <;> rfl

def paired (H : Frames L (space L)) (a : T → E₀ → ℝ) :=
  castField (box_eq L) (readout H a)

theorem paired_cont {H : Frames L (space L)}
    (hc : ∀ t, Continuous (Function.uncurry (H t))) (a : T → E₀ → ℝ) :
    Continuous (paired H a) :=
  (cast_field (box_eq L) (contReadout hc a) 0 0).1

def strength (β : ℝ) (R : ℕ) := (2 * scale)⁻¹ * (β * (R : ℝ) ^ 4)

theorem strength_pos (hb : 0 < β) {R : ℕ} (hr : 1 ≤ R) : 0 < strength β R := by
  have hs := scale_pos
  unfold strength
  positivity

theorem cube_square (hj : 30 ≤ j) (hl : 2 ^ j ≤ L) (hu : L ≤ 2 ^ (j + 1))
    (he : L = 2 * n) (hb : 0 < β) (ht : β ≤ j + 1)
    {H : Frames L (space L)} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E₀ → ℕ} (ho : Earlier H d) (a : T → E₀ → ℝ)
    {R : ℕ} (hr : 1 ≤ R) (ha : (R : ℝ) ^ 4 * power a ≤ 1) :
    ymExpect4D G chi β (cube4 L)
      (fun U ↦ Real.exp (strength β R * paired H a U ^ 2)) ≤ 4 * Real.exp 1 := by
  have hN : ∀ i, 2 ≤ cons4 L (space L) i := by
    rw [box_eq]
    intro i
    exact (show 2 ≤ L by have h := NeZero.pos L; omega)
  have hcard : Fintype.card (Site3D (space L)) ≤ 2 ^ (3 * (j + 1)) := by
    change Fintype.card (Fin 3 → ZMod L) ≤ _
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,mul_comm 3,pow_mul]
    exact Nat.pow_le_pow_left hu 3
  unfold paired
  rw [(cast_field (box_eq L) (contReadout hc a) (strength β R) β).2]
  simpa only [strength,mul_assoc] using exp_square hj hl he hN hcard hb ht hc ho a hr ha

/-- The profile may fill the entire lattice. Only its squared mass enters. -/
theorem annulus_square (hj : 30 ≤ j) (hl : 2 ^ j ≤ L) (hu : L ≤ 2 ^ (j + 1))
    (he : L = 2 * n) (hb : 0 < β) (ht : β ≤ j + 1)
    {H : Frames L (space L)} (hc : ∀ t, Continuous (Function.uncurry (H t)))
    {d : T → E₀ → ℕ} (ho : Earlier H d) (a : T → E₀ → ℝ)
    {R : ℕ} (hr : 1 ≤ R) (ha : (R : ℝ) ^ 4 * power a ≤ 1) (z : Site4D (cube4 L)) :
    ymExpect4D G chi β (cube4 L) (fun U ↦ Real.exp (strength β R *
      |annulusCondCentred G chi β L R (fun _ V ↦ paired H a V ^ 2) z U|)) ≤
      8 * Real.exp 1 := by
  exact (exp_abs_center hr ((paired_cont hc a).pow 2) (fun _ ↦ sq_nonneg _) z
    (strength_pos hb hr).le (cube_square hj hl hu he hb ht hc ho a hr ha)).trans_eq (by ring)

end
end Aperanton.AnnulusMomentsOfThePairedWilsonElectricFieldAtEveryRadius4D
