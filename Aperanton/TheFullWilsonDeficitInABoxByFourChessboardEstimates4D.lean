/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
import Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

/-!
# The exponential moment of the total Wilson deficit in a box

Include every face whose vertices lie in the seven interior slices
in each specified direction. The center of the interval in direction
zero ranges over the ring of points 8k + 4. Reflection reverses the
ring and exchanges the ends of each time edge. Disjoint interiors
let the product of all marks use the ordinary Wilson deficit once.

An application in each direction localizes a bound per lattice site
for the exponential moment of the full action. No division of the
tilt among the planes or the parity classes is required.
-/

namespace Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.MultiFunctionSlabChessboardJointBound4D (neg_sub_one_val)
open Aperanton.RingIndexedChessboardAndOddSliceJointBound4D
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
  (charge deficit charge_cont deficit_nonneg)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ d, NeZero (N d)]

section Ring

variable {M m : ℕ} [NeZero M] [NeZero m]

def band (x y : ZMod M) : Prop := ∃ r : ℤ, -3 ≤ r ∧ r ≤ 3 ∧ y = x + r

omit [NeZero M] in
theorem band_add (x y z : ZMod M) : band (x + z) (y + z) ↔ band x y := by
  unfold band
  simp only [add_right_comm x z,add_left_inj]

omit [NeZero M] in
theorem band_neg (x y : ZMod M) : band (-x) (-y) ↔ band x y := by
  constructor
  · rintro ⟨r,hr,hr',e⟩
    refine ⟨-r,by omega,by omega,?_⟩
    rw [Int.cast_neg,← neg_inj,neg_add,neg_neg,e]
  · rintro ⟨r,hr,hr',rfl⟩
    exact ⟨-r,by omega,by omega,by rw [Int.cast_neg,neg_add]⟩

def mark (M : ℕ) (k : ZMod m) : ZMod M := ((8 * k.val + 4 : ℕ) : ZMod M)

omit [NeZero M] in
theorem mark_neg (hM : M = 8 * m) (k : ZMod m) : mark M (-k - 1) = -mark M k := by
  have hk := ZMod.val_lt k
  unfold mark
  rw [neg_sub_one_val]
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add,show 8 * (m - 1 - k.val) + 4 + (8 * k.val + 4) = M by omega,
    ZMod.natCast_self]

omit [NeZero M] in
theorem mark_add (hM : M = 8 * m) (k c : ZMod m) :
    mark M (k + c) = mark M k + (((8 * c.val : ℕ) : ℤ) : ZMod M) := by
  have he : 8 * ((k.val + c.val) % m) = (8 * (k.val + c.val)) % M := by
    rw [hM, Nat.mul_mod_mul_left]
  unfold mark
  rw [ZMod.val_add,Int.cast_natCast,Nat.cast_add,he,ZMod.natCast_mod]
  push_cast
  ring

omit [NeZero M] in
theorem band_val (hM : M = 8 * m) (k : ZMod m) {y : ZMod M} (hy : band (mark M k) y) :
    8 * k.val < y.val ∧ y.val < 8 * k.val + 8 := by
  obtain ⟨r,hr,hr',rfl⟩ := hy
  let l := (8 * (k.val : ℤ) + 4 + r).toNat
  have hk := ZMod.val_lt k
  have eq : mark M k + r = (l : ZMod M) := by
    have e : (l : ℤ) = 8 * (k.val : ℤ) + 4 + r := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, e]
    unfold mark
    push_cast
    rfl
  rw [eq,ZMod.val_natCast_of_lt (show l < M by dsimp [l]; omega)]
  dsimp [l]
  omega

omit [NeZero M] in
theorem unique_band (hM : M = 8 * m) {k l : ZMod m} {y : ZMod M}
    (hk : band (mark M k) y) (hl : band (mark M l) y) : k = l := by
  have h := band_val hM k hk
  have h' := band_val hM l hl
  exact ZMod.val_injective _ (by omega)

end Ring

abbrev Axes := Finset (Fin 4)

def touches (p : Plaquette4D N) (d : Fin 4) := d = p.2.1.1 ∨ d = p.2.1.2

def along (x : Site4D N) (p : Plaquette4D N) (d : Fin 4) :=
  band (x d) (p.1 d) ∧ (touches p d → band (x d) (p.1 d + 1))

def fits (S : Axes) (x : Site4D N) (p : Plaquette4D N) := ∀ d ∈ S, along x p d

def box (S : Axes) (x : Site4D N) : Finset (Plaquette4D N) := by
  classical
  exact univ.filter (fits S x)

theorem box_mem (S : Axes) (x : Site4D N) (p : Plaquette4D N) :
    p ∈ box S x ↔ fits S x p := by simp [box]

def mass (S : Axes) (x : Site4D N) (U : Link4D N → G) := charge (box S x) U

def weight (S : Axes) (x : Site4D N) (t : ℝ) (U : Link4D N → G) :=
  Real.exp (t * mass S x U)

theorem weight_cont (S : Axes) (x : Site4D N) (t : ℝ) : Continuous (weight S x t) :=
  Real.continuous_exp.comp (continuous_const.mul (charge_cont (box S x)))

theorem transport {N' : Fin 4 → ℕ} [∀ d, NeZero (N' d)] (S T : Axes)
    (x : Site4D N) (y : Site4D N') (U : Link4D N → G) (V : Link4D N' → G)
    (e : Plaquette4D N ≃ Plaquette4D N')
    (he : ∀ p, fits S x p ↔ fits T y (e p))
    (hd : ∀ p, deficit p U = deficit (e p) V) :
    mass S x U = mass T y V := by
  classical
  unfold mass charge
  apply sum_bij (fun p _ ↦ e p)
  · exact fun p hp ↦ (box_mem _ _ _).mpr ((he p).mp ((box_mem _ _ _).mp hp))
  · exact fun _ _ _ _ h ↦ e.injective h
  · intro q hq
    obtain ⟨p,rfl⟩ := e.surjective q
    exact ⟨p,(box_mem _ _ _).mpr ((he p).mpr ((box_mem _ _ _).mp hq)),rfl⟩
  · exact fun p _ ↦ hd p

omit [∀ d, NeZero (N d)] in
theorem fits_shift (S : Axes) (x : Site4D N) (j : ℤ) (p : Plaquette4D N) :
    fits S x p ↔ fits S (shift0Site j x) (shift0PlaqEquiv j p) := by
  unfold fits
  refine forall_congr' fun d ↦ forall_congr' fun _ ↦ ?_
  by_cases hd : d = 0
  · subst d
    simp only [along,touches,shift0PlaqEquiv,Equiv.coe_fn_mk,shift0Site,Function.update_self,
      add_right_comm (p.1 0) (j : ZMod (N 0)) 1,band_add]
  · simp [along,touches,shift0PlaqEquiv,shift0Site,hd]

theorem weight_shift (S : Axes) (x : Site4D N) (j : ℤ) (t : ℝ) (U : Link4D N → G) :
    weight S x t (shift0Conf j U) = weight S (shift0Site j x) t U := by
  refine congrArg (fun z : ℝ ↦ Real.exp (t * z))
    (transport S S x (shift0Site j x) (shift0Conf j U) U (shift0PlaqEquiv j)
      (fits_shift S x j) ?_)
  intro p
  exact congrArg (fun g ↦ 2 - χ g) (plaquetteHolonomy4D_shift0Conf j U p)

theorem weight_move (S : Axes) (x : Site4D N) (b t : ℝ) (z : ZMod (N 0)) :
    ymExpect4D G χ b N (weight S (Function.update x 0 z) t) =
      ymExpect4D G χ b N (weight S x t) := by
  let j : ℤ := ((z - x 0).val : ℤ)
  have h : shift0Site j x = Function.update x 0 z := by
    simp [shift0Site,j]
  have he := ymExpect4D_shift0Conf G χ b N j (weight S x t)
  simpa only [weight_shift,h] using he

omit [∀ d, NeZero (N d)] in
theorem fits_reflect (S : Axes) (x : Site4D N) (p : Plaquette4D N) :
    fits S x p ↔ fits S (reflSite0 x) (reflPlaq0 p) := by
  obtain ⟨y,⟨⟨a,b⟩,hab⟩⟩ := p
  have hb : (0 : Fin 4) ≠ b := (lt_of_le_of_lt (Fin.zero_le a) hab).ne
  unfold fits
  refine forall_congr' fun d ↦ forall_congr' fun _ ↦ ?_
  rw [reflPlaq0_apply]
  by_cases ha : a = 0
  · subst a
    by_cases hd : d = 0
    · subst d
      have he : -y 0 - 1 = -(y 0 + 1) := by abel
      simp only [along,touches,ite_true,reflSite0,Function.update_self,
        true_or,true_implies,he,show -(y 0 + 1) + 1 = -y 0 by abel,band_neg]
      exact and_comm
    · simp [along,touches,reflSite0,hd]
  · by_cases hd : d = 0
    · subst d
      simp [along,touches,reflSite0,ha,Ne.symm ha,hb,band_neg]
    · simp [along,touches,reflSite0,ha,hd]

theorem weight_reflect (S : Axes) (x : Site4D N) (t : ℝ) (U : Link4D N → G) :
    weight S x t (reflLinkConfig0 U) = weight S (reflSite0 x) t U := by
  refine congrArg (fun z : ℝ ↦ Real.exp (t * z))
    (transport S S x (reflSite0 x) (reflLinkConfig0 U) U reflPlaq0
      (fits_reflect S x) ?_)
  intro p
  have h := s_plaquetteHolonomy4D_refl (charPlaq_conj G su2FundRep)
    (charPlaq_inv G su2FundRep) U (reflPlaq0.symm p)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun z ↦ 2 - z) h

theorem weight_support {n : ℕ} (hN : N 0 = 2 * n) {S : Axes} (hS : 0 ∈ S)
    (x : Site4D N) (hx : ∀ y, band (x 0) y → y.val < n) (t : ℝ)
    (U V : Link4D N → G) (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    weight S x t U = weight S x t V := by
  have he : mass S x U = mass S x V := by
    apply sum_congr rfl
    rintro ⟨y,⟨⟨a,b⟩,hab⟩⟩ hp
    have hy : (y 0).val < n := hx _ (((box_mem _ _ _).mp hp 0 hS).1)
    by_cases ha : a = 0
    · subst a
      exact congrArg (fun z ↦ 2 - z) (plaqVal_supp_time hN χ b hab hy hUV)
    · exact congrArg (fun z ↦ 2 - z) (plaqVal_supp_space χ a b hab ha hy.le hUV)
  rw [weight,weight,he]

variable {m : ℕ} [NeZero m]

def copyAt (S : Axes) (x : Site4D N) (t : ℝ) (a : Bool)
    (U : Link4D N → G) (k : ZMod m) : ℝ :=
  if a then weight S (Function.update x 0 (mark (N 0) k)) t U else 1

theorem copies_support {n q : ℕ} (hN : N 0 = 8 * m) (hm : m = 2 * q) (hn : n = 8 * q)
    {S : Axes} (hS : 0 ∈ S) (x : Site4D N) (t : ℝ) (a : Bool)
    (k : ZMod m) (hk : k.val < q) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    copyAt S x t a U k = copyAt S x t a V k := by
  cases a
  · simp only [copyAt,Bool.false_eq_true,ite_false]
  · simp only [copyAt,ite_true]
    refine weight_support (n := n) (by omega) hS (Function.update x 0 (mark (N 0) k)) ?_ t U V hUV
    intro y hy
    rw [Function.update_self] at hy
    have he := band_val hN k hy
    omega

theorem copies_reflect (hN : N 0 = 8 * m) (S : Axes) (x : Site4D N)
    (t : ℝ) (a : Bool) (U : Link4D N → G) (k : ZMod m) :
    copyAt S x t a (reflLinkConfig0 U) k = copyAt S x t a U (-k - 1) := by
  simp only [copyAt,weight_reflect,reflSite0,Function.update_self,Function.update_idem,
    mark_neg hN]

theorem copies_shift (hN : N 0 = 8 * m) (S : Axes) (x : Site4D N)
    (t : ℝ) (c : ZMod m) (a : Bool) (U : Link4D N → G) (k : ZMod m) :
    copyAt S x t a (shift0Conf ((8 * c.val : ℕ) : ℤ) U) k = copyAt S x t a U (k + c) := by
  simp only [copyAt,weight_shift, shift0Site,Function.update_self,Function.update_idem,
    mark_add hN]

theorem copies_sum (hN : N 0 = 8 * m) {S : Axes} (hS : 0 ∈ S) (x : Site4D N)
    (U : Link4D N → G) :
    (∑ k : ZMod m, mass S (Function.update x 0 (mark (N 0) k)) U) ≤
    mass (S.erase 0) x U := by
  classical
  let B := fun k : ZMod m ↦ box S (Function.update x 0 (mark (N 0) k))
  have at_mark (k : ZMod m) (p : Plaquette4D N) (hp : p ∈ B k) :
      band (mark (N 0) k) (p.1 0) := by
    simpa only [Function.update_self] using ((box_mem _ _ _).mp hp 0 hS).1
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (ZMod m))) B := by
    intro k _ l _ h
    exact disjoint_left.mpr fun p h₁ h₂ ↦
      h (unique_band hN (at_mark k p h₁) (at_mark l p h₂))
  have hsub : univ.biUnion B ⊆ box (S.erase 0) x := by
    intro p hp
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
    apply (box_mem _ _ _).mpr
    intro d h
    obtain ⟨hd0,hdS⟩ := mem_erase.mp h
    simpa only [along,Function.update_of_ne hd0] using (box_mem _ _ _).mp hk d hdS
  have e := sum_le_sum_of_subset_of_nonneg (f := fun p ↦ deficit p U)
    hsub (fun p _ _ ↦ deficit_nonneg p U)
  rw [sum_biUnion hd] at e
  exact e

theorem copies_product (hN : N 0 = 8 * m) {S : Axes} (hS : 0 ∈ S) (x : Site4D N)
    {t : ℝ} (ht : 0 ≤ t) (U : Link4D N → G) :
    (∏ k : ZMod m, copyAt S x t true U k) ≤ weight (S.erase 0) x t U := by
  simp only [copyAt,ite_true,weight,← Real.exp_sum,← mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (copies_sum hN hS x U) ht)

omit [NeZero m] in
theorem copies_cont (S : Axes) (x : Site4D N) (t : ℝ) (a : Bool) (k : ZMod m) :
    Continuous (fun U ↦ copyAt S x t a U k) := by
  cases a
  · exact continuous_const
  · exact weight_cont S (Function.update x 0 (mark (N 0) k)) t

omit [NeZero m] in
theorem copies_nn (S : Axes) (x : Site4D N) (t : ℝ) (a : Bool) (U : Link4D N → G)
    (k : ZMod m) : 0 ≤ copyAt S x t a U k := by
  cases a
  · exact zero_le_one
  · simp only [copyAt,ite_true,weight]
    exact (Real.exp_pos _).le

theorem one_ring {q : ℕ} (hN : N 0 = 8 * m) (hm : m = 2 * q) {S : Axes}
    (hS : 0 ∈ S) (x : Site4D N) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (L : ℝ)
    (hL : ymExpect4D G χ b N (weight (S.erase 0) x t) ≤ Real.exp (m * L)) :
    ymExpect4D G χ b N (weight S x t) ≤ Real.exp L := by
  have hc := continuous_charPlaq G su2FundRep
  have hm0 := NeZero.pos m
  let w := fun a : Bool ↦ if a then Real.exp L else 1
  have hw (a : Bool) : 0 < w a := by cases a <;> simp [w,Real.exp_pos]
  have hfull (a : Bool) :
      ymExpect4D G χ b N (fun U ↦ ∏ k : ZMod m, copyAt S x t a U k) ≤ w a ^ m := by
    cases a
    · simp only [copyAt,Bool.false_eq_true,ite_false,prod_const_one,w,one_pow]
      rw [ymExpect4D_const G hc]
    · change _ ≤ (Real.exp L) ^ m
      rw [← Real.exp_nat_mul]
      refine le_trans ?_ hL
      exact ymExpect4D_mono G hc b N (continuous_finsetProd _ fun k _ ↦ copies_cont S x t true k)
        (weight_cont _ _ _) (copies_product hN hS x ht)
  let τ := fun k : ZMod m ↦ decide (k = 0)
  have h := ymExpect4D_multi_ring_chess_axis0 (N := N) (n := 8 * q) (by omega) (by omega)
    hc (charPlaq_conj G su2FundRep) (charPlaq_inv G su2FundRep) b hm (copyAt S x t)
    (copies_cont S x t) (copies_nn S x t) (copies_support hN hm rfl hS x t)
    (copies_reflect hN S x t)
    (fun c ↦ ⟨_,copies_shift hN S x t c⟩) w hw hfull τ
  have he (U : Link4D N → G) : (∏ k, copyAt S x t (τ k) U k) =
      weight S (Function.update x 0 (mark (N 0) (0 : ZMod m))) t U := by
    simp [τ,copyAt]
  have hw' : (∏ k, w (τ k)) = Real.exp L := by simp [τ,w]
  simp only [he,hw'] at h
  rw [weight_move] at h
  exact h

section AxesChange

variable (σ : Equiv.Perm (Fin 4))

def preAxes (S : Axes) : Axes := univ.filter fun a ↦ σ a ∈ S

theorem pre_mem (S : Axes) (a : Fin 4) : a ∈ preAxes σ S ↔ σ a ∈ S := by
  simp [preAxes]

theorem pre_erase (S : Axes) :
    preAxes σ (S.erase (σ 0)) = (preAxes σ S).erase 0 := by
  ext i
  simp only [pre_mem, mem_erase,ne_eq,Equiv.apply_eq_iff_eq]

def pushPlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
  (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)

omit [∀ d, NeZero (N d)] in
theorem pushed_touch (q : Plaquette4D (N ∘ σ)) (d : Fin 4) :
    touches (pushPlaq σ q) (σ d) ↔ touches q d := by
  obtain ⟨z,⟨⟨a,b⟩,hab⟩⟩ := q
  change (σ d = (permPlane4D σ ⟨(a,b),hab⟩).val.1 ∨
    σ d = (permPlane4D σ ⟨(a,b),hab⟩).val.2) ↔ (d = a ∨ d = b)
  by_cases h : σ a < σ b
  · simp [permPlane4D,h]
  · simp [permPlane4D,h,or_comm]

omit [∀ d, NeZero (N d)] in
theorem pushed_site (q : Plaquette4D (N ∘ σ)) (d : Fin 4) :
    (pushPlaq σ q).1 (σ d) = q.1 d := by
  change permSitePull σ ((permSitePull (N := N) σ).symm q.1) d = q.1 d
  rw [Equiv.apply_symm_apply]

omit [∀ d, NeZero (N d)] in
theorem pushed_fits (S : Axes) (x : Site4D N) (q : Plaquette4D (N ∘ σ)) :
    fits (preAxes σ S) (permSitePull σ x) q ↔ fits S x (pushPlaq σ q) := by
  have he (d : Fin 4) : along (permSitePull σ x) q d ↔ along x (pushPlaq σ q) (σ d) := by
    simp only [along,pushed_site,pushed_touch,permSitePull_apply]
  constructor
  · intro h d hd
    obtain ⟨i,rfl⟩ := σ.surjective d
    exact (he i).mp (h i ((pre_mem _ _ _).mpr hd))
  · exact fun h d hd ↦ (he d).mpr (h _ ((pre_mem _ _ _).mp hd))

omit [∀ d, NeZero (N d)] in
theorem pushed_loss (q : Plaquette4D (N ∘ σ)) (U : Link4D (N ∘ σ) → G) :
    deficit q U = deficit (pushPlaq σ q) (permLinkConfig G σ U) := by
  obtain ⟨z,⟨⟨a,b⟩,hab⟩⟩ := q
  let y := (permSitePull (N := N) σ).symm z
  have he : permSitePull σ y = z := (permSitePull σ).apply_symm_apply z
  by_cases h : σ a < σ b
  · have hp : pushPlaq σ (z,⟨(a,b),hab⟩) = (y,⟨(σ a,σ b),h⟩) := by
      simp [pushPlaq,permPlane4D,h,y]
    rw [hp]
    simp only [deficit,plaquetteHolonomy4D,permLinkConfig_apply,permSitePull_shift,he]
  · have h' := lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hab.ne')
    have hp : pushPlaq σ (z,⟨(a,b),hab⟩) = (y,⟨(σ b,σ a),h'⟩) := by
      simp [pushPlaq,permPlane4D,h,y]
    rw [hp]
    have hv := plaqVal_perm_rev (charPlaq_inv G su2FundRep) σ U y h' hab rfl rfl
    rw [he] at hv
    exact congrArg (fun v ↦ 2 - v) hv.symm

theorem permute (S : Axes) (x : Site4D N) (b t : ℝ) :
    letI : ∀ d, NeZero ((N ∘ σ) d) := fun d ↦ inferInstanceAs (NeZero (N (σ d)))
    ymExpect4D G χ b (N ∘ σ) (weight (preAxes σ S) (permSitePull σ x) t) =
      ymExpect4D G χ b N (weight S x t) := by
  let inst : ∀ d, NeZero ((N ∘ σ) d) := fun d ↦ inferInstanceAs (NeZero (N (σ d)))
  rw [← ymExpect4D_perm_axes G (charPlaq_inv G su2FundRep) b N σ]
  congr 1
  funext U
  unfold weight
  rw [transport _ S _ x U _ (pushPlaq σ) (pushed_fits σ S x) (fun q ↦ pushed_loss σ q U)]

end AxesChange

theorem axis_bound {q : ℕ} {S : Axes} {d : Fin 4} (hd : d ∈ S)
    (hN : N d = 8 * m) (hm : m = 2 * q)
    (x : Site4D N) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (L : ℝ)
    (hL : ymExpect4D G χ b N (weight (S.erase d) x t) ≤ Real.exp (m * L)) :
    ymExpect4D G χ b N (weight S x t) ≤ Real.exp L := by
  let σ := Equiv.swap 0 d
  let inst : ∀ a, NeZero ((N ∘ σ) a) := fun a ↦ inferInstanceAs (NeZero (N (σ a)))
  have e : σ 0 = d := Equiv.swap_apply_left _ _
  have hs := (pre_mem σ S 0).mpr (e.symm ▸ hd)
  have hn : (N ∘ σ) 0 = 8 * m := by rw [Function.comp_apply,e,hN]
  rw [← permute σ] at hL ⊢
  have herase := pre_erase σ S
  rw [e] at herase
  rw [herase] at hL
  exact one_ring hn hm hs _ b ht L hL

/-- Shrink to a seven-site window in every coordinate. Each ring
    divides the logarithmic bound by the number of disjoint boxes. -/
theorem four_axes (q : Fin 4 → ℕ) (hN : ∀ d, N d = 16 * q d)
    (x : Site4D N) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (L : ℝ)
    (h : ymExpect4D G χ b N (weight ∅ x t) ≤ Real.exp ((∏ d, (N d : ℝ)) * L)) :
    ymExpect4D G χ b N (weight univ x t) ≤ Real.exp (4096 * L) := by
  have hn (a) : N a = 8 * (2 * q a) := by rw [hN]; ring
  let inst : ∀ a, NeZero (2 * q a) := fun a ↦
    ⟨by intro he; have hh := hn a; rw [he,mul_zero] at hh; exact NeZero.ne _ hh⟩
  refine axis_bound (mem_univ 0) (hn 0) rfl x b ht _ ?_
  refine axis_bound (d := 1) (by decide) (hn 1) rfl x b ht _ ?_
  refine axis_bound (d := 2) (by decide) (hn 2) rfl x b ht _ ?_
  refine axis_bound (d := 3) (by decide) (hn 3) rfl x b ht _ ?_
  rw [show ((((univ : Axes).erase 0).erase 1).erase 2).erase 3 = ∅ by decide]
  refine h.trans (le_of_eq (congrArg Real.exp ?_))
  simp only [Fin.prod_univ_four, hn]
  push_cast
  ring

open MeasureTheory Aperanton.WeakCouplingFloor4D

theorem empty_mass (x : Site4D N) (U : Link4D N → G) :
    mass ∅ x U = 2 * Fintype.card (Plaquette4D N) -
      ∑ p : Plaquette4D N, χ (plaquetteHolonomy4D U p) := by
  have h : box ∅ x = univ := by ext; simp [box_mem,fits]
  unfold mass charge deficit
  rw [h,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem empty_weight (x : Site4D N) (t : ℝ) :
    ymExpect4D G χ t N (weight ∅ x t) =
      Real.exp (t * (2 * Fintype.card (Plaquette4D N))) / wilsonPartition4D G χ t N := by
  have he (U : Link4D N → G) :
      wilsonBoltzmann4D χ t U * weight ∅ x t U =
      Real.exp (t * (2 * Fintype.card (Plaquette4D N))) := by
    rw [weight,empty_mass,wilsonBoltzmann4D,wilsonAction4D,← Real.exp_add]
    congr 1
    ring
  unfold ymExpect4D
  simp_rw [he]
  rw [integral_const,probReal_univ,one_smul]

theorem empty_control {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (J : Fin 4 → ℕ) [∀ i, NeZero (J i)] (x : Site4D J) (t : ℝ), 0 ≤ t →
      ymExpect4D G χ t J (weight ∅ x t) ≤
      Real.exp ((∏ d, (J d : ℝ)) * (C + δ * t)) := by
  have hc := continuous_charPlaq G su2FundRep
  obtain ⟨W,hW,hw,hf⟩ := exists_open_plaquette_floor hc (show 0 < δ / 6 by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1,hw⟩).ne' (measure_ne_top _ _)
  refine ⟨-4 * Real.log ((probHaar G) W).toReal,?_⟩
  intro J _ x t ht
  have h₁ : χ 1 = 2 := by
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 2
    simp
  have he := wilsonPartition4D_ge_smallBall hc hW hf ht J
  rw [h₁,← Real.exp_log hv,← Real.exp_nat_mul,← Real.exp_add] at he
  rw [empty_weight, div_le_iff₀ (wilsonPartition4D_pos G hc _ _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_add, card_link4D, card_plaquette4D]
  congr 1
  push_cast
  ring

/-- All the plaquettes in the interior box are charged at the full
    Wilson coupling. The coefficient of t in the cost is arbitrary. -/
theorem full_box_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (J : Fin 4 → ℕ) [∀ i, NeZero (J i)] (q : Fin 4 → ℕ),
      (∀ i, J i = 16 * q i) → ∀ (x : Site4D J) (t : ℝ), 0 ≤ t →
      ymExpect4D G χ t J (weight univ x t) ≤ Real.exp (C + ε * t) := by
  obtain ⟨C,hC⟩ := empty_control (show 0 < ε / 4096 by positivity)
  refine ⟨4096 * C,?_⟩
  intro J _ q hq x t ht
  refine (four_axes q hq x t ht _ (hC J x t ht)).trans (le_of_eq ?_)
  congr 1
  ring

end
end Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D
