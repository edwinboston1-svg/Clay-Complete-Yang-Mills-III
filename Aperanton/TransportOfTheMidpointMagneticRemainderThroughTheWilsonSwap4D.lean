/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
import Aperanton.MidpointLocalShiftUnwrapping4D
import Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D

/-!
# Transport at the middle slice of the actual Wilson swap

The centered seam weight is exterior to the finite heat evolution.
Transport the terminal fields through the first block before estimating them.
-/

namespace Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D

open Set MeasureTheory Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D (linkRightMul)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (moved)
open Aperanton.TheMagneticResponseAtOnePlaquetteWithAnExteriorWilsonTest4D
open Aperanton.CancellationOfThePrincipalWilsonTermAtOneSiteAgainstItsExterior4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
  (path u quat char_quat)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike spike_pair)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D
  (exception exception_nn exception_cont radius price small_exception)
open Aperanton.SquareArraysOfSeparatedWilsonHolonomiesForEveryNonzeroOffset4D (volume_le side)
open Aperanton.CancellationOfTheTransverseCurrentInTheUnnormalizedWilsonSlope4D (dominate)
open Aperanton.Klitys (defectSlope)

set_option autoImplicit false
noncomputable section

private lemma swap_cont
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (m : ℕ) :
    Continuous (swapInner (G := G) s β Ms m) := by
  have _ : NeZero (m + 1) := ⟨(Nat.succ_pos m).ne'⟩
  have hw : ∀ p, Continuous (wilsonP s β p) := fun _ ↦
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hsw : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
      (Link4D (cons4 (m + 1) Ms) → G) ↦
        wilsonBoltzmann4D s β p.2 * swapWeight s β Ms m p.1 p.2) := by
    refine ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul ?_
    unfold swapWeight swapW
    have hs1 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
        (Link4D (cons4 (m + 1) Ms) → G) ↦ (selfEquiv G Ms m).symm p.1) :=
      (continuous_selfEquiv_symm G Ms m).comp continuous_fst
    have hs2 : Continuous (fun p : (Link4D (cons4 (m + 1) Ms) → G) ×
        (Link4D (cons4 (m + 1) Ms) → G) ↦ (selfEquiv G Ms m).symm p.2) :=
      (continuous_selfEquiv_symm G Ms m).comp continuous_snd
    exact ((continuous_kRaw hw).comp (hs1.prodMk hs2)).div
      (((continuous_kSelf hw).comp hs1).mul ((continuous_kSelf hw).comp hs2))
      (fun _ ↦ mul_ne_zero (kSelf_wilsonP_pos s β _).ne' (kSelf_wilsonP_pos s β _).ne')
  have hint := continuous_parametric_integral_of_continuous
    (μ := linkHaar4D G (cons4 (m + 1) Ms))
    (f := fun U U' ↦ wilsonBoltzmann4D s β U' * swapWeight s β Ms m U U')
    hsw isCompact_univ
  simp only [Measure.restrict_univ] at hint
  exact hint.div_const (wilsonPartition4D G s β (cons4 (m + 1) Ms))

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "E" => ymExpect4D G χ

variable {m : ℕ}
local notation "S" => spaceSides m
local notation "P" => cons4 (m + 1) S
local notation "Q" => cons4 (2*(m + 1)) S
local notation "Ω" => (Link4D P → G)
local notation "Ψ" => (Link4D Q → G)

def radial (x : Site4D P) : ℕ := m / 2 - min (x 0).val (m - (x 0).val)

theorem radial_step (hm : 0 < m) (x : Site4D P) (i : Fin 4) :
    radial x ≤ radial (x + unitStep i) + 1 ∧ radial (x + unitStep i) ≤ radial x + 1 := by
  unfold radial
  by_cases hi : i = 0
  · subst i
    simp only [Pi.add_apply,unitStep,Pi.single_eq_same]
    have : Fact (1 < m + 1) := ⟨by omega⟩
    let a : ZMod (m + 1) := x 0
    change m / 2 - min a.val (m-a.val) ≤ m / 2 - min (a+1).val (m-(a+1).val) + 1 ∧
      m / 2 - min (a+1).val (m-(a+1).val) ≤ m / 2 - min a.val (m-a.val) + 1
    rw [ZMod.val_add, ZMod.val_one]
    have ha := ZMod.val_lt a
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt ha) with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show a.val + 1 = m + 1 from h,Nat.mod_self]
      omega
  · have he : (x + unitStep i : Site4D P) 0 = x 0 := by
      rw [Pi.add_apply,unitStep,Pi.single_eq_of_ne (Ne.symm hi),add_zero]
    rw [he]
    omega

theorem radial_radius (hm : 0 < m) : Radius (radial (m := m)) where
  pos x i := (radial_step hm x i).1
  neg x i := by
    have h := (radial_step hm (x - unitStep i) i).2
    rw [sub_add_cancel] at h
    exact h

theorem radial_slice (k : Fin (m + 1)) (y : Site3D S) :
    radial (consSite4D (timeOf m k) y) = m / 2 - min k.val (m-k.val) := by
  change m / 2 - min (timeOf m k).val (m - (timeOf m k).val) = _
  rw [timeOf,ZMod.val_natCast_of_lt k.isLt]

theorem seam_exterior (t : ℝ) {n : ℕ} (hn : n < m / 2) :
    Beyond radial n (swapInner χ t S m) := by
  intro i x hx a s U
  let V := moved i x a s U
  have he (k : Fin (m + 1)) (hk : k.val = 0 ∨ k.val = m) (y : Site3D S) (l : Fin 4) :
      V (consSite4D (timeOf m k) y,l) = U (consSite4D (timeOf m k) y,l) := by
    have hne : (consSite4D (timeOf m k) y,l) ≠ (x,i) := by
      intro h
      have h1 := congrArg Prod.fst h
      change consSite4D (timeOf m k) y = x at h1
      rw [← h1,radial_slice] at hx
      omega
    exact Function.update_of_ne hne _ _
  let v := (selfEquiv G S m).symm V
  let u := (selfEquiv G S m).symm U
  have hb (k : Fin (m + 1)) (hk : k.val = 0 ∨ k.val = m) : bS v k = bS u k := by
    funext e
    change (selfEquiv G S m).symm V (Sum.inl (k,e)) = (selfEquiv G S m).symm U (Sum.inl (k,e))
    rw [selfEquiv_symm_apply,selfEquiv_symm_apply,selfLinkEquiv_slice]
    exact he k hk e.1 e.2.succ
  have hc : bC v = bC u := by
    funext y
    change (selfEquiv G S m).symm V (Sum.inr (Sum.inr y)) =
      (selfEquiv G S m).symm U (Sum.inr (Sum.inr y))
    rw [selfEquiv_symm_apply,selfEquiv_symm_apply,selfLinkEquiv_cut]
    exact he (Fin.last m) (Or.inr rfl) y 0
  simpa only [v,u,MeasurableEquiv.apply_symm_apply] using
    swapInner_congr_boundary G χ t S m (hb 0 (Or.inl rfl)) (hb (Fin.last m) (Or.inr rfl)) hc

private theorem step_shift {N : Fin 4 → ℕ} (x : Site4D N) (i : Fin 4) :
    x + unitStep i = shiftSite4D x i := by
  funext l
  by_cases h : l = i
  · subst l
    simp [unitStep,shiftSite4D]
  · simp [unitStep,shiftSite4D,Function.update_of_ne h,Pi.single_eq_of_ne h]

private theorem loop_eq {N : Fin 4 → ℕ} (U : Link4D N → G) (x : Site4D N)
    {i j : Fin 4} (hij : i < j) :
    loop U i j x = plaquetteHolonomy4D U (x,⟨(i,j),hij⟩) := by
  simp only [loop,path,step_shift,plaquetteHolonomy4D,mul_inv_rev,mul_assoc]

private def paired (n : ℕ) (x : Site4D P) (z : Site4D Q) : Prop :=
  ∃ (k : Fin (m + 1)) (y : Site3D S), n < k.val ∧ k.val + n < m ∧
    x = consSite4D (timeOf m k) y ∧ z = consSite4D (timeLo m k) y

private theorem paired.less {n : ℕ} {x : Site4D P} {z : Site4D Q}
    (h : paired (n + 1) x z) : paired n x z := by
  obtain ⟨k,y,hl,hr,rfl,rfl⟩ := h
  exact ⟨k,y,by omega,by omega,rfl,rfl⟩

private theorem paired.next {n : ℕ} {x : Site4D P} {z : Site4D Q}
    (h : paired (n + 1) x z) (i : Fin 4) :
    paired n (x + unitStep i) (z + unitStep i) := by
  obtain ⟨k,y,hl,hr,rfl,rfl⟩ := h
  let j : Fin m := ⟨k.val,by omega⟩
  have he : k = j.castSucc := rfl
  rw [step_shift,step_shift]
  cases i using Fin.cases with
  | zero =>
    rw [he,shiftSite4D_cons_zero,shiftSite4D_cons_zero,timeOf_castSucc_add_one,
      timeLo_castSucc_add_one]
    exact ⟨j.succ,y,by simp [j]; omega,by simp [j]; omega,rfl,rfl⟩
  | succ i =>
    rw [shiftSite4D_cons_succ,shiftSite4D_cons_succ]
    exact ⟨k,shiftSite3D y i,by omega,by omega,rfl,rfl⟩

private theorem paired.prev {n : ℕ} {x : Site4D P} {z : Site4D Q}
    (h : paired (n + 1) x z) (i : Fin 4) :
    paired n (x - unitStep i) (z - unitStep i) := by
  obtain ⟨k,y,hl,hr,rfl,rfl⟩ := h
  cases i using Fin.cases with
  | zero =>
    let j : Fin m := ⟨k.val-1,by omega⟩
    have he : j.succ = k := Fin.ext (by simp [j]; omega)
    refine ⟨j.castSucc,y,by simp [j]; omega,by simp [j]; omega,?_,?_⟩
    · rw [sub_eq_iff_eq_add,step_shift,shiftSite4D_cons_zero,timeOf_castSucc_add_one,he]
    · rw [sub_eq_iff_eq_add,step_shift,shiftSite4D_cons_zero,timeLo_castSucc_add_one,he]
  | succ i =>
    let w := Function.update y i (y i - 1)
    have he : shiftSite3D w i = y := by
      funext a
      by_cases ha : a = i
      · subst a
        simp only [shiftSite3D,w,Function.update_self,sub_add_cancel]
      · simp [w,shiftSite3D,Function.update_of_ne ha]
    refine ⟨k,w,by omega,by omega,?_,?_⟩ <;>
      rw [sub_eq_iff_eq_add,step_shift,shiftSite4D_cons_succ,he]

private theorem paired.link {n : ℕ} {x : Site4D P} {z : Site4D Q}
    (h : paired n x z) (V : Ψ) (i : Fin 4) : firstBlock G S m V (x,i) = V (z,i) := by
  obtain ⟨k,y,_,hr,rfl,rfl⟩ := h
  let p := (blockEquiv G S m).symm V
  have hV : V = blockEquiv G S m (p.1,p.2) :=
    (MeasurableEquiv.apply_symm_apply (blockEquiv G S m) V).symm
  change selfEquiv G S m p.1 _ = V _
  conv_rhs => rw [hV]
  cases i using Fin.cases with
  | zero =>
    let j : Fin m := ⟨k.val,by omega⟩
    exact (congrFun (timeAt_selfEquiv_inner G S m p.1 j) y).trans
      (congrFun (timeAt_blockEquiv_lo_inner G S m p.1 p.2 j) y).symm
  | succ a =>
    exact (congrFun (sliceAt_selfEquiv G S m p.1 k) (y,a)).trans
      (congrFun (sliceAt_blockEquiv_lo G S m p.1 p.2 k) (y,a)).symm

private theorem paired.magnet {n : ℕ} {x : Site4D P} {z : Site4D Q}
    (h : paired n x z) (V : Ψ) {i j : Fin 4} (hij : i < j) :
    magnetic (firstBlock G S m V) i j x = magnetic V i j z := by
  obtain ⟨k,y,_,hr,rfl,rfl⟩ := h
  let l : Fin m := ⟨k.val,by omega⟩
  rw [magnetic,magnetic,squareQ,squareQ,loop_eq _ _ hij,loop_eq _ _ hij]
  exact congrArg (fun a ↦ (quat a).im)
    (plaquetteHolonomy4D_firstBlock_eq G S m l y ⟨(i,j),hij⟩ V)

private theorem paired.heat (V : Ψ) (X : Site4D P → ℍ) (Y : Site4D Q → ℍ)
    (he : ∀ x z, paired 0 x z → X x = Y z) (n : ℕ) {x : Site4D P} {z : Site4D Q}
    (h : paired n x z) : evolve (firstBlock G S m V) 0 n X x = evolve V 0 n Y z := by
  induction n generalizing x z with
  | zero => rw [evolve_zero,evolve_zero,he x z h]
  | succ n ih =>
    rw [evolve_succ,evolve_succ,step_at,step_at,← adjoint_sum,← adjoint_sum,
      Finset.sum_apply,Finset.sum_apply,ih h.less]
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [rise_apply,fall_apply,map_sub,advance_retreat,Pi.sub_apply,
      advance_at,retreat_at,u,h.link V i,(h.prev i).link V i,ih h.less,
      ih (h.next i),ih (h.prev i)]

private theorem paired.coincide {n : ℕ} {x y : Site4D P} {z w : Site4D Q}
    (h : paired n x z) (g : paired 0 y w) : y = x ↔ w = z := by
  obtain ⟨k,a,_,_,rfl,rfl⟩ := h
  obtain ⟨l,b,_,_,rfl,rfl⟩ := g
  constructor
  · intro e
    have et := congrArg (fun s : Site4D P ↦ (s 0).val) e
    change (timeOf m l).val = (timeOf m k).val at et
    rw [timeOf_val,timeOf_val] at et
    have eh := Fin.ext et
    have eb := congrArg (fun s : Site4D P ↦ Fin.tail s) e
    simp only [tail_consSite4D] at eb
    rw [eb,eh]
  · intro e
    have et := congrArg (fun s : Site4D Q ↦ (s 0).val) e
    change (timeLo m l).val = (timeLo m k).val at et
    rw [timeLo_val,timeLo_val] at et
    have eh := Fin.ext et
    have eb := congrArg (fun s : Site4D Q ↦ Fin.tail s) e
    simp only [tail_consSite4D] at eb
    rw [eb,eh]

private theorem paired.terminal {n : ℕ} {x : Site4D P} {z : Site4D Q}
    (h : paired n x z) (V : Ψ) (t : ℝ) :
    remnant x n t (firstBlock G S m V) = remnant z n t V := by
  have hb {i j : Fin 4} (hij : i < j) :
      boundary x i j n (firstBlock G S m V) = boundary z i j n V := by
    have he := paired.heat V (magnetic (firstBlock G S m V) i j) (magnetic V i j)
      (fun _ _ g ↦ g.magnet V hij) n h
    rw [boundary,boundary,h.magnet V hij,he]
  have hr : returns x n (firstBlock G S m V) = returns z n V := by
    unfold returns
    refine sum_congr rfl fun a _ ↦ ?_
    have he := paired.heat V (pauli (x,a)) (pauli (z,a))
      (fun y w g ↦ by simp only [pauli,vec,unitVector,spike,h.coincide g]) n h
    unfold pauli vec unitVector at he ⊢
    rw [spike_pair,spike_pair,he]
  unfold remnant
  rw [hr]
  exact congrArg (fun r : ℝ ↦ r - (2*t)⁻¹ * (3 * returns z n V))
    (sum_congr rfl fun p _ ↦ hb p.property)

variable (m)

def mid (hm : 0 < m) : Site4D P :=
  consSite4D (timeOf m (midpointFin m hm).castSucc) 0

def midFull (hm : 0 < m) : Site4D Q :=
  consSite4D (timeLo m (midpointFin m hm).castSucc) 0

variable {m}

theorem remnant_firstBlock (hm : 0 < m) (V : Ψ) (t : ℝ) {n : ℕ} (hn : n < m / 2) :
    remnant (mid m hm) n t (firstBlock G S m V) = remnant (midFull m hm) n t V := by
  have h : paired n (mid m hm) (midFull m hm) :=
    ⟨(midpointFin m hm).castSucc,0,hn,
      by change m / 2 + n < m; omega,rfl,rfl⟩
  exact h.terminal V t

variable (m)

/-- Normalized seam insertion with its expectation removed. -/
def seam (t : ℝ) (U : Ω) :=
  Real.exp (swapDefect4D G χ t (m + 1)) * swapInner χ t S m U - 1

private theorem norm_mean {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (swapDefect4D G χ t (m + 1)) * swapMean χ t S m = 1 := by
  rw [← exp_neg_swapDefect4D (continuous_charPlaq G su2FundRep) ht m,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem seam_cont (t : ℝ) : Continuous (seam m t) :=
  (continuous_const.mul (swap_cont (continuous_charPlaq G su2FundRep) t S m)).sub continuous_const

theorem seam_mean {t : ℝ} (ht : 0 ≤ t) : E t P (seam m t) = 0 := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun U : Ω ↦
      Real.exp (swapDefect4D G χ t (m + 1)) * swapInner χ t S m U) :=
    continuous_const.mul (swap_cont hc t S m)
  unfold seam
  rw [ymExpect4D_sub G hc t P ha continuous_const,ymExpect4D_const_mul,ymExpect4D_const G hc]
  exact sub_eq_zero.mpr (norm_mean m ht)

variable {m}

theorem seam_cov {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : Continuous f) :
    E t P (fun U ↦ seam m t U * f U) =
      Real.exp (swapDefect4D G χ t (m + 1)) * ymCov4D G χ t P f (swapInner χ t S m) := by
  have hc := continuous_charPlaq G su2FundRep
  let b := Real.exp (swapDefect4D G χ t (m + 1))
  have ha : Continuous (fun U : Ω ↦ b * (f U * swapInner χ t S m U)) :=
    continuous_const.mul (hf.mul (swap_cont hc t S m))
  have he (U : Ω) : seam m t U * f U = b * (f U * swapInner χ t S m U) - f U := by
    unfold seam b
    ring
  simp_rw [he]
  rw [ymExpect4D_sub G hc t P ha hf,ymExpect4D_const_mul,ymCov4D,mul_sub]
  have hb : b * E t P (swapInner χ t S m) = 1 := norm_mean m ht
  rw [mul_left_comm (Real.exp _) (E t P f),show Real.exp _ * E t P (swapInner χ t S m) = 1
    from hb,mul_one]

theorem seam_exchange {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : Continuous f) :
    E t P (fun U ↦ seam m t U * f U) =
      E t Q (fun V ↦ f (firstBlock G S m V)) - E t P f := by
  have hc := continuous_charPlaq G su2FundRep
  rw [seam_cov ht hf,ymCov4D,← ymExpect4D_firstBlock_mul_swapMean hc t S m hf]
  have he := norm_mean m ht
  unfold swapMean at *
  rw [mul_sub,mul_left_comm (Real.exp _) (E t Q _),mul_left_comm (Real.exp _) (E t P f),
    he,mul_one,mul_one]

private theorem sumLoss_mid (hm : 0 < m) (U : Ω) :
    sumLoss (mid m hm) U = 12 - midpointPlaqSum G χ m hm U := by
  have he (p : Plane) : lossAt U p.val.1 p.val.2 (mid m hm) =
      2 - χ (plaquetteHolonomy4D U (mid m hm,p)) := by
    rw [loss_real,char_quat,squareQ,loop_eq _ _ p.property]
  change (∑ p : Plane, lossAt U p.val.1 p.val.2 (mid m hm)) =
    12 - ∑ p : Plane, χ (plaquetteHolonomy4D U (mid m hm,p))
  simp_rw [he]
  rw [sum_sub_distrib,sum_planes (fun _ ↦ 2)]
  norm_num

theorem seam_loss (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    defectSlope χ t (m + 1) = 16 * ((m + 1 : ℕ) : ℝ)^4 *
      E t P (fun U ↦ seam m t U * sumLoss (mid m hm) U) := by
  have hc := continuous_charPlaq G su2FundRep
  have hp : Continuous (midpointPlaqSum G χ m hm) := continuous_sitePlaqSum G hc _
  have he (U : Ω) : seam m t U * sumLoss (mid m hm) U =
      12 * seam m t U - seam m t U * midpointPlaqSum G χ m hm U := by
    rw [sumLoss_mid]
    ring
  simp_rw [he]
  have ha : Continuous (fun U ↦ 12 * seam m t U) := continuous_const.mul (seam_cont m t)
  have hb : Continuous (fun U ↦ seam m t U * midpointPlaqSum G χ m hm U) :=
    (seam_cont m t).mul hp
  rw [ymExpect4D_sub G hc t P ha hb,
    ymExpect4D_const_mul,seam_mean m ht,seam_cov ht hp,
    defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint G hc ht hm]
  ring

private theorem half_range (hm : 0 < m) (i : Fin 4) : 2 ≤ P i ∧ m + 1 ≤ P i ∧
    P i ≤ 2 * (m + 1) := by
  cases i using Fin.cases with
  | zero => change 2 ≤ m + 1 ∧ m + 1 ≤ m + 1 ∧ m + 1 ≤ 2 * (m + 1); omega
  | succ i =>
    change 2 ≤ 2 * (m + 1) ∧ m + 1 ≤ 2 * (m + 1) ∧ 2 * (m + 1) ≤ 2 * (m + 1)
    omega

private theorem full_side (i : Fin 4) : Q i = 2 * (m + 1) := by
  cases i using Fin.cases <;> rfl

/-- Only the local nonlinear response is tested against the normalized seam. -/
def response (hm : 0 < m) (n : ℕ) (t : ℝ) :=
  16 * ((m + 1 : ℕ) : ℝ)^4 *
    E t P (fun U ↦ seam m t U * interaction (mid m hm) n t U)

/-- The error is a difference of ordinary Wilson means of terminal fields.
The maximum seam weight does not occur. -/
theorem slope_transport (hm : 0 < m) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n < m / 2) :
    defectSlope χ t (m + 1) - response hm n t = 16 * ((m + 1 : ℕ) : ℝ)^4 *
      (E t Q (remnant (midFull m hm) n t) - E t P (remnant (mid m hm) n t)) := by
  have hz : radial (mid m hm) = 0 := by
    rw [mid,radial_slice]
    change m / 2 - min (m / 2) (m - m / 2) = 0
    omega
  have hh : Beyond radial (radial (mid m hm) + n) (seam m t) := by
    rw [hz,zero_add]
    intro i x hx a s U
    unfold seam
    rw [seam_exterior t hn i x hx a s U]
  rw [seam_loss hm ht.le,response,← mul_sub,
    cancel (mid m hm) (fun i ↦ (half_range hm i).1) ht n (radial_radius hm)
      (seam_cont m t) hh (seam_mean m ht.le),
    seam_exchange ht.le (remnant_cont _ _ _)]
  simp_rw [remnant_firstBlock hm _ t hn]

section Endpoint

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (z : Site4D N)
local notation "Λ" => Site4D N
local notation "V" => (Fintype.card (Site4D N) : ℝ)

/- The interval starts at 187/1000. Retain the factor five on the return
term so the estimate holds below coupling 1/2 as well. -/
private theorem terminal_bound (U : Link4D N → G) (j : ℕ) {t : ℝ} (ht : 1 / 10 ≤ t) :
    |remnant z (depth j t + depth j t) t U| ≤
      69 * V * (Real.exp (-30 * j) + exception (radius j) t U) := by
  have ht' : 0 ≤ t := by linarith
  have hv : 1 ≤ V := by exact_mod_cast Fintype.card_pos (α := Λ)
  let b := Real.exp (-30 * j) + exception (radius j) t U
  have hb : 0 ≤ b := add_nonneg (Real.exp_pos _).le (exception_nn _ _ _)
  have ha : |(2*t)⁻¹| ≤ 5 := by
    rw [abs_of_nonneg (by positivity)]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  unfold remnant
  refine (abs_sub _ _).trans ?_
  let n := depth j t + depth j t
  have hx : |∑ p : Plane, boundary z p.val.1 p.val.2 n U| ≤ 24 * V * b := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
      boundary_bound z U p.val.1 p.val.2 j ht').trans_eq ?_)
    rw [sum_planes]
    unfold b
    ring
  have hy : |(2*t)⁻¹ * (3 * returns z n U)| ≤ 45 * b := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    refine (mul_le_mul ha (mul_le_mul_of_nonneg_left (returns_bound z U j ht')
      (by norm_num)) (by positivity) (by norm_num)).trans_eq ?_
    unfold b
    ring
  refine (add_le_add hx hy).trans ?_
  change _ ≤ 69 * V * b
  linarith only [mul_le_mul_of_nonneg_right hv hb]

theorem terminal_mean (hN : ∀ i, 2 ≤ N i) {j B : ℕ}
    (hk : ∀ i, radius j ≤ N i) (hv : ∀ i, N i ≤ 2 ^ j * B) {t : ℝ} (ht : 1 / 10 ≤ t) :
    E t N (fun U ↦ |remnant z (depth j t + depth j t) t U|) ≤ 69 * traceError B j := by
  have ht' : 0 ≤ t := by linarith
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun _ : Link4D N → G ↦ Real.exp (-30 * j)) := continuous_const
  have hb := exception_cont (N := N) (radius j) ht'
  have hg : Continuous (fun U : Link4D N → G ↦
      69 * V * (Real.exp (-30 * j) + exception (radius j) t U)) :=
    continuous_const.mul (ha.add hb)
  refine (ymExpect4D_mono G hc t N (remnant_cont z _ _).abs hg
    (fun U ↦ terminal_bound z U j ht)).trans ?_
  rw [ymExpect4D_const_mul,ymExpect4D_add G hc t N ha hb,ymExpect4D_const G hc]
  have he : Real.exp (-30 * j) + E t N (exception (radius j) t) ≤
      (1 + (B : ℝ)^4) * Real.exp (j * (-30 : ℝ)) := by
    rw [add_mul,one_mul,mul_comm (-30 : ℝ)]
    linarith only [small_exception hN hk hv ht']
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume_le hv) (by norm_num : (0 : ℝ) ≤ 69))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (69 : ℝ),mul_mul_mul_comm ((B : ℝ)^4),← Real.exp_add,traceError]
  ring_nf

end Endpoint

def runLength (j : ℕ) (t : ℝ) := depth j t + depth j t


/-- Absolute integrability against the seam costs just the two unweighted
first absolute moments, even for the signed, normalized insertion. -/
theorem seam_absolute {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} (hf : Continuous f) :
    E t P (fun U ↦ |seam m t U * f U|) ≤
      E t Q (fun V ↦ |f (firstBlock G S m V)|) + E t P (fun U ↦ |f U|) := by
  have hc := continuous_charPlaq G su2FundRep
  have ha : Continuous (fun U ↦ |seam m t U * f U|) := ((seam_cont m t).mul hf).abs
  have hb : Continuous (fun U ↦ seam m t U * |f U|) := (seam_cont m t).mul hf.abs
  have hd : Continuous (fun U ↦ 2 * |f U|) := continuous_const.mul hf.abs
  have hnn (U : Ω) : 0 ≤ swapInner χ t S m U := by
    refine ymExpect4D_nonneg G hc t P fun V ↦ ?_
    unfold swapWeight swapW
    refine div_nonneg ?_ (mul_nonneg (kSelf_wilsonP_pos χ t _).le (kSelf_wilsonP_pos χ t _).le)
    unfold kRaw tempW
    exact mul_nonneg (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have he (U : Ω) : |seam m t U * f U| ≤ seam m t U * |f U| + 2 * |f U| := by
    have hm1 : -1 ≤ seam m t U := by
      unfold seam
      linarith only [mul_nonneg (Real.exp_pos (swapDefect4D G χ t (m + 1))).le (hnn U)]
    rw [abs_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  refine (ymExpect4D_mono G hc t P ha (hb.add hd) he).trans ?_
  change E t P (fun U ↦ seam m t U * |f U| + 2 * |f U|) ≤ _
  rw [ymExpect4D_add G hc t P hb hd,seam_exchange ht hf.abs,ymExpect4D_const_mul]
  exact le_of_eq (by ring)

/-- Control the absolute value after weighting by the actual normalized seam.
The two expectations use their own Gibbs measures. -/
theorem absolute_terminal_transfer (hm : 0 < m) {j B : ℕ}
    (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 1 / 10 ≤ t) (hn : runLength j t < m / 2) :
    E t P (fun U ↦ |seam m t U * remnant (mid m hm) (runLength j t) t U|) ≤
      138 * traceError B j := by
  refine (seam_absolute (by linarith) (remnant_cont _ _ _)).trans ?_
  simp_rw [remnant_firstBlock hm _ t hn]
  have hh := terminal_mean (mid m hm) (fun i ↦ (half_range hm i).1)
    (fun i ↦ hk.trans (half_range hm i).2.1) (fun i ↦ (half_range hm i).2.2.trans hv) ht
  have hf := terminal_mean (midFull m hm)
    (fun i ↦ by rw [full_side]; omega) (j := j) (B := B)
    (fun i ↦ by rw [full_side]; omega) (fun i ↦ by rw [full_side]; exact hv) ht
  exact (add_le_add hf hh).trans_eq (by ring)

theorem terminal_transfer (hm : 0 < m) {j B : ℕ}
    (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 1 / 10 ≤ t) (hn : runLength j t < m / 2) :
    |E t P (fun U ↦ seam m t U * remnant (mid m hm) (runLength j t) t U)| ≤
      138 * traceError B j := by
  have hc : Continuous (fun U ↦ seam m t U * remnant (mid m hm) (runLength j t) t U) :=
    (seam_cont m t).mul (remnant_cont _ _ _)
  exact (dominate t hc hc.abs (fun _ ↦ le_rfl)).trans (absolute_terminal_transfer hm hk hv ht hn)

theorem slope_error (hm : 0 < m) {j B : ℕ}
    (hk : radius j ≤ m + 1) (hv : 2 * (m + 1) ≤ 2 ^ j * B)
    {t : ℝ} (ht : 1 / 10 ≤ t) (hn : runLength j t < m / 2) :
    |defectSlope χ t (m + 1) - response hm (runLength j t) t| ≤
      16 * ((m + 1 : ℕ) : ℝ)^4 * (138 * traceError B j) := by
  rw [slope_transport hm (by linarith) hn,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ 16 * ((m + 1 : ℕ) : ℝ)^4)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := terminal_transfer hm hk hv ht hn
  rw [seam_exchange (by linarith) (remnant_cont _ _ _)] at he
  simp_rw [remnant_firstBlock hm _ t hn] at he
  exact he

open Filter

/-- The light cone stays strictly inside both seams throughout the
growing coupling range, with the startup index independent of the side. -/
theorem eventually_interior :
    ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 2 ^ j ≤ m + 1 → ∀ t : ℝ, t ≤ j →
      radius j ≤ m + 1 ∧ runLength j t < m / 2 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000000000000000))]
    with j hj hsmall
  intro m hm t ht
  have hp := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp hsmall
  have hlarge : 1000000000000000000 * j^3 < m + 1 := by
    have hx : 1000000000000000000 * (j : ℝ)^3 < 2^j := by linarith only [hp]
    exact lt_of_lt_of_le (by exact_mod_cast hx) hm
  have hr : radius j ≤ 32776 * j := by
    unfold radius side
    have hs := Nat.sqrt_le_self (4096*j)
    omega
  have hc : j ≤ j^3 := Nat.le_self_pow (by decide) j
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hc' : (j : ℝ) ≤ (j : ℝ)^2 := by nlinarith only [hj']
  have hr' : (radius j : ℝ)^2 ≤ (32776 * (j : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 2
  have hd : depth j t ≤ 100000000000000000 * j^3 := by
    apply Nat.ceil_le.mpr
    push_cast
    unfold price
    linarith only [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) j),hc',Nat.cast_nonneg (α := ℝ) j]
  unfold runLength
  omega

open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (nonlinear signed_uniform)

/-- Error after restoring the entire volume in the unnormalized comparison. -/
def budget (B j : ℕ) : ℝ :=
  2208 * (B : ℝ)^4 * ((B : ℝ)^4 * (1 + (B : ℝ)^4)) * Real.exp (j * (-23 : ℝ)) +
  207 * traceError B j

theorem budget_sum (B : ℕ) : Summable (budget B) :=
  ((Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-23 : ℝ) < 0)).mul_left
    (2208 * (B : ℝ)^4 * ((B : ℝ)^4 * (1 + (B : ℝ)^4)))).add
      ((summable_traceError B).mul_left 207)

private theorem absorb_volume {j B L : ℕ} (hv : L ≤ 2 ^ j * B) :
    16 * (L : ℝ)^4 * (138 * traceError B j) + 207 * traceError B j ≤ budget B j := by
  have h₂ : (2 : ℝ)^j ≤ Real.exp j := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) j
  have hl : (L : ℝ) ≤ Real.exp j * B :=
    le_trans (b := (2 : ℝ)^j * B) (by exact_mod_cast hv)
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
  have h₄ : (L : ℝ)^4 ≤ Real.exp (4 * (j : ℝ)) * (B : ℝ)^4 := by
    have he : (Real.exp (j : ℝ))^4 = Real.exp (4 * (j : ℝ)) := by
      simpa using (Real.exp_nat_mul (j : ℝ) 4).symm
    rw [← he,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hl 4
  unfold budget
  refine add_le_add ?_ le_rfl
  unfold traceError
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by norm_num :
    (0 : ℝ) ≤ 16)) (by positivity)).trans_eq ?_
  rw [show (j : ℝ) * (-23) = 4 * j + j * (-27) by ring,Real.exp_add]
  ring

/-- Uniformly on the growing Wilson coupling interval, both the actual
slope and the signed nonlinear difference of root 1928 are given by one
midpoint interaction in the half box, with a summable absolute error. -/
theorem signed_midpoint (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (m : ℕ) (hm : 0 < m), 2 ^ j ≤ m + 1 →
      2 * (m + 1) ≤ 2 ^ j * B → ∀ t : ℝ, 1 / 10 ≤ t → t ≤ j →
      |defectSlope χ t (m + 1) - response hm (runLength j t) t| ≤ budget B j ∧
      |nonlinear (m + 1) j t - response hm (runLength j t) t| ≤ budget B j := by
  filter_upwards [eventually_interior] with j h
  intro m hm hl hv t ht ht'
  obtain ⟨hk,hn⟩ := h m hl t ht'
  have ha := slope_error hm hk hv ht hn
  have hb := signed_uniform (L := m + 1) (by omega) hk hv ht
  have hc := absorb_volume (L := m + 1) (B := B) (j := j) (by omega)
  have hd := (abs_nonneg _).trans hb
  refine ⟨by linarith only [ha,hc,hd],?_⟩
  rw [abs_sub_comm]
  refine (abs_sub_le _ (defectSlope χ t (m + 1)) _).trans ?_
  rw [abs_sub_comm _ (defectSlope χ t (m + 1))]
  exact (add_le_add ha hb).trans hc

section Crossings

open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt rate samples first least ascent dyadic_start coefficients drift time_identity
   successor credit one_multiplier via_collars)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight lowerClock)
open Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D (time_floor)
open SwapDefectSpine

local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "Goal₁" => Aperanton.TwoWallsToClayMillennium4D.Wall1ColdRoute4D
  (swapDefect4D G su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)

variable (N : ℕ) [NeZero N] (z : ℕ → ℝ)

private theorem pred_pos (k : ℕ) : 0 < 2 * dyadicConfBase N k - 1 := by
  have := dyadicConfBase_pos (NeZero.pos N) k
  omega

/-- The signed midpoint response with the two-loop factor of the actual crossing. -/
def seamRate (k : ℕ) :=
  (1 + logWeight / z k) * response (pred_pos N k) (runLength k (z k)) (z k)

def crossingError (k : ℕ) : ℝ :=
  if z k ≤ k then |rate (dyadicConfBase N k) (z k) - seamRate N z k| else 0

/-- Absolute summability on every step which can end above the fixed
clock level of the starting box. No upper bound on the samples is assumed. -/
theorem crossing_error_sum (hb : A base N ≤ 1 / 80) (hs : samples N z) :
    Summable (crossingError N z) := by
  apply Summable.of_norm_bounded_eventually
    ((budget_sum (4 * N)).mul_left (1 + 10 * logWeight))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [signed_midpoint (4 * N)] with k hk
  have hw := coefficients.1
  have hp := dyadicConfBase_pos (NeZero.pos N) k
  have he : 2 * dyadicConfBase N k - 1 + 1 = 2 * dyadicConfBase N k := by omega
  have ht : 1 / 10 ≤ z k := by
    have hu := (least hp).1.1
    have ha := (ascent hp (dyadic_start hb k)).1
    have hx := (hs k).1.1
    change base ≤ first (dyadicConfBase N k) at hu
    linarith only [hu,ha,hx]
  rw [Real.norm_eq_abs,crossingError]
  split_ifs with h
  · have hl : 2 ^ k ≤ 2 * dyadicConfBase N k - 1 + 1 := by
      rw [he]
      have : 2 ^ k ≤ dyadicConfBase N k := Nat.le_mul_of_pos_right _ (NeZero.pos N)
      omega
    have hv : 2 * (2 * dyadicConfBase N k - 1 + 1) ≤ 2 ^ k * (4*N) := by
      rw [he]
      unfold dyadicConfBase
      exact le_of_eq (by ring)
    have ha := (hk _ (pred_pos N k) hl hv (z k) ht h).1
    rw [he] at ha
    have hz : 0 < z k := by linarith
    have hx : 1 + logWeight / z k ≤ 1 + 10 * logWeight := by
      gcongr
      rw [div_le_iff₀ hz]
      linarith only [mul_le_mul_of_nonneg_left ht hw.le]
    rw [abs_abs,rate,seamRate,← mul_sub,abs_mul,abs_of_pos
      (show 0 < 1 + logWeight / z k by positivity)]
    exact mul_le_mul hx ha (abs_nonneg _) (by positivity)
  · unfold budget traceError
    rw [abs_zero]
    positivity


/-- The signed contribution for a trial clock duration. The best
duration for the exact positive rate r is (1/80 - cap) / r. -/
def seamStep (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  speed - 2 * q k + (q k)^2 / (1/80 - cap) * seamRate N z k -
    credit (dyadicConfBase N k)

private theorem step_upper (hs : samples N z) {q : ℕ → ℝ} {C : ℝ}
    (hq : ∀ k, |q k| ≤ C) (k : ℕ) (hk : z k ≤ k) :
    drift N z (k + 1) ≤ drift N z k + seamStep N z q k +
      C^2 / (1/80 - cap) * crossingError N z k := by
  let r := rate (dyadicConfBase N k) (z k)
  let d : ℝ := 1/80 - cap
  have hd : 0 < d := sub_pos.mpr cap_lt
  have hr : 0 < r := (hs k).2.2.1
  have hsq : speed - d / r ≤ speed - 2 * q k + (q k)^2 / d * r := by
    field_simp
    nlinarith only [sq_nonneg (q k * r - d)]
  have he : (q k)^2 / d * (r - seamRate N z k) ≤ C^2 / d * crossingError N z k := by
    simp only [crossingError,hk,↓reduceIte]
    have h₂ : (q k)^2 ≤ C^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq k) 2
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity :
      0 ≤ (q k)^2 / d)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hd.le) (abs_nonneg _))
  rw [drift,sum_range_succ,drift,seamStep]
  unfold d r at hsq he
  linarith only [hsq,he]

private theorem restart (hs : samples N z) (k : ℕ) (hk : ¬z k ≤ k) :
    drift N z (k + 1) ≤ lowerClock (first N) + speed := by
  have hp := dyadicConfBase_pos (NeZero.pos N) (k + 1)
  have ht := time_floor
    (FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D.first_pos hp)
  have hx := (hs k).1.2
  rw [time_identity hs,Nat.cast_succ]
  rw [successor] at ht ⊢
  have hy := mul_le_mul_of_nonneg_left ((lt_of_not_ge hk).trans hx).le coefficients.2.le
  linarith only [ht,hy]

/-- Every actual drift is controlled by a signed interval of midpoint
interactions plus one fixed finite error for the whole sequence.
An empty interval is allowed when the clock has already recovered. -/
theorem crossing_control (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {q : ℕ → ℝ} {C : ℝ} (hq : ∀ k, |q k| ≤ C) :
    ∃ D : ℝ, ∀ n, ∃ i ≤ n, (∀ k ∈ Finset.Ico i n, z k ≤ k) ∧
      drift N z n ≤ D + ∑ k ∈ Finset.Ico i n, seamStep N z q k := by
  let K := max 0 (lowerClock (first N) + speed)
  let c := C^2 / (1/80 - cap)
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (sub_pos.mpr cap_lt).le
  have he (k : ℕ) : 0 ≤ crossingError N z k := by
    unfold crossingError
    split_ifs <;> simp
  refine ⟨K + c * ∑' k, crossingError N z k,fun n ↦ ?_⟩
  have aux (n : ℕ) : ∃ i ≤ n, (∀ k ∈ Finset.Ico i n, z k ≤ k) ∧
      drift N z n ≤ K + (∑ k ∈ Finset.Ico i n, seamStep N z q k) +
        c * ∑ k ∈ Finset.Ico i n, crossingError N z k := by
    induction n with
    | zero =>
      refine ⟨0,le_rfl,by simp,?_⟩
      simp [drift,K]
    | succ k ih =>
      by_cases hk : z k ≤ k
      · obtain ⟨i,hi,hu,ha⟩ := ih
        refine ⟨i,by omega,?_,?_⟩
        · intro l hl
          obtain ⟨hl₀,hl₁⟩ := Finset.mem_Ico.mp hl
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl₁) with h | h
          · exact h.symm ▸ hk
          · exact hu l (Finset.mem_Ico.mpr ⟨hl₀,h⟩)
        · rw [sum_Ico_succ_top hi,sum_Ico_succ_top hi,mul_add]
          have hx := step_upper N z hs hq k hk
          unfold c at *
          linarith only [ha,hx]
      · refine ⟨k + 1,le_rfl,by simp,?_⟩
        simpa only [Finset.Ico_self,sum_empty,mul_zero,add_zero] using
          (restart N z hs k hk).trans (le_max_right 0 _)
  obtain ⟨i,hi,hu,ha⟩ := aux n
  refine ⟨i,hi,hu,?_⟩
  have hsum := (crossing_error_sum N z hb hs).sum_le_tsum (Finset.Ico i n) (fun k _ ↦ he k)
  linarith only [ha,mul_le_mul_of_nonneg_left hsum hc]

theorem wall_of_seam (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {q : ℕ → ℝ} {C B : ℝ} (hq : ∀ k, |q k| ≤ C)
    (h : ∀ i n : ℕ, i ≤ n → (∀ k ∈ Finset.Ico i n, z k ≤ k) →
      ∑ k ∈ Finset.Ico i n, seamStep N z q k ≤ B) : Goal₁ := by
  obtain ⟨D,hD⟩ := crossing_control N z hb hs hq
  apply via_collars
  refine one_multiplier (NeZero.pos N) hb hs (B := D + B) fun n ↦ ?_
  obtain ⟨i,hi,hu,ha⟩ := hD n
  exact ha.trans (add_le_add le_rfl (h i n hi hu))

end Crossings

end

end Aperanton.TransportOfTheMidpointMagneticRemainderThroughTheWilsonSwap4D
