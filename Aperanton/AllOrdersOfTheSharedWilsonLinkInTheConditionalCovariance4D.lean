import Aperanton.TheMinimumOverCompatibleFreeLinksInTheOrderedWilsonSquare4D
import Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D

/-!
# Exact Haar contraction on a shared link of the polynomial Wilson slice

Each link contributes four indeterminates. An occurrence in the opposite
orientation reads the same coordinates with three signs reversed. Collect
the terms of both blocks with the incident faces before applying the exact
Haar rows. The two site projections keep independent integration variables.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WilsonLinkMoments
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.HaarMomentsOfProductsOfLinearFormsOnSU2UpToTheSixthOrder4D
open Aperanton.WilsonHaarContraction4D.RefreshChoice

noncomputable section
local notation "H" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (continuous_update_pair)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
  (plaqLinks3D plaquetteHolonomy3D_eq_plaqLinks3D)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar)
open private hmul_vec hinv_vec hmul_map hinv_map coord block_ct block_slice_ct
  physical_col oneSpin sp_ct cInt from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "Σ₃" => (Site3D Λ → SU2Group)
local notation "ν₃" => siteHaar3D SU2Group Λ
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "P" => Plaquette3D Λ
local notation "R" => MvPolynomial (Fin 4) ℝ

def atLink (u : SU2Group) : R →+* ℝ := MvPolynomial.eval (column u)

def sumRows (p : R) := ∑ d ∈ p.support, p.coeff d * (row d : ℝ)

theorem contract_link (p : R) : (∫ u, atLink u p ∂H) = sumRows p := by
  have hc (i : Fin 4) : Continuous fun u ↦ column u i :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_id.mul continuous_const)
  simp_rw [atLink,MvPolynomial.eval_eq']
  rw [integral_finsetSum p.support (fun d _ ↦ cInt H
    (show Continuous (fun u ↦ p.coeff d * ∏ i, column u i ^ d i) from
      continuous_const.mul (continuous_finsetProd _ (fun i _ ↦ (hc i).pow _)))),sumRows]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [integral_const_mul,integral_row]

def bond (e : E) (X : Ω) (a : E) (i : Fin 4) : R :=
  if a = e then MvPolynomial.C (1/2 : ℝ) * MvPolynomial.X i else MvPolynomial.C (vec (X a) i)

private lemma atBond (e : E) (X : Ω) (u : SU2Group) (a : E) :
    atLink u ∘ bond e X a = vec (Function.update X e u a) := by
  funext i
  by_cases he : a = e
  · subst a
    simp only [Function.comp_apply,bond,ite_true,atLink,map_mul,MvPolynomial.eval_C,
      MvPolynomial.eval_X,coord,Function.update_self]
    ring
  simp [Function.comp_apply,bond,he,atLink]

def reading (e : E) (X : Ω) (p : P) : R :=
  let side := fun i ↦ bond e X (plaqLinks3D p i)
  2 * hmul (hmul (hmul (side 0) (side 1)) (hinv (side 2))) (hinv (side 3)) 0

theorem face_value (e : E) (X : Ω) (p : P) (u : SU2Group) :
    atLink u (reading e X p) = sqChar p (Function.update X e u) := by
  unfold reading sqChar
  dsimp only
  rw [map_mul,map_ofNat,plaquetteHolonomy3D_eq_plaqLinks3D,SU2HotWitness.charPlaq_eq]
  congr 1
  rw [← Function.comp_apply (f := atLink u),hmul_map,hmul_map,hmul_map,hinv_map,hinv_map]
  simp only [atBond,← hmul_vec,← hinv_vec]
  rfl

def weight (e : E) (X : Ω) : R :=
  ∏ p : P, ∑ j ∈ Finset.range 13,
    MvPolynomial.C ((endpoint : ℝ) ^ j / (j.factorial : ℝ)) * reading e X p ^ j

theorem weight_value (e : E) (X : Ω) (u : SU2Group) :
    atLink u (weight e X) = spatial (Function.update X e u) := by
  rw [weight,map_prod,spatial]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_sum,faceTwelve]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul,map_pow,face_value,mul_pow,show ∀ c : ℝ, atLink u (MvPolynomial.C c) = c from
    fun c ↦ MvPolynomial.eval_C c]
  ring

def harmonic (x : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | n+2 => x * harmonic x (n+1) - harmonic x n

private lemma atHarmonic (u y : SU2Group) (x : R) (h : atLink u x = χ y) (n : ℕ) :
    atLink u (harmonic x n) = spinChar n y := by
  induction n using Nat.twoStepInduction with
  | zero => rw [harmonic,map_one,spinChar_zero]
  | one => rw [harmonic,h,spinChar_one]
  | more n hn hn' => rw [harmonic,map_sub,map_mul,h,hn,hn',spinChar_add_two]

def block (e : E) (X : Ω) (m : Pattern) (Y : Ω) : R :=
  ∏ a : E, MvPolynomial.C ((m a : ℝ) + 1) *
    harmonic (2 * hmul (MvPolynomial.C ∘ vec (Y a)) (hinv (bond e X a)) 0) (m a)

theorem block_value (e : E) (X : Ω) (m : Pattern) (Y : Ω) (u : SU2Group) :
    atLink u (block e X m Y) = blockKernel m Y (Function.update X e u) := by
  rw [block,map_prod,blockKernel]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hc : atLink u ∘ (MvPolynomial.C ∘ vec (Y a)) = vec (Y a) := by
    funext i
    simp [atLink]
  rw [map_mul,oneSpin,show ∀ c : ℝ, atLink u (MvPolynomial.C c) = c from
    fun c ↦ MvPolynomial.eval_C c]
  congr 1
  apply atHarmonic
  rw [map_mul,map_ofNat,SU2HotWitness.charPlaq_eq]
  congr 1
  rw [← Function.comp_apply (f := atLink u),hmul_map,hinv_map,atBond,hc,← hinv_vec,← hmul_vec]
  rfl

theorem weight_sum (e : E) (X : Ω) : sumRows (weight e X) = zBlock [e] X := by
  rw [← contract_link]
  simp_rw [weight_value]
  rfl

theorem weight_pos (e : E) (X : Ω) : 0 < sumRows (weight e X) := by
  rw [weight_sum]
  exact zBlock_pos _ _

private lemma vary (e : E) (X : Ω) :
    Continuous (fun u : SU2Group ↦ Function.update X e u) :=
  (continuous_update_pair SU2Group e).comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1800000 in
-- The extra factor may be the other projected column. Swap only this site's average.
private lemma through_site (e : E) (X : Ω) (m : Pattern) (Y : Ω)
    {f : Ω → ℝ} (hf : Continuous f) :
    (∫ u, physicalBlock m Y (Function.update X e u) * f (Function.update X e u) ∂H) =
      ∫ g, ∫ u, blockKernel m (gauge3D g Y) (Function.update X e u) *
        f (Function.update X e u) ∂H ∂ν₃ := by
  have hc : Continuous (fun p : SU2Group × Σ₃ ↦
      blockKernel m (gauge3D p.2 Y) (Function.update X e p.1) * f (Function.update X e p.1)) :=
    ((block_ct m).comp (((continuous_gauge3D_pair SU2Group (M := Λ)).comp
      (continuous_snd.prodMk continuous_const)).prodMk ((vary e X).comp continuous_fst))).mul
        (hf.comp ((vary e X).comp continuous_fst))
  unfold physicalBlock
  simp_rw [← integral_mul_const]
  exact integral_integral_swap (cInt ((H).prod ν₃) hc)

def single (e : E) (X : Ω) (m : Pattern) (Y : Ω) :=
  ∫ g, sumRows (block e X m (gauge3D g Y) * weight e X) ∂ν₃

def joint (e : E) (X : Ω) (m n : Pattern) (Y T : Ω) :=
  ∫ g, ∫ h, sumRows (block e X m (gauge3D g Y) * block e X n (gauge3D h T) *
    weight e X) ∂ν₃ ∂ν₃

theorem single_eq (e : E) (X : Ω) (m : Pattern) (Y : Ω) :
    single e X m Y = RefreshChoice.moment [e] (physicalBlock m Y) X := by
  change single e X m Y =
    ∫ u, physicalBlock m Y (Function.update X e u) * spatial (Function.update X e u) ∂H
  rw [through_site e X m Y sp_ct.1,single]
  simp_rw [← contract_link,map_mul,block_value,weight_value]

private lemma shared (e : E) (X : Ω) (m n : Pattern) (A B : Ω) :
    sumRows (block e X m A * block e X n B * weight e X) =
    ∫ u, blockKernel n B (Function.update X e u) *
      (blockKernel m A (Function.update X e u) * spatial (Function.update X e u)) ∂H := by
  rw [← contract_link]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [map_mul,block_value,weight_value]
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

private lemma combine (e : E) (X : Ω) (m n : Pattern) (A T : Ω) :
    (∫ h, sumRows (block e X m A * block e X n (gauge3D h T) * weight e X) ∂ν₃) =
    ∫ u, blockKernel m A (Function.update X e u) *
      (physicalBlock n T (Function.update X e u) * spatial (Function.update X e u)) ∂H := by
  have hb := block_slice_ct m A
  have ht := through_site e X n T (f := fun U ↦ blockKernel m A U * spatial U)
    (hb.mul sp_ct.1)
  have he : (∫ h, sumRows (block e X m A * block e X n (gauge3D h T) * weight e X) ∂ν₃) =
      ∫ h, ∫ u, blockKernel n (gauge3D h T) (Function.update X e u) *
        (blockKernel m A (Function.update X e u) * spatial (Function.update X e u)) ∂H ∂ν₃ :=
    integral_congr_ae (Filter.Eventually.of_forall fun h ↦ shared e X m n A (gauge3D h T))
  refine (he.trans ht.symm).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_left_comm _ _ _)

-- Two independent site integrations, one shared link variable.
theorem joint_eq (e : E) (X : Ω) (m n : Pattern) (Y T : Ω) :
    joint e X m n Y T =
      RefreshChoice.moment [e] (fun U ↦ physicalBlock m Y U * physicalBlock n T U) X := by
  have ht := through_site e X m Y (f := fun U ↦ physicalBlock n T U * spatial U)
    ((physical_col n T).mul sp_ct.1)
  have he : joint e X m n Y T =
      ∫ g, ∫ u, blockKernel m (gauge3D g Y) (Function.update X e u) *
        (physicalBlock n T (Function.update X e u) * spatial (Function.update X e u)) ∂H ∂ν₃ :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ combine e X m n (gauge3D g Y) T)
  refine (he.trans ht.symm).trans ?_
  change _ = ∫ u, physicalBlock m Y (Function.update X e u) *
    physicalBlock n T (Function.update X e u) * spatial (Function.update X e u) ∂H
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

def signed (e : E) (X : Ω) (m n : Pattern) (Y T : Ω) :=
  (sumRows (weight e X) * joint e X m n Y T - single e X m Y * single e X n T) /
    sumRows (weight e X) ^ 2

theorem signed_eq (e : E) (X : Ω) (m n : Pattern) (Y T : Ω) :
    signed e X m n Y T = inner [e] (physicalBlock m Y) (physicalBlock n T) X := by
  rw [signed,joint_eq,single_eq,single_eq,weight_sum,RefreshChoice.inner]

open Aperanton.SquareOfTheSlice4D (integral_listInt)

/-- Cancel the local denominator only after adding the outer covariance.
Each of the three outer integrals uses the same choice of refreshed link. -/
def numerator (e : E) (m n : Pattern) (Y T : Ω) :=
  sliceTotal * (∫ X, joint e X m n Y T ∂μ₃) -
    (∫ X, single e X m Y ∂μ₃) * (∫ X, single e X n T ∂μ₃)

theorem read_eq (e : E) (m n : Pattern) (Y T : Ω) :
    (∫ X, source (physicalBlock m Y) X * physicalBlock n T X ∂μ₃) =
      numerator e m n Y T / sliceTotal^2 := by
  have h := physical_col
  have hm := h m Y
  have hn := h n T
  rw [spatial_center _ _ hm hn,numerator]
  simp_rw [joint_eq,single_eq,RefreshChoice.moment,integral_listInt SU2Group [e]
    (F := fun X ↦ physicalBlock m Y X * physicalBlock n T X * spatial X) ((hm.mul hn).mul sp_ct.1),
    integral_listInt SU2Group [e] (F := fun X ↦ physicalBlock m Y X * spatial X) (hm.mul sp_ct.1),
    integral_listInt SU2Group [e] (F := fun X ↦ physicalBlock n T X * spatial X) (hn.mul sp_ct.1)]
  rfl

theorem cell_eq (e : E) (m n : Pattern) :
    actualCell m n = (assignmentWeight m * assignmentWeight n *
      ∫ Y, ∫ T, numerator e m n Y T ^ 2 ∂μ₃ ∂μ₃) / sliceTotal^4 := by
  unfold actualCell
  simp_rw [read_eq e,div_pow,← pow_mul,integral_div]
  rw [mul_div_assoc]

/-- Signed tests on the ordered assignment set with a single denominator.
A scalar coefficient here multiplies a whole squared cell. -/
theorem common_denominator (e : E) (S : Finset (Pattern × Pattern))
    (c : Pattern × Pattern → ℝ) :
    (∑ p ∈ S, c p * actualCell p.1 p.2) =
      (∑ p ∈ S, c p * (assignmentWeight p.1 * assignmentWeight p.2 *
        ∫ Y, ∫ T, numerator e p.1 p.2 Y T ^ 2 ∂μ₃ ∂μ₃)) / sliceTotal^4 := by
  simp_rw [cell_eq e,← mul_div_assoc,Finset.sum_div]

open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.SeparatedPanel
open Aperanton.WilsonHaarContraction4D.OffWalk
open Aperanton.RaisedWilsonPairs4D (taylorTotal)

def total (e : E) (S : Finset (Pattern × Pattern)) :=
  ∑ p ∈ S, assignmentWeight p.1 * assignmentWeight p.2 *
    ∫ Y, ∫ T, numerator e p.1 p.2 Y T ^ 2 ∂μ₃ ∂μ₃

theorem total_eq (e : E) (S : Finset (Pattern × Pattern)) :
    total e S = sliceTotal^4 * ∑ p ∈ S, actualCell p.1 p.2 := by
  have hz : 0 < sliceTotal := common_probability.1
  have ht := common_denominator e S (fun _ ↦ 1)
  simp only [one_mul] at ht
  exact ((div_eq_iff (pow_ne_zero 4 hz.ne')).mp ht.symm).trans (mul_comm _ _)

theorem rectangle (e : E) (A B : Finset Pattern) :
    total e (A ×ˢ B) = sliceTotal^4 * pairAmount A B := by
  rw [total_eq,Finset.sum_product,pairAmount]

open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal walkVal_cons dirVal)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open private listed_witness from
  Aperanton.TheMinimumOverCompatibleFreeLinksInTheOrderedWilsonSquare4D
open private read_ct from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D

def chain (e : E) (X : Ω) : List (E × Bool) → Fin 4 → R
  | [] => MvPolynomial.C ∘ vec (1 : SU2Group)
  | (a,rev) :: w => hmul (if rev then hinv (bond e X a) else bond e X a) (chain e X w)

theorem chain_eq (e : E) (X : Ω) (w : List (E × Bool)) (u : SU2Group) :
    atLink u ∘ chain e X w = vec (walkVal w (Function.update X e u)) := by
  induction w with
  | nil =>
    funext i
    simp [chain,atLink,walkVal]
  | cons a w ih =>
    obtain ⟨a,b⟩ := a
    rw [chain,hmul_map,ih,walkVal_cons,hmul_vec]
    cases b
    · simp only [Bool.false_eq_true,ite_false,dirVal,atBond]
    · simp only [ite_true,dirVal,hinv_map,atBond,hinv_vec]

def loop (e : E) (X : Ω) (d : Desc) : R := 2 * chain e X (walkD d) 0

theorem loop_eq (e : E) (X : Ω) (d : Desc) (u : SU2Group) :
    atLink u (loop e X d) = readWalk d (Function.update X e u) := by
  rw [loop,readWalk,map_mul,map_ofNat,SU2HotWitness.charPlaq_eq]
  congr 1
  rw [← Function.comp_apply (f := atLink u),chain_eq]
  rfl

def walkOne (e : E) (d : Desc) :=
  ∫ X, sumRows (loop e X d * weight e X) ∂μ₃

def walkTwo (e : E) (d b : Desc) :=
  ∫ X, sumRows (loop e X d * loop e X b * weight e X) ∂μ₃

private lemma walkOne_eq (e : E) (d : Desc) :
    walkOne e d = ∫ X, readWalk d X * spatial X ∂μ₃ := by
  rw [← integral_listInt SU2Group [e] (F := fun X ↦ readWalk d X * spatial X)
    ((read_ct d).mul sp_ct.1),walkOne]
  simp_rw [← contract_link,map_mul,loop_eq,weight_value]
  rfl

private lemma walkTwo_eq (e : E) (d b : Desc) :
    walkTwo e d b = ∫ X, readWalk d X * readWalk b X * spatial X ∂μ₃ := by
  rw [← integral_listInt SU2Group [e] (F := fun X ↦ readWalk d X * readWalk b X * spatial X)
    (((read_ct d).mul (read_ct b)).mul sp_ct.1),walkTwo]
  simp_rw [← contract_link,map_mul,loop_eq,weight_value]
  rfl

def walkBill (e : E) (d b : Desc) :=
  fundamental ^ d.mvs.length * fundamental ^ b.mvs.length *
    (sliceTotal * walkTwo e d b - walkOne e d * walkOne e b) ^ 2

set_option maxHeartbeats 1400000 in
-- The rank-one identity removes the site and feature integrations for listed rows.
theorem listed_price (e : E) {d b : Desc} (hd : goodD d = true) (hb : goodD b = true)
    (hs : ((walkD d).map stepSrc).Nodup) (ht : ((walkD b).map stepSrc).Nodup) :
    sliceTotal^4 * actualCell (descChoice 11 d) (descChoice 11 b) = walkBill e d b := by
  have hz : 0 < sliceTotal := common_probability.1
  rw [walk_cell hd hb hs ht,spatial_center _ _ (read_ct d) (read_ct b),
    walkBill,walkTwo_eq,walkOne_eq,walkOne_eq,covariance]
  change sliceTotal^4 * (_ * ((sliceTotal * _ - _ * _) / sliceTotal^2)^2) = _
  field_simp

def pick (m : Pattern) (hm : m ∈ listedCycles) := Classical.choose (listed_witness hm)

def table (e : E) (p : Pattern × Pattern) :=
  if h : p.1 ∈ listedCycles ∧ p.2 ∈ listedCycles then walkBill e (pick p.1 h.1) (pick p.2 h.2)
  else 0

theorem table_eq (e : E) (p : Pattern × Pattern) (hp : p ∈ chosen) :
    table e p = sliceTotal^4 * actualCell p.1 p.2 := by
  have h := (Finset.mem_filter.mp hp).2
  rw [table,dite_eq_left h]
  have a := Classical.choose_spec (listed_witness h.1)
  have b := Classical.choose_spec (listed_witness h.2)
  refine (listed_price e a.2.1 b.2.1 a.2.2.1 b.2.2.1).symm.trans ?_
  exact congrArg (sliceTotal^4 * ·) (congrArg₂ actualCell a.1.symm b.1.symm)

theorem table_total (e : E) :
    total e rest = total e untouched + ∑ p ∈ chosen, table e p := by
  simp_rw [total_eq]
  rw [Finset.sum_congr rfl (table_eq e),← Finset.mul_sum,← mul_add]
  exact congrArg (sliceTotal ^ 4 * ·) (Finset.sum_sdiff
    (show chosen ⊆ rest from Finset.filter_subset _ _)).symm

def returnDifference (e : E) (t : ℝ) :=
  total e (outside ×ˢ outside) - 2 * t * total e (outside ×ˢ fourList) +
    t ^ 2 * total e (fourList ×ˢ fourList)

theorem difference_eq (e : E) (t : ℝ) : returnDifference e t = loss t := by
  rw [returnDifference,rectangle,rectangle,rectangle,loss_eq,otherSquare_eq,mixed,selected]
  ring

set_option maxHeartbeats 1500000 in
-- All remaining ordered cells and the signed difference use the same free link.
theorem signed_budget (e : E) :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) ≤
    vacuum ^ 2 * (1.401 * (total e untouched + (∑ p ∈ chosen, table e p) -
      0.000229365971 * sliceTotal ^ 4) -
      returnDifference e 0.401) := by
  rw [← table_total,difference_eq,total_eq]
  change _ ≤ vacuum ^ 2 * (1.401 * (sliceTotal ^ 4 * restCharge -
      0.000229365971 * sliceTotal ^ 4) - loss 0.401)
  linarith only [signed_after_two_means]

end
end Aperanton.WilsonHaarContraction4D.WilsonLinkMoments
