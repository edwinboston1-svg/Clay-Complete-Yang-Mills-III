/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheConstantCoefficientOfAllSpatialFacesAndTheRemainingHeavyWilsonSquare4D

/-!
# A third moment estimate for the square of the full unshifted spatial density

Use three lists of faces. In each list the faces have a removal order in
which one link of the removed face occurs nowhere else in the current list.
There is no change of the Wilson law in the centered overlap. The removals
are used only on an upper bound for the integral of its density squared.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.ThreeSheets
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.SpatialReserve (vacuum_le_slice)
open Aperanton.BondMoveDecimation4D (tempPlane Plane3)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (sqChar continuous_sqChar card_plaquettes_side_four)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
  (plaqLinks3D plaquetteHolonomy3D_update_of_forall_ne)
open Aperanton.FourSquaresOfALink4D (candSquare starSet_subset_image)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (mem_starSet)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (chi_hol_update)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open private third_price from
  Aperanton.TheReversedStripAndSmallWeightsInTheOrderedWilsonRemainder4D
open private factor_cap from
  Aperanton.TheJointCenteredSquareOfAllWilsonReturnsAndTheFullPeriodCredit4D
open private cInt plane_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "P" => Plaquette3D Λ
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μ₀" => probHaar SU2Group

-- A byte for each face, least significant first. Zero means absent.
-- The upper bits give a positive rank, the low two bits give a link position.
-- All three arrays are checked below against all four periodic neighbours.
private def data0 : ℕ → ℕ
  | 0 => 0x19000d1d001100161d2d00212f002200210029192417002f002b002424201b00
  | 1 => 0x002c00303d003d2c2b0028002c003a3a200013000c23201f001c1b0000160c00
  | 2 => 0x42444110002400203d3e3e41130000003804003400053000003a383737003333
  | 3 => 0x003f003838341a00350021002a2a2d2d1e31310000362d3a3200363200360035
  | 4 => 0x19002900320031002f292d00003105004222003e25003a3c35003a39381d003c
  | 5 => 0x001d232507002900003600091d1d002121003c000500161a052d002500250026
  | _ => 0

private def data1 : ℕ → ℕ
  | 0 => 0x003a28002c00282f00002d310036002f28272700060031003636393900180020
  | 1 => 0x330022222a000032003100332c2a1a00003232352e00003e3d1400242c2a0031
  | 2 => 0x2e0005002235393b002e001d0026252929003400372c0021251a002e1d2d3000
  | 3 => 0x3c3c3b07001a000000063c3b3b003700001e000d151900190034330005001511
  | 4 => 0x001c0020000a36393a003d423e18001c1e001d1e0038000013150f0022002100
  | 5 => 0x1e200021004247424200102004002526003e0027100f20000000293f363a233e
  | _ => 0

private def data2 : ℕ → ℕ
  | 0 => 0x3719003232353500413d3d000633302f003a0039001f1816120019002a002318
  | 1 => 0x302c2b0000231c000e1e2121002400270935001a001500002a00320639003900
  | 2 => 0x002a00053f00190025002e0035393f38003b1e2e2e0035313d00230000370030
  | 3 => 0x3f002a002900393124130004003b003434002f2823000f00001a00222c2b2c00
  | 4 => 0x393d3e001323000c0015001e2e00271400260400222225260029002c003d263f
  | 5 => 0x23001e001e1e00062e313100004121003b1e2136002d00354141470010003800
  | _ => 0

private def code (p : P) : ℕ :=
  3 * (ZMod.val (p.1 0) + 4 * ZMod.val (p.1 1) + 16 * ZMod.val (p.1 2)) +
    (3 - (p.2.1.1.val + p.2.1.2.val))

private def fieldByte (i : Fin 3) (p : P) : ℕ :=
  let n := code p
  let bits := (![data0,data1,data2] i) (n / 32)
  (bits >>> (8 * (n % 32))) % 256

private def height (i : Fin 3) (p : P) := fieldByte i p / 4
private def spot (i : Fin 3) (p : P) : Fin 4 := ⟨fieldByte i p % 4, Nat.mod_lt _ (by decide)⟩
private def pivot (i : Fin 3) (p : P) := plaqLinks3D p (spot i p)

private def faceAt (x y z : ZMod (2 * 2)) (b : Plane3) : P := (![x,y,z],b)

private lemma allSites (Q : P → Prop)
    (h : ∀ x y z b, Q (faceAt x y z b)) (p : P) : Q p := by
  have he : faceAt (p.1 0) (p.1 1) (p.1 2) p.2 = p := by
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl
  exact (congrArg Q he).mp (h (p.1 0) (p.1 1) (p.1 2) p.2)

private def safe (i : Fin 3) (p : P) : Prop :=
  0 < height i p → ∀ d : Fin 3 × Bool, d.1 ≠ (pivot i p).2 →
    candSquare (pivot i p) d = p ∨ height i (candSquare (pivot i p) d) < height i p

private instance (i : Fin 3) (p : P) : Decidable (safe i p) := by
  unfold safe
  infer_instance

-- Partition the check by direction and first coordinate to limit kernel memory.
set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 0, first coordinate 0.
private theorem check00 : ∀ y z b, safe 0 (faceAt 0 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 0, first coordinate 1.
private theorem check01 : ∀ y z b, safe 0 (faceAt 1 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 0, first coordinate 2.
private theorem check02 : ∀ y z b, safe 0 (faceAt 2 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 0, first coordinate 3.
private theorem check03 : ∀ y z b, safe 0 (faceAt 3 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 1, first coordinate 0.
private theorem check10 : ∀ y z b, safe 1 (faceAt 0 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 1, first coordinate 1.
private theorem check11 : ∀ y z b, safe 1 (faceAt 1 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 1, first coordinate 2.
private theorem check12 : ∀ y z b, safe 1 (faceAt 2 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 1, first coordinate 3.
private theorem check13 : ∀ y z b, safe 1 (faceAt 3 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 2, first coordinate 0.
private theorem check20 : ∀ y z b, safe 2 (faceAt 0 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 2, first coordinate 1.
private theorem check21 : ∀ y z b, safe 2 (faceAt 1 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 2, first coordinate 2.
private theorem check22 : ∀ y z b, safe 2 (faceAt 2 y z b) := by decide +kernel

set_option maxHeartbeats 4500000 in
-- Check all remaining coordinates and incident planes for sheet 2, first coordinate 3.
private theorem check23 : ∀ y z b, safe 2 (faceAt 3 y z b) := by decide +kernel

private theorem valid : ∀ i x y z b, safe i (faceAt x y z b) := by
  intro i x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 :=
    (show ∀ x : ZMod (2*2), x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) x
  fin_cases i <;> rcases hx with rfl | rfl | rfl | rfl
  · exact check00
  · exact check01
  · exact check02
  · exact check03
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check20
  · exact check21
  · exact check22
  · exact check23

private def exceptions : List P :=
  [(![2,2,0], ⟨(0,1), by decide⟩),
   (![0,2,2], ⟨(1,2), by decide⟩),
   (![2,0,2], ⟨(0,2), by decide⟩),
   (![3,0,1], ⟨(0,2), by decide⟩),
   (![1,3,0], ⟨(0,1), by decide⟩),
   (![0,1,3], ⟨(1,2), by decide⟩)]

private def times (p : P) : ℕ :=
  (if 0 < height 0 p then 1 else 0) + (if 0 < height 1 p then 1 else 0) +
    (if 0 < height 2 p then 1 else 0)

set_option maxHeartbeats 10000000 in
-- Count the missing copies once even if the order has many possible pivots.
private lemma freq : ∀ x y z b, times (faceAt x y z b) +
    (if faceAt x y z b ∈ exceptions then 1 else 0) = 2 := by decide +kernel

private lemma frequency (p : P) : times p + (if p ∈ exceptions then 1 else 0) = 2 :=
  allSites (fun q ↦ times q + (if q ∈ exceptions then 1 else 0) = 2) freq p

private def sheet (i : Fin 3) : Finset P := Finset.univ.filter (fun p ↦ 0 < height i p)

private lemma remove_one (i : Fin 3) (s : Finset P) (h : s ⊆ sheet i) (hn : s.Nonempty) :
    ∃ p ∈ s, ∀ q ∈ s.erase p, ∀ k, plaqLinks3D q k ≠ pivot i p := by
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image s (height i) hn
  have hv : safe i p := allSites (safe i) (valid i) p
  refine ⟨p,hp,fun q hq k he ↦ ?_⟩
  have hl := mem_starSet.mpr ⟨k,he⟩
  obtain ⟨d,hd,hdq⟩ := Finset.mem_image.mp (starSet_subset_image _ hl)
  have hw := hv (Finset.mem_filter.mp (h hp)).2 d
    (Finset.mem_erase.mp (Finset.mem_product.mp hd).1).1
  rw [hdq] at hw
  exact hw.elim (Finset.mem_erase.mp hq).1
    (not_lt.mpr (hm q (Finset.mem_erase.mp hq).2))

private def unitFace (X : Ω) (p : P) := JointTransfer.face (sqChar p X) / 1.365
private def product (s : Finset P) (X : Ω) := ∏ p ∈ s, unitFace X p

private lemma nonneg (X : Ω) (p : P) : 0 ≤ unitFace X p :=
  div_nonneg (plane_pos (tempPlane 0) (plaquetteHolonomy3D X p)).le (by norm_num)

private lemma product_ct (s : Finset P) : Continuous (product s) := by
  unfold product unitFace JointTransfer.face faceTwelve
  exact continuous_finsetProd _ fun p _ ↦ (continuous_finsetSum _ fun _ _ ↦
    ((continuous_const.mul (continuous_sqChar p)).pow _).div_const _).div_const _

private lemma unit_cost (i : Fin 3) (p : P) (X : Ω) :
    (∫ g, (unitFace (Function.update X (pivot i p) g) p)^3 ∂μ₀) ≤ 1 := by
  have h := third_price
  have ha (g : SU2Group) : |faceTwelve (endpoint * χ g)| = JointTransfer.face (χ g) :=
    abs_of_pos (plane_pos (tempPlane 0) g)
  simp_rw [ha] at h
  unfold unitFace sqChar pivot
  simp_rw [chi_hol_update (M := Λ) (fun _ ↦ by norm_num),div_pow]
  rw [integral_div,integral_mul_left_eq_self (μ := μ₀) (fun g ↦ JointTransfer.face (χ g) ^ 3) _]
  exact (div_le_one (by norm_num : (0:ℝ) < 1.365^3)).mpr h

private lemma product_nonneg (s : Finset P) (X : Ω) : 0 ≤ product s X :=
  Finset.prod_nonneg fun p _ ↦ nonneg X p

private lemma update (i : Fin 3) (s : Finset P) (p : P) (hp : p ∈ s)
    (he : ∀ q ∈ s.erase p, ∀ k, plaqLinks3D q k ≠ pivot i p) (X : Ω) (g : SU2Group) :
    product s (Function.update X (pivot i p) g) =
      unitFace (Function.update X (pivot i p) g) p * product (s.erase p) X := by
  unfold product
  rw [← Finset.mul_prod_erase _ _ hp]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun q hq ↦ ?_)
  unfold unitFace sqChar
  rw [plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ (he q hq)]

private lemma sheet_price (i : Fin 3) (s : Finset P) (hs : s ⊆ sheet i) :
    (∫ X, product s X ^ 3 ∂μ₃) ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h,product]
    obtain ⟨p,hp,he⟩ := remove_one i s hs h
    have ht := (product_ct s).pow 3
    have hm := (product_ct (s.erase p)).pow 3
    have hw (X : Ω) :
        (∫ g, product s (Function.update X (pivot i p) g)^3 ∂μ₀) =
        (∫ g, (unitFace (Function.update X (pivot i p) g) p)^3 ∂μ₀) *
          product (s.erase p) X ^ 3 := by
      simp_rw [update i s p hp he X,mul_pow,integral_mul_const]
    have hi := integral_eq_integral_integral_update μ₀ (pivot i p) ht.measurable (cInt μ₃ ht)
    refine hi.le.trans (le_trans ?_ (ih _ (Finset.erase_ssubset hp)
      ((Finset.erase_subset _ _).trans hs)))
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) (cInt μ₃ hm)
      (Filter.Eventually.of_forall ?_)
    · intro X
      exact integral_nonneg fun g ↦ pow_nonneg (product_nonneg s _) _
    · intro X
      change (∫ g, product s (Function.update X (pivot i p) g)^3 ∂μ₀) ≤ _
      rw [hw]
      exact mul_le_of_le_one_left (pow_nonneg (product_nonneg _ _) _) (unit_cost i p X)

private def rem : Finset P := exceptions.toFinset

private lemma rem_size : rem.card ≤ 6 :=
  exceptions.toFinset_card_le.trans (show exceptions.length ≤ 6 from le_rfl)

private lemma factorize (X : Ω) :
    (product Finset.univ X)^2 =
    product (sheet 0) X * product (sheet 1) X * product (sheet 2) X * product rem X := by
  have hf (s : Finset P) : product s X =
      ∏ p : P, unitFace X p ^ (if p ∈ s then 1 else 0 : ℕ) := by
    have hi (p : P) : unitFace X p ^ (if p ∈ s then 1 else 0 : ℕ) =
        if p ∈ s then unitFace X p else 1 := by split <;> simp
    simp_rw [hi]
    rw [← Finset.prod_filter]
    have h : Finset.univ.filter (fun p : P ↦ p ∈ s) = s := by ext; simp
    rw [h]
    rfl
  rw [hf (sheet 0),hf (sheet 1),hf (sheet 2),hf rem]
  unfold product
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← pow_add,← pow_add,← pow_add]
  simp only [sheet,rem,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
  exact congrArg (fun n : ℕ ↦ unitFace X p ^ n) (frequency p).symm

private lemma rem_price (X : Ω) : product rem X ≤ (2.66 / 1.365) ^ 6 := by
  refine (Finset.prod_le_prod₀ (s := rem) (f := unitFace X)
    (g := fun _ ↦ 2.66 / 1.365) (fun p _ ↦ nonneg X p)
    (fun p _ ↦ div_le_div_of_nonneg_right (factor_cap (plaquetteHolonomy3D X p))
      (by norm_num))).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (by norm_num) rem_size

private lemma three (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ (a^3 + b^3 + c^3) / 3 := by
  linarith only [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))]

private lemma aggregate :
    (∫ X, product Finset.univ X ^ 2 ∂μ₃) ≤ (2.66 / 1.365)^6 := by
  let g (i : Fin 3) (X : Ω) := product (sheet i) X ^ 3
  have hc (i : Fin 3) : Continuous (g i) := (product_ct _).pow _
  have hi (i : Fin 3) := cInt μ₃ (hc i)
  have hb (i : Fin 3) : (∫ X, g i X ∂μ₃) ≤ 1 := sheet_price i _ (Finset.Subset.refl _)
  let z := (2.66 / 1.365 : ℝ)^6
  have hz : 0 ≤ z := by unfold z; norm_num
  have h : (∫ X, product Finset.univ X ^ 2 ∂μ₃) ≤
      ∫ X, (g 0 X + g 1 X + g 2 X) / 3 * z ∂μ₃ := by
    refine integral_mono (cInt μ₃ ((product_ct _).pow _))
      ((((hi 0).add (hi 1)).add (hi 2)).div_const 3 |>.mul_const z) fun X ↦ ?_
    change product Finset.univ X ^ 2 ≤ (g 0 X + g 1 X + g 2 X) / 3 * z
    rw [factorize]
    have hn (i : Fin 3) := product_nonneg (sheet i) X
    exact (mul_le_mul_of_nonneg_left (rem_price X)
      (mul_nonneg (mul_nonneg (hn 0) (hn 1)) (hn 2))).trans
      (mul_le_mul_of_nonneg_right (three _ _ _ (hn 0) (hn 1) (hn 2)) hz)
  have hij : Integrable (fun X ↦ g 0 X + g 1 X) μ₃ := (hi 0).add (hi 1)
  rw [integral_mul_const,integral_div,integral_add hij (hi 2),
    integral_add (hi 0) (hi 1)] at h
  exact h.trans (mul_le_of_le_one_left hz (by linarith only [hb 0,hb 1,hb 2]))

open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.BallotMomentsOfSU2 (tiltPoly)
open private level_zero from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

theorem spatial_square :
    (∫ X, density X ^ 2 ∂μ₃) ≤
      (2.66 / 1.365)^6 * ((1.365:ℝ)^192 / 1.124^192)^2 := by
  have hv : 1.124^192 ≤ sliceTotal := by
    refine le_trans ?_ vacuum_le_slice
    rw [vacuum,← level_zero]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [tiltPoly,endpoint,Finset.sum_range_succ,ballot_tab,Nat.factorial]
  have he (X : Ω) :
      density X ^ 2 = product Finset.univ X ^ 2 * (1.365 ^ 192 / sliceTotal)^2 := by
    have hs : product Finset.univ X = spatial X / 1.365 ^ 192 := by
      unfold product unitFace
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,card_plaquettes_side_four]
      rfl
    rw [hs,← mul_pow,div_mul_div_cancel₀ (by positivity : (1.365:ℝ)^192 ≠ 0)]
    rfl
  simp_rw [he,integral_mul_const]
  exact mul_le_mul aggregate
    (pow_le_pow_left₀ (div_nonneg (by positivity) common_probability.1.le)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hv) _)
    (sq_nonneg _) (by positivity)

end
end Aperanton.WilsonHaarContraction4D.ThreeSheets
