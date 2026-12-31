import Aperanton.TheReflectedWilsonSquareAtOnePhysicalUnit4D
import Aperanton.SU2WilsonVariance4D
import Aperanton.CarrierSmallBallRate4D

/-!
# A first-step obstruction, with the spatial profile retained

Rotate a spatial bond at the first cut. The two directions of the
rotation give a signed contact with each incident square. The test
has exactly zero pairing with observations at other times. Integrating
the spatial test before applying Cauchy costs the sum of squared weights.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (integrable_of_continuous_compact)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)
open Aperanton.SU2RotationVariance
open Aperanton.CarrierSmallBallRate4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open private mid from Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

namespace Aperanton.WilsonSquareSignal

set_option synthInstance.maxSize 512
section Rotation

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

def largeCoupling (t : ℝ) : Prop := 1 ≤ t ∧ carrierRateConst 2 * t ^ 64 ≤ Real.exp t

theorem eventually_large : ∀ᶠ t in atTop, largeCoupling t := by
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 64).const_mul (carrierRateConst 2)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 1, hh.eventually (gt_mem_nhds zero_lt_one)] with t ht ht'
  change carrierRateConst 2 * (t ^ 64 * Real.exp (-t)) < 1 at ht'
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at ht'
  exact ⟨ht,ht'.le⟩

def face (q : Plaquette4D N) (U : field N) := s (plaquetteHolonomy4D U q)

omit [∀ i, NeZero (N i)] in
theorem face_ct (q : Plaquette4D N) : Continuous (face q) :=
  cs.comp (continuous_plaquetteHolonomy4D SU2Group q)

theorem face_floor (a : Fin 4 → ℕ) (ha : ∀ i, N i = 2 * a i)
    {t : ℝ} (ht : largeCoupling t) (q : Plaquette4D N) : 1 ≤ av t N (face q) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht.1
  have h := carrier_exp_plaquette_deficit_le_evenBox su2FundRep (by decide) a ha
    ht.1 ht'.le le_rfl q
  rw [show (2 : ℕ) * 2 * 16 = 64 from rfl, Nat.cast_ofNat] at h
  have hc := face_ct q
  have hu := av_mono t
    (X := fun U ↦ Real.exp t * (t * (1 - face q U) + 1))
    (Y := fun U ↦ Real.exp (t * (2 - face q U)))
    (continuous_const.mul ((continuous_const.mul (continuous_const.sub hc)).add continuous_const))
    (continuous_const.mul (continuous_const.sub hc)).rexp
    (fun U ↦ by
      rw [show t * (2 - face q U) = t + t * (1 - face q U) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
  have hb := hu.trans (h.trans ht.2)
  have hx : Continuous (fun U ↦ t * (1 - face q U)) :=
    continuous_const.mul (continuous_const.sub hc)
  rw [av_mul, av_add t hx continuous_const, av_const, av_mul,
    av_sub t continuous_const hc, av_const] at hb
  by_contra! hbad
  have hpos := mul_pos (Real.exp_pos t) (mul_pos ht' (sub_pos.mpr hbad))
  linarith

theorem contact (hn : ∀ i, 2 ≤ N i) (e : Link4D N) (t θ : ℝ) (q : Plaquette4D N)
    (hq : q ∈ linkStaplePlaquettes N e) :
    av t N (fun U ↦ face q U * test t θ e U) =
      2 * (1 - Real.cos θ) * av t N (face q) := by
  rw [test_pair t θ e (face_ct q), ← av_mul]
  congr 1
  funext U
  unfold face turn s
  rw [su2_plaq_rotation hn e U hq (-θ), su2_plaq_rotation hn e U hq θ,
    Real.cos_neg, Real.sin_neg]
  ring

theorem away (e : Link4D N) (t θ : ℝ) (q : Plaquette4D N)
    (hq : q ∉ linkStaplePlaquettes N e) :
    av t N (fun U ↦ face q U * test t θ e U) = 0 := by
  have hh (u : ℝ) (U : field N) : face q (turn e u U) = face q U := by
    unfold face turn
    rw [plaquetteHolonomy4D_linkMul_of_not_mem_staple e _ _ hq]
  rw [test_pair t θ e (face_ct q)]
  simp_rw [hh, ← two_mul, sub_self]
  exact av_const _ _

variable {I : Type*} [Fintype I]

def current (t θ : ℝ) (f : I → Link4D N) (p : I → ℝ) (U : field N) :=
  ∑ i, p i * test t θ (f i) U

theorem current_ct (t θ : ℝ) (f : I → Link4D N) (p : I → ℝ) :
    Continuous (current t θ f p) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (cq t θ (f i))

theorem against (t θ : ℝ) (f : I → Link4D N) (p : I → ℝ) {A : field N → ℝ}
    (ha : Continuous A) :
    av t N (fun U ↦ A U * current t θ f p U) =
      ∑ i, p i * av t N (fun U ↦ A U * test t θ (f i) U) := by
  simp_rw [current, Finset.mul_sum, mul_left_comm (A _) (p _)]
  rw [av_sum t (fun i U ↦ p i * (A U * test t θ (f i) U))
    (fun _ ↦ continuous_const.mul (ha.mul (cq _ _ _)))]
  simp_rw [av_mul]

theorem current_bound (hn : ∀ i, 2 ≤ N i) {t θ : ℝ} (ht : 0 ≤ t)
    (hr : 24 * t * (1 - Real.cos θ) ≤ 1)
    {f : I → Link4D N} (hf : Function.Injective f) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    av t N (fun U ↦ current t θ f p U ^ 2) ≤ 192 * ∑ i, p i ^ 2 := by
  classical
  let H (i j : I) := av t N (fun U ↦ test t θ (f i) U * test t θ (f j) U)
  let C (i j : I) := max 0 (H i j)
  have hs (i j : I) : C i j = C j i := by
    unfold C H
    simp_rw [mul_comm (test t θ (f i) _) (test t θ (f j) _)]
  have row (i : I) : ∑ j, C j i ≤ 192 := by
    let D := Finset.univ.filter fun j ↦ f j ∈ nearby (f i)
    have hD : D.card ≤ 24 := by
      rw [← Finset.card_image_of_injective D hf]
      apply le_trans _ (nearby_card hn (f i))
      apply Finset.card_le_card
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hj).2
    have h0 (j : I) (hj : j ∈ Finset.univ) (hd : j ∉ D) : C j i = 0 := by
      have hz : f j ∉ nearby (f i) := fun hh ↦ hd (Finset.mem_filter.mpr ⟨hj,hh⟩)
      exact max_eq_left (show H j i ≤ 0 from (test_product_far hz t θ).le)
    rw [← Finset.sum_subset (Finset.subset_univ D) h0]
    apply le_trans (b := ∑ _j ∈ D, (8 : ℝ))
    · exact Finset.sum_le_sum fun j _ ↦ max_le (by norm_num) (test_product_le hn ht hr _ _)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hh : (D.card : ℝ) ≤ 24 := by exact_mod_cast hD
      linarith
  have hrw (i : I) : av t N (fun U ↦ current t θ f p U * test t θ (f i) U) =
      ∑ j, p j * H j i := by
    simp_rw [current, Finset.sum_mul, mul_assoc]
    rw [av_sum t (fun j U ↦ p j * (test t θ (f j) U * test t θ (f i) U))
      (fun j ↦ continuous_const.mul ((cq _ _ _).mul (cq _ _ _)))]
    simp_rw [av_mul]
    rfl
  let D (i j : I) := p i ^ 2 * C j i
  have hd : ∑ i, ∑ j, D i j ≤ 192 * ∑ i, p i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    unfold D
    rw [← Finset.mul_sum, mul_comm 192]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  simp_rw [sq (current _ _ _ _ _)]
  rw [against t θ f p (current_ct _ _ _ _)]
  simp_rw [hrw, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (D i j + D j i) / 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      unfold D
      rw [hs i j, ← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (H j i))
        (mul_nonneg (hp i) (hp j)))
      change p i * p j * C j i ≤ _
      linarith only [mul_nonneg (sq_nonneg (p i - p j)) (show 0 ≤ C j i from le_max_left _ _)]
    _ ≤ _ := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ D j i)]
      rw [Finset.mul_sum] at hd
      linarith

end Rotation

section Slices
variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)]
local notation "G" => SU2Group
local notation "X" => (Link3D S → G)
local notation "σ" => sliceHaar3D G S
local notation "K" t:max => wilsonLayer su2GaugeCarrier t S

variable {L : ℕ} [NeZero L]
local notation "Λ" => cons4 L S

def squareAt (a : ZMod L) (z : Site3D S) : Plaquette4D Λ :=
  (consSite4D a z, ⟨(Fin.succ (0 : Fin 3),Fin.succ (1 : Fin 3)), by decide⟩)

def bond (a : ZMod L) (z : Site3D S) : Link4D Λ := (consSite4D a z,Fin.succ (0 : Fin 3))

omit [∀ j, NeZero (S j)] [NeZero L] in
theorem bond_inj (a : ZMod L) : Function.Injective (bond (S := S) a) := by
  intro i j h
  exact funext fun k ↦ congrArg (fun u : Link4D Λ ↦ u.1 k.succ) h

omit [∀ j, NeZero (S j)] [NeZero L] in
theorem cap_eq (a : ZMod L) (z : Site3D S) (U : field Λ) :
    cap z (sliceAt a U) = face (squareAt a z) U := by
  simp only [cap, tour, walkVal, dirVal, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, face, s, squareAt, plaquetteHolonomy4D, sliceAt, shiftSite4D_cons_succ,
    mul_assoc]

theorem touches (a : ZMod L) (z : Site3D S) :
    squareAt a z ∈ linkStaplePlaquettes Λ (bond a z) := by
  rw [mem_linkStaplePlaquettes_iff]
  exact Finset.mem_insert_self _ _

theorem misses {a b : ZMod L} (hab : a ≠ b) (z y : Site3D S) :
    squareAt b y ∉ linkStaplePlaquettes Λ (bond a z) := by
  rw [mem_linkStaplePlaquettes_iff]
  simp only [plaqBoundary, squareAt, bond, shiftSite4D_cons_succ, Finset.mem_insert,
    Finset.mem_singleton]
  rintro (h|h|h|h) <;> exact hab (congrArg (fun u : Link4D Λ ↦ u.1 0) h)

theorem sum_pair (a : ZMod L) (e : Link4D Λ) (p : Site3D S → ℝ) (t θ : ℝ) :
    av t Λ (fun U ↦ probe p (sliceAt a U) * test t θ e U) =
      ∑ z, p z * av t Λ (fun U ↦ face (squareAt a z) U * test t θ e U) := by
  simp_rw [probe, cap_eq, Finset.sum_mul, mul_assoc]
  rw [av_sum t (fun z U ↦ p z * (face (squareAt a z) U * test t θ e U))
    (fun z ↦ continuous_const.mul ((face_ct _).mul (cq _ _ _)))]
  simp_rw [av_mul]

/-- The entire signed contact vanishes if the second observable only
reads a distinct time slice, independent of the separation. -/
theorem blind {a b : ZMod L} (hab : a ≠ b) (z : Site3D S) (p : Site3D S → ℝ) (t θ : ℝ) :
    av t Λ (fun U ↦ probe p (sliceAt b U) * test t θ (bond a z) U) = 0 := by
  rw [sum_pair]
  exact Finset.sum_eq_zero fun y _ ↦ by rw [away _ _ _ _ (misses hab z y), mul_zero]

theorem periodic_cost (hn : ∀ i, 2 ≤ Λ i) (r : Fin 4 → ℕ) (hr : ∀ i, Λ i = 2 * r i)
    {a b : ZMod L} (hab : a ≠ b) {t : ℝ} (ht : largeCoupling t)
    {p : Site3D S → ℝ} (hp : ∀ z, 0 ≤ p z) :
    ∑ z, p z ^ 2 ≤ 27648 * t ^ 2 *
      av t Λ (fun U ↦ (probe p (sliceAt a U) - probe p (sliceAt b U)) ^ 2) := by
  classical
  obtain ⟨θ,hθ⟩ := choose_angle ht.1
  have ht' : 0 ≤ t := zero_le_one.trans ht.1
  have hc : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  let X₀ := fun U : field Λ ↦ probe p (sliceAt a U) - probe p (sliceAt b U)
  have ha : Continuous (fun U : field Λ ↦ probe p (sliceAt a U)) :=
    (probe_ct p).comp (continuous_sliceAt a)
  have hb : Continuous (fun U : field Λ ↦ probe p (sliceAt b U)) :=
    (probe_ct p).comp (continuous_sliceAt b)
  have hx : Continuous X₀ := ha.sub hb
  have hl (i : Site3D S) :
      2 * (1 - Real.cos θ) * p i ≤ av t Λ (fun U ↦ X₀ U * test t θ (bond a i) U) := by
    have hs (j : Site3D S) : 0 ≤ av t Λ (fun U ↦ face (squareAt a j) U *
        test t θ (bond a i) U) := by
      by_cases hh : squareAt a j ∈ linkStaplePlaquettes Λ (bond a i)
      · rw [contact hn _ _ _ _ hh]
        exact mul_nonneg (by positivity) (zero_le_one.trans (face_floor r hr ht _))
      · exact (away _ _ _ _ hh).ge
    unfold X₀
    simp_rw [sub_mul]
    erw [av_sub t (ha.mul (cq t θ (bond a i))) (hb.mul (cq t θ (bond a i)))]
    erw [blind hab i p t θ, sub_zero, sum_pair a (bond a i) p t θ]
    apply le_trans _ (Finset.single_le_sum
      (f := fun j ↦ p j * av t Λ (fun U ↦ face (squareAt a j) U * test t θ (bond a i) U))
      (fun j _ ↦ mul_nonneg (hp j) (hs j)) (Finset.mem_univ i))
    rw [contact hn _ _ _ _ (touches a i), mul_comm _ (p i)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (face_floor r hr ht _)) (hp i)
  have hu : 2 * (1 - Real.cos θ) * ∑ i, p i ^ 2 ≤
      av t Λ (fun U ↦ X₀ U * current t θ (bond a) p U) := by
    rw [against _ _ _ _ hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl i) (hp i)
  have hh := square_test t (2304*t) hx (current_ct t θ (bond a) p)
  have hw := current_bound hn ht' hθ.le (bond_inj a) hp
  have hh' := (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * (2304*t) by positivity)).trans hh
  have he := congrArg (fun u : ℝ ↦ u * ∑ z, p z ^ 2) hθ
  change _ ≤ 27648 * t ^ 2 * av t Λ (fun U ↦ X₀ U ^ 2)
  linarith only [hw, hh', he]

theorem vacuum_cost (hs : ∀ i, 2 ≤ S i) (r : Fin 3 → ℕ) (hr : ∀ i, S i = 2 * r i)
    {t l : ℝ} (ht : largeCoupling t) {v : X → ℝ} (h : Wave t l v)
    {p : Site3D S → ℝ} (hp : ∀ z, 0 ≤ p z) :
    ∑ z, p z ^ 2 ≤ 55296 * t ^ 2 *
      (energy σ (seed v p) - form σ (divided S t l) (seed v p)) := by
  let A := fun q : X × X ↦ (probe p q.1 - probe p q.2) ^ 2
  have ha : Continuous A :=
    (((probe_ct p).comp continuous_fst).sub ((probe_ct p).comp continuous_snd)).pow 2
  have hlim := vacuum_limit 0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 ha
  have hstep (k : ℕ) : ∑ z, p z ^ 2 ≤ 27648 * t ^ 2 * expectation S t 0 (2*k) A := by
    let m := 2*k+0+1+1
    have hn : ∀ i, 2 ≤ cons4 m S i :=
      Fin.cases (by rw [cons4_zero]; unfold m; omega) (fun i ↦ hs i)
    have hd : ∀ i, cons4 m S i = 2 * cons4 (k+1) r i :=
      Fin.cases (by rw [cons4_zero, cons4_zero]; unfold m; omega) (fun i ↦ hr i)
    have hb : (ZMod.finEquiv (2*k+0+1+1)) 0 ≠
        (ZMod.finEquiv (2*k+0+1+1)) (mid 0 (2*k)).succ :=
      fun he ↦ (Fin.succ_ne_zero _) ((ZMod.finEquiv _).injective he.symm)
    exact periodic_cost hn _ hd hb ht hp
  have hh : Tendsto (fun k : ℕ ↦ 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show k ≤ 2*k by omega) tendsto_id
  have hc := ge_of_tendsto ((hlim.comp hh).const_mul (27648*t^2)) (Eventually.of_forall hstep)
  have he := dirichlet h ((probe_ct p).sub (continuous_const (y := mean v p)))
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at he
  change ground σ (divided S t l) v 0 A / 2 =
    energy σ (seed v p) - form σ (divided S t l) (seed v p) at he
  rw [← he]
  linarith only [hc]

theorem necessary_budget (hs : ∀ i, 2 ≤ S i) (r : Fin 3 → ℕ) (hr : ∀ i, S i = 2 * r i)
    {t l : ℝ} (ht : largeCoupling t) {v : X → ℝ} (h : Wave t l v)
    {p : Site3D S → ℝ} (hp : ∀ z, 0 ≤ p z) (he : 0 < energy σ (seed v p))
    {u : ℝ} (hq : 1 - u ≤ quotient σ (divided S t l) (seed v p)) :
    ∑ z, p z ^ 2 ≤ 55296 * t ^ 2 * (u * energy σ (seed v p)) := by
  rw [quotient, le_div_iff₀ he] at hq
  exact (vacuum_cost hs r hr ht h hp).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Slices
end Aperanton.WilsonSquareSignal
