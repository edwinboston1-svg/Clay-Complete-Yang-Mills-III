/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiRungTrajectoryCoMovingLiftAndMartingaleVarianceSum4D
import Aperanton.SameSideWilsonCurvature4D
import Aperanton.CurvatureOfTheSwapDefectThroughThePinnedBlock4D
import Aperanton.TheCubicUpperBoundOnColdCouplingsAndTheWilsonActionJump4D

/-!
# The signed action increment on two and four Wilson arcs

Use the same N layers on both periodic boxes. Each layer counts the
temporal plaquettes once and the spatial plaquettes on either end with
weight one half. Center the arc at its full-box mean. Denote its value
by X and its conditional mean at the two cuts by f. On both boxes two
distinct arcs have cross moment exactly equal to that of their projections.

Write S for the defect slope, Q for the curvature and D for the change of
density on two cuts from the short circle to the long one. Put
Y = E[X² | cuts] + f² and B = f₀ − f₁ + f₂ − f₃ on the long circle.
Then at coupling t > 0

    t² (Q + S² / 2) + overlap = E_full[B²] − 4 E_half[D Y].

The overlap is twice the energy of the difference on the short circle
plus four times the sum of opposite covariances on the long circle.
Each of the latter is nonnegative by reflection. A constant in Y drops
out. Every single-slice energy added at both ends of each arc drops out
of B pointwise, including at the periodic seam.

Apply root 2774 to D + u (Y − z) as a single observable. The square of
its pinned mean is subtracted at every sharpness and depth. The density
term costs at most two after multiplication by A log²(A) at the stated
choice of u. The other terms retain the alternating projection and the
fluctuations of the conditional second moment.

The same comparison at one common intermediate coupling controls the
signed difference of the two mean increments. At the radius in root
2779 its variance floor gives a bound on the fraction left over.
-/

namespace Aperanton.WilsonPinnedArcs
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D
  (pullConfig carried_local continuous_pullConfig slabTwoSliceFn_pullConfig)
open Aperanton.TraceRung (slice4)
open Finset
noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * (2 * N))
local notation "P" => cons4 H M
local notation "Q" => cons4 L M

def arc (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) (U : Link4D (cons4 k M) → G) :=
  (∑ j ∈ range N, lay G R t k M ((↑(i * N) : ZMod k) + ↑j) U) - c

def centre (t : ℝ) := (N : ℝ) * layMean G R t L M

def face (t c : ℝ) := slabTwoSliceFn G χ t (0 : ZMod H) N (arc N t c H 0)

def proj (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) (U : Link4D (cons4 k M) → G) :=
  face N t c (sliceAt ((i * N : ℕ) : ZMod k) U) (sliceAt (((i + 1) * N : ℕ) : ZMod k) U)

/-- The same sum of layers read between two cuts on any longer circle. -/
theorem arc_pull (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) (U : Link4D (cons4 k M) → G) :
    arc N t c H 0 (pullConfig (0 : ZMod H) ((i * N : ℕ) : ZMod k) U) = arc N t c k i U := by
  have hn := NeZero.pos N
  simp only [arc, zero_mul, Nat.cast_zero]
  refine congrArg (· - c) (sum_congr rfl fun j hj ↦ ?_)
  have hj' := mem_range.mp hj
  exact lay_pullConfig G R t (0 : ZMod H) ((i * N : ℕ) : ZMod k) (k := j) (by omega) U

private theorem arc_loc_at (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ)
    (U V : Link4D (cons4 k M) → G)
    (h : ∀ e, slabClosed ((i * N : ℕ) : ZMod k) N e → U e = V e) :
    arc N t c k i U = arc N t c k i V := by
  unfold arc
  refine congrArg (· - c) (sum_congr rfl fun j hj ↦ ?_)
  exact lay_congr_of_slabClosed G R t _ N j (mem_range.mp hj) h

theorem arc_local (t c : ℝ) (U V : Link4D P → G)
    (h : ∀ e, slabClosed (0 : ZMod H) N e → U e = V e) :
    arc N t c H 0 U = arc N t c H 0 V :=
  arc_loc_at N t c H 0 U V (by simpa only [zero_mul, Nat.cast_zero] using h)

private theorem arc_ct (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) :
    Continuous (arc N t c k i) := by
  unfold arc
  exact (continuous_finsetSum _ fun _ _ ↦ continuous_lay G R t _).sub continuous_const

private theorem cont_two_cuts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → Y → ℝ} (hf : Continuous (fun p : Y × Y ↦ f p.1 p.2)) {g h : X → Y}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x ↦ f (g x) (h x) :=
  hf.comp' (hg.prodMk hh)

private theorem proj_ct (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) :
    Continuous (proj N t c k i) := by
  have hf : Continuous (fun p : (Link3D M → G) × (Link3D M → G) ↦ face N t c p.1 p.2) :=
    continuous_slabTwoSliceFn G (continuous_charPlaq G R) t (0 : ZMod H) N (arc_ct N t c H 0)
  unfold proj
  exact cont_two_cuts (f := face N t c) hf
    (continuous_sliceAt (Ms := M) ((i * N : ℕ) : ZMod k))
    (continuous_sliceAt (Ms := M) (((i + 1) * N : ℕ) : ZMod k))

private theorem proj_loc_at (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ)
    (U V : Link4D (cons4 k M) → G)
    (h : ∀ e, slabClosed ((i * N : ℕ) : ZMod k) N e → U e = V e) :
    proj N t c k i U = proj N t c k i V := by
  unfold proj
  refine congrArg₂ (face N t c) ?_ ?_
  · funext e
    exact h _ ((slabClosed_spatial _ _ _ e.1 e.2).mpr ⟨0, by omega, by simp⟩)
  · funext e
    exact h _ ((slabClosed_spatial _ _ _ e.1 e.2).mpr
      ⟨N, by omega, by rw [Nat.succ_mul, Nat.cast_add]⟩)

private theorem project_right (t c : ℝ) (k : ℕ) [NeZero k] (hk : 2 * N ≤ k) (i : ℕ)
    {F : (Link4D (cons4 k M) → G) → ℝ} (hf : Continuous F)
    (h : ∀ U V, (∀ e, ¬ slabInterior ((i * N : ℕ) : ZMod k) N e → U e = V e) → F U = F V) :
    E t (cons4 k M) (fun U ↦ F U * arc N t c k i U) =
      E t (cons4 k M) (fun U ↦ F U * proj N t c k i U) := by
  have hn := NeZero.pos N
  have hcopy : arc N t c k i = fun U ↦
      arc N t c H 0 (pullConfig (0 : ZMod H) ((i * N : ℕ) : ZMod k) U) :=
    funext fun U ↦ (arc_pull N t c k i U).symm
  rw [ymExpect4D_mul_slab_eq G (continuous_charPlaq G R) t ((i * N : ℕ) : ZMod k)
    hn (by omega) hf (arc_ct N t c k i) h (arc_loc_at N t c k i)]
  congr 1
  funext U
  rw [hcopy, slabTwoSliceFn_pullConfig G χ t _ _ hn (by omega) (by omega) (arc_local N t c)]
  simp only [proj, face, Nat.succ_mul, Nat.cast_add]

omit [NeZero N] in
/-- Distinct slabs share a spatial boundary at most. The last right endpoint may wrap. -/
private theorem separate (k : ℕ) [NeZero k] (i j : ℕ) (hi : (i + 1) * N ≤ k)
    (hj : (j + 1) * N ≤ k) (hne : i ≠ j) (e : Link4D (cons4 k M))
    (he : slabClosed ((i * N : ℕ) : ZMod k) N e) :
    ¬ slabInterior ((j * N : ℕ) : ZMod k) N e := by
  rw [Nat.succ_mul] at hi hj
  have hsep : i * N + N ≤ j * N ∨ j * N + N ≤ i * N := by
    rcases lt_or_gt_of_ne hne with h|h
    · left
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    · right
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
  have aux (a b : ℕ) (ha : a ≤ N) (hb : b < N) (hab : a < N ∨ 0 < b)
      (hz : ((i * N : ℕ) : ZMod k) + ↑a = ((j * N : ℕ) : ZMod k) + ↑b) : False := by
    rw [← Nat.cast_add, ← Nat.cast_add] at hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : j * N + b < k)] at hv
    rcases lt_or_eq_of_le (by omega : i * N + a ≤ k) with h|h
    · rw [ZMod.val_natCast_of_lt h] at hv
      omega
    · rw [h, ZMod.natCast_self, ZMod.val_zero] at hv
      omega
  intro h
  rcases he with ⟨he,a,ha,ea⟩|⟨he,a,ha,ea⟩ <;> rcases h with ⟨he',b,hb,eb⟩|⟨he',b,hb,eb⟩
  · exact aux a b ha.le hb (Or.inl ha) (ea.symm.trans eb)
  · exact he' he
  · exact he he'
  · refine aux a (b + 1) (by omega) (by omega) (Or.inr (by omega)) ?_
    rw [← ea, eb]
    push_cast
    ring

/-- Cross moments of distinct arcs are exactly the moments of the two boundary projections. -/
theorem cross (t c : ℝ) (k : ℕ) [NeZero k] (hk : 2 * N ≤ k) (i j : ℕ)
    (hi : (i + 1) * N ≤ k) (hj : (j + 1) * N ≤ k) (hne : i ≠ j) :
    E t (cons4 k M) (fun U ↦ arc N t c k i U * arc N t c k j U) =
      E t (cons4 k M) (fun U ↦ proj N t c k i U * proj N t c k j U) := by
  have h₁ := project_right N t c k hk j (arc_ct N t c k i)
    (fun U V h ↦ arc_loc_at N t c k i U V fun e he ↦
      h e (separate N k i j hi hj hne e he))
  have h₂ := project_right N t c k hk i (proj_ct N t c k j)
    (fun U V h ↦ proj_loc_at N t c k j U V fun e he ↦
      h e (separate N k j i hj hi hne.symm e he))
  refine h₁.trans ?_
  simp only [mul_comm (proj N t c k j _) _] at h₂
  exact h₂

open Aperanton.SiteReflectionSchwarz4D (site_refl_var_nonneg not_isNegHalfLink_of_time)
open Aperanton.SlabPolynomialAlgebra4D (shift0Conf_reflLinkConfig0)
open Aperanton.CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D
  (sq_layMean_le_layPair)

/-- Pair positivity at every strictly positive separation less than a period. -/
private theorem layer_pair_lower (t : ℝ) (ht : 0 ≤ t) (d : ℕ) (hd : 0 < d) (hu : d < L) :
    layMean G R t L M ^ 2 ≤ layPair G R t L M (d : ZMod L) := by
  rcases Nat.even_or_odd d with ⟨k,hk⟩|⟨k,hk⟩
  · have hpos := sq_layMean_le_layPair G R ht (Ms := M) (k-1) (H-k-1) L (by omega)
    rw [show 2 * (k-1) + 2 = d by omega] at hpos
    exact hpos
  have hn : 0 < H := NeZero.pos _
  have hL : Q 0 = 2 * H := rfl
  have hl (U V : Link4D Q → G) (hv : ∀ e : Link4D Q, ¬ isNegHalfLink H e → U e = V e) :
      lay G R t L M (k : ZMod L) U = lay G R t L M (k : ZMod L) V := by
    have hv' (e : Link4D Q) (he : slabClosed (0 : ZMod L) H e) : U e = V e := by
      apply hv
      obtain ⟨j,hj,heq,htl⟩ : ∃ j : ℕ, j ≤ H ∧ linkTime e = (j : ZMod L) ∧
          (e.2 = 0 → j < H) := by
        rcases he with ⟨_,j,hj,heq⟩|⟨hs,j,hj,heq⟩
        · exact ⟨j,hj.le,by simpa only [zero_add] using heq,fun _ ↦ hj⟩
        · exact ⟨j,by omega,by simpa only [zero_add] using heq,fun h ↦ (hs h).elim⟩
      apply not_isNegHalfLink_of_time hL hn (m := (j : ℤ)) (by omega) (by omega)
      · rw [Int.cast_natCast]
        exact heq
      · intro h
        exact_mod_cast htl h
    simpa only [zero_add] using lay_congr_of_slabClosed G R t (0 : ZMod L) H k (by omega) hv'
  have hmirror (U : Link4D Q → G) :
      lay G R t L M (k : ZMod L) (reflLinkConfig0 U) =
        lay G R t L M (-1 + -(k : ZMod L)) U := by
    have he := lay_shift0Conf G R t (k : ℤ) (0 : ZMod L) (reflLinkConfig0 U)
    rw [zero_add,Int.cast_natCast,shift0Conf_reflLinkConfig0,lay_reflLinkConfig0,
      lay_shift0Conf,Int.cast_neg,Int.cast_natCast] at he
    exact he.symm
  have hp := site_refl_var_nonneg hL hn (continuous_charPlaq G R)
    (charPlaq_conj G R) (charPlaq_inv G R) t (continuous_lay G R t (k : ZMod L)) hl
  have hg : (k : ZMod L) - (-1 + -(k : ZMod L)) = (d : ZMod L) := by
    rw [hk]
    push_cast
    ring
  simp_rw [hmirror] at hp
  rw [expect_lay_mul_lay,expect_lay,hg] at hp
  exact sub_nonneg.mp hp

private theorem layer_centered (t : ℝ) (ht : 0 ≤ t) (x y : ZMod L)
    (d : ℕ) (hd : 0 < d) (hu : d < L) (he : y - x = (d : ZMod L)) :
    0 ≤ E t Q (fun U ↦ (lay G R t L M x U - layMean G R t L M) *
      (lay G R t L M y U - layMean G R t L M)) := by
  let a := layMean G R t L M
  have hs := continuous_charPlaq G R
  have hx := continuous_lay G R t (Ms := M) x
  have hy := continuous_lay G R t (Ms := M) y
  have hxy : Continuous (fun U : Link4D Q → G ↦ lay G R t L M x U * lay G R t L M y U) :=
    hx.mul hy
  have hone : Continuous (fun _ : Link4D Q → G ↦ (1 : ℝ)) := continuous_const
  have key (u v : ℝ) : (u - a) * (v - a) =
      1 * (u * v) + (-a) * u + (-a) * v + a ^ 2 * 1 := by ring
  change 0 ≤ E t Q (fun U ↦ (lay G R t L M x U - a) * (lay G R t L M y U - a))
  simp_rw [key]
  rw [Aperanton.OneStep4D.expect_lin4 hs t hxy hx hy hone, ymExpect4D_const G hs t Q,
    expect_lay_mul_lay, he, expect_lay, expect_lay]
  unfold a
  linarith only [layer_pair_lower N t ht d hd hu]

/-- Opposite N-step arcs of the long circle have nonnegative covariance. -/
theorem opposite (t : ℝ) (ht : 0 ≤ t) (hN : 2 ≤ N) (i : ℕ) :
    0 ≤ E t Q (fun U ↦ arc N t (centre N t) L i U * arc N t (centre N t) L (i+2) U) := by
  let p (a j : ℕ) := (↑(a*N) : ZMod L) + ↑j
  let f (a j : ℕ) (U : Link4D Q → G) := lay G R t L M (p a j) U - layMean G R t L M
  have cf (a j : ℕ) : Continuous (f a j) :=
    (continuous_lay G R t (p a j)).sub continuous_const
  have eq (a : ℕ) (U : Link4D Q → G) :
      arc N t (centre N t) L a U = ∑ j ∈ range N, f a j U := by
    simp only [f, p, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, arc, centre]
  have hs := continuous_charPlaq G R
  simp_rw [eq, sum_mul_sum]
  rw [Aperanton.Peristrophe.ymExpect4D_sum hs t (range N)
    (fun j U ↦ ∑ k ∈ range N, f i j U * f (i+2) k U)
    (fun j _ ↦ continuous_finsetSum _ fun k _ ↦ (cf i j).mul (cf (i+2) k))]
  refine sum_nonneg fun j hj ↦ ?_
  rw [Aperanton.Peristrophe.ymExpect4D_sum hs t (range N)
    (fun k U ↦ f i j U * f (i+2) k U) (fun k _ ↦ (cf i j).mul (cf (i+2) k))]
  refine sum_nonneg fun k hk ↦ ?_
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  refine layer_centered N t ht (p i j) (p (i+2) k) (H+k-j) (by omega) (by omega) ?_
  unfold p
  rw [Nat.cast_sub (by omega : j ≤ H+k)]
  push_cast
  ring

open Aperanton.Klitys (plaqSum continuous_plaqSum)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
  (ymExpect4D_plaqSum_congr_box)

private lemma slope_means (t : ℝ) :
    slope N t = 2 * E t P (plaqSum χ) - E t Q (plaqSum χ) := by
  change Klitys.defectSlope χ t H = _
  rw [Klitys.defectSlope, Klitys.meanActionHalf_of_pos χ t (NeZero.pos H),
    Klitys.meanActionFull_of_pos χ t (NeZero.pos H),
    ymExpect4D_plaqSum_congr_box (CentreFluxSlab4D.boxHalf4D_two_mul_eq_cons4 N) χ t,
    ymExpect4D_plaqSum_congr_box
      (StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D.boxFull4D_two_mul_eq_cons4 N)
      χ t]

private lemma affine_mean (t b : ℝ) (B : Fin 4 → ℕ) [∀ μ, NeZero (B μ)] :
    E t B (fun U ↦ t * plaqSum χ U + b) = t * E t B (plaqSum χ) + b := by
  have hs := continuous_charPlaq G R
  have hc : Continuous (fun U : Link4D B → G ↦ t * plaqSum χ U) :=
    continuous_const.mul (continuous_plaqSum hs)
  rw [ymExpect4D_add G hs t B hc (continuous_const (y := b)),
    ymExpect4D_const_mul, ymExpect4D_const G hs t B b]

private lemma centre_total (t : ℝ) :
    4 * centre N t = t * E t Q (plaqSum χ) + t * ((2 : ℝ) + 1) *
      (Fintype.card (Plaquette4D Q) : ℝ) := by
  have hs := continuous_charPlaq G R
  have hm : E t Q (fun U ↦ ∑ i : ZMod L, lay G R t L M i U) =
      (L : ℝ) * layMean G R t L M := by
    rw [Peristrophe.ymExpect4D_sum hs t univ (fun i ↦ lay G R t L M i)
      (fun i _ ↦ continuous_lay G R t i)]
    simp only [expect_lay G R t, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  simp only [sum_lay G R t, sum_plaqW G R t, affine_mean] at hm
  push_cast at hm
  unfold centre
  rw [hm]
  ring

private lemma arcs_energy (t c : ℝ) (k : ℕ) [NeZero k] (n : ℕ) (hk : k = n * N) :
    E t (cons4 k M) (fun U ↦ (∑ i ∈ range n, arc N t c k i U) ^ 2) =
      t ^ 2 * Klitys.actionVariance χ t (cons4 k M) +
      (t * E t (cons4 k M) (plaqSum χ) +
        (t * ((2 : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 k M)) : ℝ) - n * c)) ^ 2 := by
  let b := t * ((2 : ℝ) + 1) * (Fintype.card (Plaquette4D (cons4 k M)) : ℝ) - n * c
  have ha (U : Link4D (cons4 k M) → G) :
      ∑ i ∈ range n, arc N t c k i U = t * plaqSum χ U + b := by
    let f : ℕ → ℝ := fun j ↦ lay G R t k M (j : ZMod k) U
    have hblocks (m : ℕ) : ∑ i ∈ range m, arc N t c k i U =
        (∑ j ∈ range (m * N), f j) - m * c := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add, Nat.cast_succ]
        simp only [f, arc, Nat.cast_add]
        ring
    rw [hblocks, ← hk]
    have hz := sum_zmod_eq_sum_range k (fun i ↦ lay G R t k M i U)
    rw [sum_lay G R t U, sum_plaqW G R t U] at hz
    unfold f b
    rw [← hz]
    push_cast
    ring
  simp only [ha]
  have hs := continuous_charPlaq G R
  have hv := expect_affine_sq_sub G hs t (cons4 k M) (continuous_plaqSum hs) t b
  rw [affine_mean] at hv
  exact sub_eq_iff_eq_add.mp hv

theorem half_energy (t : ℝ) :
    E t P (fun U ↦ (arc N t (centre N t) H 0 U + arc N t (centre N t) H 1 U) ^ 2) =
      t ^ 2 * Klitys.actionVariance χ t P + (t * slope N t / 2) ^ 2 := by
  have h := arcs_energy N t (centre N t) H 2 rfl
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  rw [h, slope_means]
  congr 2
  have hc := centre_total N t
  rw [HilbertSchmidtThermalShift4D.card_plaquette_time_mul 2 H M] at hc
  push_cast at hc ⊢
  linear_combination -hc / 2

theorem full_energy (t : ℝ) :
    E t Q (fun U ↦ (arc N t (centre N t) L 0 U + arc N t (centre N t) L 1 U +
      arc N t (centre N t) L 2 U + arc N t (centre N t) L 3 U) ^ 2) =
      t ^ 2 * Klitys.actionVariance χ t Q := by
  have h := arcs_energy N t (centre N t) L 4 (by omega)
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  rw [h]
  push_cast
  rw [← add_sub_assoc, ← centre_total, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (contrast contrast_mean contrast_cont contrast_integral contrast_bound cuts
    axisLoss axisLoss_nonneg)
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
  (pairAt ymExpect4D_slab_eq_pairAt)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift signed_variance derivative)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.CurvatureOfTheSwapDefectThroughThePinnedBlock4D (cov_through_ladder)
open Aperanton.TraceRung (kernel_box_facts)
open Aperanton.WilsonBoundaryHeat (jump reach)
open Aperanton.WilsonEndDisc (height)
open Aperanton.WilsonInterior (loss)
open Aperanton.WilsonSmallSlope (factor)
open SwapDefectSpine

local notation "Ω" k:max => (Link4D (cons4 k M) → G)
local notation "Ξ" => (Link3D M → G)
local notation "A" => swapDefect4D G χ
local notation "W" => su2GaugeCarrier

private def read (t : ℝ) (k : ℕ) [NeZero k] : C(Ω k, ℝ) →ₗ[ℝ] ℝ where
  toFun f := E t (cons4 k M) f
  map_add' f g := ymExpect4D_add G (continuous_charPlaq G R) t _ f.continuous g.continuous
  map_smul' x f := ymExpect4D_const_mul G χ t _ x f

private def raw (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) : C(Ω k, ℝ) :=
  ⟨arc N t c k i, arc_ct N t c k i⟩

private def edge (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) : C(Ω k, ℝ) :=
  ⟨proj N t c k i, proj_ct N t c k i⟩

private def localTerm (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) :=
  raw N t c k i ^ 2 + edge N t c k i ^ 2

set_option maxHeartbeats 2500000 in
-- Compare the two time shifts of the layer sum and the pinned reading together.
private theorem translate (t c : ℝ) (k : ℕ) [NeZero k] (i : ℕ) :
    read N t k (localTerm N t c k i) = read N t k (localTerm N t c k 0) := by
  let x := fun (j : ℕ) (U : Ω k) ↦ arc N t c k j U ^ 2 + proj N t c k j U ^ 2
  change E t (cons4 k M) (x i) = E t (cons4 k M) (x 0)
  rw [← ymExpect4D_shift0Conf G χ t (cons4 k M) (↑(i * N) : ℤ) (x 0)]
  refine congrArg (E t (cons4 k M)) ?_
  funext U
  have he : arc N t c k 0 (shift0Conf (↑(i * N) : ℤ) U) = arc N t c k i U := by
    unfold arc
    refine congrArg (· - c) ?_
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [lay_shift0Conf, zero_mul, Nat.cast_zero, add_zero, Int.cast_natCast, add_comm]
  have hf : proj N t c k 0 (shift0Conf (↑(i * N) : ℤ) U) = proj N t c k i U := by
    simp only [proj,sliceAt_shift0Conf,zero_mul,Nat.cast_zero,zero_add,one_mul,
      Int.cast_natCast,add_mul,Nat.cast_add,add_comm (N : ZMod k)]
  unfold x
  rw [he,hf]

/-- The conditional second moment plus the square of the conditional mean,
both at the same two boundary slices of one slab. -/
def contact (t c : ℝ) (x y : Ξ) :=
  slabTwoSliceFn G χ t (0 : ZMod H) N (fun U ↦ arc N t c H 0 U ^ 2) x y +
    face N t c x y ^ 2

private theorem contact_cont (t c : ℝ) : Continuous (Function.uncurry (contact N t c)) :=
  (continuous_slabTwoSliceFn G (continuous_charPlaq G R) t (0 : ZMod H) N
    ((arc_ct N t c H 0).pow 2)).add
    ((continuous_slabTwoSliceFn G (continuous_charPlaq G R) t (0 : ZMod H) N
      (arc_ct N t c H 0)).pow 2)

set_option maxHeartbeats 900000 in
-- Carry both the square and its two-slice conditional expectation across box sizes.
private theorem local_at_cuts (t c : ℝ) (k : ℕ) [NeZero k] (hk : 2 * N ≤ k) :
    read N t k (localTerm N t c k 0) =
      E t (cons4 k M) (fun U ↦ Function.uncurry (contact N t c) (cuts M (N - 1) k U)) := by
  have hn := NeZero.pos N
  have hm : N - 1 + 1 = N := by omega
  have hc := continuous_charPlaq G R
  let f := fun U : Ω H ↦ arc N t c H 0 U ^ 2
  have hf : Continuous f := (arc_ct N t c H 0).pow 2
  have hloc (U V : Ω H)
      (h : ∀ e, slabClosed (0 : ZMod H) (N - 1+1) e → U e = V e) : f U = f V := by
    rw [hm] at h
    exact congrArg (· ^ 2) (arc_local N t c U V h)
  let p : Ω k → Ω H := pullConfig (0 : ZMod H) (0 : ZMod k)
  have hh : (fun U ↦ f (p U)) = fun U : Ω k ↦ arc N t c k 0 U ^ 2 := by
    funext U
    have h := arc_pull N t c k 0 U
    rw [zero_mul,Nat.cast_zero] at h
    exact congrArg (· ^ 2) h
  have hp : Continuous (fun U ↦ f (p U)) := hf.comp (continuous_pullConfig _ _)
  have he := ymExpect4D_slab_eq_pairAt G hc t (0 : ZMod k) (n:=N - 1) (by omega)
    hp (carried_local _ (by omega) hloc)
  have hφ : slabTwoSliceFn G χ t (0 : ZMod k) (N - 1+1) (fun U ↦ f (p U)) =
      slabTwoSliceFn G χ t (0 : ZMod H) (N - 1+1) f := by
    funext x y
    exact slabTwoSliceFn_pullConfig G χ t _ _ (by omega) (by omega) (by omega) hloc x y
  rw [hφ,hh] at he
  let g := fun U : Ω k ↦ proj N t c k 0 U ^ 2
  have hg : Continuous g := (proj_ct N t c k 0).pow 2
  have hd := ymExpect4D_add G hc t (cons4 k M)
    (F := pairAt (slabTwoSliceFn G χ t (0 : ZMod H) (N - 1+1) f) (N - 1) (0 : ZMod k))
    (Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D.continuous_pairAt
      (continuous_slabTwoSliceFn G hc t (0 : ZMod H) (N - 1+1) hf) _ _) hg
  unfold localTerm
  rw [map_add]
  change E t (cons4 k M) (fun U ↦ arc N t c k 0 U ^ 2) + E t (cons4 k M) g = _
  rw [he,← hd]
  congr 1
  funext U
  simp only [Function.uncurry,contact,cuts,pairAt,f,g,proj,hm,zero_mul,Nat.cast_zero,
    zero_add,one_mul]

section Polarization

variable {B : Type*} [CommRing B] [Algebra ℝ B] (f : B →ₗ[ℝ] ℝ)

private theorem two (x y u v : B) (h : f (x * y) = f (u * v)) :
    f ((x + y) ^ 2) = f (x ^ 2 + u ^ 2) + f (y ^ 2 + v ^ 2) - f ((u - v) ^ 2) := by
  have e : (x + y) ^ 2 =
      (x ^ 2 + u ^ 2) + (y ^ 2 + v ^ 2) - (u - v) ^ 2 +
        ((x * y - u * v) + (x * y - u * v)) := by ring
  rw [e]
  simp only [map_add,map_sub,h,sub_self,add_zero]

private theorem four (x y z w u v p q : B)
    (h₁ : f (x * y) = f (u * v)) (h₂ : f (x * z) = f (u * p))
    (h₃ : f (x * w) = f (u * q)) (h₄ : f (y * z) = f (v * p))
    (h₅ : f (y * w) = f (v * q)) (h₆ : f (z * w) = f (p * q)) :
    f ((x + y + z + w) ^ 2) =
      f (x ^ 2 + u ^ 2) + f (y ^ 2 + v ^ 2) + f (z ^ 2 + p ^ 2) + f (w ^ 2 + q ^ 2) +
        4 * (f (x * z) + f (y * w)) - f ((u - v + p - q) ^ 2) := by
  let d := x*y - u*v + (x*z - u*p) + (x*w - u*q) +
    (y*z - v*p) + (y*w - v*q) + (z*w - p*q)
  have hd : f d = 0 := by
    simp only [d,map_add,map_sub,h₁,h₂,h₃,h₄,h₅,h₆,sub_self,zero_add]
  let b := u*p + v*q
  have hb : f b = f (x * z) + f (y * w) := by rw [h₂,h₅,← map_add]
  have e : (x+y+z+w)^2 = (x^2+u^2)+(y^2+v^2)+(z^2+p^2)+(w^2+q^2) +
      (b+b+(b+b)) - (u-v+p-q)^2 + (d+d) := by unfold b d; ring
  rw [e]
  simp only [map_add,map_sub,hd,hb]
  ring

end Polarization

/-- The signed change of density on the two slices. -/
def delta (t : ℝ) := contrast W t M (N - 1) H

/-- The conditional second order term on the short circle. -/
def response (t : ℝ) (U : Ω H) :=
  Function.uncurry (contact N t (centre N t)) (cuts M (N - 1) H U)

private theorem response_cont (t : ℝ) : Continuous (response N t) := by
  have hc : Continuous (fun U : Ω H ↦ cuts M (N - 1) H U) :=
    (continuous_sliceAt 0).prodMk (continuous_sliceAt _)
  exact (contact_cont N t (centre N t)).comp hc

private theorem delta_cont (t : ℝ) : Continuous (delta N t) := contrast_cont W t M (N - 1) H

/-- Only the centered part of the pinned response is seen by the seam. -/
theorem delta_mean (t : ℝ) : E t P (delta N t) = 0 :=
  contrast_mean W t M (N - 1) H (by have := NeZero.pos N; omega)

def seam (t : ℝ) := E t P (fun U ↦ delta N t U * response N t U)

private theorem seam_eq (t : ℝ) :
    seam N t = read N t L (localTerm N t (centre N t) L 0) -
      read N t H (localTerm N t (centre N t) H 0) := by
  rw [local_at_cuts N _ _ L (by omega),local_at_cuts N _ _ H le_rfl]
  exact contrast_integral W t M (N - 1) H (by have := NeZero.pos N; omega)
    (F := Function.uncurry (contact N t (centre N t))) (contact_cont N t (centre N t))

/-- A single oscillation around the four cuts. -/
def cycle (t : ℝ) (U : Ω L) :=
  proj N t (centre N t) L 0 U - proj N t (centre N t) L 1 U +
    proj N t (centre N t) L 2 U - proj N t (centre N t) L 3 U

/-- Remove an arbitrary single-slice energy at both ends of each arc. -/
def remainder (t : ℝ) (h : Ξ → ℝ) (i : ℕ) (U : Ω L) :=
  proj N t (centre N t) L i U - h (sliceAt ((i * N : ℕ) : ZMod L) U) -
    h (sliceAt (((i + 1) * N : ℕ) : ZMod L) U)

/-- Every additive endpoint contribution cancels before squaring, pointwise. -/
theorem cycle_eq (t : ℝ) (h : Ξ → ℝ) (U : Ω L) :
    cycle N t U = remainder N t h 0 U - remainder N t h 1 U +
      remainder N t h 2 U - remainder N t h 3 U := by
  have hz : (((3 + 1) * N : ℕ) : ZMod L) = ((0 * N : ℕ) : ZMod L) := by
    rw [show (3 + 1) * N = L by omega,ZMod.natCast_self,zero_mul,Nat.cast_zero]
  unfold cycle remainder
  rw [hz]
  ring

def oppositePair (t : ℝ) (i : ℕ) :=
  E t Q (fun U ↦ arc N t (centre N t) L i U * arc N t (centre N t) L (i + 2) U)

/-- The two terms subtracted from the four-cut square. -/
def overlap (t : ℝ) :=
  2 * E t P (fun U ↦ (proj N t (centre N t) H 0 U - proj N t (centre N t) H 1 U) ^ 2) +
    4 * (oppositePair N t 0 + oppositePair N t 1)

theorem overlap_nonneg (hN : 2 ≤ N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ overlap N t := by
  unfold overlap
  exact add_nonneg
    (mul_nonneg two_pos.le (ymExpect4D_nonneg G (continuous_charPlaq G R) t P
      (fun U ↦ sq_nonneg _)))
    (mul_nonneg (by norm_num) (add_nonneg (opposite N t ht hN 0) (opposite N t ht hN 1)))

private theorem cx (t : ℝ) (k : ℕ) [NeZero k] (hk : 2 * N ≤ k)
    (i j : ℕ) (hi : (i + 1) * N ≤ k) (hj : (j + 1) * N ≤ k) (hne : i ≠ j) :
    read N t k (raw N t (centre N t) k i * raw N t (centre N t) k j) =
      read N t k (edge N t (centre N t) k i * edge N t (centre N t) k j) :=
  cross N t (centre N t) k hk i j hi hj hne

private theorem short_energy (t : ℝ) :
    t ^ 2 * Klitys.actionVariance χ t P + (t * slope N t / 2) ^ 2 =
      2 * read N t H (localTerm N t (centre N t) H 0) -
        E t P (fun U ↦ (proj N t (centre N t) H 0 U - proj N t (centre N t) H 1 U) ^ 2) := by
  have e := two (read N t H) _ _ _ _ (cx N t H le_rfl 0 1 (by omega) (by omega) (by decide))
  have hd := translate N t (centre N t) H 1
  rw [← half_energy]
  conv_rhs => lhs; rw [two_mul]; rhs; rw [← hd]
  exact e

private theorem long_energy (t : ℝ) :
    t ^ 2 * Klitys.actionVariance χ t Q =
      4 * read N t L (localTerm N t (centre N t) L 0) +
        4 * (oppositePair N t 0 + oppositePair N t 1) -
        E t Q (fun U ↦ cycle N t U ^ 2) := by
  have e := four (read N t L) _ _ _ _ _ _ _ _
    (cx N t L (by omega) 0 1 (by omega) (by omega) (by decide))
    (cx N t L (by omega) 0 2 (by omega) (by omega) (by decide))
    (cx N t L (by omega) 0 3 (by omega) (by omega) (by decide))
    (cx N t L (by omega) 1 2 (by omega) (by omega) (by decide))
    (cx N t L (by omega) 1 3 (by omega) (by omega) (by decide))
    (cx N t L (by omega) 2 3 (by omega) (by omega) (by decide))
  let d := fun i ↦ read N t L (localTerm N t (centre N t) L i)
  have hd : 4 * d 0 = d 0 + d 1 + d 2 + d 3 := by
    have h (i : ℕ) : d i = d 0 := translate N t (centre N t) L i
    rw [h 1,h 2,h 3]
    ring
  rw [← full_energy]
  change _ = 4 * d 0 + _ - _
  rw [hd]
  exact e

/-- Exact signed curvature on the interacting periodic boxes. The only
unprojected products remaining on the full box enter with a negative sign. -/
theorem signed_identity {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) + overlap N t =
      E t Q (fun U ↦ cycle N t U ^ 2) - 4 * seam N t := by
  have he : weightedShift N t =
      2 * Klitys.actionVariance χ t P - Klitys.actionVariance χ t Q := by
    rw [signed_variance]
    exact defectCurvature_eq_two_mul_actionVariance_sub G R ht N
  rw [he,seam_eq]
  unfold overlap
  linarith only [short_energy N t,long_energy N t]

open MeasureTheory
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.MultiRungTrajectoryCoMovingLiftAndMartingaleVarianceSum4D
open Aperanton.FourPointCumulantThroughALadderOfRungs4D
open Aperanton.ThirdCumulantThroughALadderOfRungs4D

section Coarse

variable (a : ℕ → ℝ) (t : ℝ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] (r : ℕ)

private theorem pinned_subtraction {f : (Link4D (scaleBox4D r B) → G) → ℝ}
    (hf : Continuous f) :
    ladderMean G χ a t B r (fun V ↦ (pinnedBlock χ a t B r f V) ^ 2) ≤
      E t (scaleBox4D r B) (fun U ↦ f U ^ 2) := by
  have hc := continuous_charPlaq G R
  have hv (V : Link4D B → G) : 0 ≤ condCov χ a t B r f f V := by
    let g := fun ω : TrajLink4D B r → G ↦ f (trajTopConfig V ω)
    have hg : Continuous g := hf.comp (continuous_trajTopConfig G V)
    have h : 0 ≤ trajVar G χ a t B r V g :=
      iterTrajExpect_nonneg_of_nonneg hc a t B r V (fun ω ↦ sq_nonneg _)
    rw [trajVar_eq_sq_sub_sq hc a t B r V hg] at h
    simp only [pow_two] at h
    exact h
  have hV : 0 ≤ ladderMean G χ a t B r (condCov χ a t B r f f) := by
    unfold ladderMean Aperanton.Measure.gibbs
    exact div_nonneg (integral_nonneg fun V ↦
      mul_nonneg (iterStapledBoltzmann4D_pos' G hc a t B r V).le (hv V))
      (integral_nonneg fun V ↦ (iterStapledBoltzmann4D_pos' G hc a t B r V).le)
  have he := cov_through_ladder hc a t B r hf hf
  rw [ymExpect4D_eq_ladderMean_pinnedBlock hc a t B r hf] at he
  unfold ladderCov at he
  simp only [pow_two]
  linarith only [he,hV]

/-- Pull a test to the top box of a ladder with the indicated shape. -/
def onTop {D : Fin 4 → ℕ} (e : scaleBox4D r B = D) (f : (Link4D D → G) → ℝ) :
    (Link4D (scaleBox4D r B) → G) → ℝ := e.symm ▸ f

/-- The energy of the conditional mean after fixing the bottom field. -/
def captured {D : Fin 4 → ℕ} (e : scaleBox4D r B = D) (f : (Link4D D → G) → ℝ) :=
  ladderMean G χ a t B r (fun V ↦ (pinnedBlock χ a t B r (onTop B r e f) V) ^ 2)

private theorem captured_le {D : Fin 4 → ℕ} [∀ i, NeZero (D i)]
    (e : scaleBox4D r B = D) {f : (Link4D D → G) → ℝ} (hf : Continuous f) :
    captured a t B r e f ≤ E t D (fun U ↦ f U ^ 2) := by
  subst D
  exact pinned_subtraction a t B r hf

end Coarse

/-- The seam and the centered conditional second moment share one pin. -/
def joint (t z u : ℝ) (U : Ω H) := delta N t U + u * (response N t U - z)

def width (t z : ℝ) := E t P (fun U ↦ (response N t U - z) ^ 2)

private theorem joint_second (t z u : ℝ) :
    E t P (fun U ↦ joint N t z u U ^ 2) =
      E t P (fun U ↦ delta N t U ^ 2) + 2 * u * seam N t + u ^ 2 * width N t z := by
  have hc := continuous_charPlaq G R
  let d := delta N t
  let y := fun U ↦ response N t U - z
  have hd : Continuous d := delta_cont N t
  have hy : Continuous y := (response_cont N t).sub continuous_const
  have hp : E t P (fun U ↦ d U * y U) = seam N t := by
    unfold y
    simp_rw [mul_sub,mul_comm (d _) z]
    rw [ymExpect4D_sub G hc t P (F := fun U ↦ d U * response N t U) (F' := fun U ↦ z * d U)
      (hd.mul (response_cont N t)) (continuous_const.mul hd),
      ymExpect4D_const_mul]
    change _ - _ * E t P (delta N t) = _
    rw [delta_mean,mul_zero,sub_zero]
    rfl
  have he : (fun U ↦ joint N t z u U ^ 2) =
      fun U ↦ d U ^ 2 + 2 * u * (d U * y U) + u ^ 2 * y U ^ 2 := by
    funext U
    unfold joint d y
    ring
  have h₁ : Continuous fun U ↦ 2 * u * (d U * y U) := continuous_const.mul (hd.mul hy)
  have h₂ : Continuous fun U ↦ u ^ 2 * y U ^ 2 := continuous_const.mul (hy.pow 2)
  rw [he,ymExpect4D_add G hc t P (F := fun U ↦ d U ^ 2 + 2 * u * (d U * y U))
      ((hd.pow 2).add h₁) h₂,
    ymExpect4D_add G hc t P (F := fun U ↦ d U ^ 2) (hd.pow 2) h₁,ymExpect4D_const_mul,
    ymExpect4D_const_mul, hp]
  rfl

private theorem seam_second {t : ℝ} (ht : 0 ≤ t) :
    E t P (fun U ↦ delta N t U ^ 2) ≤ Real.exp (A t H / 2) - 1 := by
  refine (contrast_bound W t M (N - 1) H (by have := NeZero.pos N; omega)).trans
    (sub_le_sub ?_ le_rfl)
  apply Real.exp_le_exp.mpr
  rw [(kernel_box_facts G R ht N).1]
  change (axisLoss W t M H - axisLoss W t M L) / 2 ≤ axisLoss W t M H / 2
  linarith only [axisLoss_nonneg W t M (H-1) L (by have := NeZero.pos N; omega)]

section Signed

variable (aSeq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)]
  {r : ℕ}

/-- A trial coefficient shared by the contact and the projected seam. The
energy of their joint pinned mean is a subtraction at every depth and
every sharpness. -/
theorem signed_pinned (e : scaleBox4D r B = P) {t : ℝ} (ht : 0 < t) (z u : ℝ) :
    u * (t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) + overlap N t) +
        2 * captured aSeq t B r e (joint N t z u) ≤
      u * E t Q (fun U ↦ cycle N t U ^ 2) +
        2 * (Real.exp (A t H / 2) - 1 + u ^ 2 * width N t z) := by
  have hj : Continuous (joint N t z u) := by
    unfold joint
    exact (delta_cont N t).add (continuous_const.mul ((response_cont N t).sub continuous_const))
  have h : captured aSeq t B r e (joint N t z u) ≤ E t P (fun U ↦ joint N t z u U ^ 2) :=
    captured_le aSeq t B r (D := P) e (f := joint N t z u) hj
  rw [joint_second] at h
  rw [signed_identity N ht]
  linarith only [h, seam_second N ht.le]

/-- At the trial coefficient a² log²(a)/t², the contribution of the
change of density alone is at most two in the requested units. -/
theorem signed_weighted (e : scaleBox4D r B = P) {t b : ℝ} (ht : 0 < t) (he : A t H = b)
    (hb : 0 < b) (hb' : b ≤ 1 / 80) (z : ℝ) :
    let u := factor b * b / t ^ 2
    factor b * (weightedShift N t + slope N t ^ 2 / 2 + overlap N t / t ^ 2) +
        2 * captured aSeq t B r e (joint N t z u) / b ≤
      2 + (u * E t Q (fun U ↦ cycle N t U ^ 2) + 2 * u ^ 2 * width N t z) / b := by
  intro u
  have hex : Real.exp (b / 2) - 1 ≤ b := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(b / 2)))
      (Real.exp_pos (b / 2)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hm
    have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ 1 + b by linarith)
    have hn := mul_le_mul_of_nonneg_left (show 0 ≤ b - b ^ 2 by nlinarith) (Real.exp_pos (b / 2)).le
    linarith only [h,hn]
  have h := signed_pinned N aSeq (B := B) (r := r) e ht z u
  rw [he] at h
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add,mul_div_cancel₀ _ hb.ne',mul_add b 2,mul_div_cancel₀ _ hb.ne']
  have hid : b * (factor b * (weightedShift N t + slope N t ^ 2 / 2 + overlap N t / t ^ 2)) =
      u * (t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) + overlap N t) := by
    unfold u
    field_simp
  rw [hid]
  linarith only [h,hex]

end Signed

/-- Increment of the full periodic mean over the same coupling interval
as the half-box increment of root 2778. -/
def fullJump (b s : ℝ) :=
  Klitys.meanActionFull χ (b + s) H - Klitys.meanActionFull χ (b - s) H

def signedJump (b s : ℝ) := 2 * jump N b s - fullJump N b s

theorem jump_eq (b s : ℝ) :
    signedJump N b s = slope N (b+s) - slope N (b-s) := by
  change 2 * jump N b s - fullJump N b s =
    Klitys.defectSlope χ (b+s) H - Klitys.defectSlope χ (b-s) H
  unfold Klitys.defectSlope jump fullJump
  rw [Klitys.meanActionHalf_of_pos χ (b+s) (NeZero.pos H),
    Klitys.meanActionHalf_of_pos χ (b-s) (NeZero.pos H)]
  rw [show su2GaugeCarrier.wilsonPlaq = χ from rfl]
  ring

/-- Both action increments are differentiated at one common coupling.
The same point works for every coarsening, pin, center and trial coefficient. -/
theorem jump_control {b s : ℝ} (hs : 0 < s) (hsb : s < b) :
    ∃ t ∈ Set.Ioo (b - s) (b + s),
      signedJump N b s = 2 * s * weightedShift N t ∧
      ∀ (aSeq : ℕ → ℝ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] (r : ℕ)
        (e : scaleBox4D r B = P) (z u : ℝ),
      u * (t ^ 2 * (signedJump N b s + s * slope N t ^ 2) + 2 * s * overlap N t) +
          4 * s * captured aSeq t B r e (joint N t z u) ≤
        2 * s * (u * E t Q (fun U ↦ cycle N t U ^ 2) +
          2 * (Real.exp (A t H / 2) - 1 + u ^ 2 * width N t z)) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (slope N) (weightedShift N)
    (show b - s < b + s by linarith)
    (fun x _ ↦ (derivative N x).continuousAt.continuousWithinAt) (fun x _ ↦ derivative N x)
  rw [eq_div_iff (by linarith : b + s - (b - s) ≠ 0)] at he
  have hh : signedJump N b s = 2 * s * weightedShift N t := by
    rw [jump_eq]
    linarith only [he]
  refine ⟨t,ht,hh,?_⟩
  intro aSeq B _ r e z u
  rw [hh]
  have hp : 0 < t := by linarith only [hsb,ht.1]
  have h := signed_pinned N aSeq (B := B) (r := r) e hp z u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * s))
  exact le_of_eq (by ring)

open private size ht_pos reach_sq from
  Aperanton.TheActionJumpAtTheColdBoundaryOfTheWilsonCurvature4D

/-- Loss after subtraction of the jointly pinned energy and the opposite pairs. -/
def cost (t z u : ℝ) (aSeq : ℕ → ℝ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)]
    (r : ℕ) (e : scaleBox4D r B = P) :=
  E t Q (fun U ↦ cycle N t U ^ 2) - overlap N t - t ^ 2 * slope N t ^ 2 / 2 +
    2 * (Real.exp (A t H / 2) - 1 + u ^ 2 * width N t z -
      captured aSeq t B r e (joint N t z u)) / u

private theorem relative {d n b t s j q : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hb : 0 < b) (hs : 0 < s)
    (ht : 1 + b ≤ 14 * t) (hj : d * n * s ≤ (1 + b) * j) :
    0 < j ∧ d / 392 * n * (1 + b) * (2 * s * q / j) ≤ max 0 (t ^ 2 * q) := by
  have hj' : 0 < j := pos_of_mul_pos_right ((by positivity : 0 < d * n * s).trans_le hj)
    (by positivity)
  refine ⟨hj',?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hj']
  rcases le_total q 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
      (mul_nonneg (le_max_left _ _) hj'.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hj'.le)
  have h₁ := mul_le_mul_of_nonneg_right hj (show 0 ≤ (1 + b) * q by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (show 0 ≤ q * j by positivity)
  linarith only [h₁,h₂]

/-- For every cold comparison, control the fraction of the half increment
left over at the radius of root 2779. A fixed positive fraction requires a
cost growing at least linearly in the side and in 1 + b, for every ladder. -/
theorem signed_fraction :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], 8 ≤ n → ∀ {b a : ℝ}, 187 / 1000 ≤ b →
      A b (2 * n) = a → 0 < a → a ≤ 1 / 80 →
      0 < jump n b (reach a) ∧ ∃ t ∈ Set.Ioo (b - reach a) (b + reach a),
        signedJump n b (reach a) = 2 * reach a * weightedShift n t ∧
        ∀ (aSeq : ℕ → ℝ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] (r : ℕ)
          (e : scaleBox4D r B = cons4 (2 * n) (slice4 n)) (z u : ℝ), 0 < u →
          c * (n : ℝ) * (1 + b) * (signedJump n b (reach a) / jump n b (reach a)) ≤
            max 0 (cost n t z u aSeq B r e) := by
  obtain ⟨d,hd,hlo⟩ := WilsonLineGap.jump_lower
  refine ⟨d * 10 ^ 20 / 392, by positivity, ?_⟩
  intro n _ hn b a hb he ha hu
  have ht := ht_pos ha (show a ≤ 1 / 40 by linarith)
  obtain ⟨hs,hs'⟩ := size ha ht
  have hj : d * 10 ^ 20 * (n : ℝ) * reach a ≤ (1 + b) * jump n b (reach a) := by
    apply le_of_mul_le_mul_right _ hs
    refine le_trans ?_ (hlo n hn (by linarith) he ha hu)
    exact le_of_eq (by linear_combination d * (n : ℝ) * reach_sq ht)
  obtain ⟨t,ht',heq,_⟩ := jump_control n hs (by linarith : reach a < b)
  have hp : 0 < t := by linarith only [hb,hs',ht'.1]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hj',h⟩ := relative (d := d * 10 ^ 20) (q := weightedShift n t) (by positivity) hn'
    (by linarith : 0 < b) hs (by linarith only [hb,hs',ht'.1] : 1 + b ≤ 14 * t) hj
  refine ⟨hj',t,ht',heq,?_⟩
  intro aSeq B _ r e z u hu'
  rw [heq]
  refine h.trans (max_le_max le_rfl ?_)
  have hg := signed_pinned n aSeq (B := B) (r := r) e hp z u
  unfold cost
  rw [← sub_le_iff_le_add',le_div_iff₀ hu']
  linarith only [hg]

end
end Aperanton.WilsonPinnedArcs
