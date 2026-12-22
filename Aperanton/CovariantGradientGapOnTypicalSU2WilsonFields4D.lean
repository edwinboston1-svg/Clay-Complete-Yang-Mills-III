import Aperanton.ManyPrescribedRectangleHolonomiesAtEverySiteOfTheWilsonLaw4D
import Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D

/-!
# A covariant gradient bound on typical Wilson fields

The two noncommuting SU(2) matrices of the toron construction act on
the three real Lie coordinates by rotations about distinct axes.
Use neighborhoods of these matrices for the rectangular holonomies
based at a site. Even though the neighborhoods use a choice of frame,
the resulting inequality is for all Lie-algebra fields simultaneously.

A path estimate by Cauchy-Schwarz charges the discrepancy around a
rectangle to its four sides. Summing over sites preserves the total
energy of each translated link direction. The two directions in the
plane of the rectangles suffice for the estimate.

The resulting set is closed and gauge invariant. On this set the full
orbit Laplacian in the fundamental representation obeys the same bound
in Frobenius norm. The last comparison restricts both Wilson integrals
to this set before estimating the retained transfer trace.
-/

noncomputable section

open MeasureTheory Filter Topology Set Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D
open Aperanton.Su2OneLinkSharpRow4D Aperanton.Su2SharpEquipartition4D
open Aperanton.Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D
open Aperanton.SU2RotationVariance
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D
open Aperanton.ManyPrescribedRectangleHolonomiesAtEverySiteOfTheWilsonLaw4D
open Aperanton.TotalVariationUnderTranslationOfTheWilsonAction4D
  (integrate ensemble probability)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)

namespace Aperanton.CovariantGradientGapOnTypicalSU2WilsonFields4D

local notation "G" => SU2Group
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ρ" => su2FundRep.ρ
local notation "P" => su2EaterP
local notation "Q" => su2Swap

section Local

def mismatch (g : G) (M : Mat) := qn (su2Ad g M - M)

def patch (p g : G) := max 0 (1 - 8 * qn (ρ g - ρ p))

theorem patch_nn (p g : G) : 0 ≤ patch p g := le_max_left _ _

theorem patch_le (p g : G) : patch p g ≤ 1 := by
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (by norm_num) (qn_nonneg _)))

theorem patch_at (p : G) : patch p p = 1 := by simp [patch, qn]

theorem patch_cont (p : G) : Continuous (patch p) := by
  have hc (i : Fin 2) : Continuous (fun g ↦ Complex.normSq ((ρ g - ρ p) i 0)) :=
    Complex.continuous_normSq.comp ((su2FundRep.ρ_cont i 0).sub continuous_const)
  exact continuous_const.max (continuous_const.sub (continuous_const.mul ((hc _).add (hc _))))

theorem patch_rate (p : G) : 0 < rate (patch p) :=
  rate_pos (patch_cont p) (patch_nn p) ⟨p, by rw [patch_at]; norm_num⟩

theorem sub_energy (A B : Mat) : qn (A - B) ≤ 2 * qn A + 2 * qn B := by
  unfold qn
  simp only [Matrix.sub_apply]
  linarith only [normSq_sub_le (A 0 0) (B 0 0), normSq_sub_le (A 1 0) (B 1 0)]

theorem add_energy (A B : Mat) : qn (A + B) ≤ 2 * qn A + 2 * qn B := by
  have h := qn_nonneg (A - B)
  rw [qn_sub] at h
  rw [qn_add]
  linarith only [h]

theorem target_floor {M : Mat} (h : QShape M) (h₀ : (M 0 0).re = 0) :
    2 * qn M ≤ mismatch P M ∨ 2 * qn M ≤ mismatch Q M := by
  have ha := lieCoord23_sq_le_qn (su2Ad P M - M)
  have hb := lieCoord1_sq_le_qn (su2Ad Q M - M)
  have h₁ (A B : Mat) : lieCoord1 (A - B) = lieCoord1 A - lieCoord1 B := by
    simp [lieCoord1]
  have h₂ (A B : Mat) : lieCoord2 (A - B) = lieCoord2 A - lieCoord2 B := by
    simp [lieCoord2]
  have h₃ (A B : Mat) : lieCoord3 (A - B) = lieCoord3 A - lieCoord3 B := by
    simp [lieCoord3]
  rw [h₂, h₃, (su2Ad_su2EaterP_coords M).2.1, (su2Ad_su2EaterP_coords M).2.2] at ha
  rw [h₁, (su2Ad_su2Swap_coords h).1] at hb
  unfold mismatch
  by_contra! hs
  linarith only [ha, hb, hs.1, hs.2, su2_traceless_qn_eq_sum_lieCoord_sq h₀]

theorem ad_right (g : G) (M : Mat) : su2Ad g M * ρ g = ρ g * M := by
  rw [su2Ad, Matrix.mul_assoc, ← su2FundRep.ρ_mul, inv_mul_cancel,
    su2FundRep.ρ_one, Matrix.mul_one]

theorem ad_mul (g h : G) (M : Mat) : su2Ad (g * h) M = su2Ad g (su2Ad h M) := by
  simp only [su2Ad, su2FundRep.ρ_mul, mul_inv_rev, Matrix.mul_assoc]

theorem ad_sub (g : G) (A B : Mat) : su2Ad g (A - B) = su2Ad g A - su2Ad g B := by
  rw [su2Ad, Matrix.mul_sub, Matrix.sub_mul]
  rfl

theorem transport_error (p g : G) {M : Mat} (h : QShape M) :
    qn (su2Ad g M - su2Ad p M) ≤ 4 * qn (ρ g - ρ p) * qn M := by
  have he : (su2Ad g M - su2Ad p M) * ρ g =
      (ρ g - ρ p) * M - su2Ad p M * (ρ g - ρ p) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, ad_right, ad_right]
    abel
  have hq := qShape_sub (qShape_rho g) (qShape_rho p)
  have hm := qShape_su2Ad p h
  have hu := sub_energy ((ρ g - ρ p) * M) (su2Ad p M * (ρ g - ρ p))
  rw [← he, qn_mul (qShape_sub (qShape_su2Ad g h) hm) (qShape_rho g), qn_rho,
    qn_mul hq h, qn_mul hm hq, qn_su2Ad p h] at hu
  linarith only [hu]

theorem patch_price (p g : G) {M : Mat} (h : QShape M)
    (hp : 2 * qn M ≤ mismatch p M) :
    patch p g * qn M ≤ 2 * mismatch g M := by
  have he : su2Ad p M - M = (su2Ad g M - M) - (su2Ad g M - su2Ad p M) := by abel
  have ha := sub_energy (su2Ad g M - M) (su2Ad g M - su2Ad p M)
  rw [← he] at ha
  unfold mismatch at hp ⊢
  unfold patch
  rcases le_total (1 - 8 * qn (ρ g - ρ p)) 0 with hh | hh
  · rw [max_eq_left hh, zero_mul]
    exact mul_nonneg (by norm_num) (qn_nonneg _)
  rw [max_eq_right hh]
  linarith only [ha, hp, transport_error p g h, qn_nonneg M]

end Local

section Legs

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

def leg (U : X) (α : S → Mat) (i : Fin 4) (n : ℕ) (x : S) :=
  su2Ad (axisPathHolonomy U i n x) (α (iterShiftSite i n x)) - α x

def directional (U : X) (α : S → Mat) (i : Fin 4) :=
  ∑ x, qn (su2CovGrad U α (x, i))

def energy (U : X) (α : S → Mat) := directional U α 0 + directional U α 1

theorem directional_nn (U : X) (α : S → Mat) (i : Fin 4) :
    0 ≤ directional U α i := Finset.sum_nonneg fun _ _ ↦ qn_nonneg _

theorem energy_nn (U : X) (α : S → Mat) : 0 ≤ energy U α :=
  add_nonneg (directional_nn U α _) (directional_nn U α _)

omit [∀ i, NeZero (N i)] in
theorem leg_shape (U : X) {α : S → Mat} (h : ∀ x, QShape (α x))
    (i : Fin 4) (n : ℕ) (x : S) : QShape (leg U α i n x) :=
  qShape_sub (qShape_su2Ad _ (h _)) (h _)

omit [∀ i, NeZero (N i)] in
theorem grad_shape (U : X) {α : S → Mat} (h : ∀ x, QShape (α x))
    (i : Fin 4) (x : S) : QShape (su2CovGrad U α (x, i)) :=
  qShape_sub (qShape_su2Ad _ (h _)) (h _)

omit [∀ i, NeZero (N i)] in
theorem leg_sum (U : X) (α : S → Mat) (i : Fin 4) (n : ℕ) (x : S) :
    leg U α i n x = ∑ r ∈ Finset.range n,
      su2Ad (axisPathHolonomy U i r x) (su2CovGrad U α (iterShiftSite i r x, i)) := by
  let F := fun r ↦ su2Ad (axisPathHolonomy U i r x) (α (iterShiftSite i r x))
  have he (r : ℕ) : F (r + 1) - F r =
      su2Ad (axisPathHolonomy U i r x) (su2CovGrad U α (iterShiftSite i r x, i)) := by
    simp only [F, axisPathHolonomy, iterShiftSite, su2CovGrad, ad_mul, ad_sub]
  simp_rw [← he]
  rw [Finset.sum_range_sub]
  simp only [leg, F, axisPathHolonomy, iterShiftSite, su2Ad_one]

omit [∀ i, NeZero (N i)] in
theorem leg_bound (U : X) {α : S → Mat} (h : ∀ x, QShape (α x))
    (i : Fin 4) (n : ℕ) (x : S) :
    qn (leg U α i n x) ≤ n * ∑ r ∈ Finset.range n,
      qn (su2CovGrad U α (iterShiftSite i r x, i)) := by
  rw [leg_sum]
  refine (qn_sum_le _ _).trans_eq ?_
  rw [Finset.card_range]
  exact congrArg ((n : ℝ) * ·) (Finset.sum_congr rfl fun r _ ↦
    qn_su2Ad _ (grad_shape U h i (iterShiftSite i r x)))

theorem sum_shift (f : S → ℝ) (i : Fin 4) (n : ℕ) :
    ∑ x, f (iterShiftSite i n x) = ∑ x, f x := by
  have hi : Function.Injective (iterShiftSite (N := N) i n) := by
    intro x y e
    funext r
    have hc := congrFun e r
    by_cases hr : r = i
    · subst r
      rw [iterShiftSite_self, iterShiftSite_self] at hc
      exact add_right_cancel hc
    simpa only [iterShiftSite_of_ne hr] using hc
  exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)).sum_comp f

theorem leg_total (U : X) {α : S → Mat} (h : ∀ x, QShape (α x)) (i : Fin 4) (n : ℕ) :
    ∑ x, qn (leg U α i n x) ≤ (n : ℝ) ^ 2 * directional U α i := by
  refine (Finset.sum_le_sum fun x _ ↦ leg_bound U h i n x).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he (r : ℕ) : ∑ x : S, qn (su2CovGrad U α (iterShiftSite i r x, i)) =
      directional U α i := sum_shift (fun y ↦ qn (su2CovGrad U α (y, i))) i r
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, mul_assoc]

end Legs

section Rectangles

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

theorem broken_path (g h : G) (A B C : Mat) (hb : QShape B) (hc : QShape C) :
    qn (su2Ad (g * h) C - A) ≤
      2 * qn (su2Ad g B - A) + 2 * qn (su2Ad h C - B) := by
  have he : su2Ad (g * h) C - A = (su2Ad g B - A) + su2Ad g (su2Ad h C - B) := by
    rw [ad_mul, ad_sub]
    abel
  rw [he]
  refine (add_energy _ _).trans_eq ?_
  rw [qn_su2Ad g (qShape_sub (qShape_su2Ad h hc) hb)]

theorem closing (p q : G) (A B : Mat) (ha : QShape A) (hb : QShape B) :
    mismatch (p * q⁻¹) A ≤ 2 * qn (su2Ad p B - A) + 2 * qn (su2Ad q B - A) := by
  have he : su2Ad (p * q⁻¹) A - A = (su2Ad p B - A) -
      su2Ad (p * q⁻¹) (su2Ad q B - A) := by
    rw [ad_sub, ← ad_mul, mul_assoc, inv_mul_cancel, mul_one]
    abel
  rw [mismatch, he]
  refine (sub_energy _ _).trans_eq ?_
  rw [qn_su2Ad _ (qShape_sub (qShape_su2Ad q hb) ha)]

omit [∀ i, NeZero (N i)] in
theorem loop_price (U : X) {α : S → Mat} (h : ∀ x, QShape (α x))
    (b m : ℕ) (x : S) :
    mismatch (rectangle x b m U) (α x) ≤ 4 * (qn (leg U α 1 m x) +
      qn (leg U α 0 b (iterShiftSite 1 m x)) + qn (leg U α 0 b x) +
      qn (leg U α 1 m (iterShiftSite 0 b x))) := by
  let u := iterShiftSite 1 m x
  let v := iterShiftSite 0 b x
  let z := iterShiftSite 0 b u
  have hz : z = iterShiftSite 1 m v := corner x b m
  have hp := broken_path (up x m U) (axisPathHolonomy U 0 b u)
    (α x) (α u) (α z) (h u) (h z)
  have hq := broken_path (axisPathHolonomy U 0 b x) (up v m U)
    (α x) (α v) (α (iterShiftSite 1 m v)) (h v) (h _)
  have hd := closing (up x m U * axisPathHolonomy U 0 b u)
    (axisPathHolonomy U 0 b x * up v m U) (α x) (α z) (h x) (h z)
  refine hd.trans ?_
  have hb : qn (su2Ad (axisPathHolonomy U 0 b x * up v m U) (α z) - α x) ≤
      2 * qn (leg U α 0 b x) + 2 * qn (leg U α 1 m v) := by
    rw [hz]
    exact hq
  have ha : qn (su2Ad (up x m U * axisPathHolonomy U 0 b u) (α z) - α x) ≤
      2 * qn (leg U α 1 m x) + 2 * qn (leg U α 0 b u) := hp
  dsimp only [u, v] at ha hb
  linarith only [ha, hb]

theorem loop_total (U : X) {α : S → Mat} (h : ∀ x, QShape (α x)) (b m : ℕ) :
    ∑ x, mismatch (rectangle x b m U) (α x) ≤
      8 * ((m : ℝ) ^ 2 + (b : ℝ) ^ 2) * energy U α := by
  refine (Finset.sum_le_sum fun x _ ↦ loop_price U h b m x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_shift (fun y ↦ qn (leg U α 0 b y)) 1 m,
    sum_shift (fun y ↦ qn (leg U α 1 m y)) 0 b]
  unfold energy
  linarith only [leg_total U h 1 m, leg_total U h 0 b,
    mul_nonneg (sq_nonneg (m : ℝ)) (directional_nn U α 0),
    mul_nonneg (sq_nonneg (b : ℝ)) (directional_nn U α 1)]

end Rectangles

section Coercivity

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

def density := min (rate (patch P)) (rate (patch Q))

theorem density_pos : 0 < density := lt_min (patch_rate _) (patch_rate _)

def exceptional (N : Fin 4 → ℕ) (b n : ℕ) :=
  missed N b n (patch P) ∪ missed N b n (patch Q)

theorem exceptional_measurable (b n : ℕ) : MeasurableSet (exceptional N b n) :=
  (missed_measurable _ _ _ (patch_cont _)).union (missed_measurable _ _ _ (patch_cont _))

omit [∀ i, NeZero (N i)] in
theorem patch_sum (p : G) {b n : ℕ} {U : X} (hu : U ∉ missed N b n (patch p))
    (x : S) {M : Mat} (h : QShape M) (hp : 2 * qn M ≤ mismatch p M)
    (hr : density ≤ rate (patch p)) :
    density * n * qn M ≤
      2 * ∑ i ∈ Finset.range n, mismatch (rectangle x b (i + 1) U) M := by
  have h₁ := (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)).trans (ample hu x)
  refine (mul_le_mul_of_nonneg_right h₁ (qn_nonneg M)).trans ?_
  rw [tally, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ patch_price p _ h hp

omit [∀ i, NeZero (N i)] in
theorem local_bound {b n : ℕ} {U : X} (hu : U ∉ exceptional N b n)
    (x : S) {M : Mat} (h : QShape M) (h₀ : (M 0 0).re = 0) :
    density * n * qn M ≤
      2 * ∑ i ∈ Finset.range n, mismatch (rectangle x b (i + 1) U) M := by
  rcases target_floor h h₀ with hp | hq
  · exact patch_sum P (fun a ↦ hu (Or.inl a)) x h hp (min_le_left _ _)
  exact patch_sum Q (fun a ↦ hu (Or.inr a)) x h hq (min_le_right _ _)

theorem coercive {b n : ℕ} (hn : 0 < n) {U : X} (hu : U ∉ exceptional N b n)
    (α : S → Mat) (h : ∀ x, QShape (α x)) (h₀ : ∀ x, (α x 0 0).re = 0) :
    density * ∑ x, qn (α x) ≤ 16 * ((n : ℝ) ^ 2 + (b : ℝ) ^ 2) * energy U α := by
  have ha := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ local_bound hu x (h x) (h₀ x)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at ha
  have hb (i : ℕ) (hi : i ∈ Finset.range n) :
      ∑ x, mismatch (rectangle x b (i + 1) U) (α x) ≤
        8 * ((n : ℝ) ^ 2 + (b : ℝ) ^ 2) * energy U α := by
    refine (loop_total U h b (i + 1)).trans ?_
    have he := energy_nn U α
    have ht : i + 1 ≤ n := Finset.mem_range.mp hi
    gcongr
  have hc := Finset.sum_le_sum hb
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by exact_mod_cast hn)
  linarith only [ha, hc]

end Coercivity

section Probability

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

def stiff (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (c : ℝ) (j : ℕ) :=
  {U : field N | ∀ α : Site4D N → Mat, (∀ x, QShape (α x)) →
    (∀ x, (α x 0 0).re = 0) → c * ∑ x, qn (α x) ≤ (j : ℝ) ^ 2 * energy U α}

theorem energy_cont (α : S → Mat) : Continuous (fun U : X ↦ energy U α) := by
  have h (x : S) (i : Fin 4) : Continuous (fun U : X ↦ su2CovGrad U α (x, i)) := by
    have hr : Continuous (fun g : G ↦ ρ g) :=
      continuous_matrix fun a d ↦ su2FundRep.ρ_cont a d
    have hu : Continuous (fun U : X ↦ U (x, i)) := continuous_apply _
    have ha : Continuous (fun _ : X ↦ α (shiftSite4D x i)) := continuous_const
    have hb : Continuous (fun _ : X ↦ α x) := continuous_const
    exact (((hr.comp hu).mul ha).mul (hr.comp hu.inv)).sub hb
  have he (i : Fin 4) : Continuous (fun U : X ↦ directional U α i) := by
    apply continuous_finsetSum
    intro x _
    have hi (a : Fin 2) := Complex.continuous_normSq.comp
      ((continuous_apply (0 : Fin 2)).comp ((continuous_apply a).comp (h x i)))
    exact (hi 0).add (hi 1)
  exact (he 0).add (he 1)

theorem stiff_closed (c : ℝ) (j : ℕ) : IsClosed (stiff N c j) := by
  unfold stiff
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.mul (energy_cont α))

def coefficient (C : ℕ) := density / (16 * ((C : ℝ) ^ 2 + 256 ^ 2))

theorem coefficient_pos (C : ℕ) : 0 < coefficient C := div_pos density_pos (by positivity)

theorem stiff_of_loops {j C : ℕ} (hj : 120 ≤ j) (hc : 0 < C) {U : X}
    (hu : U ∉ exceptional N (reach j) (C * j)) : U ∈ stiff N (coefficient C) j := by
  intro α h h₀
  have hj' : 0 < j := by omega
  have hs := coercive (mul_pos hc hj') hu α h h₀
  have hb : (reach j : ℝ) ≤ 256 * j := by exact_mod_cast reach_le hj
  rw [coefficient, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast at hs
  refine hs.trans ?_
  have he := energy_nn U α
  calc
    _ ≤ 16 * (((C : ℝ) * j) ^ 2 + (256 * j : ℝ) ^ 2) * energy U α := by gcongr
    _ = _ := by ring

theorem typical (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], Fits j N →
        (ensemble N t).real (stiff N c j)ᶜ ≤ Real.exp (-R * j) := by
  obtain ⟨a, ha⟩ := exists_nat_ge ((R + 1 + 9) / density)
  let C := a + 1
  have hc : 0 < C := Nat.succ_pos a
  have he : R + 1 + 9 ≤ density * C := by
    have h := (div_le_iff₀ density_pos).mp ha
    unfold C
    push_cast
    linarith only [h, density_pos]
  have hp := enough (R + 1) C (patch_cont P) (patch_nn P)
    (he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg C)))
  have hq := enough (R + 1) C (patch_cont Q) (patch_nn Q)
    (he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg C)))
  refine ⟨coefficient C, coefficient_pos C, ?_⟩
  filter_upwards [hp, hq, eventually_ge_atTop 120] with j h₁ h₂ hj
  intro t ht N _ hn
  let _ := probability N t
  have he' : (stiff N (coefficient C) j)ᶜ ⊆ exceptional N (reach j) (C * j) := by
    intro U hu
    exact not_not.mp fun hv ↦ hu (stiff_of_loops hj hc hv)
  refine (measureReal_mono he').trans ((measureReal_union_le _ _).trans
    ((add_le_add (h₁ t ht N hn) (h₂ t ht N hn)).trans ?_))
  have h₀ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  rw [← two_mul]
  calc
    _ ≤ Real.exp j * Real.exp (-(R + 1) * j) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [h₀, Real.add_one_le_exp j])
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Probability

section Gauge

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "X" => field N
local notation "S" => Site4D N

theorem ad_scalar (g : G) {M : Mat} (h : QShape M) :
    (su2Ad g M 0 0).re = (M 0 0).re := by
  have he : (su2Ad g M).trace = M.trace := by
    rw [su2Ad, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← su2FundRep.ρ_mul,
      inv_mul_cancel, su2FundRep.ρ_one, Matrix.one_mul]
  have ht (B : Mat) (hb : QShape B) : B.trace.re = 2 * (B 0 0).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
      hb.1, Complex.conj_re, two_mul]
  have hh := ht _ (qShape_su2Ad g h)
  rw [he, ht M h] at hh
  linarith only [hh]

theorem gauge_decomposition (γ : S → G) (U : X) (α : S → Mat) (i : Fin 4)
    (h : ∀ x, QShape (α x)) :
    directional (gaugeTransform4D γ U) α i =
      directional U (fun x ↦ su2Ad (γ x)⁻¹ (α x)) i := by
  apply Finset.sum_congr rfl
  intro x _
  have he := qn_su2Ad (γ x)⁻¹ (grad_shape (gaugeTransform4D γ U) h i x)
  rw [← he]
  simp only [su2CovGrad, gaugeTransform4D, ad_sub, ← ad_mul,
    ← mul_assoc, inv_mul_cancel, one_mul]

theorem stiff_gauge (γ : S → G) {U : X} {c : ℝ} {j : ℕ} (hu : U ∈ stiff N c j) :
    gaugeTransform4D γ U ∈ stiff N c j := by
  intro α h h₀
  have hh (x : S) : QShape (su2Ad (γ x)⁻¹ (α x)) := qShape_su2Ad _ (h _)
  have he (x : S) : (su2Ad (γ x)⁻¹ (α x) 0 0).re = 0 := (ad_scalar _ (h x)).trans (h₀ x)
  have hb := hu _ hh he
  have ha (x : S) := qn_su2Ad (γ x)⁻¹ (h x)
  simp_rw [ha] at hb
  rw [energy, gauge_decomposition γ U α 0 h, gauge_decomposition γ U α 1 h]
  exact hb

open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D

theorem frob_qn {M : Mat} (h : QShape M) : frobNorm M ^ 2 = 2 * qn M := by
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
  simp only [Fin.sum_univ_two, h.1, h.2, qn, Complex.normSq_apply,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

theorem orbit_lower {U : X} {c : ℝ} {j : ℕ} (hu : U ∈ stiff N c j)
    (α : S → Mat) (h : ∀ x, QShape (α x)) (h₀ : ∀ x, (α x 0 0).re = 0) :
    c * ∑ x, frobNorm (α x) ^ 2 ≤
      (j : ℝ) ^ 2 * orbitCovLapQuad4D su2FundRep U α := by
  have he (x : S) (i : Fin 4) : frobNorm (covGaugeDiff4D su2FundRep U α (x, i)) ^ 2 =
      2 * qn (su2CovGrad U α (x, i)) := by
    have he := frob_qn (grad_shape U h i x)
    simp only [su2CovGrad, su2Ad, ρ_inv_eq_conjTranspose G] at he
    exact he
  have hh (x : S) := frob_qn (h x)
  simp_rw [hh]
  rw [← Finset.mul_sum, orbitCovLapQuad4D, Fintype.sum_prod_type, Finset.sum_comm]
  have hd (i : Fin 4) :
      ∑ x : S, frobNorm (covGaugeDiff4D su2FundRep U α (x, i)) ^ 2 =
        2 * directional U α i := by
    simp_rw [he]
    rw [← Finset.mul_sum]
    rfl
  simp_rw [hd]
  rw [Fin.sum_univ_four]
  have hc := hu α h h₀
  unfold energy at hc
  linarith only [hc, mul_nonneg (sq_nonneg (j : ℝ)) (directional_nn U α 2),
    mul_nonneg (sq_nonneg (j : ℝ)) (directional_nn U α 3)]

end Gauge

section Comparison

open Aperanton.ExcludingTheNearFlatTailOfTheWilsonComparison4D
open Aperanton.ACommonEnergyWindowForTheTwoWilsonBoxes4D (signed_transfer)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

theorem ensemble_real {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
    {B : Set (field N)} (he : MeasurableSet B) (t : ℝ) :
    (ensemble N t).real B =
      part (linkHaar4D G N) score t B / partition (linkHaar4D G N) score t := by
  rw [← mul_one ((ensemble N t).real B), ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator he, integrate, av, ymExpect4D, part, ← integral_indicator he]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  change Real.exp (t * score U) * B.indicator (fun _ ↦ (1 : ℝ)) U =
    B.indicator (fun V ↦ Real.exp (t * score V)) U
  by_cases h : U ∈ B <;> simp [h]

def stiffZ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (c : ℝ) (j : ℕ) (t : ℝ) :=
  part (linkHaar4D G N) score t (stiff N c j)

theorem stiff_log {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {c t ε : ℝ} {j : ℕ}
    (he : ε ≤ 1 / 2) (hp : (ensemble N t).real (stiff N c j)ᶜ ≤ ε) :
    0 < stiffZ N c j t ∧
      logZ N t - Real.log (stiffZ N c j t) ∈ Icc 0 (2 * ε) := by
  have hm := (stiff_closed (N := N) c j).measurableSet.compl
  rw [ensemble_real hm] at hp
  have hz : 0 < partition (linkHaar4D G N) score t := wilsonPartition4D_pos G cs t N
  have h := log_cost score_cont hm hz he ((div_le_iff₀ hz).mp hp)
  rw [compl_compl] at h
  exact h

def signedStiff (M : ℕ) [NeZero M] (c : ℝ) (j : ℕ) (t : ℝ) :=
  2 * Real.log (stiffZ (boxHalf4D (2 ^ j * M)) c j t) -
    Real.log (stiffZ (boxFull4D (2 ^ j * M)) c j t)

theorem comparison {R : ℝ} (hr : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) [NeZero M], ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      0 < stiffZ (boxHalf4D (2 ^ j * M)) c j t ∧
      0 < stiffZ (boxFull4D (2 ^ j * M)) c j t ∧
      |signedStiff M c j t - A t (2 ^ j * M)| ≤ 4 * Real.exp (-R * j) ∧
      lowTrace M j t ≤ Real.exp
        (signedStiff M c j t + 4 * Real.exp (-R * j) + matrixError M j) := by
  obtain ⟨c, hc, h⟩ := typical R
  obtain ⟨a, ha⟩ := exists_nat_ge (1 / R)
  refine ⟨c, hc, ?_⟩
  intro M _
  filter_upwards [h, both_fit M, eventually_ge_atTop 120, eventually_ge_atTop a] with j
    hp hf hj hj'
  intro t ht
  have he : Real.exp (-R * j) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hl := (div_le_iff₀ hr).mp (ha.trans (Nat.cast_le.mpr hj'))
    linarith only [hl, Real.add_one_le_exp (R * j)]
  have h₁ := stiff_log he (hp t ht _ hf.1)
  have h₂ := stiff_log he (hp t ht _ hf.2)
  have hs : |signedStiff M c j t - A t (2 ^ j * M)| ≤ 4 * Real.exp (-R * j) := by
    rw [swapDefect4D_of_nonneg G _ (band_bound hj ht).1.le (NeZero.pos _)]
    exact signed_transfer h₁.2 h₂.2
  refine ⟨h₁.1, h₂.1, hs, (trace_window M hj ht).1.trans (Real.exp_le_exp.mpr ?_)⟩
  linarith only [(abs_le.mp hs).1, (abs_le.mp (wilson_matrix M hj ht)).1]

end Comparison

end Aperanton.CovariantGradientGapOnTypicalSU2WilsonFields4D
