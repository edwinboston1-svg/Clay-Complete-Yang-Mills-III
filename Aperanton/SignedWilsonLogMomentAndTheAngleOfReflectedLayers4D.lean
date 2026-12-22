import Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
import Aperanton.ClaySpecCouplingAnalytic4D
import Aperanton.SlabPolynomialCluster4D
import Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

/-!
# Signed Wilson log moments and the angle of reflected layers

Use the angle arccos(exp(-A/2)) of the normalized comparison. The
Hilbert-Schmidt inequality on a reflected layer gives a length estimate
even if A has zeros in the interval of couplings. The speed uses the
connected two-layer expectation on the half box. No estimates on two
separate extensive variances enter.

The final section evaluates the one-link bound on a further strip of
tilts and compares both Wilson boxes uniformly over the extended window.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.PlaquetteWordTrace4D Aperanton.WordVarianceCluster4D
open Aperanton.TraceRung Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D
open Aperanton.SecondStatementInTheTheoryOwnMean4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
open SwapDefectSpine SwapDefectChain

namespace Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D

/-- The sine squared is the normalized replica observable averaged over both copies. -/
def wilsonAngle (A : ℝ) := Real.arccos (Real.exp (-A / 2))

theorem sin_wilsonAngle (A : ℝ) :
    Real.sin (wilsonAngle A) = Real.sqrt (1 - Real.exp (-A)) := by
  rw [wilsonAngle, Real.sin_arccos, sq, ← Real.exp_add, add_halves]

private lemma speed_estimate {x W a p ε : ℝ} {n : ℕ}
    (hx : 0 < x) (hw : 0 ≤ W) (ha : 0 ≤ a) (hε : 0 < ε)
    (hs : (x * p) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 * (Real.exp a - 1) * W) :
    let u := Real.exp (-(a + ε) / 2);
    -(1 / Real.sqrt (1 - u ^ 2)) * (u * (-p / 2)) ≤ 2 * n * Real.sqrt W / x := by
  intro u
  have hu2 : u ^ 2 = Real.exp (-(a + ε)) := by
    rw [sq, ← Real.exp_add, add_halves]
  have hu : 0 < 1 - u ^ 2 := by
    rw [hu2, sub_pos, Real.exp_lt_one_iff]
    linarith
  have hh : (Real.exp a - 1) * u ^ 2 ≤ 1 - u ^ 2 := by
    rw [sub_mul, one_mul, hu2, ← Real.exp_add]
    exact sub_le_sub (Real.exp_le_one_iff.mpr (by linarith)) le_rfl
  have hs' : (x * p * u) ^ 2 ≤ (4 * (n : ℝ) * Real.sqrt W * Real.sqrt (1 - u ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow (4 * (n : ℝ) * _), mul_pow (4 * (n : ℝ)) (Real.sqrt W),
      Real.sq_sqrt hw, Real.sq_sqrt hu.le]
    refine (mul_le_mul_of_nonneg_right hs (sq_nonneg u)).trans ?_
    convert mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (4 * (n : ℝ)) ^ 2 * W by positivity) using 1
    ring
  have hle := le_of_sq_le_sq hs' (by positivity)
  have hh' := Real.sqrt_pos.mpr hu
  field_simp
  linarith only [hle]

/-- The full interval estimate. Add a positive offset to A before
differentiation, then remove the offset at the two endpoints. -/
theorem angle_sub_le_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {A p φ : ℝ → ℝ} (n : ℕ)
    (hA : ∀ x ∈ Icc a b, 0 ≤ A x) (hp : ∀ x ∈ Icc a b, HasDerivAt A (p x) x)
    (hcont : ContinuousOn φ (Icc a b))
    (hs : ∀ x ∈ Ioo a b, ∃ W : ℝ, 0 ≤ W ∧
      (x * p x) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 * (Real.exp (A x) - 1) * W ∧
      2 * n * Real.sqrt W / x ≤ φ x) :
    wilsonAngle (A b) - wilsonAngle (A a) ≤ ∫ x in a..b, φ x := by
  let f (ε x : ℝ) := wilsonAngle (A x + ε)
  have hlim (x : ℝ) : Tendsto (fun ε ↦ f ε x) (𝓝[>] 0) (𝓝 (wilsonAngle (A x))) := by
    have h : Continuous (fun ε ↦ f ε x) := by unfold f wilsonAngle; fun_prop
    simpa only [f, add_zero] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto ((hlim b).sub (hlim a)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let u (x : ℝ) := Real.exp (-(A x + ε) / 2)
  let v (x : ℝ) := -(1 / Real.sqrt (1 - u x ^ 2)) * (u x * (-p x / 2))
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (f ε) (v x) x := by
    have h1 : u x < 1 := Real.exp_lt_one_iff.mpr (by linarith [hA x hx])
    have h2 : -1 < u x := lt_trans (by norm_num) (Real.exp_pos _)
    exact (Real.hasDerivAt_arccos h2.ne' h1.ne).comp x
      ((((hp x hx).add_const ε).neg.div_const 2).exp)
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := f ε) (g' := v) hab
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (hcont.integrableOn_Icc) ?_
  intro x hx
  obtain ⟨W, hw, hp', hbound⟩ := hs x hx
  exact (speed_estimate (ha.trans hx.1) hw (hA x (Ioo_subset_Icc_self hx)) hε hp').trans hbound

section Layers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

private lemma continuous_plaq_moment (R : ContUnitaryRep G d) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (m : Plaquette4D N → ℕ) :
    Continuous (fun x ↦ ymExpect4D G (charPlaq G R) x N (plaqMono G R x m)) := by
  have he (x : ℝ) :
      plaqMono G R x m = fun U ↦ (∏ p, x ^ m p) * plaqMono G R 1 m U := by
    funext U
    simp only [plaqMono, mul_pow, one_mul, Finset.prod_mul_distrib]
  have hs (x : ℝ) : ymExpect4D G (charPlaq G R) x N (plaqMono G R x m) =
      (∏ p, x ^ m p) * ymExpect4D G (charPlaq G R) x N (plaqMono G R 1 m) := by
    rw [he x, WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  rw [funext hs]
  refine (continuous_finsetProd _ fun p _ ↦ continuous_id.pow (m p)).mul ?_
  exact continuous_iff_continuousAt.mpr fun x ↦
    (ClaySpecCouplingAnalytic4D.analyticAt_ymExpect4D (continuous_charPlaq G R) N
      (SlabPolynomialCluster4D.continuous_plaqMono G R 1 m) x).continuousAt

variable (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) [NeZero N] (b c : ℕ)

/-- The connected reflected expectation from the half box, with both layer
sums expressed by ordinary Wilson expectations. -/
def reflectedLayerCov (x : ℝ) :=
  pairE G C.rep x (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) (2 * b) (2 * c) -
    meanE G C.rep x (2 * N) (slice4 N) layerSlab (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2

theorem reflectedLayerCov_continuous :
    Continuous (reflectedLayerCov C N b c) := by
  unfold reflectedLayerCov pairE meanE
  refine Continuous.sub (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)
    ((continuous_finsetSum _ fun i _ ↦ ?_).pow 2)
  · exact continuous_const.mul (continuous_plaq_moment C.rep _ _)
  · exact continuous_const.mul (continuous_plaq_moment C.rep _ _)

theorem reflectedLayerCov_nonneg (hN : b + 2 + c = N) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ reflectedLayerCov C N b c x :=
  sub_nonneg.mpr (wilson_reflected_cov_nonneg G C.rep hx (slice4 N) layerSlab
    (fun _ ↦ 1) 1 layerSlab_length b c (2 * N) (by omega))

/-- Integrated speed bound between the two couplings. -/
def reflectedLength (y z : ℝ) :=
  ∫ x in y..z, 2 * (N : ℝ) * Real.sqrt (reflectedLayerCov C N b c x) / x

/-- The split of the two layers may depend on the intermediate coupling.
There is no continuity or measurability requirement on this choice. -/
theorem wilsonAngle_sub_le_of_splits {y z : ℝ} (hy : 0 < y) (hz : y ≤ z)
    {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc y z))
    (hs : ∀ x ∈ Ioo y z, ∃ i j, i + 2 + j = N ∧
      2 * N * Real.sqrt (reflectedLayerCov C N i j x) / x ≤ φ x) :
    wilsonAngle (swapDefect4D G C.wilsonPlaq z (2 * N)) -
      wilsonAngle (swapDefect4D G C.wilsonPlaq y (2 * N)) ≤ ∫ x in y..z, φ x := by
  refine angle_sub_le_integral (A := fun x ↦ swapDefect4D G C.wilsonPlaq x (2 * N))
    (p := fun x ↦ defectSlope C.wilsonPlaq x (2 * N)) hy hz N
    (fun x _ ↦ C.interfaceICrit_swapDefect4D.hA_nonneg x _)
    (fun x hx ↦ hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G C.rep)
      (hy.trans_le hx.1) (NeZero.pos _))
    hc ?_
  intro x hx
  obtain ⟨i, j, hij, h⟩ := hs x hx
  have hx' := hy.trans hx.1
  exact ⟨_, reflectedLayerCov_nonneg C N i j hij hx'.le,
    sq_mul_defectSlope_le G C.rep hx' N i j hij, h⟩

/-- No upper bound on either endpoint or on any intermediate defect is needed. -/
theorem wilsonAngle_sub_le_reflectedLength (hN : b + 2 + c = N)
    {y z : ℝ} (hy : 0 < y) (hz : y ≤ z) :
    wilsonAngle (swapDefect4D G C.wilsonPlaq z (2 * N)) -
      wilsonAngle (swapDefect4D G C.wilsonPlaq y (2 * N)) ≤ reflectedLength C N b c y z := by
  unfold reflectedLength
  refine wilsonAngle_sub_le_of_splits C N hy hz ?_ fun _ _ ↦ ⟨b, c, hN, le_rfl⟩
  exact (continuous_const.mul (reflectedLayerCov_continuous C N b c).sqrt).continuousOn.div
    continuousOn_id fun x hx ↦ (hy.trans_le hx.1).ne'

end Layers

/-- A fixed angular allowance at a cold starting side. Increasing A is the
only case that costs anything in the signed estimate. -/
theorem signed_le_of_angle {a z : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ 7459 / 200 * (1 / 80) ^ 2)
    (hh : wilsonAngle z - wilsonAngle a ≤ 1 / 29) :
    z - a ≤ 1 / 150 := by
  by_cases h : z ≤ a
  · linarith
  have haz := le_of_not_ge h
  have hmon : wilsonAngle a ≤ wilsonAngle z :=
    Real.arccos_le_arccos (Real.exp_le_exp.mpr (by linarith))
  have hd := (le_abs_self _).trans (Real.abs_sin_sub_sin_le (wilsonAngle z) (wilsonAngle a))
  rw [abs_of_nonneg (sub_nonneg.mpr hmon), sin_wilsonAngle, sin_wilsonAngle] at hd
  have h0 : 0 ≤ 1 - Real.exp (-a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h1 : 0 ≤ 1 - Real.exp (-z) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : Real.sqrt (1 - Real.exp (-a)) ≤ 77 / 1000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt h0]
    linarith only [hc, Real.add_one_le_exp (-a)]
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg (1 - Real.exp (-z)))
    (sub_le_iff_le_add'.mp (hd.trans hh)) 2
  rw [Real.sq_sqrt h1, add_sq, Real.sq_sqrt h0] at h3
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - a)) (Real.exp_pos (-z)).le
  rw [← Real.exp_add, show -z + (z - a) = -a by ring] at h4
  by_contra! hb
  have h5 := mul_lt_mul_of_pos_left hb (Real.exp_pos (-z))
  linarith only [h2, h3, h4, h5, hc, Real.add_one_le_exp (-a)]

section Comparison

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d)

/-- On the doubled box a single admissible split of the two layers suffices.
Only the integral over the actual increment is tested. -/
theorem signed_gain_of_reflectedLength {N : ℕ} [NeZero N] {b c : ℕ} (hN : b + 2 + c = N)
    {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (ha : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (hl : reflectedLength C N b c β (β + t) ≤ 1 / 29) :
    cgfMismatch C.wilsonPlaq β t (2 * N) ≤ 1 / 150 := by
  have hcont : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  rw [← swapDefect4D_add_sub_eq_cgfMismatch hcont hβ.le ht]
  exact signed_le_of_angle (C.interfaceICrit_swapDefect4D.hA_nonneg β _)
    (wilson_double_cap C ha)
    ((wilsonAngle_sub_le_reflectedLength C N b c hN hβ (le_add_of_nonneg_right ht)).trans hl)

/-- Every split must have length above the allowance if the gain bound fails. -/
theorem all_lengths_large_of_excess {N : ℕ} [NeZero N] {β t : ℝ} (hβ : 0 < β)
    (ht : 0 ≤ t) (ha : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (hg : 1 / 150 < cgfMismatch C.wilsonPlaq β t (2 * N)) :
    ∀ b c, b + 2 + c = N → 1 / 29 < reflectedLength C N b c β (β + t) :=
  fun _ _ hN ↦ lt_of_not_ge fun hl ↦ not_le_of_gt hg
    (signed_gain_of_reflectedLength C hN hβ ht ha hl)

/-- A failed signed estimate forces large connected response at all
separations at one and the same intermediate coupling. -/
theorem simultaneous_response_of_excess {N : ℕ} [NeZero N] {β t : ℝ}
    (hβ : 0 < β) (ht : 0 < t)
    (ha : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (hg : 1 / 150 < cgfMismatch C.wilsonPlaq β t (2 * N)) :
    ∃ x ∈ Ioo β (β + t), ∀ b c, b + 2 + c = N →
      (x / (58 * (N : ℝ) * t)) ^ 2 < reflectedLayerCov C N b c x := by
  by_contra! h
  have he : ∀ x ∈ Ioo β (β + t), ∃ b c, b + 2 + c = N ∧
      2 * N * Real.sqrt (reflectedLayerCov C N b c x) / x ≤ 1 / (29 * t) := by
    intro x hx
    obtain ⟨b, c, hbc, hc⟩ := h x hx
    have hx' := hβ.trans hx.1
    have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hs := Real.sqrt_le_sqrt hc
    rw [Real.sqrt_sq (by positivity)] at hs
    refine ⟨b, c, hbc, ?_⟩
    calc
      _ ≤ 2 * N * (x / (58 * (N : ℝ) * t)) / x := by gcongr
      _ = 1 / (29 * t) := by field_simp; ring
  have hw := wilsonAngle_sub_le_of_splits C N hβ (le_add_of_nonneg_right ht.le)
    (φ := fun _ ↦ 1 / (29 * t)) continuousOn_const he
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    show t * (1 / (29 * t)) = 1 / 29 by field_simp] at hw
  have hcont : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  rw [← swapDefect4D_add_sub_eq_cgfMismatch hcont hβ.le ht.le] at hg
  exact not_le_of_gt hg
    (signed_le_of_angle (C.interfaceICrit_swapDefect4D.hA_nonneg β _)
      (wilson_double_cap C ha) hw)

end Comparison

/-! ## From the layer sum to one reflected insertion -/

private lemma quadratic_sum_le {ι : Type*} [Fintype ι] (P : ι → ι → ℝ) (m : ι → ℝ)
    (hp : ∀ a : ι → ℝ,
      (∑ i, a i * m i) ^ 2 ≤ ∑ i, ∑ j, a i * a j * P i j) :
    (∑ i, ∑ j, P i j) - (∑ i, m i) ^ 2 ≤
      Fintype.card ι * ∑ i, (P i i - m i ^ 2) := by
  classical
  let Q := fun i j ↦ P i j - m i * m j
  have h (i j : ι) : Q i j + Q j i ≤ Q i i + Q j j := by
    let e (a k : ι) : ℝ := if a = k then 1 else 0
    have hv := hp (fun k ↦ e i k - e j k)
    have ee (F : ι → ℝ) : (∑ k, (e i k - e j k) * F k) = F i - F j := by
      simp [e, sub_mul, ite_mul, Finset.sum_sub_distrib]
    simp only [mul_assoc, ← Finset.mul_sum, ee] at hv
    unfold Q
    linarith only [hv]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h i j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have ht : (∑ i, ∑ j, Q j i) = ∑ i, ∑ j, Q i j := Finset.sum_comm
  rw [ht] at hs
  have hq : (∑ i, ∑ j, Q i j) ≤ Fintype.card ι * ∑ i, Q i i := by linarith
  simpa only [Q, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq] using hq

open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
  (card_link3D_and_plaquette3D_slice4)

section Diagonal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) [NeZero N] (b c : ℕ)

abbrev LayerIndex (n : ℕ) := Link3D (slice4 n) ⊕ Plaquette3D (slice4 n)

def layerMean (x : ℝ) (i : LayerIndex N) :=
  ymExpect4D G C.wilsonPlaq x (cons4 (2 * N) (slice4 N))
    (plaqMono G C.rep x (wordIdx (meanWord layerSlab i ((1 + 1) + 2 * b + 2 * c))))

def layerPair (x : ℝ) (i j : LayerIndex N) :=
  ymExpect4D G C.wilsonPlaq x (cons4 (2 * N) (slice4 N))
    (plaqMono G C.rep x (wordIdx (pairWord layerSlab i j (2 * b) (2 * c))))

/-- Connected diagonal of the reflected pair. Each of the two one-plaquette
words carries one factor of x. -/
def normalizedDiagonal (x : ℝ) (i : LayerIndex N) :=
  (layerPair C N b c x i i - layerMean C N b c x i ^ 2) / x ^ 2

theorem layerIndex_card : Fintype.card (LayerIndex N) = 384 * N ^ 3 := by
  obtain ⟨hl, hp⟩ := card_link3D_and_plaquette3D_slice4 N
  change Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) = 384 * N ^ 3
  rw [Fintype.card_sum, hl, hp]
  ring

/-- Reflection positivity for arbitrary coefficients pays for all the
off-diagonal entries. The right side contains one sum over the layer. -/
theorem reflectedLayerCov_le_diagonal (hN : b + 2 + c = N) {x : ℝ} (hx : 0 < x) :
    reflectedLayerCov C N b c x ≤
      (384 * (N : ℝ) ^ 3) * ∑ i, x ^ 2 * normalizedDiagonal C N b c x i := by
  have hp (a : LayerIndex N → ℝ) :
      (∑ i, a i * layerMean C N b c x i) ^ 2 ≤
        ∑ i, ∑ j, a i * a j * layerPair C N b c x i j :=
    wilson_reflected_cov_nonneg G C.rep hx.le (slice4 N) layerSlab a 1
      layerSlab_length b c (2 * N) (by omega)
  have hh := quadratic_sum_le _ _ hp
  rw [layerIndex_card] at hh
  push_cast at hh
  simp only [reflectedLayerCov, pairE, meanE, one_mul, normalizedDiagonal,
    mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')]
  exact hh

/-- Failure forces a diagonal entry above an explicit inverse eighth
power threshold at every split, at a single intermediate coupling. -/
theorem single_insertion_of_excess {β t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    (ha : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (hg : 1 / 150 < cgfMismatch C.wilsonPlaq β t (2 * N)) :
    ∃ x ∈ Ioo β (β + t), ∀ i j, i + 2 + j = N →
      (x / (58 * (N : ℝ) * t)) ^ 2 < reflectedLayerCov C N i j x ∧
      ∃ p, (1 / (22272 * (N : ℝ) ^ 4 * t)) ^ 2 < normalizedDiagonal C N i j x p := by
  obtain ⟨x, hx, hall⟩ := simultaneous_response_of_excess C hβ ht ha hg
  refine ⟨x, hx, fun i j hij ↦ ⟨hall i j hij, ?_⟩⟩
  have hx0 := hβ.trans hx.1
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h := (hall i j hij).trans_le (reflectedLayerCov_le_diagonal C N i j hij hx0)
  by_contra! hbad
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦
    mul_le_mul_of_nonneg_left (hbad p) (sq_nonneg x)
  rw [Finset.sum_const, Finset.card_univ, layerIndex_card, nsmul_eq_mul] at hsum
  push_cast at hsum
  have h' := h.trans_le (mul_le_mul_of_nonneg_left hsum (by positivity))
  apply (lt_irrefl ((x / (58 * (N : ℝ) * t)) ^ 2))
  convert h' using 1
  field_simp
  ring

end Diagonal

/-! ## A further uniform interval for the signed log moment -/

open Aperanton.FluxSurfaceGasTable
open Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
open Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D

/- Twelve rational cells for the remaining range of tilts up to the
fixed-gauge row threshold at the one-link constant 2549/10000. -/
set_option maxHeartbeats 2400000 in
-- Each of the twelve cells needs exact rational normalization of its variance bound.
private lemma final_strip {κ a b v : ℝ} (hκ1 : (561 / 250 : ℝ) ≤ κ)
    (hκ2 : κ ≤ 2244324 / 1000000) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Adm4 κ a b v) : Tfun5 (3 / 5) κ a b v ≤ 2549 / 10000 := by
  rcases le_total a (34 / 100 : ℝ) with h0 | h0
  · exact cellA5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 0) (a₂ := 34 / 100) (vl := 2089 / 10000) (bb := 1)
      (vb := 2123 / 10000) (r := 7863 / 10000) (z₁ := 16 / 20) (z₂ := 45 / 20)
      (S₂ := 928 / 625) (S₃ := 20851 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) ha h0 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (16 / 20) = 32 / 20 by norm_num]; exact shc_h32) shc_h45
      (by norm_num) (by norm_num)
  rcases le_total a (42 / 100 : ℝ) with h1 | h1
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 34 / 100) (a₂ := 42 / 100) (vl := 2089 / 10000) (bb := 9405 / 10000)
      (bl := 9075 / 10000) (r := 7863 / 10000) (z₁ := 19 / 20) (z₂ := 43 / 20)
      (S₂ := 8601 / 5000) (S₃ := 3939 / 2000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h0 h1 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (19 / 20) = 38 / 20 by norm_num]; exact shc_h38) shc_h43
      (by norm_num)
  rcases le_total a (49 / 100 : ℝ) with h2 | h2
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 42 / 100) (a₂ := 49 / 100) (vl := 2089 / 10000) (bb := 9076 / 10000)
      (bl := 8717 / 10000) (r := 7863 / 10000) (z₁ := 22 / 20) (z₂ := 41 / 20)
      (S₂ := 20261 / 10000) (S₃ := 18633 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h1 h2 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (22 / 20) = 44 / 20 by norm_num]; exact shc_h44) shc_h41
      (by norm_num)
  rcases le_total a (54 / 100 : ℝ) with h3 | h3
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 49 / 100) (a₂ := 54 / 100) (vl := 2089 / 10000) (bb := 8718 / 10000)
      (bl := 8416 / 10000) (r := 7863 / 10000) (z₁ := 25 / 20) (z₂ := 40 / 20)
      (S₂ := 12101 / 5000) (S₃ := 3627 / 2000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h2 h3 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (25 / 20) = 50 / 20 by norm_num]; exact shc_h50) shc_h40
      (by norm_num)
  rcases le_total a (60 / 100 : ℝ) with h4 | h4
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 54 / 100) (a₂ := 60 / 100) (vl := 2089 / 10000) (bb := 8417 / 10000)
      (bl := 8000 / 10000) (r := 7863 / 10000) (z₁ := 27 / 20) (z₂ := 38 / 20)
      (S₂ := 3429 / 1250) (S₃ := 8601 / 5000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h3 h4 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (27 / 20) = 54 / 20 by norm_num]; exact shc_h54) shc_h38
      (by norm_num)
  rcases le_total a (66 / 100 : ℝ) with h5 | h5
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 60 / 100) (a₂ := 66 / 100) (vl := 2089 / 10000) (bb := 8000 / 10000)
      (bl := 7512 / 10000) (r := 7863 / 10000) (z₁ := 30 / 20) (z₂ := 36 / 20)
      (S₂ := 6679 / 2000) (S₃ := 8173 / 5000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h4 h5 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (30 / 20) = 60 / 20 by norm_num]; exact shc_h60) shc_h36
      (by norm_num)
  rcases le_total a (72 / 100 : ℝ) with h6 | h6
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 66 / 100) (a₂ := 72 / 100) (vl := 2089 / 10000) (bb := 7513 / 10000)
      (bl := 6939 / 10000) (r := 7863 / 10000) (z₁ := 33 / 20) (z₂ := 34 / 20)
      (S₂ := 41027 / 10000) (S₃ := 3891 / 2500)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h5 h6 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (33 / 20) = 66 / 20 by norm_num]; exact shc_h66) shc_h34
      (by norm_num)
  rcases le_total a (79 / 100 : ℝ) with h7 | h7
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 72 / 100) (a₂ := 79 / 100) (vl := 2089 / 10000) (bb := 6940 / 10000)
      (bl := 6131 / 10000) (r := 7863 / 10000) (z₁ := 36 / 20) (z₂ := 32 / 20)
      (S₂ := 50797 / 10000) (S₃ := 928 / 625)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h6 h7 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (36 / 20) = 72 / 20 by norm_num]; exact shc_h72) shc_h32
      (by norm_num)
  rcases le_total a (86 / 100 : ℝ) with h8 | h8
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 79 / 100) (a₂ := 86 / 100) (vl := 2089 / 10000) (bb := 6132 / 10000)
      (bl := 5102 / 10000) (r := 7863 / 10000) (z₁ := 40 / 20) (z₂ := 28 / 20)
      (S₂ := 6823 / 1000) (S₃ := 13603 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h7 h8 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (40 / 20) = 80 / 20 by norm_num]; exact shc_h80) shc_h28
      (by norm_num)
  rcases le_total a (93 / 100 : ℝ) with h9 | h9
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 86 / 100) (a₂ := 93 / 100) (vl := 2089 / 10000) (bb := 5103 / 10000)
      (bl := 3675 / 10000) (r := 7863 / 10000) (z₁ := 42 / 20) (z₂ := 23 / 20)
      (S₂ := 79377 / 10000) (S₃ := 2471 / 2000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h8 h9 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (42 / 20) = 84 / 20 by norm_num]; exact shc_h84) shc_h23
      (by norm_num)
  rcases le_total a (99 / 100 : ℝ) with h10 | h10
  · exact cellB5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 93 / 100) (a₂ := 99 / 100) (vl := 2089 / 10000) (bb := 3676 / 10000)
      (bl := 1410 / 10000) (r := 7863 / 10000) (z₁ := 45 / 20) (z₂ := 17 / 20)
      (S₂ := 20003 / 2000) (S₃ := 11249 / 10000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h9 h10 h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (45 / 20) = 90 / 20 by norm_num]; exact shc_h90) shc_h17
      (by norm_num)
  exact cellA5 (t := 3 / 5) (κ₁ := 561 / 250) (κ₂ := 2244324 / 1000000)
      (a₁ := 99 / 100) (a₂ := 1) (vl := 2089 / 10000) (bb := 1411 / 10000)
      (vb := 2123 / 10000) (r := 7863 / 10000) (z₁ := 45 / 20) (z₂ := 7 / 20)
      (S₂ := 20003 / 2000) (S₃ := 5103 / 5000)
      (by norm_num) (by norm_num) (by norm_num) hκ1 hκ2 (by norm_num) h10 ha' h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 : ℝ) * (45 / 20) = 90 / 20 by norm_num]; exact shc_h90) shc_h7
      (by norm_num) (by norm_num)

/-- The fixed-gauge cold interval up to the strict row threshold for
the fixed one-link constant. -/
theorem su2_window_of_strict_row {B : ℝ} (hB : 0 ≤ B)
    (hrow : 110 * (2 * (2549 / 10000) * B) ^ 2 < 1) :
    SU2ColdWindowUpTo B := by
  have htop : B ≤ 187027 / 1000000 := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 187027 / 1000000) h.le 2
    linarith only [h', hrow]
  refine su2ColdWindowUpTo_of_tiltKR_fixed hB (by norm_num : (0 : ℝ) ≤ 2549 / 10000)
    (tiltKR_of_frameCov (by norm_num) ?_) hrow
  apply frameCov_of_num5 (t := 3 / 5) (by norm_num) (by norm_num)
  intro κ a b v hk hk' ha hb hab hv hv4 hvA hvN hvan
  rcases le_total κ (561 / 250) with h | h
  · exact num_bound_wide hk h ha hb hab hv hv4 hvA hvN hvan
  · exact final_strip h (by linarith only [htop, hk']) ha
      (by nlinarith only [hab, sq_nonneg b]) ⟨hb, hab, hv, hv4, hvA, hvN, hvan⟩

/-- A rational endpoint strictly above 187/1000. -/
theorem su2_window_1870267 : SU2ColdWindowUpTo (1870267 / 10000000) :=
  su2_window_of_strict_row (by norm_num) (by norm_num)

/-- Both signs of the Wilson log-moment difference, uniformly in the side
and in the two couplings. No comparison hypothesis is used. -/
theorem su2_signed_gain_window :
    ∃ M : ℕ, ∀ N : ℕ, ∀ hN : 0 < N, M ≤ N → ∀ β t : ℝ, 0 ≤ β → 0 ≤ t →
      β + t ≤ 1870267 / 10000000 →
      let _ : NeZero N := ⟨hN.ne'⟩
      |cgfMismatch su2GaugeCarrier.wilsonPlaq β t (2 * N)| ≤ 7459 / 1280000 ∧
      cgfMismatch su2GaugeCarrier.wilsonPlaq β t (2 * N) < 1 / 150 := by
  obtain ⟨M, hm⟩ := su2_window_1870267
  refine ⟨M, fun N hN hMN β t hβ ht hbt ↦ ?_⟩
  let _ : NeZero N := ⟨hN.ne'⟩
  have hc : Continuous su2GaugeCarrier.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hu := wilson_double_cap su2GaugeCarrier (hm N hMN _ (add_nonneg hβ ht) hbt)
  have hv := wilson_double_cap su2GaugeCarrier (hm N hMN β hβ (by linarith))
  have hn := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg
  have hl : |cgfMismatch su2GaugeCarrier.wilsonPlaq β t (2 * N)| ≤ 7459 / 1280000 := by
    rw [← swapDefect4D_add_sub_eq_cgfMismatch hc hβ ht, abs_le]
    constructor
    · linarith only [hv, hn (β + t) (2 * N)]
    · linarith only [hu, hn β (2 * N)]
  exact ⟨hl, lt_of_le_of_lt ((le_abs_self _).trans hl) (by norm_num)⟩

/-! ## The exact interacting SU(2) orbit -/

/-- On a common starting box, either the gain and moment bounds hold at
all indices of the exact orbit, or the first failure of the signed bound
forces a simultaneous covariance excess and a length excess for every
split. The moment bound holds through the starting point of that step. -/
theorem su2_exact_orbit_response :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ hM : 0 < M, ∀ β : ℝ, 0 < β → β ≤ 1870267 / 10000000 →
      let y := twoLoopOrbit (faithfulOneLoopSlope su2F) β
      let N := dyadicConfBase M
      let R := fun k ↦ replicaSecondMoment su2GaugeCarrier (y k) (N k - 1)
      let g := rungGain su2GaugeCarrier hM y
      (∀ k, g k ≤ 1 / 150 ∧ R k < 1 / 172) ∨
      ∃ k, (∀ j < k, g j ≤ 1 / 150) ∧ (∀ j ≤ k, R j < 1 / 172) ∧ 1 / 150 < g k ∧
        let _ : NeZero (N k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
        (∀ b c, b + 2 + c = N k →
          1 / 29 < reflectedLength su2GaugeCarrier (N k) b c (y k) (y (k + 1))) ∧
        ∃ x ∈ Ioo (y k) (y (k + 1)), ∀ b c, b + 2 + c = N k →
          (x / (58 * (N k : ℝ) * (y (k + 1) - y k))) ^ 2 <
            reflectedLayerCov su2GaugeCarrier (N k) b c x ∧
          ∃ p, (1 / (22272 * (N k : ℝ) ^ 4 * (y (k + 1) - y k))) ^ 2 <
            normalizedDiagonal su2GaugeCarrier (N k) b c x p := by
  classical
  obtain ⟨m, hm⟩ := su2_window_1870267
  refine ⟨m + 2, fun M hM' ↦ ?_⟩
  have hM : 0 < M := by omega
  refine ⟨hM, fun β hβ htop ↦ ?_⟩
  intro y N R g
  have hp := faithfulOneLoopSlope_pos su2F
  have hy (k : ℕ) : 0 < y k := twoLoopOrbit_pos hp hβ k
  have hs (k : ℕ) : y k < y (k + 1) := twoLoopOrbit_strictMono_step hp hβ k
  have ha : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (y 0) M ≤ 1 / 80 :=
    hm M (by omega) β hβ.le htop
  by_cases h : ∃ k, 1 / 150 < g k
  · right
    let k := Nat.find h
    have hg : 1 / 150 < g k := Nat.find_spec h
    have hg' (j : ℕ) (hj : j < k) : g j ≤ 1 / 150 := le_of_not_gt (Nat.find_min h hj)
    have hc (j : ℕ) (hj : j ≤ k) :
        swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (y j) (N j) ≤ 1 / 80 := by
      induction j with
      | zero => simpa only [N, dyadicConfBase, pow_zero, one_mul] using ha
      | succ j ih => exact (cold_next_of_rungGain su2GaugeCarrier hM j (hy j).le
          (hs j).le (ih (by omega)) (hg' j hj)).le
    have hr (j : ℕ) (hj : j ≤ k) : R j < 1 / 172 :=
      replicaSecondMoment_double su2GaugeCarrier (hy j).le (dyadicConfBase_pos hM j) (hc j hj)
    refine ⟨k, hg', hr, hg, ?_⟩
    let _ : NeZero (N k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
    have hl := all_lengths_large_of_excess su2GaugeCarrier (hy k)
      (sub_nonneg.mpr (hs k).le) (hc k le_rfl) hg
    have he := single_insertion_of_excess su2GaugeCarrier (N k) (hy k)
      (sub_pos.mpr (hs k)) (hc k le_rfl) hg
    rw [add_sub_cancel] at hl he
    exact ⟨hl, he⟩
  · have hg (k : ℕ) : g k ≤ 1 / 150 := le_of_not_gt fun hk ↦ h ⟨k, hk⟩
    have hr := replica_all_of_rungGain su2GaugeCarrier hM (hy 0).le
      (fun k ↦ (hs k).le) ha hg
    exact Or.inl fun k ↦ ⟨hg k, hr k⟩

/-- It suffices to bound only the diagonal on one split at each coupling.
The chosen split may vary with the coupling and the rung. -/
theorem su2_orbit_of_one_split :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ hM : 0 < M, ∀ β : ℝ, 0 < β → β ≤ 1870267 / 10000000 →
      let y := twoLoopOrbit (faithfulOneLoopSlope su2F) β
      let N := dyadicConfBase M
      (∀ k, ∀ x ∈ Ioo (y k) (y (k + 1)),
        let _ : NeZero (N k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
        ∃ b c, b + 2 + c = N k ∧ ∀ p,
          normalizedDiagonal su2GaugeCarrier (N k) b c x p ≤
            (1 / (22272 * (N k : ℝ) ^ 4 * (y (k + 1) - y k))) ^ 2) →
      ∀ k, rungGain su2GaugeCarrier hM y k ≤ 1 / 150 ∧
        replicaSecondMoment su2GaugeCarrier (y k) (N k - 1) < 1 / 172 := by
  obtain ⟨M₀, h⟩ := su2_exact_orbit_response
  refine ⟨M₀, fun M hm ↦ ?_⟩
  obtain ⟨hM, h'⟩ := h M hm
  refine ⟨hM, fun β hβ hx ↦ ?_⟩
  intro y N hd
  rcases h' β hβ hx with hgood | ⟨k, -, -, -, -, x, hxi, hbad⟩
  · exact hgood
  · obtain ⟨b, c, hbc, hb⟩ := hd k x hxi
    obtain ⟨p, hp⟩ := (hbad b c hbc).2
    exact (not_le_of_gt hp (hb p)).elim

end Aperanton.SignedWilsonLogMomentAndTheAngleOfReflectedLayers4D
