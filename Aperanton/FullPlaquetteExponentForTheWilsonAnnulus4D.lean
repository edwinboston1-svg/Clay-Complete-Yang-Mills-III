/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D
import Aperanton.SparseWilsonCubeCorrelators4D

/-!
# The full plaquette exponent for the annulus of the Wilson cube field

Average exponentials over the 24 faces before centering. The two signs
of the centered observable have different costs. Their sum is bounded by
one plus the bound on the uncentered exponential. This preserves the full
plaquette exponent under ball conditioning and annulus averaging.
-/
namespace Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D

set_option autoImplicit false
noncomputable section

section General
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M : ℕ} [NeZero M] {s : G → ℝ} {β a C : ℝ}

/-- Jensen on the 24 faces, for the actual cube insertion. -/
theorem face_exponential (hs : Continuous s) (h1 : 0 < s 1)
    (hp : ∀ p : Plaquette4D (cube4 M), ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a / s 1 * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C)
    (x : Site4D (cube4 M)) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a * (1 - plaqCubeCellField s x U))) ≤ C := by
  let z := fun f : CubeFace4D ↦ (cubeShiftSite x f.1.1, f.1.2)
  let D := fun (f : CubeFace4D) (U : Link4D (cube4 M) → G) ↦
    a / s 1 * (s 1 - s (plaquetteHolonomy4D U (z f)))
  have he (U : Link4D (cube4 M) → G) :
      a * (1 - plaqCubeCellField s x U) = ∑ f, (1 / 24 : ℝ) * D f U := by
    unfold D z plaqCubeCellField
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
    push_cast
    field_simp
  have hc (f : CubeFace4D) : Continuous (fun U ↦ Real.exp (D f U)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G (z f)))))
  have hh (U : Link4D (cube4 M) → G) :
      Real.exp (a * (1 - plaqCubeCellField s x U)) ≤
      (1 / 24 : ℝ) * ∑ f, Real.exp (D f U) := by
    rw [he, Finset.mul_sum]
    have hj := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : CubeFace4D ↦ (1 / 24 : ℝ)) (p := fun f ↦ D f U)
      (fun _ _ ↦ by norm_num)
      (by rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; norm_num)
      (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul] using hj
  have hm := WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_plaqCubeCellField hs x))))
    (continuous_const.mul (continuous_finsetSum _ (fun f _ ↦ hc f))) hh
  refine hm.trans ?_
  change ymExpect4D G s β (cube4 M) (fun U ↦ 1 / 24 * ∑ f, Real.exp (D f U)) ≤ C
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Peristrophe.ymExpect4D_sum hs β Finset.univ (fun f U ↦ Real.exp (D f U)) (fun f _ ↦ hc f)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun f _ ↦ hp (z f))) (show (0 : ℝ) ≤ 1 / 24 by norm_num)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
  push_cast
  linarith

/-- A centered absolute exponential moment from a single positive tilt.
The two costs are u and C/u, with 1 ≤ u ≤ C. -/
theorem annulus_from_faces (hs : Continuous s) (h1 : 0 < s 1)
    (habs : ∀ g, |s g| ≤ s 1) (ha : 0 ≤ a)
    (hp : ∀ p : Plaquette4D (cube4 M), ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a / s 1 * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C)
    {R : ℕ} (hR : 1 ≤ R) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) ≤
        1 + C := by
  let φ := plaqCubeCellField s (N := cube4 M)
  let μ := fieldMean s β (cube4 M) φ
  let u := Real.exp (a * (1 - μ))
  let X := annulusCondCentred G s β M R φ 0
  have hφ (x : Site4D (cube4 M)) : Continuous (φ x) := continuous_plaqCubeCellField hs x
  have hx : Continuous X := continuous_annulusCondCentred G hs β hφ 0
  have hle (U : Link4D (cube4 M) → G) : φ 0 U ≤ 1 :=
    (le_abs_self _).trans (abs_plaqCubeCellField_le s habs h1 0 U)
  have hm : μ ≤ 1 := (WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    (hφ 0) continuous_const hle).trans_eq (ymExpect4D_const hs β 1)
  have hu : 1 ≤ u := Real.one_le_exp (mul_nonneg ha (sub_nonneg.mpr hm))
  have he := face_exponential hs h1 hp 0
  have hj := ymExpect4D_exp_ge_exp_ymExpect4D G hs β (cube4 M)
    (F := fun U ↦ a * (1 - φ 0 U)) (continuous_const.mul (continuous_const.sub (hφ 0)))
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    WilsonTimeSymmetries4D.ymExpect4D_sub G hs β _ continuous_const (hφ 0),
    ymExpect4D_const hs β] at hj
  have huC : u ≤ C := hj.trans he
  have hd (t : ℝ) : ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * X U)) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (t * (φ 0 U - μ))) :=
    (ymExpect4D_exp_annulusCondCentred_le G hs β hR (ψ := φ) 0 (hφ 0) t).trans
      (ymExpect4D_exp_ballCondExpect_sub_const_le G hs β 0 (hφ 0) μ t)
  have hplus : ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (a * X U)) ≤ u := by
    refine (hd a).trans ?_
    refine (WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
      (Real.continuous_exp.comp (continuous_const.mul ((hφ 0).sub continuous_const)))
      (continuous_const (y := u)) ?_).trans_eq (ymExpect4D_const hs β u)
    exact fun U ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hle U) μ) ha)
  have hminus : u * ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (-a * X U)) ≤ C := by
    refine (mul_le_mul_of_nonneg_left (hd (-a)) (zero_le_one.trans hu)).trans ?_
    rw [← WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    refine le_trans (le_of_eq ?_) he
    congr 1
    funext U
    unfold u
    rw [← Real.exp_add]
    congr 1
    change a * (1 - μ) + -a * (φ 0 U - μ) = a * (1 - φ 0 U)
    ring
  have hex (t : ℝ) : Continuous (fun U ↦ Real.exp (t * X U)) :=
    Real.continuous_exp.comp (continuous_const.mul hx)
  have hpt (U : Link4D (cube4 M) → G) :
      Real.exp (a * |X U|) ≤ Real.exp (a * X U) + Real.exp (-a * X U) := by
    rcases le_total 0 (X U) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (WilsonTimeSymmetries4D.ymExpect4D_mono G hs β (cube4 M)
    (Real.continuous_exp.comp (continuous_const.mul hx.abs)) ((hex a).add (hex (-a))) hpt).trans ?_
  change ymExpect4D G s β (cube4 M)
    (fun U ↦ Real.exp (a * X U) + Real.exp (-a * X U)) ≤ 1 + C
  rw [WilsonTimeSymmetries4D.ymExpect4D_add G hs β _ (hex a) (hex (-a))]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hu)
  nlinarith only [hminus, mul_le_mul_of_nonneg_left hplus (zero_le_one.trans hu),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr huC)]

end General

private lemma other_axis (i j : Fin 4) : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  exact (show ∀ a b : Fin 4, ∃ k : Fin 4, k ≠ a ∧ k ≠ b by decide) i j

section Fundamental

variable {M : ℕ} [NeZero M] {m R : ℕ} {a β : ℝ}

/-- The uncut SU(2) expectation, including the endpoint a = 2β. -/
theorem su2_annulus (he : M = 2 * m) (hm : 2 ≤ m) (hR : 1 ≤ R)
    (hβ : 0 < β) (ha : 0 ≤ a) (hmax : a ≤ 2 * β) :
    let s := charPlaq SU2Group su2FundRep
    ymExpect4D SU2Group s β (cube4 M)
      (fun U ↦ Real.exp (a * |annulusCondCentred SU2Group s β M R
        (plaqCubeCellField s) 0 U|)) ≤ 1 + Real.exp 50 := by
  intro s
  have h1 : s 1 = 2 := by simpa using charPlaq_one_dim su2FundRep
  have ht : ∀ g, |s g| ≤ s 1 := fun g ↦ by
    rw [h1]
    simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
  refine annulus_from_faces (continuous_charPlaq SU2Group su2FundRep)
    (show 0 < s 1 by rw [h1]; norm_num) ht ha ?_ hR
  intro p
  obtain ⟨ρ,hρ,hρ'⟩ := other_axis p.2.1.1 p.2.1.2
  change ymExpect4D SU2Group s β (cube4 M)
    (fun U ↦ Real.exp (a / s 1 * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ _
  rw [h1]
  have hM : 2 ≤ cube4 M ρ := by unfold cube4; omega
  exact su2_exp_plaquette_deficit_le_exp50_4D p he hm he hm ρ hρ hρ' hM hβ
    (by positivity) (by linarith)

/-- The full exponent of the fundamental SU(n) field on every even cube
of side at least four, simultaneously for every annulus radius. -/
theorem sun_annulus {n : ℕ} (hn : 2 ≤ n) (he : M = 2 * m) (hm : 2 ≤ m)
    (hR : 1 ≤ R) (hβ : 0 < β) (ha : 0 ≤ a) (hmax : a ≤ n * β) :
    let s := charPlaq (SUNGroup n) (sunFundRep n)
    ymExpect4D (SUNGroup n) s β (cube4 M)
      (fun U ↦ Real.exp (a * |annulusCondCentred (SUNGroup n) s β M R
        (plaqCubeCellField s) 0 U|)) ≤ 1 + Real.exp (25 * (n : ℝ) ^ 2) := by
  intro s
  have h1 : s 1 = (n : ℝ) := charPlaq_one_dim (sunFundRep n)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : ∀ g, |s g| ≤ s 1 := fun g ↦ by
    rw [h1]
    exact abs_charPlaq_le_dim _ _ _
  refine annulus_from_faces (continuous_charPlaq _ (sunFundRep n))
    (show 0 < s 1 by rw [h1]; exact hn') ht ha ?_ hR
  intro p
  obtain ⟨ρ,hρ,hρ'⟩ := other_axis p.2.1.1 p.2.1.2
  change ymExpect4D (SUNGroup n) s β (cube4 M)
    (fun U ↦ Real.exp (a / s 1 * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ _
  rw [h1]
  have hM : 2 ≤ cube4 M ρ := by unfold cube4; omega
  exact sun_exp_plaquette_deficit_le_exp25nsq_4D n p he hm he hm ρ hρ hρ' hM hβ
    (by positivity) ((div_le_iff₀ hn').mpr (by linarith))

end Fundamental

open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

section RemainingRadii
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (F : FaithfulGaugeCarrier G d)

/-- The extra R^4 pays for the remaining tail after insertion of the annulus weight. -/
def annulusCap (ε c : ℝ) (m R : ℕ) :=
  ballCap F ε 0 (2 * c * (R : ℝ) ^ 4 + (R : ℝ) ^ 4) m (2 * R)

def densityConstant (ε c : ℝ) :=
  (8 * Real.log 2 * (c / (2 * slope F)) + 3750 * Real.log 2 + 2 * c + 1) /
    (ε / 48 * slope F)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Beyond the full SU(2) plaquette exponent, every retained count obeys
a uniform O(1/m) bound after division by R^4. -/
theorem count_bound {ε c β : ℝ} (hε : 0 < ε)
    {m R : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hβ : slope F * m ≤ β)
    (hr : 2 * β < c * (R : ℝ) ^ 4) {j : ℕ} (hj : j < annulusCap F ε c m R) :
    (m : ℝ) * j ≤ densityConstant F ε c * (R : ℝ) ^ 4 := by
  have hs := slope_pos F
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : (m : ℝ) ≤ c / (2 * slope F) * (R : ℝ) ^ 4 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hs' : (seats (2 * R) : ℝ) ≤ 3750 * (R : ℝ) ^ 4 := by
    unfold seats
    push_cast
    have h := pow_le_pow_left₀ (by positivity)
      (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) 4
    linarith
  unfold annulusCap ballCap at hj
  have h := (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp hj)
  unfold densityConstant
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_left hx (show 0 ≤ 8 * Real.log 2 by positivity),
    mul_le_mul_of_nonneg_right hs' hl.le]

theorem retained_density (M : ℕ) [NeZero M] {ε c β : ℝ} (hε : 0 < ε)
    {m R : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hβ : slope F * m ≤ β) (hr : 2 * β < c * (R : ℝ) ^ 4)
    {U : Link4D (box M m) → G}
    (hU : U ∈ sparse F ε (2 * R) (annulusCap F ε c m R) (box M m)) (z : Site4D (box M m)) :
    (m : ℝ) * (((localPlaqs (2 * R) z).filter (fun p ↦ ε ≤ (d : ℝ) -
      F.wilsonPlaq (plaquetteHolonomy4D U p))).card : ℝ) ≤
      densityConstant F ε c * (R : ℝ) ^ 4 :=
  count_bound F hε hm hR hβ hr ((sparse_iff F ε _ _ U).mp hU z)

private lemma cut_comparison {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (β : ℝ)
    {W : (Link4D N → G) → ℝ} (hW : Integrable
      (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * W U) (linkHaar4D G N))
    {S : Set (Link4D N → G)} (hS : MeasurableSet S)
    {B : ℝ} (hB : ∀ U, |W U| ≤ B) :
    |ymExpect4D G F.wilsonPlaq β N W - ymExpect4D G F.wilsonPlaq β N (S.indicator W)| ≤
      B * ymExpect4D G F.wilsonPlaq β N (Sᶜ.indicator fun _ ↦ 1) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  let w := wilsonBoltzmann4D F.wilsonPlaq β (N := N)
  let μ := linkHaar4D G N
  have hz := wilsonPartition4D_pos G hs β N
  have h₁ : Integrable (fun U ↦ w U * S.indicator W U) μ := by
    convert hW.indicator hS using 1
    funext U
    by_cases hu : U ∈ S <;> simp [hu,w]
  have h₂ : Integrable (fun U ↦ w U * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) U) μ := by
    have hi : Integrable w μ := integrable_continuous_linkHaar4D G
      (continuous_wilsonBoltzmann4D G hs β)
    convert hi.indicator hS.compl using 1
    funext U
    by_cases hu : U ∈ S <;> simp [hu]
  have h := norm_integral_le_of_norm_le (μ := μ)
    (f := fun U ↦ w U * W U - w U * S.indicator W U) (h₂.const_mul B)
    (Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs]
      have hw : 0 < w U := wilsonBoltzmann4D_pos _ _ _
      by_cases hu : U ∈ S
      · simp [hu]
      · simp only [hu, Set.mem_compl_iff, not_false_eq_true, Set.indicator_of_mem,
          Set.indicator_of_notMem, mul_zero, sub_zero, mul_one, abs_mul, abs_of_pos hw]
        exact (mul_le_mul_of_nonneg_left (hB U) hw.le).trans_eq (mul_comm _ _))
  rw [Real.norm_eq_abs, integral_sub hW h₁, integral_const_mul] at h
  unfold ymExpect4D
  rw [← sub_div, abs_div, abs_of_pos hz, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hz.le

/-- A single threshold in m works for every annulus radius and every
nonnegative strength c. The decay includes the exponential insertion. -/
theorem annulus_radius_error (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      ∀ c : ℝ, 0 ≤ c → ∀ (ε₀ : ℝ) (R : ℕ), 1 ≤ R →
        let L := twoLoopTorusSide M (fun j ↦ j) m
        let W := annulusWeight F L β c ε₀ R
        let k := annulusCap F ε c m R
        |ymExpect4D G F.wilsonPlaq β (box M m) W -
          ymExpect4D G F.wilsonPlaq β (box M m)
            ((sparse F ε (2 * R) k (box M m)).indicator W)| ≤
          (2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4)) := by
  filter_upwards [weighted_escape F M hε 0] with m hm
  intro β hβ c hc ε₀ R hR L W k
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcut := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    F ε₀ (M := L) (R := R)).2.1
  have ha : Continuous (annulusIntegrand F L β c R) :=
    (continuous_const.mul (continuous_annulusCondCentred G hs β (R := R)
      (continuous_plaqCubeCellField hs) 0).abs).rexp
  have hi : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * W U)
      (linkHaar4D G (box M m)) := by
    convert (integrable_wB_mul hs β ha).indicator hcut using 1
    funext U
    unfold W annulusWeight
    by_cases h : U ∈ spanningCutSetGoodEvent4D F ε₀ L R <;> simp [h]
  have hb : ∀ U, |W U| ≤ Real.exp (2 * c * (R : ℝ) ^ 4) := by
    intro U
    unfold W annulusWeight
    by_cases h : U ∈ spanningCutSetGoodEvent4D F ε₀ L R
    · rw [Set.indicator_of_mem h]
      exact annulus_integrand_bound F L β hc hR U
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact (Real.exp_pos _).le
  refine (cut_comparison F β hi (sparse_meas F ε (2 * R) k) hb).trans ?_
  have hx := hm β hβ (2 * R) (2 * c * (R : ℝ) ^ 4 + (R : ℝ) ^ 4)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one, Real.exp_add] at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [mul_right_comm]
  exact hx

end RemainingRadii

abbrev fundamental : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- On the diagonal physical sequence the small-radius part of the annulus
clause holds with no retained-event hypothesis. The threshold uses the actual
coupling of the rung. -/
theorem su2_diagonal (M : ℕ) [NeZero M] (C : ℝ) (hC : 1 ≤ C)
    (ε₀ : ℝ) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope fundamental ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope fundamental ≤ δ j) :
    let F := fundamental
    let β := faithfulTwoLoopBetaSchedule F b δ
    ∀ j : ℕ, 1 ≤ j → ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) ^ 4 ≤ F.c_R * C * (2 * β j) →
      ymExpect4D SU2Group F.wilsonPlaq (β j) (box M j)
        (annulusWeight F (twoLoopTorusSide M (fun i ↦ i) j) (β j)
          (F.c_R * C)⁻¹ ε₀ R) ≤ 1 + Real.exp 50 := by
  intro F β j hj R hR hr
  let L := twoLoopTorusSide M (fun i ↦ i) j
  have hm : 2 ≤ 2 ^ j * dyadicConfBase M j := by
    have hd := dyadicConfBase_pos (NeZero.pos M) j
    have ht : 2 ≤ (2:ℕ)^j := by
      simpa using Nat.pow_le_pow_right (show (0:ℕ) < 2 by decide) hj
    exact ht.trans (Nat.le_mul_of_pos_right _ hd)
  have hβ : 0 < β j := lt_of_lt_of_le
    (mul_pos (slope_pos F) (Nat.cast_pos.mpr hj)) (schedule_floor F hb hδ j)
  have hpos : 0 < F.c_R * C := mul_pos F.hc_R_pos (zero_lt_one.trans_le hC)
  let a := (F.c_R * C)⁻¹ * (R : ℝ) ^ 4
  have ha : 0 ≤ a := by unfold a; positivity
  have hmax : a ≤ 2 * β j := (inv_mul_le_iff₀ hpos).mpr hr
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq SU2Group F.rep
  have hφ := continuous_plaqCubeCellField hs (N := cube4 L)
  have hw : Continuous (annulusIntegrand F L (β j) (F.c_R * C)⁻¹ R) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_annulusCondCentred SU2Group hs (β j) (R := R) hφ 0).abs)
  apply le_trans (le_abs_self _)
  refine (abs_ymExpect4D_le hs (β j) _ hw ?_).trans
    (su2_annulus (M := L) rfl hm hR hβ ha hmax)
  intro U
  unfold annulusWeight
  by_cases h : U ∈ All20FamiliesSpanningCutSetAndHlfFreeHoffB4D.spanningCutSetGoodEvent4D F ε₀ L R
  · rw [Set.indicator_of_mem h]
    exact (abs_of_pos (Real.exp_pos _)).le
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact (Real.exp_pos _).le

/-- A quantitative alternative at every radius on one physical sequence.
In the second range, the sparse numerator uses the original annulus
conditional means, with the rough count controlled around *every* site. -/
theorem su2_all_radii (M : ℕ) [NeZero M] (C : ℝ) (hC : 1 ≤ C)
    (ε₀ : ℝ) {ε : ℝ} (hε : 0 < ε) {b : ℝ} {δ : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope fundamental ≤ b)
    (hδ : ∀ j, -faithfulOneLoopSlope fundamental ≤ δ j) :
    let F := fundamental
    let β := faithfulTwoLoopBetaSchedule F b δ
    let c := (F.c_R * C)⁻¹
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      let W := annulusWeight F (twoLoopTorusSide M (fun i ↦ i) j) (β j) c ε₀ R
      let E := ymExpect4D SU2Group F.wilsonPlaq (β j) (box M j)
      let S := sparse F ε (2 * R) (annulusCap F ε c j R) (box M j)
      (c * (R : ℝ) ^ 4 ≤ 2 * β j ∧ E W ≤ 1 + Real.exp 50) ∨
      (2 * β j < c * (R : ℝ) ^ 4 ∧
        |E W - E (S.indicator W)| ≤ (2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4)) ∧
        ∀ U ∈ S, ∀ z : Site4D (box M j),
          (j : ℝ) * (((localPlaqs (2 * R) z).filter (fun p ↦ ε ≤ (2 : ℝ) -
            F.wilsonPlaq (plaquetteHolonomy4D U p))).card : ℝ) ≤
          densityConstant F ε c * (R : ℝ) ^ 4) := by
  intro F β c
  have hpos := mul_pos F.hc_R_pos (zero_lt_one.trans_le hC)
  filter_upwards [annulus_radius_error F M hε, eventually_ge_atTop 1] with j he hj
  intro R hR W E S
  rcases le_or_gt (c * (R : ℝ) ^ 4) (2 * β j) with h|h
  · exact Or.inl ⟨h, su2_diagonal M C hC ε₀ hb hδ j hj R hR ((inv_mul_le_iff₀ hpos).mp h)⟩
  have hy := schedule_floor F hb hδ j
  refine Or.inr ⟨h,he (β j) hy c (inv_nonneg.mpr hpos.le) ε₀ R hR,?_⟩
  intro U hu z
  simpa only [Nat.cast_ofNat] using retained_density F M hε hj hR hy h hu z

end
end Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
