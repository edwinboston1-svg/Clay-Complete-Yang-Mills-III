/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.RowsOfWordsAndLoopsTiedToTheirOwnTermsInTheTarget4D
import Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D

/-!
# The cost of a single Wilson trial against the full incoming law

The upper bound averages the exponentials for six separate incident
faces by convexity. For the reverse bound pair each group element with
its inverse and use the defining SU(2) trace identity. Both estimates
produce the same Haar integral. It cancels in the comparison between
two environments at a common trial, without an angular cap.
-/

namespace Aperanton.AUniformTrialDensityComparisonForTheWilsonStar4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.Peristrophe
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D (intC)
open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D (W W_cont W_pos)

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "ν" => probHaar G₂

def aligned (β : ℝ) := ∫ g : G₂, Real.exp (6*β*χ g) ∂ν

theorem tangent (a b : ℝ) : Real.exp a * (b - a + 1) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rwa [← Real.exp_add, show a + (b-a) = b by ring] at h

theorem six {ι : Type*} (s : Finset ι) (hs : s.card = 6) (f : ι → ℝ) :
    6 * Real.exp (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.exp (6*f i) := by
  let a := ∑ i ∈ s, f i
  have h := Finset.sum_le_sum (s := s) (fun i _ ↦ tangent a (6*f i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, hs] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  unfold a at h
  linarith only [h]

theorem paired {a b c : ℝ} (h : 2 * a ≤ b + c) :
    2*Real.exp a ≤ Real.exp b + Real.exp c := by
  linarith only [tangent a b, tangent a c, mul_le_mul_of_nonneg_left h (Real.exp_pos a).le]

section Star
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
local notation "E" => Link4D N
local notation "Φ" => (E → G₂)

theorem star_shape (hN : ∀ j, 2 ≤ N j) (e : E) (U : Φ)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e) :
    ∃ v : G₂, χ (plaquetteHolonomy4D U p) = χ v ∧
      ∀ g : G₂, χ (plaquetteHolonomy4D (linkMul e g U) p) = χ (v * g) := by
  rcases plaquetteHolonomy4D_linkMul_shape hN e U hp with
    ⟨P, Q, he, hg⟩ | ⟨P, Q, he, hg⟩
  · refine ⟨Q * P, ?_, fun g ↦ ?_⟩
    · rw [← he, su2_charPlaq_comm]
    rw [hg, su2_charPlaq_cyclic, su2_charPlaq_comm g]
  refine ⟨(Q * P)⁻¹, ?_, fun g ↦ ?_⟩
  · rw [← he, charPlaq_inv, su2_charPlaq_comm]
  rw [hg, su2_charPlaq_cyclic, ← charPlaq_inv G₂ su2FundRep (g⁻¹ * (Q * P)), mul_inv_rev,
    inv_inv]

theorem star_cont (e : E) (U : Φ) :
    Continuous (fun g : G₂ ↦ stapleSum e (linkMul e g U)) := by
  refine (continuous_stapleSum e).comp (continuous_pi fun l ↦ ?_)
  by_cases h : l = e
  · simp only [linkMul, h, ↓reduceIte]
    exact continuous_id.mul continuous_const
  simp only [linkMul, ite_eq_right h]
  exact continuous_const

theorem star_inv (hN : ∀ j, 2 ≤ N j) (e : E) (U : Φ) (g : G₂) :
    stapleSum e (linkMul e g U) + stapleSum e (linkMul e g⁻¹ U) = stapleSum e U * χ g := by
  unfold stapleSum
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨v, hv, he⟩ := star_shape hN e U hp
  rw [he, he, hv, Aperanton.RowsTiedToTheirOwnTerms4D.char_mul_char]

def tilted (β : ℝ) (e : E) (U : Φ) (g : G₂) :=
  Real.exp (β * stapleSum e (linkMul e g U))

theorem tilted_cont (β : ℝ) (e : E) (U : Φ) : Continuous (tilted β e U) :=
  Real.continuous_exp.comp (continuous_const.mul (star_cont e U))

theorem aligned_cont (β : ℝ) : Continuous (fun g : G₂ ↦ Real.exp (6*β*χ g)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G₂ su2FundRep))

theorem aligned_pos (β : ℝ) : 0 < aligned β := by
  unfold aligned
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (intC (aligned_cont β))]
  rw [show Function.support (fun g ↦ Real.exp (6*β*χ g)) = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne', measure_univ]
  exact one_pos

theorem star_upper (hN : ∀ j, 2 ≤ N j) (β : ℝ) (e : E) (U : Φ) :
    (∫ g, tilted β e U g ∂ν) ≤ aligned β := by
  let s := linkStaplePlaquettes N e
  let v := fun (p : Plaquette4D N) (g : G₂) ↦
    Real.exp (6*β*χ (plaquetteHolonomy4D (linkMul e g U) p))
  have hs : s.card = 6 := card_linkStaplePlaquettes hN e
  have hv (p) (hp : p ∈ s) : Continuous (v p) ∧ (∫ g, v p g ∂ν) = aligned β := by
    obtain ⟨w, _, hw⟩ := star_shape hN e U hp
    have he : v p = fun g ↦ Real.exp (6*β*χ (w*g)) := by funext g; unfold v; rw [hw]
    rw [he]
    exact ⟨(aligned_cont β).comp (continuous_const.mul continuous_id),
      integral_mul_left_eq_self (fun g ↦ Real.exp (6*β*χ g)) w⟩
  have hm (g) : 6 * tilted β e U g ≤ ∑ p ∈ s, v p g := by
    unfold tilted stapleSum
    rw [Finset.mul_sum]
    simpa only [v, mul_assoc] using six s hs
      (fun p ↦ β * χ (plaquetteHolonomy4D (linkMul e g U) p))
  have hi : (∫ g, 6 * tilted β e U g ∂ν) ≤ ∫ g, ∑ p ∈ s, v p g ∂ν :=
    integral_mono (intC ((tilted_cont β e U).const_mul 6))
      (intC (continuous_finsetSum s fun p hp ↦ (hv p hp).1)) hm
  rw [integral_const_mul, integral_finsetSum s (fun p hp ↦ intC (hv p hp).1),
    Finset.sum_congr rfl (fun p hp ↦ (hv p hp).2), Finset.sum_const, hs, nsmul_eq_mul] at hi
  norm_num only [Nat.cast_ofNat] at hi
  linarith only [hi]

theorem averaged {F G : G₂ → ℝ} {b c : ℝ}
    (cf : Continuous F) (cg : Continuous G)
    (h : ∀ g, 2 * (b * F g) ≤ c * (G g + G g⁻¹)) :
    b * (∫ g, F g ∂ν) ≤ c * ∫ g, G g ∂ν := by
  have ci : Continuous (fun g : G₂ ↦ G g⁻¹) := cg.comp continuous_inv
  have hi : (∫ g, 2 * (b * F g) ∂ν) ≤ ∫ g, c * (G g + G g⁻¹) ∂ν :=
    integral_mono (intC ((cf.const_mul b).const_mul 2)) (intC ((cg.add ci).const_mul c)) h
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (intC cg) (intC ci), integral_inv_eq_self G ν] at hi
  linarith only [hi]

set_option maxHeartbeats 450000 in
-- Combine inverse traces with the convex comparison on the six-face star.
/-- Lower comparison for the *ratio* at the selected trial. Inserting a
lower bound on the untilted integral alone would lose a factor. -/
theorem star_lower (hN : ∀ j, 2 ≤ N j) {β : ℝ} (hb : 0 ≤ β) (e : E) (U : Φ) :
    Real.exp (-12 * β) * aligned β ≤
      Real.exp (-(β * stapleSum e U)) * ∫ g, tilted β e U g ∂ν := by
  let c := Real.exp (-(β * stapleSum e U))
  let b := Real.exp (-12 * β)
  have hx (g : G₂) : 2 * (b * Real.exp (6*β*χ g)) ≤
      c * (tilted β e U g + tilted β e U g⁻¹) := by
    unfold b c tilted
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply paired
    have hu := (abs_le.mp (abs_stapleSum_le hN e U)).2
    have hg := (abs_le.mp (su2_abs_charPlaq_le_two g)).2
    have he := star_inv hN e U g
    linarith only [mul_nonneg hb (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hg)),
      congrArg (fun x : ℝ ↦ β*x) he]
  exact averaged (aligned_cont β) (tilted_cont β e U) hx

theorem raw_comparison (hN : ∀ j, 2 ≤ N j) {β : ℝ} (hb : 0 ≤ β) (e : E) (U : Φ) :
    wilsonBoltzmann4D χ β U * (Real.exp (-12 * β) * aligned β) ≤
      (∫ g : G₂, wilsonBoltzmann4D χ β (linkMul e g U) ∂ν) ∧
    (∫ g : G₂, wilsonBoltzmann4D χ β (linkMul e g U) ∂ν) ≤
      wilsonBoltzmann4D χ β U * (Real.exp (12 * β) * aligned β) := by
  have he (g : G₂) : wilsonBoltzmann4D χ β (linkMul e g U) =
      wilsonBoltzmann4D χ β U * (Real.exp (-(β * stapleSum e U)) * tilted β e U g) := by
    rw [wilsonBoltzmann4D_linkMul_eq, tilted, ← Real.exp_add]
    unfold linkMulDeltaAction stapleSum
    rw [Finset.sum_sub_distrib, mul_sub]
    congr 2
    ring
  simp_rw [he, integral_const_mul]
  have hw := (wilsonBoltzmann4D_pos χ β U).le
  have hc : Real.exp (-(β * stapleSum e U)) ≤ Real.exp (12 * β) := by
    have ht := (abs_le.mp (abs_stapleSum_le hN e U)).1
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hb])
  exact ⟨mul_le_mul_of_nonneg_left (star_lower hN hb e U) hw,
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (star_upper hN β e U) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hc (aligned_pos β).le)) hw⟩

end Star

section Record

variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "π₀" => linkHaar4D G₂ N

theorem raw_pin (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (z : G₂) (U : Ω) :
    W β h e z U * (Real.exp (-12 * β) * aligned β) ≤ (∫ g, W β h e g U ∂ν) ∧
    (∫ g, W β h e g U ∂ν) ≤ W β h e z U * (Real.exp (12 * β) * aligned β) := by
  have eq (g : G₂) : linkMul e g (pin h e z U) = pin h e (g*z) U := by
    funext l
    by_cases hl : l = e <;> simp [linkMul, pin, hl]
  have hz := raw_comparison («N» := N) (fun _ ↦ hM) hb e (pin h e z U)
  simp_rw [eq] at hz
  have hi : (∫ g, W β h e (g*z) U ∂ν) = (∫ g, W β h e g U ∂ν) :=
    integral_mul_right_eq_self (fun g ↦ W β h e g U) z
  rw [← hi]
  exact hz

theorem average_bounds {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    (F : G₂ → Y → ℝ) (z : G₂) (a b : ℝ)
    (cf : Continuous (fun p : G₂ × Y ↦ F p.1 p.2))
    (h : ∀ y, F z y * a ≤ (∫ g, F g y ∂ν) ∧ (∫ g, F g y ∂ν) ≤ F z y * b) :
    (∫ y, F z y ∂μ) * a ≤ (∫ g, ∫ y, F g y ∂μ ∂ν) ∧
    (∫ g, ∫ y, F g y ∂μ ∂ν) ≤ (∫ y, F z y ∂μ) * b := by
  have cq : Continuous (fun y ↦ ∫ g, F g y ∂ν) :=
    continuous_integral_compact ν _ (cf.comp (continuous_snd.prodMk continuous_fst))
  have cz : Continuous (F z) := cf.comp (continuous_const.prodMk continuous_id)
  have hh : (∫ g, ∫ y, F g y ∂μ ∂ν) = ∫ y, ∫ g, F g y ∂ν ∂μ :=
    integral_integral_swap (intC cf)
  rw [hh, ← integral_mul_const a, ← integral_mul_const b]
  exact ⟨integral_mono (intC (cz.mul continuous_const)) (intC cq) (fun y ↦ (h y).1),
    integral_mono (intC cq) (intC (cz.mul continuous_const)) (fun y ↦ (h y).2)⟩

set_option maxHeartbeats 550000 in
-- Change the integration order and compare both normalized fields on the full torus.
/-- The same constant works in the numerator and denominator for
any nonnegative observable missing the trial, including a joint tilt. -/
theorem parent_bounds (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (he : h e = none) (z : G₂) {f : Ω → ℝ} (hf : Continuous f)
    (hn : ∀ U, 0 ≤ f U) (hm : Misses e f) :
    mass β h e f z * (Real.exp (-12 * β) * aligned β) ≤ parent β h f ∧
    parent β h f ≤ mass β h e f z * (Real.exp (12 * β) * aligned β) := by
  let F := fun g U ↦ W β h e g U * f (pin h e g U)
  have cf : Continuous (fun a : G₂ × Ω ↦ F a.1 a.2) :=
    ((continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β).mul hf).comp
      (pin_joint h e)
  have fr (g : G₂) (U : Ω) : f (pin h e g U) = f (pin h e z U) := by
    have heq := hm (pin h e z U) (z⁻¹ * g)
    rwa [← pin_right, mul_inv_cancel_left] at heq
  have hx (U : Ω) : (∫ g, F g U ∂ν) = (∫ g, W β h e g U ∂ν) * f (pin h e z U) := by
    unfold F
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun g ↦ congrArg (W β h e g U * ·) (fr g U))
  rw [parent_mass β h e he hf]
  refine average_bounds (μ := π₀) F z _ _ cf ?_
  intro U
  rw [hx]
  change (W β h e z U * f (pin h e z U)) * _ ≤ _ ∧
    _ ≤ (W β h e z U * f (pin h e z U)) * _
  rw [mul_right_comm (W β h e z U) (f _) (Real.exp (-12 * β) * aligned β),
    mul_right_comm (W β h e z U) (f _) (Real.exp (12 * β) * aligned β)]
  exact ⟨mul_le_mul_of_nonneg_right (raw_pin hM hb h e z U).1 (hn _),
    mul_le_mul_of_nonneg_right (raw_pin hM hb h e z U).2 (hn _)⟩

theorem divide {a b A B t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 < A)
    (_ht : 0 < t) {β : ℝ}
    (hu : A ≤ a * (Real.exp (12 * β) * t)) (hl : b * (Real.exp (-12 * β) * t) ≤ B) :
    b / a ≤ Real.exp (24*β) * (B / A) := by
  rw [← mul_div_assoc, div_le_div_iff₀ ha hA]
  calc
    _ ≤ b * (a * (Real.exp (12 * β)*t)) := mul_le_mul_of_nonneg_left hu hb
    _ = Real.exp (24*β) * (b * (Real.exp (-12 * β)*t)) * a := by
      rw [show (12:ℝ)*β = 24*β + -12 * β by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le) ha.le

/-- The denominator may include the entire exponential tilt. The
positive observable in the numerator must also miss the fresh link. -/
theorem trial_forecast (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (he : h e = none) (z : G₂) {d f : Ω → ℝ}
    (cd : Continuous d) (hd : ∀ U, 0 < d U) (md : Misses e d)
    (cf : Continuous f) (hf : ∀ U, 0 ≤ f U) (mf : Misses e f) :
    mass β h e (fun U ↦ d U * f U) z / mass β h e d z ≤
      Real.exp (24*β) * (parent β h (fun U ↦ d U * f U) / parent β h d) := by
  have ht := aligned_pos β
  have dp := mass_pos β h e cd hd z
  have ha := parent_bounds hM hb h e he z cd (fun U ↦ (hd U).le) md
  have hp : 0 < parent β h d :=
    (mul_pos dp (mul_pos (Real.exp_pos _) ht)).trans_le ha.1
  have hn (U) : 0 ≤ d U * f U := mul_nonneg (hd U).le (hf U)
  have hm : Misses e (fun U ↦ d U * f U) :=
    fun U g ↦ congrArg₂ (· * ·) (md U g) (mf U g)
  have hb' : 0 ≤ mass β h e (fun U ↦ d U * f U) z :=
    integral_nonneg fun U ↦ mul_nonneg (W_pos β h e z U).le (hn _)
  exact divide dp hb' hp ht ha.2 (parent_bounds hM hb h e he z (cd.mul cf) hn hm).1

/-- Apply both comparisons at the same trial with the actual two
heads and their joint exponential, even for an incomplete record. -/
theorem both_forecasts {n : ℕ} (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    (h : L → Option G₂) (e : L) (he : h e = none) (z : G₂)
    (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool) (x : Fin n → Site4D N)
    (hx : ∀ j, R / 2 + 2 < torusInfDist M (x j) e.1)
    {f : Ω → ℝ} (cf : Continuous f) (hf : ∀ U, 0 ≤ f U) (mf : Misses e f) :
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    mass β h e f z / mass β h e (fun _ ↦ 1) z ≤
      Real.exp (24*β) * (parent β h f / parent β h (fun _ ↦ 1)) ∧
    mass β h e (fun U ↦ T U * f U) z / mass β h e T z ≤
      Real.exp (24*β) * (parent β h (fun U ↦ T U * f U) / parent β h T) := by
  intro T
  have ht : Misses e T :=
    fun U g ↦ congrArg Real.exp ((both_miss β R c b ε x e hx).2 U g)
  constructor
  · simpa only [one_mul] using trial_forecast hM hb h e he z
      (d := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos) (fun _ _ ↦ rfl) cf hf mf
  exact trial_forecast hM hb h e he z (Real.continuous_exp.comp (source_cont β R c b ε x))
    (fun _ ↦ Real.exp_pos _) ht cf hf mf

open scoped Classical in
/-- Faces for which the change of the character can depend on the
completion. This definition counts neither fixed faces nor untouched
faces. All already pinned links remain in h. -/
def activeFaces (h : L → Option G₂) (e : L) :=
  Finset.univ.filter fun p : Plaquette4D N ↦
    ∃ (z v : G₂) (U V : Ω),
      χ (plaquetteHolonomy4D (pin h e z U) p) + χ (plaquetteHolonomy4D (pin h e v V) p) ≠
      χ (plaquetteHolonomy4D (pin h e v U) p) + χ (plaquetteHolonomy4D (pin h e z V) p)

theorem active_cross {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (z v : G₂) (U V : Ω) :
    W β h e z U * W β h e v V ≤ Real.exp (8*β*(activeFaces h e).card) *
      (W β h e v U * W β h e z V) := by
  classical
  let A := fun g u p ↦ χ (plaquetteHolonomy4D (pin h e g u) p)
  let d := fun p ↦ (A z U p + A v V p) - (A v U p + A z V p)
  have hl (p) : d p ≤ 8 := by
    have hx (g u) : |A g u p| ≤ 2 := su2_abs_charPlaq_le_two _
    unfold d
    linarith only [(abs_le.mp (hx z U)).2, (abs_le.mp (hx v V)).2,
      (abs_le.mp (hx v U)).1, (abs_le.mp (hx z V)).1]
  have he : (∑ p ∈ activeFaces h e, d p) = ∑ p, d p := by
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    apply sub_eq_zero.mpr
    by_contra hc
    exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z,v,U,V,hc⟩)
  have hu := Finset.sum_le_sum (s := activeFaces h e) (fun p _ ↦ hl p)
  rw [he, Finset.sum_const, nsmul_eq_mul] at hu
  unfold d at hu
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hu
  unfold W wilsonBoltzmann4D
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  unfold wilsonAction4D
  unfold A at hu
  linarith only [mul_le_mul_of_nonneg_left hu hb]

theorem active_mass {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (z v : G₂) {f d : Ω → ℝ}
    (cf : Continuous f) (hf : ∀ U, 0 ≤ f U) (mf : Misses e f)
    (cd : Continuous d) (hd : ∀ U, 0 ≤ d U) (md : Misses e d) :
    mass β h e f z * mass β h e d v ≤ Real.exp (8*β*(activeFaces h e).card) *
      (mass β h e f v * mass β h e d z) := by
  let B := fun g (k : Ω → ℝ) U ↦ W β h e g U * k (pin h e g U)
  let c := Real.exp (8*β*(activeFaces h e).card)
  have cb (g) {k : Ω → ℝ} (ck : Continuous k) : Continuous (B g k) :=
    (W_cont β h e g).mul (ck.comp (pin_cont h e g))
  have eq (k : Ω → ℝ) (hk : Misses e k) (U) : k (pin h e z U) = k (pin h e v U) := by
    have hq := hk (pin h e v U) (v⁻¹*z)
    rwa [← pin_right, mul_inv_cancel_left] at hq
  have ca : Continuous (fun p : Ω × Ω ↦ B z f p.1 * B v d p.2) :=
    ((cb z cf).comp continuous_fst).mul ((cb v cd).comp continuous_snd)
  have ck : Continuous (fun p : Ω × Ω ↦ B v f p.1 * B z d p.2) :=
    ((cb v cf).comp continuous_fst).mul ((cb z cd).comp continuous_snd)
  have hi : (∫ p : Ω × Ω, B z f p.1 * B v d p.2 ∂Measure.prod π₀ π₀) ≤
      ∫ p : Ω × Ω, c * (B v f p.1 * B z d p.2) ∂Measure.prod π₀ π₀ := by
    refine integral_mono (intC ca) (intC (ck.const_mul c)) ?_
    rintro ⟨u,w⟩
    change B z f u * B v d w ≤ c * (B v f u * B z d w)
    unfold B
    rw [eq f mf u, eq d md w, mul_mul_mul_comm (W β h e z u),
      mul_mul_mul_comm (W β h e v u), ← mul_assoc c]
    exact mul_le_mul_of_nonneg_right (active_cross hb h e z v u w) (mul_nonneg (hf _) (hd _))
  rw [integral_const_mul, integral_prod_mul (B z f) (B v d),
    integral_prod_mul (B v f) (B z d)] at hi
  exact hi

/-- A second conversion for a nearly held star. Use the smaller
of this estimate and the aligned integral estimate. -/
theorem active_forecast (hM : 2 ≤ M) {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (he : h e = none) (z : G₂) {f d : Ω → ℝ}
    (cf : Continuous f) (hf : ∀ U, 0 ≤ f U) (mf : Misses e f)
    (cd : Continuous d) (hd : ∀ U, 0 < d U) (md : Misses e d) :
    mass β h e f z / mass β h e d z ≤ Real.exp (8*β*(activeFaces h e).card) *
      (parent β h f / parent β h d) := by
  have ha := mass_pos β h e cd hd z
  have hp : 0 < parent β h d :=
    (mul_pos ha (mul_pos (Real.exp_pos _) (aligned_pos β))).trans_le
      (parent_bounds hM hb h e he z cd (fun U ↦ (hd U).le) md).1
  rw [← mul_div_assoc, div_le_div_iff₀ ha hp, parent_mass β h e he cd,
    parent_mass β h e he cf, mul_assoc, ← integral_mul_const, ← integral_const_mul,
    ← integral_const_mul]
  exact integral_mono (intC ((mass_cont β h e cd).const_mul _))
    (intC (((mass_cont β h e cf).mul continuous_const).const_mul _))
    (fun v ↦ active_mass hb h e z v cf hf mf cd (fun U ↦ (hd U).le) md)

theorem active_subset (h : L → Option G₂) (e : L) :
    activeFaces h e ⊆ linkStaplePlaquettes N e := by
  classical
  intro p hp
  obtain ⟨_, z, v, U, V, hc⟩ := Finset.mem_filter.mp hp
  by_contra hn
  have hi (u : Ω) : plaquetteHolonomy4D (pin h e z u) p =
      plaquetteHolonomy4D (pin h e v u) p := by
    have he : linkMul e (z*v⁻¹) (pin h e v u) = pin h e z u := by
      funext l
      by_cases hl : l = e <;> simp [hl, linkMul, pin]
    rw [← he, plaquetteHolonomy4D_linkMul_of_not_mem_staple e _ _ hn]
  exact hc (by rw [hi U, hi V])

theorem active_count (hM : 2 ≤ M) (h : L → Option G₂) (e : L) :
    (activeFaces h e).card ≤ 6 :=
  (Finset.card_le_card (active_subset h e)).trans_eq
    (card_linkStaplePlaquettes («N» := N) (fun _ ↦ hM) e)

open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D (score W_deriv)
open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

theorem score_constant {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (he : activeFaces h e = ∅) (z : G₂) (i : Fin 3) (U V : Ω) :
    score β h e z i U = score β h e z i V := by
  have hx (v : G₂) : W β h e v U * W β h e z V = W β h e v V * W β h e z U := by
    have ha := active_cross hb h e v z U V
    have hd := active_cross hb h e z v U V
    simp only [he, Finset.card_empty, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at ha hd
    rw [mul_comm (W β h e v V)]
    exact le_antisymm ha hd
  have hu := (W_deriv β h e z i U).mul_const (W β h e z V)
  simp_rw [hx] at hu
  have hh := hu.unique ((W_deriv β h e z i V).mul_const (W β h e z U))
  apply mul_left_cancel₀ (mul_pos (W_pos β h e z U) (W_pos β h e z V)).ne'
  linarith only [hh]

/-- No mixed term survives a fully held star. The insertions may still
read arbitrarily many of the other free links. -/
theorem zero_currents {β : ℝ} (hb : 0 ≤ β) (h : L → Option G₂) (e : L)
    (he : activeFaces h e = ∅) (z : G₂) (i : Fin 3) (X T : Ω → ℝ) :
    let a := mass β h e (fun _ ↦ 1) z
    let b := mass β h e T z
    let x := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z i
    let db := flux β h e T z i
    let dx := flux β h e X z i
    likeCurrent a b da db = 0 ∧ signedCurrent a b x da db dx = 0 := by
  have eq (f : Ω → ℝ) : flux β h e f z i = score β h e z i 1 * mass β h e f z := by
    unfold flux mass
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    change W β h e z U * (score β h e z i U * f (pin h e z U)) =
      score β h e z i 1 * (W β h e z U * f (pin h e z U))
    rw [score_constant hb h e he z i U 1, mul_left_comm]
  simp only [eq, signedCurrent, likeCurrent]
  constructor <;> ring

end Record
end
end Aperanton.AUniformTrialDensityComparisonForTheWilsonStar4D
