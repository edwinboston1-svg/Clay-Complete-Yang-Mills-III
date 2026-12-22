import Aperanton.LayerEnergyOfSpacedWilsonObservations4D

/-!
# Exact conditional resampling of arbitrary sets of spacetime bonds

Each mask picks spatial bonds and temporal sites independently at
every time. An update samples all picked variables together with the
conditional density of the strip. Partial replica exchange tests when
two functions have zero conditional covariance. No independence
hypothesis on the frozen variables is required.
-/

noncomputable section

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D (History cost)
open Aperanton.ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D (haar_auto)
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D
  (pairing pairing_comm square_cost)
open Aperanton.LayerEnergyOfSpacedWilsonObservations4D (pairing_minus pairing_average)

namespace Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {f : D → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

structure Mask (S : Fin 3 → ℕ) where
  links : ℕ → Finset (Link3D S)
  sites : ℕ → Finset (Site3D S)

variable {S : Fin 3 → ℕ} {N : ℕ}
local notation "X" => Config S
local notation "D" => Field S
local notation "Ω" => History S N
local notation "Y" => C(Ω, ℝ)
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "π₂" => Measure.prod πN πN

variable (m : Mask S)

def Within (r m : Mask S) : Prop :=
  (∀ i, r.links i ⊆ m.links i) ∧ (∀ i, r.sites i ⊆ m.sites i)

theorem within_self : Within m m := ⟨fun _ ↦ Subset.rfl, fun _ ↦ Subset.rfl⟩

def splice (a b : Ω) : Ω := fun i ↦
  (fun e ↦ if e ∈ m.links i.val then (b i).1 e else (a i).1 e,
    fun y ↦ if y ∈ m.sites i.val then (b i).2 y else (a i).2 y)

def swap (z : Ω × Ω) := (splice m z.1 z.2, splice m z.2 z.1)

def Fixed (f : Ω → ℝ) := ∀ a b, f (splice m a b) = f a

theorem splice_cont : Continuous (fun z : Ω × Ω ↦ splice m z.1 z.2) := by
  apply continuous_pi
  intro i
  apply Continuous.prodMk
  · apply continuous_pi
    intro e
    split <;> fun_prop
  · apply continuous_pi
    intro y
    split <;> fun_prop

theorem swap_cont : Continuous (swap (N := N) m) :=
  (splice_cont m).prodMk ((splice_cont m).comp continuous_swap)

theorem splice_mul (a b c d : Ω) :
    splice m (a * c) (b * d) = splice m a b * splice m c d := by
  funext i
  apply Prod.ext
  · funext e
    by_cases h : e ∈ m.links i.val <;> simp [splice,h]
  · funext y
    by_cases h : y ∈ m.sites i.val <;> simp [splice,h]

theorem splice_twice (a b : Ω) : splice m (splice m a b) (splice m b a) = a := by
  funext i
  apply Prod.ext
  · funext e
    by_cases h : e ∈ m.links i.val <;> simp [splice,h]
  · funext y
    by_cases h : y ∈ m.sites i.val <;> simp [splice,h]

theorem swap_involutive : Function.Involutive (swap (N := N) m) :=
  fun z ↦ Prod.ext (splice_twice m z.1 z.2) (splice_twice m z.2 z.1)

theorem splice_over {r : Mask S} (h : Within r m) (a b c : Ω) :
    splice m (splice r a b) c = splice m a c := by
  funext i
  apply Prod.ext
  · funext e
    by_cases he : e ∈ r.links i.val
    · simp [splice, h.1 _ he]
    · simp [splice, he]
  · funext y
    by_cases hy : y ∈ r.sites i.val
    · simp [splice, h.2 _ hy]
    · simp [splice, hy]

variable [∀ i, NeZero (S i)]

theorem integral_swap {f : Ω × Ω → ℝ} (hf : Continuous f) :
    ∫ z, f (swap m z) ∂(πN).prod πN = ∫ z, f z ∂(πN).prod πN := by
  let _ : Measure.IsMulLeftInvariant (sliceHaar3D G S) := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulRightInvariant (sliceHaar3D G S) := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulLeftInvariant (siteHaar3D G S) := by unfold siteHaar3D; infer_instance
  let _ : Measure.IsMulRightInvariant (siteHaar3D G S) := by unfold siteHaar3D; infer_instance
  let _ : MeasurableMul X := inferInstance
  let _ : MeasurableMul (Site3D S → G) := inferInstance
  let _ : MeasurableMul D := inferInstance
  let _ : MeasurableMul Ω := inferInstance
  let _ : Measure.IsMulLeftInvariant ((sliceHaar3D G S).prod (siteHaar3D G S)) := inferInstance
  let _ : Measure.IsMulRightInvariant ((sliceHaar3D G S).prod (siteHaar3D G S)) := inferInstance
  let _ : (πN).IsMulLeftInvariant := by unfold product; infer_instance
  let _ : (πN).IsMulRightInvariant := by unfold product; infer_instance
  exact haar_auto ((πN).prod πN) (swap_cont m) (swap_involutive m) (fun a b ↦
    Prod.ext (splice_mul m a.1 a.2 b.1 b.2) (splice_mul m a.2 a.1 b.2 b.1)) hf

local notation "Ω₂" => Ω × Ω

def marginal (w : Ω → ℝ) (a : Ω) := ∫ b, w (splice m a b) ∂πN

def density (w : Ω → ℝ) (z : Ω₂) :=
  w z.1 * w (splice m z.1 z.2) / marginal m w z.1

variable {w : History S N → ℝ}

theorem marginal_cont (hw : Continuous w) : Continuous (marginal m w) :=
  continuous_integral_compact πN (fun a b ↦ w (splice m a b)) (hw.comp (splice_cont m))

theorem marginal_pos (hw : Continuous w) (hp : ∀ a, 0 < w a) (a) : 0 < marginal m w a := by
  let _ : (πN).IsOpenPosMeasure := by
    unfold product sliceHaar3D siteHaar3D
    infer_instance
  have hc : Continuous (fun b ↦ w (splice m a b)) :=
    (hw.comp (splice_cont m)).comp (f := fun b : Ω ↦ (a,b))
      (continuous_const.prodMk continuous_id)
  exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc) (fun b ↦ (hp _).le)
    (hp (splice m a a)).ne'

theorem marginal_fix {r : Mask S} (hu : Within r m) (a b) :
    marginal m w (splice r a b) = marginal m w a := by
  simp_rw [marginal, splice_over m hu]

theorem pair_cont (hw : Continuous w) (hp : ∀ a, 0 < w a) :
    Continuous (density m w) :=
  ((hw.comp continuous_fst).mul (hw.comp (splice_cont m))).div
    ((marginal_cont m hw).comp continuous_fst) fun _ ↦ (marginal_pos m hw hp _).ne'

theorem pair_pos (hw : Continuous w) (hp : ∀ a, 0 < w a) (z : Ω₂) :
    0 < density m w z := div_pos (mul_pos (hp _) (hp _)) (marginal_pos m hw hp _)

theorem pair_first (hw : Continuous w) (hp : ∀ a, 0 < w a) {f : Ω → ℝ} (hf : Continuous f) :
    ∫ z, density m w z * f z.1 ∂π₂ = ∫ a, w a * f a ∂πN := by
  have hc : Continuous (fun z ↦ density m w z * f z.1) :=
    (pair_cont m hw hp).mul (hf.comp continuous_fst)
  rw [integral_prod _ (cInt hc)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  change (∫ b, w a * w (splice m a b) / marginal m w a * f a ∂πN) = _
  rw [integral_mul_const, integral_div, integral_const_mul]
  change w a * marginal m w a / marginal m w a * f a = w a * f a
  rw [mul_div_cancel_right₀ _ (marginal_pos m hw hp _).ne']

def resample (hw : Continuous w) (hp : ∀ a, 0 < w a)
    (m : Mask S) (f : Y) : Y where
  toFun a := marginal m (fun b ↦ w b * f b) a / marginal m w a
  continuous_toFun := (marginal_cont m (hw.mul f.continuous)).div (marginal_cont m hw)
    (fun a ↦ (marginal_pos m hw hp a).ne')

variable (hw : Continuous w) (hp : ∀ a, 0 < w a)

theorem resample_fixed (f : Y) : Fixed m (resample hw hp m f) := by
  intro a b
  simp only [resample, ContinuousMap.coe_mk, marginal_fix m (within_self m)]

theorem cross_pair (f g : Y) :
    (∫ z, density m w z * (f z.1 * g (splice m z.1 z.2)) ∂π₂) =
      pairing w f (resample hw hp m g) := by
  have hc : Continuous (fun z ↦ density m w z * (f z.1 * g (splice m z.1 z.2))) :=
    (pair_cont m hw hp).mul ((f.continuous.comp continuous_fst).mul
      (g.continuous.comp (splice_cont m)))
  rw [integral_prod _ (cInt hc)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  change (∫ b, w a * w (splice m a b) / marginal m w a *
    (f a * g (splice m a b)) ∂πN) =
      w a * (f a * ((∫ b, w (splice m a b) * g (splice m a b) ∂πN) / marginal m w a))
  rw [← integral_div, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun b ↦ by ring)

/-- The two conditional replicas share the complement of the mask.
Exchanging only r leaves the product of the weights unchanged. -/
def Factor (r : Mask S) (w : Ω → ℝ) :=
  Within r m ∧ ∀ a b,
    w (splice r a b) * w (splice m (splice r a b) (splice r b a)) =
      w a * w (splice m a b)

omit [∀ i, NeZero (S i)] in
theorem factor_self : Factor m m w := by
  refine ⟨within_self m, fun a b ↦ ?_⟩
  rw [splice_twice, mul_comm]

theorem density_swap {r : Mask S} (h : Factor m r w) (z : Ω₂) :
    density m w (swap r z) = density m w z := by
  unfold density swap
  dsimp only
  rw [h.2, marginal_fix m h.1]

local notation "P" => resample hw hp m

theorem cross_cut {r : Mask S} (h : Factor m r w)
    {f g : Y} (hf : Fixed r f)
    (hg : ∀ a b, g (splice m (splice r a b) (splice r b a)) = g a) :
    pairing w f (P g) = pairing w f g := by
  have hh : Continuous (fun a ↦ f a * g a) := f.continuous.mul g.continuous
  rw [← cross_pair m hw hp, pairing, ← pair_first m hw hp hh]
  have hc : Continuous (fun z ↦ density m w z * (f z.1 * g (splice m z.1 z.2))) :=
    (pair_cont m hw hp).mul ((f.continuous.comp continuous_fst).mul
      (g.continuous.comp (splice_cont m)))
  rw [← integral_swap r hc]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [density_swap m h]
  change density m w z * (f (splice r z.1 z.2) *
    g (splice m (splice r z.1 z.2) (splice r z.2 z.1))) = _
  rw [hf _ _, hg]

theorem projection (f g : Y) (hg : Fixed m g) :
    pairing w g (P f) = pairing w g f :=
  cross_cut m hw hp (factor_self m) hg fun _ _ ↦ congrArg f (splice_twice m _ _)

theorem resample_symm (f g : Y) : pairing w f (P g) = pairing w g (P f) := by
  rw [pairing_comm w f, ← projection m hw hp f _ (resample_fixed m hw hp g),
    pairing_comm, projection m hw hp g _ (resample_fixed m hw hp f), pairing_comm]

theorem best (f g : Y) (hg : Fixed m g) :
    cost πN w f (P f) + cost πN w (P f) g = cost πN w f g := by
  have he := projection m hw hp f _ (resample_fixed m hw hp f)
  have hh := projection m hw hp f g hg
  rw [pairing_comm w _ f] at he
  rw [pairing_comm w g, pairing_comm w g] at hh
  rw [square_cost hw, square_cost hw, square_cost hw, he, hh]
  ring

private lemma iAdd {T : Type*} [MeasurableSpace T] {μ : Measure T} {f g : T → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun a ↦ f a + g a) μ := hf.add hg

theorem resample_step (f g v : Y) (hv : Fixed m v) :
    cost πN w f (P g) ≤ cost πN w f g + cost πN w f v := by
  let u := P g
  have hu : Fixed m u := resample_fixed m hw hp g
  have hvu : Fixed m (v - u) := by
    intro a b
    change v (splice m a b) - u (splice m a b) = v a - u a
    rw [hv a b, hu a b]
  have hi (p : Y) : Integrable (fun a ↦ w a * ((v - u) a * p a)) πN :=
    cInt (hw.mul ((v - u).continuous.mul p.continuous))
  have he : pairing w (v - u) g - pairing w (v - u) u = 0 :=
    sub_eq_zero.mpr (projection m hw hp g _ hvu).symm
  unfold pairing at he
  rw [← integral_sub (hi g) (hi u)] at he
  change cost πN w f u ≤ _
  have hc (p : Y) : Integrable (fun a ↦ w a * (f a - p a) ^ 2) πN :=
    cInt (hw.mul ((f.continuous.sub p.continuous).pow 2))
  have hz := ((hi g).sub' (hi u)).const_mul 2
  unfold cost
  rw [← integral_add (hc g) (hc v)]
  have hh := integral_mono (hc u) (iAdd (iAdd (hc g) (hc v)) hz) (fun a ↦ by
    simp only [ContinuousMap.sub_apply]
    nlinarith only [mul_nonneg (hp a).le (sq_nonneg ((g a - u a) - (f a - v a)))])
  rwa [integral_add (iAdd (hc g) (hc v)) hz, integral_const_mul, he, mul_zero, add_zero] at hh

open Aperanton.LayerEnergyOfSpacedWilsonObservations4D (average)

/-- Conditional orthogonality of every earlier observation to every
later one permits an inverse-square estimate. The last observation
enters the cost, but is absent from the average. -/
theorem cut_energy {n : ℕ} (hn : 0 < n) (F : ℕ → Y)
    (h : ∀ i < n, ∀ j ≤ n, i < j → pairing w (F i) (P (F j)) = pairing w (F i) (F j)) :
    (n : ℝ) ^ 2 * cost πN w (average n F) (P (average n F)) ≤
      ∑ i ∈ range n, cost πN w (F i) (F (i + 1)) := by
  let E (f g : Y) := pairing w f g - pairing w f (P g)
  have symm (f g) : E f g = E g f := by
    unfold E
    rw [pairing_comm w f g, resample_symm m hw hp]
  have mean (g) : E (average n F) g = (n : ℝ)⁻¹ * ∑ i ∈ range n, E (F i) g := by
    unfold E
    rw [pairing_average hw, pairing_average hw, sum_sub_distrib, mul_sub]
  have diag (f) : E f f = cost πN w f (P f) := by
    have he := projection m hw hp f _ (resample_fixed m hw hp f)
    rw [pairing_comm w _ f] at he
    rw [square_cost hw, he]
    unfold E
    ring
  have sum (i) (hi : i ∈ range n) :
      E (F i) (average n F) = (n : ℝ)⁻¹ * E (F i) (F i) := by
    rw [symm, mean, sum_eq_single_of_mem i hi]
    intro j hj hne
    rcases lt_or_gt_of_ne hne with hji|hij
    · exact sub_eq_zero.mpr (h j (mem_range.mp hj) i (mem_range.mp hi).le hji).symm
    · rw [symm]
      exact sub_eq_zero.mpr (h i (mem_range.mp hi) j (mem_range.mp hj).le hij).symm
  have hs : (∑ i ∈ range n, E (F i) (average n F)) =
      ∑ i ∈ range n, (n : ℝ)⁻¹ * E (F i) (F i) := sum_congr rfl sum
  rw [← diag, mean, hs, ← Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, ← mul_assoc, sq, mul_assoc (n : ℝ) (n : ℝ), mul_inv_cancel₀ hn',
    mul_one, mul_inv_cancel₀ hn', one_mul]
  refine sum_le_sum fun i hi ↦ ?_
  let f := F i
  let g := F (i + 1)
  have hx : 0 ≤ cost πN w (P f) g :=
    integral_nonneg fun _ ↦ mul_nonneg (hp _).le (sq_nonneg _)
  have he := projection m hw hp f _ (resample_fixed m hw hp f)
  rw [pairing_comm w _ f] at he
  have hh : pairing w f (P g) = pairing w f g :=
    h i (mem_range.mp hi) _ (mem_range.mp hi) (Nat.lt_succ_self i)
  rw [square_cost hw, he, pairing_comm w (P f) g, resample_symm m hw hp g f, hh] at hx
  change E f f ≤ cost πN w f g
  rw [square_cost hw]
  unfold E
  linarith only [hx]

end Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
