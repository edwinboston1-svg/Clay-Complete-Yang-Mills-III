import Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D

/-!
# Spectral weight detected by straight Wilson transports

Fix any disjoint family of straight spatial segments of length at least
8192 j². The test family may have arbitrary finite size. Each of its
members may use the whole vector of ordered products. The only norm
constraint is the Bessel bound in the squared vacuum measure.

At each starting field apply the likelihood bound on the middle slice
to one linear combination, with the predictions themselves as coefficients.
This bounds the sum of the squared predictions without a dimension factor.
Use reversibility to read that sum in the Gram eigenbasis. Suppressing
the top mode gives a bound for the part of the retained thermal trace
seen by the test family, with its original eigenvalue multiplicities.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (mean packet packet_cont packet_norm mean_cont transition_joint stationary)
open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D (Triple)
open Aperanton.StraightTransportsBetweenTwoPrescribedWilsonSlices4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace band_bound)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
  (space label)

namespace Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Tests

theorem via_reference {a x b d : ℝ} (h : Window d a x) (h' : Window d b x) :
    Window (2 * d) a b := by
  constructor
  · have hu := mul_le_mul_of_nonneg_left h'.hi (Real.exp_pos (-(2 * d))).le
    rw [← mul_assoc, ← Real.exp_add, show -(2 * d) + d = -d by ring] at hu
    exact hu.trans h.lo
  · have hu := mul_le_mul_of_nonneg_left h'.lo (Real.exp_pos (2 * d)).le
    rw [← mul_assoc, ← Real.exp_add, show 2 * d + -d = d by ring] at hu
    exact h.hi.trans hu

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
local notation "Λ" => gramTopEig G S R t k
local notation "E" => gramEig G S R t k
local notation "V" => vacuum S t k b
local notation "K" => transition S t k b
local notation "P" => mean S t k b

def weight (x : X) := V x ^ 2

local notation "w" => weight S t k b

def mass (f : X → ℝ) := ∫ x, w x * f x ∂μS

local notation "m" => mass S t k b

theorem weight_cont : Continuous w := (vacuum_cont S t k b).pow 2

theorem mass_const (hb : E b = Λ) (c : ℝ) : m (fun _ ↦ c) = Λ * c := by
  simp only [mass, weight, integral_mul_const, sq, vacuum_norm, hb]

theorem mass_nonneg {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) : 0 ≤ m f :=
  integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (hn x))

theorem mass_linear {ι : Type} [Fintype ι] {F : ι → X → ℝ}
    (hf : ∀ i, Continuous (F i)) (a : ι → ℝ) :
    m (fun x ↦ ∑ i, a i * F i x) = ∑ i, a i * m (F i) := by
  have hi (i) : Integrable (fun x ↦ a i * (w x * F i x)) μS :=
    cInt (continuous_const.mul ((weight_cont S t k b).mul (hf i)))
  simp only [mass, Finset.mul_sum, mul_left_comm (w _) (a _)]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp only [integral_const_mul]

theorem mean_linear {ι : Type} [Fintype ι] {F : ι → X → ℝ}
    (hf : ∀ i, Continuous (F i)) (a : ι → ℝ) (x : X) :
    P (fun y ↦ ∑ i, a i * F i y) x = ∑ i, a i * P (F i) x := by
  have hi (i) : Integrable (fun y ↦ a i * (K x y * F i y)) μS :=
    cInt (continuous_const.mul ((transition_cont S t k b x).mul (hf i)))
  simp only [mean, Finset.mul_sum, mul_left_comm (K x _) (a _)]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp only [integral_const_mul]

theorem abs_mass_sq (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) :
    m (fun x ↦ |f x|) ^ 2 ≤ Λ * m (fun x ↦ f x ^ 2) := by
  have hx (x) : Triple (w x) (w x * |f x|) (w x * f x ^ 2) 0 := by
    have hn : 0 ≤ w x := sq_nonneg _
    refine ⟨hn, mul_nonneg hn (abs_nonneg _), mul_nonneg hn (sq_nonneg _), ?_⟩
    rw [Real.exp_zero, one_mul, mul_pow, sq_abs]
    exact le_of_eq (by ring)
  have hw := weight_cont S t k b
  have h := (Triple.average (μ := μS) hw (hw.mul hf.abs) (hw.mul (hf.pow 2)) hx).bound
  have he : ∫ x, w x ∂μS = Λ := by simp only [weight, sq, vacuum_norm, hb]
  rw [Real.exp_zero, one_mul, he] at h
  exact h

end Tests

def amplitude (d : ℝ) := (Real.exp (2 * d) - Real.exp (-(2 * d))) / 2

theorem signed_amplitude {d a b c : ℝ} (hp : Window (2 * d) (a + b) c)
    (hn : Window (2 * d) (a - b) c) : |b| ≤ amplitude d * c := by
  unfold amplitude
  rw [abs_le]
  constructor
  · linarith only [hp.lo, hn.hi]
  · linarith only [hn.lo, hp.hi]

theorem amplitude_nn {d : ℝ} (hd : 0 ≤ d) : 0 ≤ amplitude d :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hd]))) (by norm_num)

theorem amplitude_bound {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1 / 4) : amplitude d ≤ 3 * d := by
  have h1 := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2 * d by positivity)
    (by linarith only [hu])
  have h2 : 1 / (1 - 2 * d) ≤ 1 + 4 * d := by
    apply (div_le_iff₀ (by linarith only [hu] : 0 < 1 - 2 * d)).mpr
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hu)]
  unfold amplitude
  linarith only [h1, h2, Real.add_one_le_exp (-(2 * d))]

section ProductTests

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {I : Type} [Fintype I]
local notation "X" => Config S
local notation "Y" => (I → G)
local notation "μS" => sliceHaar3D G S
local notation "σ" => Measure.pi (fun _ : I ↦ probHaar G)

variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) I)
variable {t : ℝ} {j : ℕ} {b : Modes S (4 * j)}
local notation "E" => gramEig G S R t (4 * j)
local notation "Λ" => gramTopEig G S R t (4 * j)
local notation "P" => mean S t (4 * j) b
local notation "K" => transition S t (4 * j) b
local notation "w" => weight S t (4 * j) b
local notation "m" => mass S t (4 * j) b

def Reads (f : X → ℝ) := ∃ u : Y → ℝ, Continuous u ∧ ∀ x, f x = u (sample D x)

omit [∀ i, NeZero (S i)] [Fintype I] in
theorem Reads.cont {f : X → ℝ} (hf : Reads D f) : Continuous f := by
  obtain ⟨u, hu, he⟩ := hf
  exact (hu.comp (sample_cont D)).congr (fun x ↦ (he x).symm)

omit [∀ i, NeZero (S i)] [Fintype I] in
theorem Reads.comp {f : X → ℝ} (hf : Reads D f) {q : ℝ → ℝ} (hq : Continuous q) :
    Reads D (fun x ↦ q (f x)) := by
  obtain ⟨u, hu, he⟩ := hf
  exact ⟨q ∘ u, hq.comp hu, fun x ↦ congrArg q (he x)⟩

omit [∀ i, NeZero (S i)] [Fintype I] in
theorem Reads.linear {ι : Type} [Fintype ι] {f : ι → Config S → ℝ}
    (hf : ∀ i, Reads D (f i)) (a : ι → ℝ) :
    Reads D (fun x ↦ ∑ i, a i * f i x) := by
  unfold Reads at hf
  choose u hu he using hf
  refine ⟨fun v ↦ ∑ i, a i * u i v,
    continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (hu i)), ?_⟩
  intro x
  simp_rw [he]

theorem positive_prediction (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ r, 8192 * j ^ 2 ≤ D.len r)
    (hb : E b = Λ) {f : X → ℝ} (hf : Reads D f) (hn : ∀ x, 0 ≤ f x) (x : X) :
    Window (2 * charge j S I) (Λ * P f x) (m f) := by
  obtain ⟨q, hq, h⟩ := hf
  let F := fun (_ : X) v ↦ max (q v) 0
  have hc : Continuous (Function.uncurry F) := (hq.comp continuous_snd).max continuous_const
  have he : PrivateLinks D F := fun _ _ _ _ _ ↦ rfl
  have hu : observed D F = f := by
    funext y
    simp only [observed, F, ← h, max_eq_left (hn _)]
  let c := ∫ v, max (q v) 0 ∂σ
  have hm : washed F = fun _ ↦ c := rfl
  have hp := (band_bound hj ht).1.le
  have hall (y) : Window (charge j S I) (P f y) c := by
    have hz := transition_window D hj ht hS hd hl hb hc (fun _ _ ↦ le_max_right _ _) he y
    rw [hu, hm, mean, mean, integral_mul_const, transition_mass S t _ hp hb, one_mul] at hz
    exact hz
  have hc' : Continuous f := hu ▸ observed_cont D hc
  have ha : Window (charge j S I) (m f) (m (fun _ ↦ c)) := by
    have hv := vacuum_window S t (4 * j) (d := charge j S I) hp hb hc' (continuous_const (y := c))
    refine hv (fun y ↦ ?_)
    have hh : P (fun _ ↦ c) y = c := by
      rw [mean, integral_mul_const, transition_mass S t _ hp hb, one_mul]
    rw [hh]
    exact hall y
  rw [mass_const _ _ _ _ hb] at ha
  exact via_reference ((hall x).scale (gramTopEig_pos G R hp _ _).le) ha

theorem centered_readout (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ r, 8192 * j ^ 2 ≤ D.len r)
    (hb : E b = Λ) {f : X → ℝ} (hf : Reads D f) (hz : m f = 0) (x : X) :
    Λ * P f x ^ 2 ≤ amplitude (charge j S I) ^ 2 * m (fun y ↦ f y ^ 2) := by
  have hp := (band_bound hj ht).1.le
  have hv := gramTopEig_pos G R hp S (4 * j)
  have hc := Reads.cont D hf
  have ha := positive_prediction D hj ht hS hd hl hb
    (Reads.comp D hf (q := fun a ↦ |a| + a) (by fun_prop))
    (fun y ↦ by linarith only [neg_le_abs (f y)]) x
  have hb' := positive_prediction D hj ht hS hd hl hb
    (Reads.comp D hf (q := fun a ↦ |a| - a) (by fun_prop))
    (fun y ↦ sub_nonneg.mpr (le_abs_self _)) x
  have hw := weight_cont S t (4 * j) b
  have hk := transition_cont S t (4 * j) b x
  have ia : Integrable (fun y ↦ w y * |f y|) μS := cInt (hw.mul hc.abs)
  have ib : Integrable (fun y ↦ w y * f y) μS := cInt (hw.mul hc)
  have ic : Integrable (fun y ↦ K x y * |f y|) μS := cInt (hk.mul hc.abs)
  have id' : Integrable (fun y ↦ K x y * f y) μS := cInt (hk.mul hc)
  unfold mean mass at ha hb'
  unfold mass at hz
  simp only [mul_add, mul_sub, integral_add ic id', integral_add ia ib, integral_sub ic id',
    integral_sub ia ib, hz, add_zero, sub_zero] at ha hb'
  have hh : |Λ * P f x| ≤ amplitude (charge j S I) * m (fun y ↦ |f y|) :=
    signed_amplitude ha hb'
  have hm := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, mul_pow, mul_pow] at hm
  have he := mul_le_mul_of_nonneg_left (abs_mass_sq S t (4 * j) b hb hc)
    (sq_nonneg (amplitude (charge j S I)))
  apply le_of_mul_le_mul_left _ hv
  linarith only [hm, he]

end ProductTests

section Family

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {I : Type} [Fintype I]
  {ι : Type} [Fintype ι]
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
variable (D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) I)
variable (t : ℝ) {j : ℕ} (b : Modes S (4 * j))
local notation "E" => gramEig G S R t (4 * j)
local notation "Λ" => gramTopEig G S R t (4 * j)
local notation "P" => mean S t (4 * j) b
local notation "m" => mass S t (4 * j) b

structure Tested (f : ι → X → ℝ) : Prop where
  reads : ∀ i, Reads D (f i)
  zero : ∀ i, m (f i) = 0
  bessel : ∀ a : ι → ℝ, m (fun x ↦ (∑ i, a i * f i x) ^ 2) ≤ Λ * ∑ i, a i ^ 2

variable {D t b} {f : ι → Config S → ℝ}

omit [Fintype I] in
theorem Tested.cont (h : Tested D t b f) (i : ι) : Continuous (f i) := Reads.cont D (h.reads i)

theorem powers (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ r, 8192 * j ^ 2 ≤ D.len r)
    (hb : E b = Λ) (h : Tested D t b f) (x : X) :
    ∑ i, P (f i) x ^ 2 ≤ amplitude (charge j S I) ^ 2 := by
  let a := fun i ↦ P (f i) x
  let A := ∑ i, a i ^ 2
  let F := fun y ↦ ∑ i, a i * f i y
  have hz : m F = 0 := by
    unfold F
    rw [mass_linear S t (4 * j) b h.cont]
    simp only [h.zero, mul_zero, sum_const_zero]
  have hn : Reads D F := Reads.linear D h.reads a
  have hq := centered_readout D hj ht hS hd hl hb hn hz x
  have hF : P F x = A := by
    unfold F A
    rw [mean_linear S t (4 * j) b h.cont]
    exact sum_congr rfl fun i _ ↦ (sq (a i)).symm
  rw [hF] at hq
  have hu : Λ * A ^ 2 ≤ amplitude (charge j S I) ^ 2 * (Λ * A) :=
    hq.trans (mul_le_mul_of_nonneg_left (h.bessel a) (sq_nonneg _))
  change A ≤ _
  by_cases hA : 0 < A
  · have hv := gramTopEig_pos G R (band_bound hj ht).1.le S (4 * j)
    apply le_of_mul_le_mul_right _ (mul_pos hv hA)
    linarith only [hu]
  · exact (le_of_not_gt hA).trans (sq_nonneg _)

theorem total_prediction (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ r, 8192 * j ^ 2 ≤ D.len r)
    (hb : E b = Λ) (h : Tested D t b f) :
    ∑ i, m (fun x ↦ P (f i) x ^ 2) ≤ Λ * amplitude (charge j S I) ^ 2 := by
  let w := weight S t (4 * j) b
  have hw := weight_cont S t (4 * j) b
  have hu (i) := mean_cont S t (4 * j) (band_bound hj ht).1.le hb (h.cont i)
  have hi (i) : Integrable (fun x ↦ w x * P (f i) x ^ 2) μS :=
    cInt (hw.mul ((hu i).pow 2))
  have hi' : Integrable (fun x ↦ w x * amplitude (charge j S I) ^ 2) μS :=
    cInt (hw.mul continuous_const)
  rw [← mass_const S t _ b hb]
  unfold mass
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)]
  refine integral_mono (integrable_finsetSum _ (fun i _ ↦ hi i)) hi' (fun x ↦ ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (powers hj ht hS hd hl hb h x) (sq_nonneg _)

end Family

section Hilbert

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
local notation "Λ" => gramTopEig G S R t k
local notation "E" => gramEig G S R t k
local notation "V" => vacuum S t k b
local notation "K" => transition S t k b
local notation "P" => mean S t k b
local notation "w" => weight S t k b
local notation "m" => mass S t k b
local notation "u" => relative S t k b
local notation "B" => Modes S k

def pairing (f g : X → ℝ) := m (fun x ↦ f x * g x)

local notation "q" => pairing S t k b

theorem pairing_swap (f g : X → ℝ) : q f g = q g f := by
  exact congrArg m (funext (fun _ ↦ mul_comm _ _))

theorem pairing_linear {ι : Type} [Fintype ι] {f : X → ℝ} (hf : Continuous f)
    {g : ι → X → ℝ} (hg : ∀ i, Continuous (g i)) (a : ι → ℝ) :
    q f (fun x ↦ ∑ i, a i * g i x) = ∑ i, a i * q f (g i) := by
  have he (x : X) : f x * (∑ i, a i * g i x) = ∑ i, a i * (f x * g i x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [pairing, he]
  exact mass_linear S t k b (F := fun i x ↦ f x * g i x) (fun i ↦ hf.mul (hg i)) a

theorem schwarz {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    q f g ^ 2 ≤ m (fun x ↦ f x ^ 2) * m (fun x ↦ g x ^ 2) := by
  have hw := weight_cont S t k b
  have hc := hw.mul (hf.mul hg)
  have he (x) : Triple (w x * f x ^ 2) |w x * (f x * g x)| (w x * g x ^ 2) 0 := by
    have hn : 0 ≤ w x := sq_nonneg _
    refine ⟨mul_nonneg hn (sq_nonneg _), abs_nonneg _, mul_nonneg hn (sq_nonneg _), ?_⟩
    rw [Real.exp_zero, one_mul, sq_abs]
    exact le_of_eq (by ring)
  have hi := (Triple.average (μ := μS) (hw.mul (hf.pow 2)) hc.abs (hw.mul (hg.pow 2)) he).bound
  rw [Real.exp_zero, one_mul] at hi
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs
    (μ := μS) (f := fun x ↦ w x * (f x * g x))) 2).trans hi

theorem relative_mass (ht : 0 ≤ t) (hb : E b = Λ) (i : B) :
    m (fun x ↦ u i x ^ 2) = E i := by
  have he (x : X) : w x * u i x ^ 2 = wave S t k i x * wave S t k i x := by
    unfold weight relative
    rw [← mul_pow, mul_div_cancel₀ _ (vacuum_pos S t k ht hb x).ne', sq]
  unfold mass
  simp_rw [he]
  simpa only [ite_true] using wave_inner S t k i i

theorem pairing_step (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) (i : B) :
    q (P f) (u i) = E i / Λ * q f (u i) := by
  let H := fun (x y : X) ↦ w x * (K x y * f y) * u i x
  have hi : Integrable (Function.uncurry H) ((μS).prod μS) :=
    cInt ((((weight_cont S t k b).comp continuous_fst).mul
      ((transition_joint S t k ht hb).mul (hf.comp continuous_snd))).mul
      ((relative_cont S t k ht hb i).comp continuous_fst))
  have he (y x : X) : H x y = (w y * f y) * (K y x * u i x) := by
    unfold H weight
    rw [← mul_assoc, reversible S t k ht hb]
    ring
  calc
    q (P f) (u i) = ∫ x, ∫ y, H x y ∂μS ∂μS := by
      simp only [pairing, mass, mean, H, integral_mul_const, integral_const_mul]
      simp only [mul_assoc]
    _ = ∫ y, ∫ x, H x y ∂μS ∂μS := integral_integral_swap hi
    _ = _ := by
      simp_rw [he, integral_const_mul, relative_eigen S t k ht hb]
      unfold pairing mass
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall (fun _ ↦ by ring))

def component (f : X → ℝ) (i : B) := q f (u i) ^ 2 / E i

theorem component_nn (f : X → ℝ) (i : B) : 0 ≤ component S t k b f i :=
  div_nonneg (sq_nonneg _) (gramEig_nonneg G S R t k i)

theorem spectral_bessel (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f) :
    ∑ i, component S t k b f i ≤ m (fun x ↦ f x ^ 2) := by
  let a := fun i ↦ q f (u i) / E i
  let F := packet S t k b a
  let C := ∑ i, component S t k b f i
  have hp : q f F = C := by
    unfold F packet
    rw [pairing_linear S t k b hf (relative_cont S t k ht hb)]
    exact sum_congr rfl fun i _ ↦ by unfold component a; rw [sq, div_mul_eq_mul_div]
  have hu : m (fun x ↦ F x ^ 2) = C := by
    unfold F mass weight
    rw [packet_norm S t k ht hb a]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold component a
    by_cases he : E i = 0
    · simp [he]
    · field_simp
  have hm := schwarz S t k b hf (packet_cont S t k ht hb a)
  change q f F ^ 2 ≤ _ * m (fun x ↦ F x ^ 2) at hm
  rw [hp, hu, sq] at hm
  by_cases h : 0 < C
  · exact le_of_mul_le_mul_right hm h
  · exact (le_of_not_gt h).trans (mass_nonneg S t k b fun _ ↦ sq_nonneg _)

theorem spectral_time (ht : 0 ≤ t) (hb : E b = Λ) {f : X → ℝ} (hf : Continuous f)
    (s : Finset B) {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ s, (E i / Λ) ^ n * component S t k b f i ≤ m (fun x ↦ P f x ^ 2) := by
  have hq := spectral_bessel S t k b ht hb (mean_cont S t k ht hb hf)
  refine le_trans ?_ hq
  refine (sum_le_sum (s := s) (g := component S t k b (P f)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ component_nn S t k b (P f) i))
  intro i _
  have he : component S t k b (P f) i = (E i / Λ) ^ 2 * component S t k b f i := by
    rw [component, component, pairing_step S t k b ht hb hf, mul_pow, mul_div_assoc]
  rw [he]
  have hr := Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D.ratio_mem S t k ht i
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.1 hr.2 hn)
    (component_nn S t k b f i)

end Hilbert

section Detected

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)] {I : Type} [Fintype I]
  {ι : Type} [Fintype ι]
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S
variable {D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle (cons4 3 S) I}
variable {t : ℝ} {j : ℕ} {b : Modes S (4 * j)} {f : ι → Config S → ℝ}
local notation "B" => Modes S (4 * j)
local notation "E" => gramEig G S R t (4 * j)
local notation "Λ" => gramTopEig G S R t (4 * j)
local notation "P" => mean S t (4 * j) b
local notation "q" => pairing S t (4 * j) b
local notation "m" => mass S t (4 * j) b
local notation "u" => relative S t (4 * j) b

def visibility (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
    (f : ι → Config S → ℝ) (i : Modes S k) :=
  (∑ a, component S t k b (f a) i) / gramTopEig G S R t k

local notation "p" => visibility S t (4 * j) b f

theorem visibility_nn (ht : 0 ≤ t) (i : B) : 0 ≤ p i :=
  div_nonneg (sum_nonneg fun _ _ ↦ component_nn _ _ _ _ _ _)
    (gramTopEig_pos G R ht S (4 * j)).le

omit [Fintype I] in
theorem visibility_le (ht : 0 ≤ t) (hb : E b = Λ) (h : Tested D t b f) (i : B) :
    p i ≤ 1 := by
  have hp := gramTopEig_pos G R ht S (4 * j)
  let a := fun r ↦ q (f r) (u i)
  let F := fun y ↦ ∑ r, a r * f r y
  let A := ∑ r, a r ^ 2
  have hh : q (u i) F = A := by
    unfold F
    rw [pairing_linear _ _ _ _ (relative_cont S t (4 * j) ht hb i) h.cont]
    exact sum_congr rfl fun r _ ↦ by rw [pairing_swap _ _ _ _ (u i), sq]
  have hc : Continuous F := continuous_finsetSum _ fun r _ ↦ continuous_const.mul (h.cont r)
  have h1 := schwarz S t (4 * j) b (relative_cont S t _ ht hb i) hc
  rw [hh, relative_mass _ _ _ _ ht hb] at h1
  have h2 : A ^ 2 ≤ E i * (Λ * A) :=
    h1.trans (mul_le_mul_of_nonneg_left (h.bessel a) (gramEig_nonneg G S R t (4 * j) i))
  have h3 : A ≤ Λ * E i := by
    by_cases hA : 0 < A
    · apply le_of_mul_le_mul_right _ hA
      linarith only [h2]
    · exact (le_of_not_gt hA).trans (mul_nonneg hp.le (gramEig_nonneg G S R t _ i))
  rw [visibility, div_le_one hp]
  unfold component
  rw [← Finset.sum_div]
  change A / E i ≤ Λ
  rcases (gramEig_nonneg G S R t _ i).eq_or_lt with he|he
  · rw [← he, div_zero]; exact hp.le
  exact (div_le_iff₀ he).mpr h3

def detected (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ) (k : ℕ) (b : Modes S k)
    (f : ι → Config S → ℝ) (s : Finset (Modes S k)) (n : ℕ) :=
  ∑ i ∈ s, (gramEig G S R t k i / gramTopEig G S R t k) ^ n * visibility S t k b f i

theorem detected_le (hj : 120 ≤ j) (ht : t ∈ band j)
    (hS : ∀ i, 2 ≤ S i) (hd : Middle D) (hl : ∀ r, 8192 * j ^ 2 ≤ D.len r)
    (hb : E b = Λ) (h : Tested D t b f) (s : Finset B) {n : ℕ} (hn : 2 ≤ n) :
    detected S t (4 * j) b f s n ≤ amplitude (charge j S I) ^ 2 := by
  have hp := (band_bound hj ht).1.le
  have ha := total_prediction hj ht hS hd hl hb h
  have he (i : B) : (E i / Λ) ^ n * p i =
      (∑ a, (E i / Λ) ^ n * component S t (4 * j) b (f a) i) / Λ := by
    rw [visibility, ← mul_div_assoc, Finset.mul_sum]
  unfold detected
  simp_rw [he]
  rw [← Finset.sum_div, sum_comm, div_le_iff₀ (gramTopEig_pos G R hp S (4 * j)), mul_comm _ Λ]
  exact (Finset.sum_le_sum fun a _ ↦ spectral_time S t (4 * j) b hp hb (h.cont a) s hn).trans ha

end Detected

section Trace

open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
  (bandModes ratio ratio_range)

variable {ι I : Type} [Fintype ι] [Fintype I]

def excited (L j : ℕ) [NeZero L] (t : ℝ) (b : label L j) :=
  by classical exact (bandModes L j t).erase b

def remaining (L j : ℕ) [NeZero L] (t : ℝ) (b : label L j)
    (f : ι → Config (space L) → ℝ) :=
  ∑ i ∈ excited L j t b, ratio L j t i ^ L *
    (1 - visibility (space L) t (4 * j) b f i)

def seen (L j : ℕ) [NeZero L] (t : ℝ) (b : label L j) (f : ι → Config (space L) → ℝ) :=
  detected (space L) t (4 * j) b f (excited L j t b) L

variable (B : ℕ) [NeZero B] {j : ℕ} {t : ℝ}
local notation "L" => 2 ^ j * B
local notation "S" => space (2 ^ j * B)
local notation "E" => gramEig G (space (2 ^ j * B)) R t (4 * j)
local notation "Λ" => gramTopEig G (space (2 ^ j * B)) R t (4 * j)

variable {b : label (2 ^ j * B) j} {f : ι → Config (space (2 ^ j * B)) → ℝ}
variable {D :
  Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
    (cons4 3 (space (2 ^ j * B))) I}

theorem exact_trace (ht : 0 ≤ t) (hb : E b = Λ) :
    lowTrace B j t = 1 + seen L j t b f + remaining L j t b f := by
  classical
  have he : lowTrace B j t = ∑ i ∈ bandModes L j t, ratio L j t i ^ L := rfl
  have hi := (Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.top
    L j t ht hb).1
  rw [he, ← Finset.add_sum_erase _ (fun i ↦ ratio L j t i ^ L) hi]
  have hr : ratio L j t b = 1 := by
    unfold ratio
    rw [hb, div_self (gramTopEig_pos G R ht S (4 * j)).ne']
  rw [hr, one_pow, add_assoc]
  unfold seen detected remaining excited
  rw [← Finset.sum_add_distrib]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  unfold ratio
  ring

omit [Fintype I] in
theorem remaining_nn (ht : 0 ≤ t) (hb : E b = Λ) (h : Tested D t b f) :
    0 ≤ remaining L j t b f := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (pow_nonneg (ratio_range L j t ht i).1 _) (sub_nonneg.mpr (visibility_le ht hb h i))

def allowance (B j : ℕ) := (3 * price B j) ^ 2

omit [NeZero B] in
theorem allowance_summable : Summable (allowance B) := by
  have hs := (Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-2 : ℝ) < 0)).mul_left
    ((3 * (264 * (B : ℝ) ^ 3)) ^ 2)
  refine hs.congr fun j ↦ ?_
  unfold allowance price
  rw [← mul_assoc (3 : ℝ) _ (Real.exp _), mul_pow _ (Real.exp _), sq (Real.exp _),
    ← Real.exp_add, show (j : ℝ) * (-2) = j * (-1 : ℝ) + j * (-1 : ℝ) by ring]

omit [Fintype I] in
theorem seen_bound [Finite I] (hj : 120 ≤ j) (ht : t ∈ band j) (hp : price B j ≤ 1 / 4)
    (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p) (hb : E b = Λ) (h : Tested D t b f) :
    seen L j t b f ≤ allowance B j := by
  let := Fintype.ofFinite I
  have hn : 2 ≤ L := by
    have hu : j ≤ 2 ^ j * B := Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos B))
    omega
  have hS : ∀ i, 2 ≤ S i := by intro i; change 2 ≤ 2 * (2 ^ j * B); omega
  have hc := at_scale B j D (fun p ↦ lt_of_lt_of_le (by positivity) (hl p))
  refine (detected_le hj ht hS hd hl hb h (excited L j t b) hn).trans ?_
  have hz := charge_nn («S» := space (2 ^ j * B)) (P := I) j
  exact pow_le_pow_left₀ (amplitude_nn hz) ((amplitude_bound hz (hc.trans hp)).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))) 2

omit [Fintype I] in
theorem whole_bound [Finite I] (hj : 120 ≤ j) (ht : t ∈ band j) (hp : price B j ≤ 1 / 4)
    (hd : Middle D) (hl : ∀ p, 8192 * j ^ 2 ≤ D.len p) (hb : E b = Λ) (h : Tested D t b f) :
    1 + remaining L j t b f ≤ lowTrace B j t ∧
      lowTrace B j t ≤ 1 + remaining L j t b f + allowance B j := by
  have hh := (band_bound hj ht).1.le
  rw [exact_trace B (f := f) hh hb]
  have h₀ : 0 ≤ seen L j t b f := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (ratio_range L j t hh i).1 _) (visibility_nn hh i)
  constructor
  · linarith only [h₀]
  · linarith only [seen_bound B hj ht hp hd hl hb h]

theorem late_bound :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      ∀ {ι I : Type} [Fintype ι] [Finite I]
        {D : Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D.Bundle
          (cons4 3 (space (2 ^ j * B))) I},
        Middle D → (∀ r, 8192 * j ^ 2 ≤ D.len r) →
        ∀ {b : label (2 ^ j * B) j} {f : ι → Config (space (2 ^ j * B)) → ℝ},
        gramEig G (space (2 ^ j * B)) R t (4 * j) b =
          gramTopEig G (space (2 ^ j * B)) R t (4 * j) →
        Tested D t b f →
        (1 + 1 / 94 < lowTrace B j t → 1 / 95 < remaining (2 ^ j * B) j t b f) ∧
          (remaining (2 ^ j * B) j t b f ≤ 1 / 95 → lowTrace B j t ≤ 1 + 1 / 94) := by
  filter_upwards [eventually_ge_atTop 120,
    (price_summable B).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (allowance_summable B).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 94 - 1 / 95))] with n hn hp ha
  intro s hs ι' I' inst₁ inst₂ D' hd hl c f' hc hf
  have hx := (whole_bound B hn hs (le_of_lt hp) hd hl hc hf).2
  change allowance B n < 1 / 94 - 1 / 95 at ha
  constructor <;> intro h <;> linarith only [hx, ha, h]

end Trace

end Aperanton.ThermalWeightDetectedByAllStraightWilsonTransports4D
