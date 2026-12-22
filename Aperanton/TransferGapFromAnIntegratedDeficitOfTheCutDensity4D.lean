import Aperanton.ThePeriodicWilsonMassOfRowsWithLargeColumnEnergy4D
import Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D

/-!
# A transfer gap from an integrated one-sided comparison

Let F be the positive symmetric kernel of an open slab. Normalize its
square to obtain the joint law of two cuts. Compare the square root
of this density with a multiple of the square root of the product of
its marginals. Charge only the squared positive deficit, integrated
against the two reference measures.

A combination of the first two modes can be made orthogonal to the
square root of the marginal. Taking its absolute value gains the full
product contribution, up to a controlled error. Cauchy-Schwarz on each
row bounds the size of the product contribution from below by the
square of the Rayleigh quotient. The error neither counts the modes
nor requires any lower bound at an individual endpoint pair.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (energy energy_nonneg evolve evolve_cont rows_cont rows_total symmetry)
open Aperanton.WeightedGramBlocks (integral_mul_sq_le)

namespace Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private lemma cInt {D : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [CompactSpace D] [BorelSpace D] {ν : Measure D} [IsFiniteMeasure ν]
    {f : D → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

local notation "π₂" => μ.prod μ

def amplitude (F : X → X → ℝ) (x : X) := Real.sqrt (energy μ (F x))

def radius (F : X → X → ℝ) := Real.sqrt (mass μ F)

def missing (F : X → X → ℝ) (a : ℝ) (x y : X) :=
  max (a * (amplitude μ F x * amplitude μ F y) - radius μ F * F x y) 0

def Shortfall (F : X → X → ℝ) (a ε : ℝ) : Prop :=
  mass μ (missing μ F a) ≤ (ε * mass μ F) ^ 2

def form (F : X → X → ℝ) (f : X → ℝ) :=
  ∫ p : X × X, F p.1 p.2 * (f p.1 * f p.2) ∂π₂

def Ceiling (F : X → X → ℝ) (topVal : ℝ) : Prop :=
  ∀ f : X → ℝ, Continuous f → form μ F f ≤ topVal * energy μ f

variable {F : X → X → ℝ} (hc : Continuous (Function.uncurry F))
local notation "v" => amplitude μ F
local notation "Z" => mass μ F
local notation "q" => radius μ F

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem amplitude_sq (F : X → X → ℝ) (x : X) :
    amplitude μ F x ^ 2 = energy μ (F x) :=
  Real.sq_sqrt (energy_nonneg μ _)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem radius_sq (F : X → X → ℝ) : radius μ F ^ 2 = mass μ F :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

include hc in
theorem amplitude_cont : Continuous v := (rows_cont μ hc).sqrt

include hc in
theorem amplitude_energy : energy μ v = Z := by
  unfold energy
  simp_rw [amplitude_sq]
  exact rows_total μ hc

include hc in
theorem missing_cont (a : ℝ) : Continuous (Function.uncurry (missing μ F a)) := by
  have hv := amplitude_cont μ hc
  exact ((continuous_const.mul
    ((hv.comp continuous_fst).mul (hv.comp continuous_snd))).sub
    (continuous_const.mul hc)).max continuous_const

omit [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma pair_cont {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun p : X × X ↦ f p.1 * f p.2) :=
  (hf.comp continuous_fst).mul (hf.comp continuous_snd)

include hc in
theorem form_eq {f : X → ℝ} (hf : Continuous f) :
    form μ F f = ∫ x, f x * evolve μ F f x ∂μ := by
  have hi : Integrable (fun p : X × X ↦ F p.1 p.2 * (f p.1 * f p.2)) π₂ :=
    cInt (hc.mul (pair_cont hf))
  rw [form,integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [evolve]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_left_comm _ _ _)

theorem product_integral {f : X → ℝ} (hf : Continuous f) :
    (∫ p : X × X, f p.1 * f p.2 ∂π₂) = (∫ x, f x ∂μ) ^ 2 := by
  rw [integral_prod _ (cInt (pair_cont hf))]
  simp_rw [integral_const_mul]
  rw [integral_mul_const,sq]

theorem pair_sq {f : X → ℝ} (hf : Continuous f) :
    (∫ p : X × X, (f p.1 * f p.2) ^ 2 ∂π₂) = energy μ f ^ 2 := by
  simp_rw [mul_pow]
  exact product_integral μ (f := fun x ↦ f x ^ 2) (hf.pow 2)

include hc in
theorem form_sq {f : X → ℝ} (hf : Continuous f) :
    form μ F f ^ 2 ≤ Z * energy μ f ^ 2 := by
  have h := integral_mul_sq_le π₂ hc (pair_cont hf)
  simp only [← sq] at h
  rw [pair_sq μ hf] at h
  exact h

include hc in
theorem form_bound {f : X → ℝ} (hf : Continuous f) {u : ℝ} (hu : 0 ≤ u)
    (h : Z ≤ u ^ 2) : |form μ F f| ≤ u * energy μ f := by
  have he := (form_sq μ hc hf).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [← mul_pow] at he
  exact (sq_le_sq.mp he).trans_eq (abs_of_nonneg (mul_nonneg hu (energy_nonneg μ f)))

omit [SecondCountableTopology X] in
include hc in
theorem point_bound {f : X → ℝ} (hf : Continuous f) (x : X) :
    |evolve μ F f x| ≤ v x * Real.sqrt (energy μ f) := by
  have hx : Continuous (F x) := hc.comp (continuous_const.prodMk continuous_id)
  have h := integral_mul_sq_le μ hx hf
  simp_rw [← sq] at h
  have hp : 0 ≤ v x * Real.sqrt (energy μ f) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ (abs_nonneg _) hp,sq_abs,mul_pow,amplitude_sq,
    Real.sq_sqrt (energy_nonneg μ f)]
  exact h

include hc in
theorem form_row {f : X → ℝ} (hf : Continuous f) :
    form μ F f ≤ (∫ x, v x * |f x| ∂μ) * Real.sqrt (energy μ f) := by
  rw [form_eq μ hc hf,← integral_mul_const]
  have h : Integrable (fun x ↦ f x * evolve μ F f x) μ :=
    cInt (hf.mul (evolve_cont μ hc hf))
  refine integral_mono h ((cInt ((amplitude_cont μ hc).mul hf.abs)).mul_const _) fun x ↦ ?_
  change f x * evolve μ F f x ≤ v x * |f x| * Real.sqrt (energy μ f)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm (v x),mul_assoc]
  exact mul_le_mul_of_nonneg_left (point_bound μ hc hf x) (abs_nonneg _)

def excess (F : X → X → ℝ) (a : ℝ) (x y : X) :=
  radius μ F * F x y + missing μ F a x y - a * (amplitude μ F x * amplitude μ F y)

include hc in
theorem excess_cont (a : ℝ) : Continuous (Function.uncurry (excess μ F a)) :=
  ((continuous_const.mul hc).add (missing_cont μ hc a)).sub
    (continuous_const.mul (pair_cont (amplitude_cont μ hc)))

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem excess_nn (F : X → X → ℝ) (a : ℝ) (x y : X) : 0 ≤ excess μ F a x y := by
  unfold excess missing
  linarith only [le_max_left (a * (amplitude μ F x * amplitude μ F y) -
    radius μ F * F x y) 0]

include hc in
theorem excess_form (a : ℝ) {f : X → ℝ} (hf : Continuous f) :
    form μ (excess μ F a) f = q * form μ F f + form μ (missing μ F a) f -
      a * (∫ x, v x * f x ∂μ) ^ 2 := by
  let G := missing μ F a
  let g := fun x ↦ v x * f x
  have hg : Continuous g := (amplitude_cont μ hc).mul hf
  have hi : Integrable (fun p : X × X ↦ F p.1 p.2 * (f p.1 * f p.2)) π₂ :=
    cInt (hc.mul (pair_cont hf))
  have hj : Integrable (fun p : X × X ↦ G p.1 p.2 * (f p.1 * f p.2)) π₂ :=
    cInt ((missing_cont μ hc a).mul (pair_cont hf))
  have hk : Integrable (fun p : X × X ↦ g p.1 * g p.2) π₂ := cInt (pair_cont hg)
  have hm : Integrable (fun p : X × X ↦ q * (F p.1 p.2 * (f p.1 * f p.2)) +
      G p.1 p.2 * (f p.1 * f p.2)) π₂ := (hi.const_mul _).add hj
  unfold form
  rw [← product_integral μ hg, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) hj, ← integral_sub hm (hk.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only [excess,G,g]
  ring

include hc in
theorem form_abs (hn : ∀ x y, 0 ≤ F x y) {f : X → ℝ} (hf : Continuous f) :
    form μ F f ≤ form μ F (fun x ↦ |f x|) := by
  refine integral_mono (cInt (hc.mul (pair_cont hf)))
    (cInt (hc.mul (pair_cont hf.abs))) fun p ↦ ?_
  change F p.1 p.2 * (f p.1 * f p.2) ≤ F p.1 p.2 * (|f p.1| * |f p.2|)
  rw [← abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (hn _ _)

section Gain

variable {a ε topVal : ℝ} (hp : 0 < mass μ F) (he : 0 ≤ ε) (h : Shortfall μ F a ε)
    (hl : Ceiling μ F topVal)

include hc hp he h in
theorem loss {f : X → ℝ} (hf : Continuous f) :
    |form μ (missing μ F a) f| ≤ ε * Z * energy μ f :=
  form_bound μ (missing_cont μ hc a) hf (mul_nonneg he hp.le) h

include hc hp he h hl in
theorem vacuum_floor : (a - ε) * q ≤ topVal := by
  have hv := amplitude_cont μ hc
  have hz := amplitude_energy μ hc
  have hm : (∫ x, v x * v x ∂μ) = Z := by simp_rw [← sq]; exact hz
  have h₀ : 0 ≤ form μ (excess μ F a) v :=
    integral_nonneg fun p ↦ mul_nonneg (excess_nn μ F a p.1 p.2)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [excess_form μ hc a hv,hm] at h₀
  have h₁ := (abs_le.mp (loss μ hc hp he h hv)).2
  have h₂ := hl v hv
  rw [hz] at h₁ h₂
  have hq : 0 < q := Real.sqrt_pos.mpr hp
  apply (mul_le_mul_iff_right₀ (mul_pos hq hp)).mp
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ hq.le,
    congrArg (fun z ↦ (a - ε) * Z * z) (radius_sq μ F)]

include hc hp he h hl in
theorem centered_gain {f : X → ℝ} (hf : Continuous f) (hz : ∫ x, v x * f x ∂μ = 0) :
    q * form μ F f + a * (∫ x, v x * |f x| ∂μ) ^ 2 ≤
      (q * topVal + 2 * ε * Z) * energy μ f := by
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have h₀ := form_abs μ (excess_cont μ hc a) (excess_nn μ F a) hf
  have h₁ := (abs_le.mp (loss μ hc hp he h hf)).1
  have h₂ := (abs_le.mp (loss μ hc hp he h hf.abs)).2
  have h₃ := hl _ hf.abs
  have ha : energy μ (fun x ↦ |f x|) = energy μ f := by simp [energy]
  rw [excess_form μ hc a hf,excess_form μ hc a hf.abs,hz] at h₀
  rw [ha] at h₂ h₃
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_left h₃ hq]

include hc hp he h hl in
theorem centered_bound (ha : 0 ≤ a) {f : X → ℝ} (hf : Continuous f)
    (hz : ∫ x, v x * f x ∂μ = 0) (hf' : 0 < energy μ f) {d : ℝ} (hd : 0 ≤ d)
    (hmin : d * energy μ f ≤ form μ F f) :
    q * d + a * d ^ 2 ≤ q * topVal + 2 * ε * Z := by
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hi := pow_le_pow_left₀ (mul_nonneg hd hf'.le) (hmin.trans (form_row μ hc hf)) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hf'.le] at hi
  have hj : d ^ 2 * energy μ f ≤ (∫ x, v x * |f x| ∂μ) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hf').mp
    linarith only [hi]
  apply (mul_le_mul_iff_left₀ hf').mp
  linarith only [centered_gain μ hc hp he h hl hf hz,mul_le_mul_of_nonneg_left hmin hq,
    mul_le_mul_of_nonneg_left hj ha]

end Gain

include hc in
theorem schur (hn : ∀ x y, 0 ≤ F x y) (hs : ∀ x y, F x y = F y x)
    {u : X → ℝ} (hu : Continuous u) (hp : ∀ x, 0 < u x)
    {b : ℝ} (he : ∀ x, evolve μ F u x = b * u x) : Ceiling μ F b := by
  intro f hf
  let g := fun x ↦ f x ^ 2 / u x
  have hg : Continuous g := (hf.pow 2).div hu fun x ↦ (hp x).ne'
  have rowInt (x : X) {r : X → ℝ} (hr : Continuous r) :
      Integrable (fun y ↦ F x y * r y) μ :=
    cInt ((hc.comp (continuous_const.prodMk continuous_id)).mul hr)
  have hi (x) : 2 * (f x * evolve μ F f x) ≤
      g x * evolve μ F u x + u x * evolve μ F g x := by
    rw [← mul_assoc]
    unfold evolve
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((rowInt x hu).const_mul _) ((rowInt x hg).const_mul _)]
    refine integral_mono ((rowInt x hf).const_mul _)
      (((rowInt x hu).const_mul _).add ((rowInt x hg).const_mul _)) fun y ↦ ?_
    change 2 * f x * (F x y * f y) ≤ g x * (F x y * u y) + u x * (F x y * g y)
    have ha : 2 * f x * f y ≤ g x * u y + u x * g y := by
      unfold g
      have hx := hp x
      have hy := hp y
      field_simp
      nlinarith only [sq_nonneg (f x * u y - f y * u x)]
    linarith only [mul_le_mul_of_nonneg_left ha (hn x y)]
  have hj {r s : X → ℝ} (hr : Continuous r) (ht : Continuous s) :
      Integrable (fun x ↦ r x * evolve μ F s x) μ :=
    cInt (hr.mul (evolve_cont μ hc ht))
  have hk : (∫ x, 2 * (f x * evolve μ F f x) ∂μ) ≤
      ∫ x, g x * evolve μ F u x + u x * evolve μ F g x ∂μ :=
    integral_mono ((hj hf hf).const_mul 2) ((hj hg hu).add (hj hu hg)) hi
  rw [integral_const_mul,integral_add (hj hg hu) (hj hu hg),symmetry μ hc hs hu hg] at hk
  have ha (x) : g x * evolve μ F u x = b * f x ^ 2 := by
    rw [he]
    unfold g
    have := (hp x).ne'
    field_simp
  have hb (x) : evolve μ F u x * g x = b * f x ^ 2 := (mul_comm _ _).trans (ha x)
  simp_rw [ha,hb,integral_const_mul] at hk
  rw [form_eq μ hc hf,energy]
  linarith only [hk]

omit [SecondCountableTopology X] in
include hc in
theorem linear_evolve {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (s t : ℝ) (x : X) :
    evolve μ F (fun y ↦ s * f y + t * g y) x =
      s * evolve μ F f x + t * evolve μ F g x := by
  have hi {r : X → ℝ} (hr : Continuous r) :
      Integrable (fun y ↦ F x y * r y) μ :=
    cInt ((hc.comp (continuous_const.prodMk continuous_id)).mul hr)
  unfold evolve
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi hf).const_mul _) ((hi hg).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

omit [SecondCountableTopology X] in
theorem linear_pair {u f g : X → ℝ} (hu : Continuous u)
    (hf : Continuous f) (hg : Continuous g) (s t : ℝ) :
    (∫ x, u x * (s * f x + t * g x) ∂μ) =
      s * (∫ x, u x * f x ∂μ) + t * ∫ x, u x * g x ∂μ := by
  have hi {r : X → ℝ} (hr : Continuous r) :
      Integrable (fun x ↦ u x * r x) μ := cInt (hu.mul hr)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi hf).const_mul _) ((hi hg).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

omit [SecondCountableTopology X] in
theorem combo {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : (∫ x, f x * g x ∂μ) = 0) (r s u w : ℝ) :
    (∫ x, (r * f x + s * g x) * (u * f x + w * g x) ∂μ) =
      u * r * energy μ f + w * s * energy μ g := by
  have hh : Continuous (fun x ↦ r * f x + s * g x) :=
    (continuous_const.mul hf).add (continuous_const.mul hg)
  have hx : ∫ x, g x * f x ∂μ = 0 := by simpa only [mul_comm] using hfg
  rw [linear_pair μ hh hf hg]
  simp_rw [mul_comm (r * f _ + s * g _) _,linear_pair μ hf hf hg,linear_pair μ hg hf hg]
  simp only [hfg,hx,← sq,energy]
  ring

include hc in
theorem two_modes {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hff : 0 < energy μ f) (hgg : 0 < energy μ g)
    (hfg : (∫ x, f x * g x ∂μ) = 0)
    {b d : ℝ} (hb : ∀ x, evolve μ F f x = b * f x)
    (hd : ∀ x, evolve μ F g x = d * g x) (hle : d ≤ b) :
    ∃ u : X → ℝ, Continuous u ∧ (∫ x, v x * u x ∂μ) = 0 ∧ 0 < energy μ u ∧
      d * energy μ u ≤ form μ F u := by
  let c := ∫ x, v x * f x ∂μ
  let e := ∫ x, v x * g x ∂μ
  by_cases hz : c = 0
  · refine ⟨f,hf,hz,hff,?_⟩
    rw [form_eq μ hc hf]
    have h (x) : f x * evolve μ F f x = b * f x ^ 2 := by rw [hb]; ring
    simp_rw [h,integral_const_mul]
    exact mul_le_mul_of_nonneg_right hle hff.le
  let u := fun x ↦ e * f x + -c * g x
  have hu : Continuous u := (continuous_const.mul hf).add (continuous_const.mul hg)
  have hn : ∫ x, v x * u x ∂μ = 0 := by
    unfold u
    rw [linear_pair μ (amplitude_cont μ hc) hf hg]
    change e * c + -c * e = 0
    ring
  have he : energy μ u = e ^ 2 * energy μ f + c ^ 2 * energy μ g := by
    simp only [energy, u, sq]
    rw [combo μ hf hg hfg]
    simp only [energy,sq]
    ring
  have hp : 0 < energy μ u := by
    rw [he]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hff.le)
      (mul_pos (sq_pos_of_ne_zero hz) hgg)
  have hu' (x) : evolve μ F u x = e * b * f x + -c * d * g x := by
    unfold u
    rw [linear_evolve μ hc hf hg,hb,hd]
    ring
  refine ⟨u,hu,hn,hp,?_⟩
  rw [form_eq μ hc hu,he]
  simp_rw [hu']
  unfold u
  rw [combo μ hf hg hfg]
  linarith only [mul_le_mul_of_nonneg_right hle (mul_nonneg (sq_nonneg e) hff.le)]

include hc in
theorem two_mode_bound (hp : 0 < Z) {a ε b d : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ ε) (h : Shortfall μ F a ε) (hl : Ceiling μ F b)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hff : 0 < energy μ f) (hgg : 0 < energy μ g)
    (hfg : (∫ x, f x * g x ∂μ) = 0)
    (hb : ∀ x, evolve μ F f x = b * f x)
    (hd : ∀ x, evolve μ F g x = d * g x) (hd' : 0 ≤ d) (hle : d ≤ b) :
    (a - ε) * q ≤ b ∧ q * d + a * d ^ 2 ≤ q * b + 2 * ε * Z := by
  obtain ⟨u,hu,hz,hu',hm⟩ := two_modes μ hc hf hg hff hgg hfg hb hd hle
  exact ⟨vacuum_floor μ hc hp he h hl,centered_bound μ hc hp he h hl ha hu hz hu' hd' hm⟩

section Comparison

variable {H : X → X → ℝ} (hh : Continuous (Function.uncurry H))

omit [SecondCountableTopology X] in
include hc hh in
theorem amplitude_compare {c : ℝ} (hc' : 0 ≤ c) (hn : ∀ x y, 0 ≤ F x y)
    (hle : ∀ x y, F x y ≤ c * H x y) (x : X) :
    amplitude μ F x ≤ c * amplitude μ H x := by
  have hi (A : X → X → ℝ) (h : Continuous (Function.uncurry A)) :
      Integrable (fun y ↦ A x y ^ 2) μ :=
    cInt ((h.comp (continuous_const.prodMk continuous_id)).pow 2)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc' (Real.sqrt_nonneg _))).mp
  change amplitude μ F x ^ 2 ≤ (c * amplitude μ H x) ^ 2
  rw [mul_pow,amplitude_sq,amplitude_sq,energy,energy,← integral_const_mul]
  refine integral_mono (hi F hc) ((hi H hh).const_mul _) fun y ↦ ?_
  change F x y ^ 2 ≤ c ^ 2 * H x y ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hn x y) (hle x y) _

include hc hh in
theorem radius_compare {c : ℝ} (hc' : 0 ≤ c) (hn : ∀ x y, 0 ≤ F x y)
    (hle : ∀ x y, F x y ≤ c * H x y) :
    radius μ F ≤ c * radius μ H := by
  have hi (A : X → X → ℝ) (h : Continuous (Function.uncurry A)) :
      Integrable (fun p : X × X ↦ A p.1 p.2 ^ 2) π₂ := cInt (h.pow 2)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc' (Real.sqrt_nonneg _))).mp
  change radius μ F ^ 2 ≤ (c * radius μ H) ^ 2
  rw [mul_pow,radius_sq,radius_sq,mass,mass,← integral_const_mul]
  refine integral_mono (hi F hc) ((hi H hh).const_mul _) fun p ↦ ?_
  change F p.1 p.2 ^ 2 ≤ c ^ 2 * H p.1 p.2 ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hn _ _) (hle _ _) _

include hc hh in
theorem missing_compare {c d a b : ℝ} (hc' : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x y, 0 ≤ F x y) (hg : ∀ x y, 0 ≤ H x y)
    (hu : ∀ x y, F x y ≤ c * H x y) (hv : ∀ x y, H x y ≤ d * F x y)
    (ha : 0 ≤ a) (hab : a * (c * d) ^ 2 ≤ b) (x y : X) :
    d ^ 2 * missing μ F a x y ≤ missing μ H b x y := by
  have hr := amplitude_compare μ hc hh hc' hf hu
  have hi := mul_le_mul (hr x) (hr y) (Real.sqrt_nonneg _)
    (mul_nonneg hc' (Real.sqrt_nonneg _))
  have hj := mul_le_mul (radius_compare μ hh hc hd hg hv) (hv x y) (hg _ _)
    (mul_nonneg hd (Real.sqrt_nonneg _))
  unfold missing
  rw [mul_max_of_nonneg _ _ (sq_nonneg d),mul_zero]
  refine max_le_max ?_ le_rfl
  linarith only [hj, mul_le_mul_of_nonneg_left hi (mul_nonneg ha (sq_nonneg d)),
    mul_le_mul_of_nonneg_right hab (show 0 ≤ amplitude μ H x * amplitude μ H y from
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

include hc hh in
theorem shortfall_compare {c d a b ε : ℝ} (hc' : 0 ≤ c) (hd : 0 < d)
    (hf : ∀ x y, 0 ≤ F x y) (hg : ∀ x y, 0 ≤ H x y)
    (hu : ∀ x y, F x y ≤ c * H x y) (hv : ∀ x y, H x y ≤ d * F x y)
    (ha : 0 ≤ a) (hab : a * (c * d) ^ 2 ≤ b) (h : Shortfall μ H b ε) :
    Shortfall μ F a ε := by
  have hs := missing_compare μ hc hh hc' hd.le hf hg hu hv ha hab
  have hz := radius_compare μ hh hc hd.le hg hv
  have hi := pow_le_pow_left₀ (show 0 ≤ radius μ H from Real.sqrt_nonneg _) hz 2
  rw [mul_pow,radius_sq,radius_sq] at hi
  have hj : 0 ≤ mass μ H := by rw [← radius_sq]; exact sq_nonneg _
  have hle : (d ^ 2) ^ 2 * mass μ (missing μ F a) ≤ mass μ (missing μ H b) := by
    unfold mass
    rw [← integral_const_mul]
    refine integral_mono ((cInt ((missing_cont μ hc a).pow 2)).const_mul _)
      (cInt ((missing_cont μ hh b).pow 2)) fun p ↦ ?_
    change (d ^ 2) ^ 2 * missing μ F a p.1 p.2 ^ 2 ≤ missing μ H b p.1 p.2 ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg d) (le_max_right _ _)) (hs _ _) _
  apply (mul_le_mul_iff_right₀ (show 0 < (d ^ 2) ^ 2 by positivity)).mp
  refine (hle.trans h).trans ?_
  rw [mul_pow ε,mul_pow ε,mul_left_comm _ (ε ^ 2),← mul_pow (d ^ 2) (mass μ F)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj hi 2) (sq_nonneg ε)

end Comparison

/-- A numerical test for the ratio. The coefficient of the product
density in the square-root comparison is a, and the error is at most ε
in the norm of square-integrable functions. -/
theorem ratio_test {a ε r p b d : ℝ}
    (hp : 0 < p) (he : 0 ≤ ε) (ha : ε < a) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : (1 - r) * (a - ε) + 2 * ε ≤ a * r ^ 2 * (a - ε) ^ 2)
    (hb : (a - ε) * p ≤ b) (hd : p * d + a * d ^ 2 ≤ p * b + 2 * ε * p ^ 2) :
    d ≤ r * b := by
  have hs := sub_pos.mpr ha
  have hb' := (mul_pos hs hp).trans_le hb
  have hu : (1 - r) * p * b + 2 * ε * p ^ 2 ≤ a * r ^ 2 * b ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') hs.le) hb'.le)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hs hp).le hb 2)
      (show 0 ≤ 2 * ε by positivity)
    have h₃ := mul_le_mul_of_nonneg_right ht (sq_nonneg b)
    apply (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp
    linarith only [h₁,h₂,h₃]
  by_contra! hh
  have hx := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hr hb'.le) hh.le 2) (he.trans ha.le)
  linarith only [hu,hx,hd,mul_lt_mul_of_pos_left hh hp]

include hc in
theorem gap_of_shortfall (hp : 0 < Z) {a ε r b d : ℝ}
    (he : 0 ≤ ε) (ha : ε < a) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : (1 - r) * (a - ε) + 2 * ε ≤ a * r ^ 2 * (a - ε) ^ 2)
    (h : Shortfall μ F a ε) (hl : Ceiling μ F b)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hff : 0 < energy μ f) (hgg : 0 < energy μ g)
    (hfg : (∫ x, f x * g x ∂μ) = 0)
    (hb : ∀ x, evolve μ F f x = b * f x)
    (hd : ∀ x, evolve μ F g x = d * g x) (hd' : 0 ≤ d) (hle : d ≤ b) :
    d ≤ r * b := by
  have hh := two_mode_bound μ hc hp (he.trans ha.le) he h hl hf hg hff hgg hfg hb hd hd' hle
  apply ratio_test (show 0 < q from Real.sqrt_pos.mpr hp) he ha hr hr' ht hh.1
  rw [radius_sq]
  exact hh.2

end Aperanton.TransferGapFromAnIntegratedDeficitOfTheCutDensity4D
