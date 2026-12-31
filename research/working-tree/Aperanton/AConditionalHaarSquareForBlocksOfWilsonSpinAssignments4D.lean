import Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

/-!
# A common set of integrated links in the side-four Wilson measure

The bit of a positive link selects the entire group element, including
all its uses by different faces. The conditional kernel has a separate
normalizer at each held field. The density of the outer field is retained.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.HeldWilson
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar_zero)
open private sp_ct compare_sp cInt density_nn oneSpin block_slice_ct
  assignmentWeight_nn physical_col continuous_variance read_eq mixed_row_ct
  read_sum fluctuation_cost rootDensity_sq fluctuation block_join averaged_read
  block_ct cont_pair_on scalar_eigen read_ct physical_ct
  projected_source_ct projected_source_gauge reflect_spin block_symm
  fluctuation_ct fluctuation_pair rootDensity from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ

def paste (D : Bits) (X V : Ω) : Ω := fun e ↦ if D e then V e else X e

private lemma paste_ct (D : Bits) :
    Continuous (fun p : Ω × Ω ↦ paste D p.1 p.2) := by
  refine continuous_pi fun e ↦ ?_
  cases he : D e
  · simp only [paste, he, Bool.false_eq_true, ↓reduceIte]
    exact (continuous_apply e).comp continuous_fst
  · simp only [paste, he, ↓reduceIte]
    exact (continuous_apply e).comp continuous_snd

private lemma twice (D : Bits) (X V T : Ω) :
    paste D (paste D X V) T = paste D X T := by
  funext e
  cases h : D e <;> simp [paste,h]

/-- The deterministic, held and free records both have probability Haar
as reference. No cardinality multiplier is attached to a mask. -/
theorem joint (D : Bits) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ X, ∫ V, f (paste D X V) ∂μ₃ ∂μ₃) = ∫ X, f X ∂μ₃ := by
  let _ : Measure.IsMulLeftInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  let _ : Measure.IsMulRightInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have hs (X V : Ω) : paste D X (X * V) = X * paste D 1 V := by
    funext e
    cases h : D e <;> simp [paste,h]
  have ht (X : Ω) : (∫ V, f (paste D X V) ∂μ₃) = ∫ V, f (X * paste D 1 V) ∂μ₃ := by
    have h := integral_mul_left_eq_self (μ := μ₃) (fun V ↦ f (paste D X V)) X
    simp only [hs] at h
    exact h.symm
  simp_rw [ht]
  have hc : Continuous (paste D 1) :=
    (paste_ct D).comp (continuous_const.prodMk continuous_id)
  rw [integral_integral_swap (cInt ((μ₃).prod μ₃)
    (hf.comp (continuous_fst.mul (hc.comp continuous_snd))))]
  exact integral_eq_const (Filter.Eventually.of_forall fun V ↦
    integral_mul_right_eq_self (μ := μ₃) f (paste D 1 V))

def heldMass (D : Bits) (X : Ω) : ℝ := ∫ V, density (paste D X V) ∂μ₃

private lemma den_ct : Continuous density := sp_ct.1.div_const _

private lemma mass_ct (D : Bits) : Continuous (heldMass D) :=
  continuous_integral_compact μ₃ (fun X V ↦ density (paste D X V)) (den_ct.comp (paste_ct D))

theorem mass_pos (D : Bits) (X : Ω) : 0 < heldMass D X := by
  have hp (V : Ω) : 0 < density (paste D X V) :=
    div_pos (compare_sp _).1 common_probability.1
  have hc : Continuous (fun V ↦ density (paste D X V)) :=
    den_ct.comp ((paste_ct D).comp (continuous_const.prodMk continuous_id))
  apply (integral_pos_iff_support_of_nonneg (fun V ↦ (hp V).le) (cInt μ₃ hc)).mpr
  rw [show Function.support (fun V ↦ density (paste D X V)) = Set.univ from
      Set.eq_univ_of_forall fun V ↦ (hp V).ne', measure_univ]
  exact zero_lt_one

def conditional (D : Bits) (X V : Ω) : ℝ := density (paste D X V) / heldMass D X

private lemma conditional_ct (D : Bits) :
    Continuous (fun p : Ω × Ω ↦ conditional D p.1 p.2) :=
  (den_ct.comp (paste_ct D)).div ((mass_ct D).comp continuous_fst)
    (fun p ↦ (mass_pos D p.1).ne')

theorem normalized (D : Bits) (X : Ω) : (∫ V, conditional D X V ∂μ₃) = 1 := by
  unfold conditional
  rw [integral_div]
  exact div_self (mass_pos D X).ne'

private lemma held (D : Bits) (X V T : Ω) :
    conditional D (paste D X T) V = conditional D X V := by
  simp only [conditional, heldMass, twice]

def outer (D : Bits) (f : Ω → ℝ) : Prop := ∀ X V, f (paste D X V) = f X

def inner (D : Bits) (f : Ω → ℝ) : Prop := ∀ X V, f (paste D X V) = f V

/-- A free link has zero index in a retained assignment. -/
def outside (D : Bits) (m : Pattern) : Prop := ∀ e, D e = true → m e = 0

/-- A held link has zero index in a free assignment. -/
def inside (D : Bits) (m : Pattern) : Prop := ∀ e, D e = false → m e = 0

private lemma inner_kernel {D : Bits} {n : Pattern} (h : inside D n) (Y : Ω) :
    inner D (blockKernel n Y) := by
  intro X V
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases he : D e
  · simp [oneSpin,h e he,spinChar_zero]
  · simp [paste,he]

theorem outer_projected {D : Bits} {m : Pattern} (h : outside D m) (Z : Ω) :
    outer D (physicalBlock m Z) := by
  intro X V
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases he : D e
  · simp [paste,he]
  · simp [oneSpin,h e he,spinChar_zero]

private lemma hold_weight {D : Bits} {g : Ω → ℝ} (hg : Continuous g) (h : outer D g) :
    (∫ X, density X * g X ∂μ₃) = ∫ X, heldMass D X * g X ∂μ₃ := by
  rw [← joint D (den_ct.mul hg)]
  unfold outer at h
  simp_rw [h,integral_mul_const]
  rfl

def weighted (f : Ω → ℝ) (X : Ω) := density X * f X

private lemma held_cov {D : Bits} {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ho : outer D f) (hi : inner D g) :
    (∫ X, weighted f X * g X ∂μ₃) =
      ∫ X, weighted f X * (∫ V, conditional D X V * g V ∂μ₃) ∂μ₃ := by
  let b := fun X ↦ ∫ V, conditional D X V * g V ∂μ₃
  have hb : Continuous b := continuous_integral_compact μ₃
    (fun X V ↦ conditional D X V * g V) ((conditional_ct D).mul (hg.comp continuous_snd))
  have hb' : outer D b := by
    intro X V
    simp only [b,held]
  have h0 : outer D (fun X ↦ f X * b X) :=
    fun X V ↦ by rw [ho X V,hb' X V]
  have hc : Continuous (weighted f) := den_ct.mul hf
  rw [← joint D (hc.mul hg)]
  change _ = ∫ X, density X * f X * b X ∂μ₃
  simp_rw [mul_assoc (density _) (f _)]
  rw [hold_weight (hf.mul hb) h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  have he (V : Ω) : weighted f (paste D X V) * g (paste D X V) =
      heldMass D X * (f X * (conditional D X V * g V)) := by
    unfold weighted conditional
    rw [ho X V, hi X V]
    have := (mass_pos D X).ne'
    field_simp
  simp_rw [he, integral_const_mul]
  rfl

/-- Integral of the held test against the conditional kernel at the held density. -/
def profile (D : Bits) (f : Ω → ℝ) (V : Ω) : ℝ :=
  ∫ X, weighted f X * conditional D X V ∂μ₃

private lemma profile_ct {f : Ω → ℝ} (hf : Continuous f) (D : Bits) :
    Continuous (profile D f) :=
  continuous_integral_compact μ₃ (fun V X ↦ weighted f X * conditional D X V)
    (((show Continuous (weighted f) from den_ct.mul hf).comp
      continuous_snd).mul ((conditional_ct D).comp continuous_swap))

set_option maxHeartbeats 1400000 in
-- Exchange the fixed link projection and the conditional Haar integral.
theorem projected_profile {D : Bits} {n : Pattern} {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer D f) (hi : inside D n) (Y : Ω) :
    readBlock (weighted f) n Y = readBlock (profile D f) n Y := by
  let g := blockKernel n Y
  have hg : Continuous g := block_slice_ct n Y
  have hc : Continuous (weighted f) := den_ct.mul hf
  have he (X : Ω) :
      weighted f X * (∫ V, conditional D X V * g V ∂μ₃) =
      ∫ V, g V * (weighted f X * conditional D X V) ∂μ₃ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; ring)
  calc
    _ = ∫ X, weighted f X * g X ∂μ₃ :=
      integral_congr_ae (Filter.Eventually.of_forall fun X ↦ mul_comm _ _)
    _ = _ := held_cov hf hg ho (inner_kernel hi Y)
    _ = ∫ X, ∫ V, g V * (weighted f X * conditional D X V) ∂μ₃ ∂μ₃ := by simp_rw [he]
    _ = _ := by
      rw [integral_integral_swap (cInt ((μ₃).prod μ₃)
        ((hg.comp continuous_snd).mul ((hc.comp continuous_fst).mul (conditional_ct D))))]
      simp_rw [integral_const_mul]
      rfl

def centered (f : Ω → ℝ) (X : Ω) := f X - ∫ V, density V * f V ∂μ₃

def response (D : Bits) (f : Ω → ℝ) := profile D (centered f)

private lemma response_ct {f : Ω → ℝ} (hf : Continuous f) (D : Bits) :
    Continuous (response D f) := profile_ct (f := centered f) (hf.sub continuous_const) D

theorem projected {D : Bits} {n : Pattern} {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer D f) (hi : inside D n) (Y : Ω) :
    readBlock (source f) n Y = readBlock (response D f) n Y :=
  projected_profile (f := centered f) (hf.sub continuous_const)
    (fun X V ↦ by simp only [centered,ho X V]) hi Y

/-- Marginalizing the conditional kernel over the actual held record
removes its common contribution to all columns, including the constant. -/
def price (D : Bits) : ℝ := ∫ V, sliceVariance (fun X ↦ conditional D X V) ∂μ₃

private lemma var_ct (D : Bits) :
    Continuous (fun V ↦ sliceVariance (fun X ↦ conditional D X V)) := by
  have h := (conditional_ct D).comp continuous_swap
  exact (continuous_integral_compact μ₃ (fun V X ↦ density X * conditional D X V ^ 2)
    ((den_ct.comp continuous_snd).mul (h.pow 2))).sub
    ((continuous_integral_compact μ₃ (fun V X ↦ density X * conditional D X V)
      ((den_ct.comp continuous_snd).mul h)).pow 2)

private lemma var_nn {x : Ω → ℝ} (hx : Continuous x) : 0 ≤ sliceVariance x := by
  rw [← fluctuation_cost hx]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

theorem price_nonneg (D : Bits) : 0 ≤ price D :=
  integral_nonneg fun _ ↦ var_nn ((conditional_ct D).comp (continuous_id.prodMk continuous_const))

theorem conditional_bessel {D : Bits} {f : Ω → ℝ} (hf : Continuous f)
    (ho : outer D f) (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) :
    ∑ n ∈ S, mixedRow f n ≤ sliceVariance f * price D := by
  have he (n) (hn : n ∈ S) : mixedRow f n =
      ∫ Y, readBlock (response D f) n Y ^ 2 ∂μ₃ := by
    rw [read_eq hf]
    simp_rw [projected hf ho (hi n hn)]
  rw [Finset.sum_congr rfl he]
  refine (read_sum (response_ct hf D) S).trans ?_
  rw [price, ← integral_const_mul]
  refine integral_mono (cInt μ₃ ((response_ct hf D).pow 2))
    ((cInt μ₃ (var_ct D)).const_mul _) fun V ↦ ?_
  exact signed_spatial_cauchy hf
    (show Continuous (fun X ↦ conditional D X V) from
      (conditional_ct D).comp (continuous_id.prodMk continuous_const))

set_option maxHeartbeats 1400000 in
-- Compute the whole centered row before applying the projection estimate.
/-- All columns of a retained row, with their true eigenvalues. -/
theorem row {D : Bits} {m : Pattern} (ho : outside D m)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) {r : ℝ}
    (hr : 0 ≤ r) (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    ∑ n ∈ S, actualCell m n ≤ actualTrace m * (r * price D) := by
  have h (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [actualTrace, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ h n), ← integral_mul_const]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ h n))
    ((cInt μ₃ (continuous_variance m)).mul_const _) fun Z ↦ ?_
  have hf := physical_col m Z
  calc
    _ ≤ ∑ n ∈ S, r * mixedRow (physicalBlock m Z) n := by
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hw n hn) ?_
      rw [read_eq hf]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    _ = r * (∑ n ∈ S, mixedRow (physicalBlock m Z) n) := (Finset.mul_sum _ _ _).symm
    _ ≤ r * (sliceVariance (physicalBlock m Z) * price D) :=
      mul_le_mul_of_nonneg_left (conditional_bessel hf (outer_projected ho Z) S hi) hr
    _ = _ := by ring

/-- A sublist of a rectangle can use the common-field bound. The
complement must be taken against that same sublist. -/
theorem price_entries (D : Bits) (A S : Finset Pattern)
    (ho : ∀ m ∈ A, outside D m) (hi : ∀ n ∈ S, inside D n)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ n ∈ S, assignmentWeight n ≤ r)
    (P : Finset (Pattern × Pattern)) (hp : P ⊆ A ×ˢ S) :
    (∑ p ∈ P, actualCell p.1 p.2) ≤ (∑ m ∈ A, actualTrace m) * (r * price D) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : Pattern × Pattern ↦ actualCell p.1 p.2) hp
    (fun p _ _ ↦ actualCell_nonneg _ _)).trans ?_
  rw [Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm ↦ row (ho m hm) S hi hr hw

private lemma constant_free {n : Pattern} (hn : n ≠ 0) (X : Ω) :
    readBlock (fun _ ↦ 1) n X = 0 := by
  have h := block_join n 0 X 1
  have hz (U : Ω) : blockKernel 0 U 1 = 1 := by simp [blockKernel,oneSpin,spinChar_zero]
  simpa only [Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D.joinSlabs,
    hz,ite_eq_right hn,readBlock] using h

/-- The raw reference mean of a nonzero projected assignment is zero.
There is no assertion here about its interacting mean. -/
theorem physical_haar_zero {n : Pattern} (hn : n ≠ 0) (Y : Ω) :
    (∫ V, physicalBlock n Y V ∂μ₃) = 0 := by
  have h := averaged_read n Y (f := fun _ ↦ 1) continuous_const
  simpa only [mul_one, constant_free hn, integral_zero] using h

private lemma physical_inner {D : Bits} {n : Pattern} (hi : inside D n) (Y : Ω) :
    inner D (physicalBlock n Y) := by
  intro X V
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ inner_kernel hi _ X V)

/-- Multiplication by an arbitrary retained factor still leaves zero
reference mean on the free links, here proved before reweighting. -/
theorem retained_haar_zero {D : Bits} {n : Pattern} (hi : inside D n) (hn : n ≠ 0)
    (Y X : Ω) {f : Ω → ℝ} (ho : outer D f) :
    (∫ V, f (paste D X V) * physicalBlock n Y (paste D X V) ∂μ₃) = 0 := by
  have he (V : Ω) := physical_inner hi Y X V
  simp_rw [ho X,he,integral_const_mul,physical_haar_zero hn,mul_zero]

def chiCost (D : Bits) (X : Ω) : ℝ :=
  ∫ V, (conditional D X V - 1)^2 ∂μ₃

/-- The free law is normalized separately at the specified field X. -/
theorem reference_bessel (D : Bits) (X : Ω) (S : Finset Pattern) (hs : ∀ n ∈ S, n ≠ 0) :
    (∑ n ∈ S, ∫ Y, readBlock (conditional D X) n Y ^ 2 ∂μ₃) ≤ chiCost D X := by
  have hc : Continuous (conditional D X) :=
    (conditional_ct D).comp (continuous_const.prodMk continuous_id)
  have he (n : Pattern) (hn : n ∈ S) (Y : Ω) :
      readBlock (conditional D X) n Y = readBlock (fun V ↦ conditional D X V - 1) n Y := by
    have hb := block_slice_ct n Y
    have h : (∫ V, blockKernel n Y V * 1 ∂μ₃) = 0 := constant_free (hs n hn) Y
    unfold readBlock
    simp_rw [mul_sub]
    rw [integral_sub (cInt μ₃ (hb.mul hc)) (cInt μ₃ (hb.mul continuous_const)),h,sub_zero]
  have hc' : Continuous (fun V ↦ conditional D X V - 1) := hc.sub continuous_const
  refine le_trans ?_ (read_sum hc' S)
  refine Finset.sum_le_sum fun n hn ↦ le_of_eq ?_
  simp_rw [he n hn]

private lemma var_at_one {g : Ω → ℝ} (hg : Continuous g) :
    sliceVariance g + ((∫ X, density X * g X ∂μ₃) - 1)^2 =
      ∫ X, density X * (g X - 1)^2 ∂μ₃ := by
  have h (X : Ω) : density X * (g X - 1)^2 =
      density X * g X ^ 2 - 2 * (density X * g X) + density X := by ring
  have h₁ := cInt μ₃ (den_ct.mul (hg.pow 2))
  have h₂ := (cInt μ₃ (den_ct.mul hg)).const_mul (2:ℝ)
  simp_rw [h]
  rw [integral_add (h₁.sub h₂) (cInt μ₃ den_ct),integral_sub h₁ h₂,
    integral_const_mul,common_probability.2,sliceVariance]
  ring

/-- The unused part of the conditional chi-square cost is exactly
the square of a free-field marginal shift, averaged under reference Haar. -/
theorem price_exact (D : Bits) :
    price D + (∫ V, ((∫ X, density X * conditional D X V ∂μ₃) - 1)^2 ∂μ₃) =
      ∫ X, heldMass D X * chiCost D X ∂μ₃ := by
  have hc : Continuous (chiCost D) :=
    continuous_integral_compact μ₃ (fun X V ↦ (conditional D X V - 1)^2)
      (((conditional_ct D).sub continuous_const).pow 2)
  have ho : outer D (chiCost D) := by
    intro X V
    simp only [chiCost,held]
  have hg : Continuous (fun V ↦ ∫ X, density X * conditional D X V ∂μ₃) :=
    continuous_integral_compact μ₃ (fun V X ↦ density X * conditional D X V)
      ((den_ct.comp continuous_snd).mul ((conditional_ct D).comp continuous_swap))
  rw [← hold_weight hc ho,price,← integral_add (cInt μ₃ (var_ct D))
    (cInt μ₃ ((hg.sub continuous_const).pow 2))]
  have he (V : Ω) := var_at_one (g := fun X ↦ conditional D X V)
    ((conditional_ct D).comp (continuous_id.prodMk continuous_const))
  simp_rw [he]
  rw [integral_integral_swap (cInt ((μ₃).prod μ₃) ((den_ct.comp continuous_snd).mul
    ((((conditional_ct D).comp continuous_swap).sub continuous_const).pow 2)))]
  simp_rw [integral_const_mul]
  rfl

def marginal (D : Bits) (V : Ω) : ℝ := ∫ X, density X * conditional D X V ∂μ₃

def baseline (D : Bits) : ℝ := ∫ V, (marginal D V - 1)^2 ∂μ₃

private lemma marginal_ct (D : Bits) : Continuous (marginal D) :=
  continuous_integral_compact μ₃ (fun V X ↦ density X * conditional D X V)
    ((den_ct.comp continuous_snd).mul ((conditional_ct D).comp continuous_swap))

private lemma add_baseline (D : Bits) {g : Ω → ℝ} (hg : Continuous g) (V : Ω) :
    profile D g V =
    response D g V + (∫ X, weighted g X ∂μ₃) * marginal D V := by
  have hc : Continuous (fun X ↦ conditional D X V) :=
    (conditional_ct D).comp (continuous_id.prodMk continuous_const)
  have h : Continuous (weighted (centered g)) := den_ct.mul (hg.sub continuous_const)
  unfold response profile marginal
  rw [← integral_const_mul, ← integral_add (cInt μ₃ (h.mul hc))
    ((cInt μ₃ (den_ct.mul hc)).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
    dsimp only
    unfold weighted centered
    ring)

private lemma subtract_const {n : Pattern} (hn : n ≠ 0)
    {g : Ω → ℝ} (hg : Continuous g) (b : ℝ) (Y : Ω) :
    readBlock g n Y = readBlock (fun V ↦ g V - b) n Y := by
  have hc := block_slice_ct n Y
  have h : (∫ V, blockKernel n Y V * 1 ∂μ₃) = 0 := constant_free hn Y
  simp only [mul_one] at h
  unfold readBlock
  simp_rw [mul_sub]
  rw [integral_sub (cInt μ₃ (hc.mul hg)) ((cInt μ₃ hc).mul_const _),
    integral_mul_const,h,zero_mul,sub_zero]

private lemma young (a b t : ℝ) (ht : 0 < t) :
    (a + b)^2 ≤ (1+t) * a^2 + (1+1/t) * b^2 := by
  apply le_of_mul_le_mul_left _ ht
  field_simp
  nlinarith only [sq_nonneg (t*a-b)]

set_option maxHeartbeats 1800000 in
-- Carry the retained multiplier through the splice and the common density.
/-- Both terms are paid under one outer law. The centered part is priced
by the conditional variance. Only the Haar reference constant is discarded
from the second term. -/
theorem retained_profile {D : Bits} {g : Ω → ℝ} (hg : Continuous g) (ho : outer D g)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    (∑ n ∈ S, ∫ Y, readBlock (weighted g) n Y ^ 2 ∂μ₃) ≤
      (1+t) * (sliceVariance g * price D) +
        (1+1/t) * (∫ X, weighted g X ∂μ₃)^2 * baseline D := by
  let b := ∫ X, weighted g X ∂μ₃
  let R := fun V ↦ profile D g V - b
  have hR : Continuous R := (profile_ct hg D).sub continuous_const
  have he (n) (hn : n ∈ S) : (∫ Y, readBlock (weighted g) n Y ^ 2 ∂μ₃) =
      ∫ Y, readBlock R n Y ^ 2 ∂μ₃ := by
    unfold R
    simp_rw [projected_profile hg ho (hi n hn),subtract_const (hs n hn) (profile_ct hg D) b]
  rw [Finset.sum_congr rfl he]
  refine (read_sum hR S).trans ?_
  have hc : Continuous (fun V ↦ (marginal D V - 1)^2) :=
    ((marginal_ct D).sub continuous_const).pow 2
  have hn : (∫ V, response D g V ^ 2 ∂μ₃) ≤ sliceVariance g * price D := by
    rw [price,← integral_const_mul]
    refine integral_mono (cInt μ₃ ((response_ct hg D).pow 2))
      ((cInt μ₃ (var_ct D)).const_mul _) fun V ↦ ?_
    exact signed_spatial_cauchy hg
      (show Continuous (fun X ↦ conditional D X V) from
        (conditional_ct D).comp (continuous_id.prodMk continuous_const))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1+t)) le_rfl)
  rw [baseline, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((cInt μ₃ ((response_ct hg D).pow 2)).const_mul _)
      ((cInt μ₃ hc).const_mul _)]
  refine integral_mono (cInt μ₃ (hR.pow 2))
    (((cInt μ₃ ((response_ct hg D).pow 2)).const_mul _).add ((cInt μ₃ hc).const_mul _))
      fun V ↦ ?_
  have hx : R V = response D g V + b * (marginal D V - 1) := by
    unfold R b
    rw [add_baseline D hg]
    ring
  rw [hx]
  refine (young _ _ t ht).trans ?_
  unfold b
  exact le_of_eq (by ring)

private lemma variance_mul {f x : Ω → ℝ} (hf : Continuous f) (hx : Continuous x)
    {L : ℝ} (hl : ∀ X, x X ^ 2 ≤ L) :
    sliceVariance (fun X ↦ centered f X * x X) ≤ L * sliceVariance f := by
  have hc : Continuous (centered f) := hf.sub continuous_const
  have he : (∫ X, density X * centered f X ^ 2 ∂μ₃) = sliceVariance f := by
    rw [← fluctuation_cost hf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    unfold centered fluctuation
    rw [← rootDensity_sq X]
    ring
  rw [← he,← integral_const_mul]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  refine integral_mono (cInt μ₃ (den_ct.mul ((hc.mul hx).pow 2)))
    ((cInt μ₃ (den_ct.mul (hc.pow 2))).const_mul _) fun X ↦ ?_
  rw [mul_pow,← mul_assoc,mul_comm L]
  exact mul_le_mul_of_nonneg_left (hl X) (mul_nonneg (density_nn X) (sq_nonneg _))

/-- A retained factor is allowed to depend on every held link, including
all the repeated reads of the first assignment. The baseline coefficient
is the actual centered pairing with this retained factor. -/
theorem retained_multiplier {D : Bits} {f x : Ω → ℝ}
    (hf : Continuous f) (hx : Continuous x) (ho : outer D f) (hx' : outer D x)
    {L : ℝ} (hl : ∀ X, x X ^ 2 ≤ L)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    (∑ n ∈ S, ∫ Y, readBlock (fun X ↦ source f X * x X) n Y ^ 2 ∂μ₃) ≤
      (1+t) * (L * sliceVariance f * price D) +
        (1+1/t) * (∫ X, source f X * x X ∂μ₃)^2 * baseline D := by
  let g := fun X ↦ centered f X * x X
  have hg : Continuous g := (hf.sub continuous_const).mul hx
  have hg' : outer D g := fun X V ↦ by simp only [g,centered,ho X V,hx' X V]
  have e : (fun X ↦ source f X * x X) = weighted g := by
    funext X
    exact mul_assoc _ _ _
  have eb : (∫ X, source f X * x X ∂μ₃) = ∫ X, weighted g X ∂μ₃ :=
    congrArg (fun j ↦ ∫ X, j X ∂μ₃) e
  rw [eb,e]
  refine (retained_profile hg hg' S hi hs t ht).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (variance_mul hf hx hl) (price_nonneg D)) (by positivity)
  · exact le_rfl

/-- Center the entire retained-density product, with the free Haar
baseline removed only for nonconstant assignments. -/
def entry (D : Bits) (x : Ω → ℝ) (V X : Ω) := x X * (conditional D X V - 1)

def centeredCost (D : Bits) (x : Ω → ℝ) := ∫ V, sliceVariance (entry D x V) ∂μ₃

private lemma entry_ct (D : Bits) {x : Ω → ℝ} (hx : Continuous x) :
    Continuous (fun p : Ω × Ω ↦ entry D x p.1 p.2) :=
  (hx.comp continuous_snd).mul (((conditional_ct D).comp continuous_swap).sub continuous_const)

private lemma cost_ct (D : Bits) {x : Ω → ℝ} (hx : Continuous x) :
    Continuous fun V ↦ sliceVariance (entry D x V) :=
  (continuous_integral_compact μ₃ (fun V X ↦ density X * entry D x V X ^ 2)
    ((den_ct.comp continuous_snd).mul ((entry_ct D hx).pow 2))).sub
    ((continuous_integral_compact μ₃ (fun V X ↦ density X * entry D x V X)
      ((den_ct.comp continuous_snd).mul (entry_ct D hx))).pow 2)

set_option maxHeartbeats 1400000 in
-- Expand the centered square including both averaged density terms.
theorem centeredCost_exact (D : Bits) {x : Ω → ℝ} (hx : Continuous x) :
    centeredCost D x =
      (∫ X, density X * x X ^ 2 * chiCost D X ∂μ₃) -
      ∫ V, (∫ X, density X * entry D x V X ∂μ₃)^2 ∂μ₃ := by
  have hc := entry_ct D hx
  have h₁ := continuous_integral_compact μ₃ (fun V X ↦ density X * entry D x V X ^ 2)
    ((den_ct.comp continuous_snd).mul (hc.pow 2))
  have h₂ := continuous_integral_compact μ₃ (fun V X ↦ density X * entry D x V X)
    ((den_ct.comp continuous_snd).mul hc)
  unfold centeredCost sliceVariance
  rw [integral_sub (cInt μ₃ h₁) (cInt μ₃ (h₂.pow 2)),integral_integral_swap
    (cInt ((μ₃).prod μ₃) ((den_ct.comp continuous_snd).mul (hc.pow 2)))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  unfold chiCost entry
  simp_rw [mul_pow,← mul_assoc,integral_const_mul]

set_option maxHeartbeats 2200000 in
-- Use the centered profile for every assignment in the retained family.
theorem centered_row {D : Bits} {f x : Ω → ℝ}
    (hf : Continuous f) (hx : Continuous x) (ho : outer D f) (hx' : outer D x)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0) :
    (∑ n ∈ S, ∫ Y, readBlock (fun X ↦ source f X * x X) n Y ^ 2 ∂μ₃) ≤
      sliceVariance f * centeredCost D x := by
  let g := fun X ↦ centered f X * x X
  let b := ∫ X, weighted g X ∂μ₃
  have hg : Continuous g := (hf.sub continuous_const).mul hx
  have hg' : outer D g := fun X V ↦ by simp only [g,centered,ho X V,hx' X V]
  have hw : Continuous (weighted g) := den_ct.mul hg
  have e : (fun X ↦ source f X * x X) = weighted g := funext fun X ↦ mul_assoc _ _ _
  let R := fun V ↦ profile D g V - b
  have hR : Continuous R := (profile_ct hg D).sub continuous_const
  have he (n) (hn : n ∈ S) : (∫ Y, readBlock (weighted g) n Y ^ 2 ∂μ₃) =
      ∫ Y, readBlock R n Y ^ 2 ∂μ₃ := by
    unfold R
    simp_rw [projected_profile hg hg' (hi n hn),subtract_const (hs n hn) (profile_ct hg D) b]
  rw [e,Finset.sum_congr rfl he]
  refine (read_sum hR S).trans ?_
  rw [centeredCost,← integral_const_mul]
  refine integral_mono (cInt μ₃ (hR.pow 2)) ((cInt μ₃ (cost_ct D hx)).const_mul _) fun V ↦ ?_
  have hc : Continuous (fun X ↦ conditional D X V) :=
    (conditional_ct D).comp (continuous_id.prodMk continuous_const)
  have hz : R V = ∫ X, source f X * entry D x V X ∂μ₃ := by
    unfold R profile b
    rw [← integral_sub (cInt μ₃ (hw.mul hc)) (cInt μ₃ hw)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [← e]
    unfold entry
    ring
  rw [hz]
  exact signed_spatial_cauchy hf (hx.mul (hc.sub continuous_const))

/-! ## One common retained index in the second column -/

/-- Each label belongs to one side of this mask. The first column of
the covariance can still read any of the retained links, with repeats. -/
def joinIndex (D : Bits) (r n : Pattern) : Pattern :=
  fun e ↦ if D e then n e else r e

theorem join_injective (D : Bits) (r : Pattern) {n p : Pattern}
    (hn : inside D n) (hp : inside D p) (he : joinIndex D r n = joinIndex D r p) : n = p := by
  funext e
  cases h : D e
  · rw [hn e h,hp e h]
  · simpa [joinIndex,h] using congrFun he e

theorem joined_weight {D : Bits} {r n : Pattern} (hr : outside D r) (hn : inside D n) :
    assignmentWeight (joinIndex D r n) = assignmentWeight r * assignmentWeight n := by
  unfold assignmentWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : D e
  · simp only [joinIndex,h, Bool.false_eq_true, ↓reduceIte,hn e h,scalar_eigen,mul_one]
  · simp only [joinIndex,h, ↓reduceIte,hr e h,scalar_eigen,one_mul]

private lemma retained_kernel {D : Bits} {r : Pattern} (hr : outside D r) (W : Ω) :
    outer D (blockKernel r W) := by
  intro X V
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : D e
  · simp [paste,h]
  · simp [oneSpin,hr e h,spinChar_zero]

theorem joined_kernel {D : Bits} {r n : Pattern} (hr : outside D r) (hn : inside D n)
    (W Y X : Ω) :
    blockKernel (joinIndex D r n) (paste D W Y) X =
      blockKernel r W X * blockKernel n Y X := by
  unfold blockKernel
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : D e
  · simp [joinIndex,paste,h,oneSpin,hn e h,spinChar_zero]
  · simp [joinIndex,paste,h,oneSpin,hr e h,spinChar_zero]

private lemma joined_read {D : Bits} {r n : Pattern} (hr : outside D r) (hn : inside D n)
    (f : Ω → ℝ) (W Y : Ω) :
    readBlock (source f) (joinIndex D r n) (paste D W Y) =
    readBlock (fun X ↦ source f X * blockKernel r W X) n Y := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  rw [joined_kernel hr hn]
  ring

/-- The subtraction here is the full centered vector subtraction for
a fixed retained kernel, made separately before integrating its index. -/
def heldPrice (D : Bits) (K : Ω → Ω → ℝ) :=
  ∫ W, centeredCost D (K W) ∂μ₃

set_option maxHeartbeats 1400000 in
-- Verify joint continuity of the conditional density and both kernel arguments.
private lemma heldPrice_ct (D : Bits) {K : Ω → Ω → ℝ}
    (hK : Continuous (fun p : Ω × Ω ↦ K p.1 p.2)) :
    Continuous fun W ↦ centeredCost D (K W) := by
  have hd : Continuous (fun p : (Ω × Ω) × Ω ↦ density p.2) :=
    den_ct.comp continuous_snd
  have he : Continuous (fun p : (Ω × Ω) × Ω ↦ entry D (K p.1.1) p.1.2 p.2) :=
    (cont_pair_on K hK (fun p : (Ω × Ω) × Ω ↦ p.1.1) (fun p ↦ p.2)
      (continuous_fst.comp continuous_fst) continuous_snd).mul
      ((cont_pair_on (conditional D) (conditional_ct D) (fun p : (Ω × Ω) × Ω ↦ p.2)
        (fun p ↦ p.1.2)
        continuous_snd (continuous_snd.comp continuous_fst)).sub continuous_const)
  have h₁ := continuous_integral_compact μ₃
    (fun p : Ω × Ω ↦ fun X ↦ density X * entry D (K p.1) p.2 X ^ 2)
    (hd.mul (he.pow 2))
  have h₂ := continuous_integral_compact μ₃
    (fun p : Ω × Ω ↦ fun X ↦ density X * entry D (K p.1) p.2 X)
    (hd.mul he)
  exact continuous_integral_compact μ₃ (fun W V ↦ sliceVariance (entry D (K W) V))
    (h₁.sub (h₂.pow 2))

set_option maxHeartbeats 1700000 in
-- The block factorization must hold under each splice inside the Haar square.
private lemma joined_sum {D : Bits} {r : Pattern} {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer D f) {K : Ω → Ω → ℝ}
    (hK : Continuous (fun p : Ω × Ω ↦ K p.1 p.2)) (hk : ∀ W, outer D (K W))
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0)
    (hid : ∀ n ∈ S, ∀ W Y : Ω, readBlock (source f) (joinIndex D r n) (paste D W Y) =
      readBlock (fun X ↦ source f X * K W X) n Y) :
    ∑ n ∈ S, mixedRow f (joinIndex D r n) ≤ sliceVariance f * heldPrice D K := by
  have hc : Continuous (source f) := den_ct.mul (hf.sub continuous_const)
  let G := fun n W Y ↦ readBlock (source f) (joinIndex D r n) (paste D W Y) ^ 2
  have hg (n) : Continuous (fun W ↦ ∫ Y, G n W Y ∂μ₃) :=
    continuous_integral_compact μ₃ (G n) (((read_ct hc _).comp (paste_ct D)).pow 2)
  have he (n) : mixedRow f (joinIndex D r n) = ∫ W, ∫ Y, G n W Y ∂μ₃ ∂μ₃ := by
    rw [read_eq hf]
    exact (joint D ((read_ct hc _).pow 2)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun n _ ↦ cInt μ₃ (hg n)),heldPrice,← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ cInt μ₃ (hg n)))
    ((cInt μ₃ (heldPrice_ct D hK)).const_mul _) fun W ↦ ?_
  refine le_trans ?_ (centered_row hf
    (show Continuous (K W) from hK.comp (continuous_const.prodMk continuous_id)) ho (hk W) S hi hs)
  refine Finset.sum_le_sum fun n hn ↦ le_of_eq ?_
  simp_rw [G,hid n hn]

set_option maxHeartbeats 1800000 in
-- Integrate both feature variables after controlling the complete row.
/-- The price of a full family of joined second assignments. The retained
and free eigenvalue factors occur once each. The actual first column is
gauge averaged, allowing the exact row identity before the split. -/
private lemma joined_cells_for {K : Ω → Ω → ℝ}
    (hK : Continuous (fun p : Ω × Ω ↦ K p.1 p.2)) {D : Bits} {m r : Pattern}
    (hm : outside D m) (hr : outside D r)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) (hw : ∀ n ∈ S, assignmentWeight n ≤ a)
    (hk : ∀ W, outer D (K W))
    (hid : ∀ Z, ∀ n ∈ S, ∀ W Y : Ω,
      readBlock (source (physicalBlock m Z)) (joinIndex D r n) (paste D W Y) =
        readBlock (fun X ↦ source (physicalBlock m Z) X * K W X) n Y) :
    ∑ j ∈ S.image (joinIndex D r), actualCell m j ≤
      actualTrace m * (assignmentWeight r * a * heldPrice D K) := by
  have h (n : Pattern) : Integrable (fun Z ↦ assignmentWeight (joinIndex D r n) *
      mixedRow (physicalBlock m Z) (joinIndex D r n)) μ₃ :=
    (cInt μ₃ (mixed_row_ct m _)).const_mul _
  rw [Finset.sum_image (fun n hn p hp he ↦ join_injective D r (hi n hn) (hi p hp) he)]
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [actualTrace,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ h n),← integral_mul_const]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ h n))
    ((cInt μ₃ (continuous_variance m)).mul_const _) fun Z ↦ ?_
  have hf := physical_col m Z
  calc
    _ ≤ ∑ n ∈ S, assignmentWeight r * a * mixedRow (physicalBlock m Z) (joinIndex D r n) := by
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ ?_
      · rw [joined_weight hr (hi n hn)]
        exact mul_le_mul_of_nonneg_left (hw n hn) (assignmentWeight_nn r)
      · rw [read_eq hf]
        exact integral_nonneg fun _ ↦ sq_nonneg _
    _ = assignmentWeight r * a * (∑ n ∈ S, mixedRow (physicalBlock m Z) (joinIndex D r n)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ assignmentWeight r * a * (sliceVariance (physicalBlock m Z) * heldPrice D K) :=
      mul_le_mul_of_nonneg_left (joined_sum (r := r) hf (outer_projected hm Z) hK hk S hi hs
        (hid Z))
        (mul_nonneg (assignmentWeight_nn r) ha)
    _ = _ := by ring

theorem joined_cells {D : Bits} {m r : Pattern} (hm : outside D m) (hr : outside D r)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0)
    {a : ℝ} (ha : 0 ≤ a) (hw : ∀ n ∈ S, assignmentWeight n ≤ a) :
    ∑ j ∈ S.image (joinIndex D r), actualCell m j ≤
      actualTrace m * (assignmentWeight r * a * heldPrice D (blockKernel r)) :=
  joined_cells_for (block_ct r) hm hr S hi hs ha hw (retained_kernel hr)
    (fun Z n hn ↦ joined_read hr (hi n hn) (physicalBlock m Z))

local notation "Γ" => (Site3D Λ → SU2Group)
local notation "ν₃" => siteHaar3D SU2Group Λ

/-- A set of sites separating the two parts of a joined column. Neither
part is required to be separated from the first covariance row. -/
def separate (r n : Pattern) : Prop := ∃ c : Site3D Λ → Bool,
    (∀ e, r e ≠ 0 → c e.1 = true ∧ c (shiftSite3D e.1 e.2) = true) ∧
    (∀ e, n e ≠ 0 → c e.1 = false ∧ c (shiftSite3D e.1 e.2) = false)

set_option maxHeartbeats 2600000 in
-- Factor both the link product and the vertex average across disjoint sectors.
/-- Average only the site rotations on the retained support. The full
centered source is invariant under each of these rotations. -/
theorem separated_projection {D : Bits} {r n : Pattern} (hr : outside D r)
    (hn : inside D n) (hv : separate r n) {φ : Ω → ℝ} (hφ : Continuous φ)
    (hinv : ∀ (τ : Γ) X, φ (gauge3D τ X) = φ X) (W Y : Ω) :
    readBlock φ (joinIndex D r n) (paste D W Y) =
    readBlock (fun X ↦ φ X * physicalBlock r W X) n Y := by
  obtain ⟨c,hrc,hnc⟩ := hv
  let g := fun X ↦ φ X * blockKernel n Y X
  have hg : Continuous g :=
    hφ.mul
      (block_slice_ct n Y)
  have ha (τ : Γ) : readBlock g r (gauge3D τ W) = readBlock g r W := by
    let σ : Γ := fun z ↦ if c z then τ z else 1
    have h₁ (X : Ω) : blockKernel r (gauge3D τ W) X = blockKernel r (gauge3D σ W) X := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : r e = 0
      · simp [he,oneSpin,spinChar_zero]
      · obtain ⟨h₁,h₂⟩ := hrc e he
        simp [gauge3D,σ,h₁,h₂]
    have h₂ (X : Ω) : blockKernel n Y (gauge3D σ⁻¹ X) = blockKernel n Y X := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : n e = 0
      · simp [he,oneSpin,spinChar_zero]
      · obtain ⟨h₁,h₂⟩ := hnc e he
        simp [gauge3D,σ,h₁,h₂]
    let E := (gaugeHomeomorph3D SU2Group (M := Λ) σ⁻¹).toMeasurableEquiv
    have hm : MeasurePreserving E μ₃ μ₃ := measurePreserving_gauge3D SU2Group σ⁻¹
    unfold readBlock
    rw [← hm.integral_comp' (fun X ↦ blockKernel r W X * g X)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    change blockKernel r (gauge3D τ W) X * g X =
      blockKernel r W (gauge3D σ⁻¹ X) * g (gauge3D σ⁻¹ X)
    unfold g
    rw [h₁,reflect_spin,block_symm r _ W,hinv,h₂]
  calc
    _ = readBlock g r W := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only [g]
      rw [joined_kernel hr hn]
      ring
    _ = ∫ X, physicalBlock r W X * g X ∂μ₃ := by
      rw [averaged_read r W hg]
      simp_rw [ha]
      simp
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      dsimp only [g]
      ring

theorem isolated_projection {D : Bits} {r n : Pattern} (hr : outside D r)
    (hn : inside D n) (hv : separate r n) (m : Pattern) (Z W Y : Ω) :
    readBlock (source (physicalBlock m Z)) (joinIndex D r n) (paste D W Y) =
    readBlock (fun X ↦ source (physicalBlock m Z) X * physicalBlock r W X) n Y :=
  separated_projection hr hn hv
    ((projected_source_ct m).comp (continuous_const.prodMk continuous_id))
    (projected_source_gauge m Z) W Y

/-- With a separating site set the retained price uses the physical
kernel itself. Both assemblies use the full centered vector. -/
theorem separated_cells {D : Bits} {m r : Pattern} (hm : outside D m) (hr : outside D r)
    (S : Finset Pattern) (hi : ∀ n ∈ S, inside D n) (hs : ∀ n ∈ S, n ≠ 0)
    (hv : ∀ n ∈ S, separate r n)
    {a : ℝ} (ha : 0 ≤ a) (hw : ∀ n ∈ S, assignmentWeight n ≤ a) :
    ∑ j ∈ S.image (joinIndex D r), actualCell m j ≤
      actualTrace m * (assignmentWeight r * a * heldPrice D (physicalBlock r)) :=
  joined_cells_for (physical_ct r) hm hr S hi hs ha hw (outer_projected hr)
    (fun Z n hn ↦ isolated_projection hr (hi n hn) (hv n hn) m Z)

/-! ## A control on a real joined column -/

open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam continuous_walkFam)
open Aperanton.CutLayerLessTheFourLinkWalks4D (sq_walkJ)

set_option maxHeartbeats 2000000 in
-- Use a face probe in the projected integral with the full product measure.
/-- The entire square has strictly positive centered price on the
interacting slice, even though a single one of its links has zero
physical projection. -/
theorem square_entry_pos (p : Plaquette3D Λ) :
    0 < actualCell (walkPattern (Sum.inl p)) (walkPattern (Sum.inl p)) := by
  let i : Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D.WalkIdx := Sum.inl p
  let f := walkFam i
  have hf : Continuous f := continuous_walkFam i
  have hh : 0 < (∫ X, density X * f X ∂μ₃) := by
    have h : 0 < ∫ X, spatial X * f X ∂μ₃ :=
      lt_of_lt_of_le (mul_pos (by norm_num) common_probability.1) (polynomial_square_lower p)
    simp_rw [density,div_mul_eq_mul_div,integral_div]
    exact div_pos h common_probability.1
  have hn : walkPattern i ≠ 0 := by
    intro h
    have hl := labelDegree_walk i
    rw [h] at hl
    simp [labelDegree] at hl
  have hz : (∫ X, f X ∂μ₃) = 0 := by
    by_contra ha
    have hh' : (∫ X, f X ∂μ₃) = 0 := by
      have hz0 : (∫ _X : Ω, (0:ℝ) ∂μ₃) = 0 := by simp
      refine Eq.trans ?_ hz0
      refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
      have h := physical_haar_zero hn X
      simp_rw [physicalBlock_walk,integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_right ha
    exact ha hh'
  have hv : 0 < ∫ X, source f X * f X ∂μ₃ := by
    rw [← fluctuation_pair hf hf]
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ mul_self_nonneg _) ?_
    intro h
    have hz' := (integral_eq_zero_iff_of_nonneg (fun X ↦ mul_self_nonneg (fluctuation f X))
      (cInt μ₃ ((fluctuation_ct hf).mul (fluctuation_ct hf)))).mp h.symm
    have he : f =ᵐ[μ₃] (fun _ ↦ ∫ V, density V * f V ∂μ₃) := by
      filter_upwards [hz'] with X hX
      have hr : rootDensity X ≠ 0 := (Real.sqrt_pos.mpr
        (div_pos (compare_sp X).1 common_probability.1)).ne'
      have he' := mul_self_eq_zero.mp hX
      unfold fluctuation at he'
      exact mul_left_cancel₀ hr ((sub_eq_zero.mp he').trans (mul_comm _ _))
    have eq := integral_congr_ae he
    rw [hz,integral_const,probReal_univ,one_smul] at eq
    exact hh.ne eq
  rw [actualCell_walk]
  exact mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) fundamental_window.1) _)
    (pow_pos hv 2)

set_option maxHeartbeats 2000000 in
-- The two factors of the same face enter through a common projection.
/-- Removing the site-separation hypothesis from the second projection
would kill a positive entry. Peel off the first link and keep the
other three. The first row here is the entire square. -/
theorem split_square_control (p : Plaquette3D Λ) :
    ∃ (D : Bits) (r n : Pattern), outside D r ∧ inside D n ∧
      joinIndex D r n = walkPattern (Sum.inl p) ∧
      (∀ W X, physicalBlock r W X = 0) ∧
      0 < actualCell (joinIndex D r n) (joinIndex D r n) ∧ ¬ separate r n := by
  let m := walkPattern (Sum.inl p)
  let e : Link3D Λ := (p.1,p.2.1.1)
  let D := fun a : Link3D Λ ↦ decide (a ≠ e)
  let r : Pattern := fun a ↦ if a = e then m a else 0
  let n : Pattern := fun a ↦ if a = e then 0 else m a
  have hr : outside D r := by
    intro a ha
    exact ite_eq_right (of_decide_eq_true ha)
  have hi : inside D n := by
    intro a ha
    have : a = e := by simpa [D] using ha
    exact ite_eq_left this
  have hj : joinIndex D r n = m := by
    funext a
    by_cases h : a = e <;> simp [joinIndex,D,r,n,h]
  have h₁ : (m e : ℕ) = 1 := (sq_walkJ 11 p).1
  have hv : 0 < actualCell (joinIndex D r n) (joinIndex D r n) := by
    rw [hj]
    exact square_entry_pos p
  have hzero (W X : Ω) : physicalBlock r W X = 0 := by
    apply odd_axis_vanishes r e.2 W X
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
    · simp only [r,ite_eq_left rfl,h₁]
      exact odd_one
    · intro a _ ha
      simp [r,ha]
  refine ⟨D,r,n,hr,hi,hj,hzero,hv,?_⟩
  intro hs
  let j := joinIndex D r n
  have hz (Z T : Ω) : readBlock (source (physicalBlock j Z)) j T = 0 := by
    have h := isolated_projection hr hi hs j Z T T
    have ht : paste D T T = T := by funext a; simp [paste]
    rw [ht] at h
    refine h.trans ?_
    simp [readBlock,hzero]
  have hz' (Z : Ω) : mixedRow (physicalBlock j Z) j = 0 := by
    rw [read_eq (physical_col j Z)]
    simp_rw [hz]
    simp
  change 0 < actualCell j j at hv
  rw [actualCell_row] at hv
  simp_rw [hz'] at hv
  simp at hv

/-! ### The unrestricted tail, with the actual common density -/

open private expSpatial plane_pos level_zero from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private split_amount from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (sqChar continuous_sqChar card_plaquettes_side_four)
open Aperanton.BallotMomentsOfSU2 (tiltPoly tiltPoly_nonneg)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.BondMoveDecimation4D (tempW tempPlane)
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D (layerOf)
local notation "χ₁" => charPlaq SU2Group su2FundRep

private lemma raw_zero (p : Plaquette3D Λ) : (∫ X, sqChar p X ∂μ₃) = 0 := by
  have hn : walkPattern (Sum.inl p) ≠ 0 := by
    intro h
    have hl := labelDegree_walk (Sum.inl p)
    rw [h] at hl
    simp [labelDegree] at hl
  change (∫ X, walkFam (Sum.inl p) X ∂μ₃) = 0
  by_contra ha
  apply ha
  refine Eq.trans ?_ (show (∫ _X : Ω, (0:ℝ) ∂μ₃) = 0 by simp)
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  have h := physical_haar_zero hn X
  simp_rw [physicalBlock_walk, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_right ha

set_option maxHeartbeats 2000000 in
-- Compare the spatial partition to its exponential with its absolute error.
theorem spatial_lower : (1 : ℝ) ≤ 1.0000002 * sliceTotal := by
  let a : Plaquette3D Λ → Ω → ℝ := fun p X ↦ endpoint * sqChar p X
  have ha (p : Plaquette3D Λ) : Continuous (a p) := continuous_const.mul (continuous_sqChar p)
  have hz : (∫ X, (∑ p, a p X) + 1 ∂μ₃) = (1 : ℝ) := by
    rw [integral_add (integrable_finsetSum _ (fun p _ ↦ cInt μ₃ (ha p))) (integrable_const _),
      integral_finsetSum _ (fun p _ ↦ cInt μ₃ (ha p))]
    simp [a, integral_const_mul, raw_zero]
  rw [← hz, sliceTotal, ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ (fun p _ ↦ cInt μ₃ (ha p))).add
    (integrable_const _)) ((cInt μ₃ sp_ct.1).const_mul _) fun X ↦ ?_
  refine (Real.add_one_le_exp _).trans ?_
  rw [Real.exp_sum]
  exact (compare_sp X).2.2

set_option maxHeartbeats 1200000 in
-- Collect the rational bounds for all thirteen spin coefficients.
private lemma factor_cap (g : SU2Group) :
    faceTwelve (endpoint * χ₁ g) ≤ (2.66 : ℝ) := by
  have ht : |χ₁ g| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
  have hb : |(endpoint : ℝ) * χ₁ g| ≤ 0.97784 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by norm_num [endpoint])
  refine le_trans (b := faceTwelve 0.97784) ?_ ?_
  · refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
    exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb _)
  · norm_num [faceTwelve, Finset.sum_range_succ, Nat.factorial]

theorem spatial_density_cap (X : Ω) : density X ≤ 1.0000002 * 2.66 ^ 192 := by
  have h : spatial X ≤ 2.66 ^ 192 := by
    refine (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun p : Plaquette3D Λ ↦ faceTwelve (endpoint * sqChar p X))
      (g := fun _ ↦ (2.66 : ℝ)) (fun p _ ↦ (plane_pos (tempPlane 0)
        (plaquetteHolonomy3D X p)).le) (fun p _ ↦ factor_cap (plaquetteHolonomy3D X p))).trans ?_
    rw [Finset.prod_const, Finset.card_univ, card_plaquettes_side_four]
  apply (div_le_iff₀ common_probability.1).mpr
  refine h.trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (by positivity) spatial_lower

private lemma nlinks : Fintype.card (Link3D Λ) = 192 := by
  rw [Fintype.card_prod, Fintype.card_pi]
  simp [ZMod.card]

set_option maxHeartbeats 1800000 in
-- The gauge average must retain the entire product of dimension factors.
theorem diagonal_cap (X : Ω) :
    (∑ m : Pattern, assignmentWeight m * physicalBlock m X X) ≤
      (2.66 : ℝ)^192 / 1.12^192 := by
  have hv : 1.12^192 ≤ vacuum := by
    rw [vacuum, ← level_zero]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num [tiltPoly, endpoint, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab,
      Aperanton.SquareMeanOfSU2AtTheSecondWindow4D.ballot_tab_high, Nat.factorial]
  have h : layerOf SU2Group Λ endpointPlane X X ≤ 2.66^192 := by
    let ν := siteHaar3D SU2Group Λ
    suffices layerOf SU2Group Λ endpointPlane X X ≤ ∫ _ : Site3D Λ → SU2Group,
        (2.66 : ℝ)^192 ∂ν by simpa [ν] using this
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ ↦
      Finset.prod_nonneg (fun e _ ↦ (plane_pos _ _).le)) (integrable_const _)
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    unfold tempW
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ (2.66 : ℝ))
      (fun e _ ↦ (plane_pos _ _).le) (fun e _ ↦ factor_cap _)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, nlinks]
  rw [all_physical_spins] at h
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hv ?_).trans h
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (assignmentWeight_nn m) ?_
  rw [← physical_reproduces]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

private lemma trace_le (m : Pattern) :
    actualTrace m ≤ ∫ X, density X * (assignmentWeight m * physicalBlock m X X) ∂μ₃ := by
  have hc : Continuous (fun p : Ω × Ω ↦ density p.2 * physicalBlock m p.1 p.2 ^ 2) :=
    (den_ct.comp continuous_snd).mul ((physical_ct m).pow 2)
  have hv : (∫ Z, sliceVariance (physicalBlock m Z) ∂μ₃) ≤
      ∫ Z, ∫ X, density X * physicalBlock m Z X ^ 2 ∂μ₃ ∂μ₃ :=
    integral_mono (cInt μ₃ (continuous_variance m))
      (cInt μ₃ (continuous_integral_compact μ₃
        (fun Z X ↦ density X * physicalBlock m Z X ^ 2) hc))
      (fun _ ↦ sub_le_self _ (sq_nonneg _))
  rw [integral_integral_swap (cInt (μ₃.prod μ₃) hc)] at hv
  refine (mul_le_mul_of_nonneg_left hv (assignmentWeight_nn m)).trans (le_of_eq ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
  simp only [integral_const_mul, sq, physical_reproduces, mul_left_comm]

theorem trace_cap :
    (∑ m : Pattern, actualTrace m) ≤ (2.66 : ℝ)^192 / 1.12^192 := by
  refine (Finset.sum_le_sum fun m _ ↦ trace_le m).trans ?_
  have hc (m : Pattern) : Continuous (fun X ↦ density X *
      (assignmentWeight m * physicalBlock m X X)) :=
    den_ct.mul (continuous_const.mul ((physical_ct m).comp (continuous_id.prodMk continuous_id)))
  rw [← integral_finsetSum _ (fun m _ ↦ cInt μ₃ (hc m))]
  simp_rw [← Finset.mul_sum]
  refine (integral_mono (cInt μ₃ (den_ct.mul (continuous_finsetSum _
    fun m _ ↦ continuous_const.mul ((physical_ct m).comp (continuous_id.prodMk continuous_id)))))
    ((cInt μ₃ den_ct).mul_const _) (fun X ↦ mul_le_mul_of_nonneg_left (diagonal_cap X)
      (density_nn X))).trans ?_
  rw [integral_mul_const, common_probability.2, one_mul]

set_option maxHeartbeats 1400000 in
-- Bring the unweighted projection estimate back to the interacting source.
private lemma density_bessel {f : Ω → ℝ} (hf : Continuous f) (S : Finset Pattern)
    {d : ℝ} (hd : ∀ X, density X ≤ d) :
    ∑ n ∈ S, mixedRow f n ≤ sliceVariance f * d := by
  have hg : Continuous (source f) := den_ct.mul (hf.sub continuous_const)
  simp_rw [read_eq hf]
  refine (read_sum hg S).trans ?_
  rw [← fluctuation_cost hf, ← integral_mul_const]
  refine integral_mono (cInt μ₃ (hg.pow 2))
    ((cInt μ₃ ((fluctuation_ct hf).mul (fluctuation_ct hf))).mul_const _) fun X ↦ ?_
  have he : source f X ^ 2 = fluctuation f X * fluctuation f X * density X := by
    unfold source fluctuation
    rw [mul_comm (∫ V, density V * f V ∂μ₃) (rootDensity X), ← mul_sub, ← sq, mul_pow,
      mul_pow, rootDensity_sq]
    ring
  exact he.le.trans (mul_le_mul_of_nonneg_left (hd X) (mul_self_nonneg _))

set_option maxHeartbeats 1400000 in
-- Use the density square only after integrating the feature diagonal.
/-- The first sector carries its centered trace. In the second slot the
Bessel inequality acts on the entire centered density times the test. -/
theorem density_row (m : Pattern) (S : Finset Pattern)
    {d r : ℝ} (hd : ∀ X, density X ≤ d) (hr : 0 ≤ r)
    (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    ∑ n ∈ S, actualCell m n ≤ actualTrace m * (r * d) := by
  have h (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [actualTrace, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ h n), ← integral_mul_const]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ h n))
    ((cInt μ₃ (continuous_variance m)).mul_const _) fun Z ↦ ?_
  have hf := physical_col m Z
  calc
    _ ≤ ∑ n ∈ S, r * mixedRow (physicalBlock m Z) n := by
      refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hw n hn) ?_
      rw [read_eq hf]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    _ = r * (∑ n ∈ S, mixedRow (physicalBlock m Z) n) := (Finset.mul_sum _ _ _).symm
    _ ≤ r * (sliceVariance (physicalBlock m Z) * d) :=
      mul_le_mul_of_nonneg_left (density_bessel hf S hd) hr
    _ = _ := by ring

theorem repeat_cap (N : ℕ) (n : Pattern) (hn : N ≤ labelDegree n) :
    assignmentWeight n ≤ 0.23527^N * (17/25)^ (N - 192) := by
  have h (i : Fin 13) : 0 ≤ eigen i :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  have he : N - 192 ≤ ∑ e, ((n e : ℕ) - 1) := by
    have h₁ : labelDegree n ≤ ∑ e, ((n e : ℕ) - 1 + 1) :=
      Finset.sum_le_sum fun e _ ↦ by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nlinks, smul_eq_mul,
      mul_one] at h₁
    omega
  refine (Finset.prod_le_prod₀ (fun e _ ↦ h (n e)) (fun e _ ↦ eigen_repeated (n e))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by positivity) (by positivity)

set_option maxHeartbeats 2200000 in
-- Combine the two ordered rectangles at a common degree threshold.
/-- Both mixed orders and the high-high square on the complete interacting law. -/
theorem both_high (N : ℕ) (hN : 6 ≤ N) :
    upperCharge N ≤ 2 * ((2.66^192 / 1.12^192) *
      ((0.23527^N * (17/25)^(N - 192)) * (1.0000002 * 2.66^192))) := by
  have h : pairAmount Finset.univ (upperList N) ≤
      (∑ m : Pattern, actualTrace m) *
        ((0.23527^N * (17/25)^(N - 192)) * (1.0000002 * 2.66^192)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ density_row m (upperList N) spatial_density_cap
      (by positivity) (fun n hn ↦ repeat_cap N n (Finset.mem_filter.mp hn).2.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right trace_cap (by positivity))) (by norm_num))
  rw [split_amount N hN, upperCharge]
  have hp : 0 ≤ pairAmount (upperList N) (upperList N) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  linarith only [hp]

set_option maxHeartbeats 2200000 in
-- The degree and link-count powers are evaluated as exact rational numbers.
theorem tail244 : upperCharge 244 ≤ 0.00000001 := by
  refine (both_high 244 (by norm_num)).trans ?_
  norm_num

theorem signed_tail244 :
    unpaid ≤ vacuum ^ 2 * sliceTotal ^ 4 * (middleCharge 244 + 0.00000001) -
      (secondForm * sliceTotal / firstForm - firstForm) ^ 2 := by
  rw [unpaid_split 244 (by norm_num)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl tail244) (by positivity)) le_rfl

/-! ### Subtraction before projection at a newly read link -/

open private marked survives twist erase_vanishes from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

/-- The common marginal on the links outside D, with the original normalizer.
The test is centered at its actual Wilson mean. -/
def marginalSource (D : Bits) (f : Ω → ℝ) (X : Ω) := heldMass D X * centered f X

private lemma source_cont {f : Ω → ℝ} (hf : Continuous f) (D : Bits) :
    Continuous (marginalSource D f) := (mass_ct D).mul (hf.sub continuous_const)

private lemma outer_source {D : Bits} {f : Ω → ℝ} (ho : outer D f) :
    outer D (marginalSource D f) := by
  intro X V
  simp only [marginalSource, heldMass, centered, ho X V, twice]

/-- No exterior plaquette is discarded when replacing the density by its marginal. -/
theorem marginal_read {D : Bits} {n : Pattern} {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer D f) (hn : outside D n) (Y : Ω) :
    readBlock (source f) n Y = readBlock (marginalSource D f) n Y := by
  have hk : outer D (blockKernel n Y) := by
    intro X V
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    cases he : D e
    · simp [paste,he]
    · simp [oneSpin,hn e he,spinChar_zero]
  have hc : Continuous (centered f) := hf.sub continuous_const
  have h := hold_weight (g := fun X ↦ blockKernel n Y X * centered f X)
    ((block_slice_ct n Y).mul hc)
    (fun X V ↦ by simp only [hk X V,centered,ho X V])
  unfold readBlock source marginalSource centered
  unfold centered at h
  simpa only [mul_left_comm] using h

private lemma killed {E : Bits} {n : Pattern} {g : Ω → ℝ} (hg : Continuous g)
    (ho : outer E g) (hn : ¬ outside E n) (Y : Ω) :
    readBlock g n Y = 0 := by
  unfold outside at hn
  push Not at hn
  obtain ⟨e, he, hn⟩ := hn
  have hh : ¬ survives e.2 E n := fun h ↦ hn (h e ⟨rfl,he⟩)
  have hp (X V : Ω) : X * twist e.2 E V = paste E X (X * twist e.2 E V) := by
    funext a
    cases ha : E a <;> simp [paste,twist,marked,ha]
  have ht (X V : Ω) : g (X * twist e.2 E V) = g X :=
    (congrArg g (hp X V)).trans (ho _ _)
  have hi : eraseMean g e.2 E = g := by
    funext X
    simp [eraseMean,ht]
  rw [← hi]
  exact erase_vanishes hg hh Y

def nested (D E : Bits) : Prop := ∀ e, D e = true → E e = true

/-- First integrate the spatial weight over D, then over the larger mask E.
This is an equality for every held field X. -/
theorem nested_density {D E : Bits} (h : nested D E) (X : Ω) :
    (∫ V, heldMass D (paste E X V) ∂μ₃) = heldMass E X := by
  have he (V W : Ω) : paste D (paste E X V) W = paste E X (paste D V W) := by
    funext e
    cases hd : D e
    · cases ht : E e <;> simp [paste, hd, ht]
    · simp [paste,hd,h e hd]
  have hc : Continuous (fun V ↦ density (paste E X V)) :=
    den_ct.comp ((paste_ct E).comp (continuous_const.prodMk continuous_id))
  simp only [heldMass,he]
  exact joint D hc

/-- A raw marginal source generally has a nonzero constant component on
a held record. Its value includes the full held mass, without dividing by it. -/
theorem fixed_record {D E : Bits} (h : nested D E) {f : Ω → ℝ}
    (ho : outer E f) (X : Ω) :
    (∫ V, marginalSource D f (paste E X V) ∂μ₃) = marginalSource E f X := by
  simp only [marginalSource,centered,ho X,integral_mul_const,nested_density h]

/-- The Haar difference has zero conditional constant component because
the coarser source is subtracted for each X, even when its value is nonzero. -/
theorem fixed_difference {D E : Bits} (h : nested D E) {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer E f) (X : Ω) :
    (∫ V, (marginalSource D f (paste E X V) -
      marginalSource E f (paste E X V)) ∂μ₃) = 0 := by
  have hp : Continuous (paste E X) :=
    (paste_ct E).comp (continuous_const.prodMk continuous_id)
  rw [integral_sub (cInt μ₃ ((source_cont hf D).comp hp))
    (cInt μ₃ ((source_cont hf E).comp hp)),fixed_record h ho,
    fixed_record (D := E) (fun _ he ↦ he) ho, sub_self]

private lemma restrict_outer {D E : Bits} (h : nested D E) {f : Ω → ℝ}
    (he : outer E f) : outer D f := by
  intro X V
  have hi : paste E X (paste D X V) = paste D X V := by
    funext a
    cases hd : D a
    · cases ha : E a <;> simp [paste,hd,ha]
    · simp [paste,hd,h a hd]
  exact (congrArg f hi.symm).trans (he _ _)

/-- The whole projection is unchanged on a bucket of assignments that
first acquire support between the two masks. The bucket can have any
number of nonzero labels, with arbitrary nonzero multiplicities. -/
theorem innovation_read {D E : Bits} (h : nested D E) {n : Pattern} {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer E f) (hd : outside D n) (he : ¬ outside E n) (Y : Ω) :
    readBlock (source f) n Y =
      readBlock (fun X ↦ marginalSource D f X - marginalSource E f X) n Y := by
  have hb := block_slice_ct n Y
  have hz := killed (source_cont hf E) (outer_source ho) he Y
  rw [marginal_read hf (restrict_outer h ho) hd]
  unfold readBlock at hz ⊢
  simp_rw [mul_sub]
  rw [integral_sub (cInt μ₃ (hb.mul (source_cont hf D)))
    (cInt μ₃ (hb.mul (source_cont hf E))), hz, sub_zero]

def marginalEnergy (D : Bits) (f : Ω → ℝ) : ℝ := ∫ X, marginalSource D f X ^ 2 ∂μ₃

private lemma marginal_test {D : Bits} {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) (ho : outer D f) (hk : outer D g) :
    (∫ X, marginalSource D f X * g X ∂μ₃) = ∫ X, source f X * g X ∂μ₃ := by
  have hc : Continuous (centered f) := hf.sub continuous_const
  have h := hold_weight (g := fun X ↦ centered f X * g X) (hc.mul hg)
    (fun X V ↦ by simp only [centered, ho X V, hk X V])
  simpa only [marginalSource,source,centered,mul_assoc] using h.symm

set_option maxHeartbeats 1800000 in
-- Expand the difference of the normalized conditional energies at nested masks.
theorem innovation_energy {D E : Bits} (h : nested D E) {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer E f) :
    (∫ X, (marginalSource D f X - marginalSource E f X) ^ 2 ∂μ₃) =
      marginalEnergy D f - marginalEnergy E f := by
  have hD := source_cont hf D
  have hE := source_cont hf E
  have ha := outer_source ho
  have he := (marginal_test hf hE (restrict_outer h ho) (restrict_outer h ha)).trans
    (marginal_test hf hE ho ha).symm
  have hh (X : Ω) : (marginalSource D f X - marginalSource E f X)^2 =
      marginalSource D f X ^ 2 - 2 * (marginalSource D f X * marginalSource E f X) +
        marginalSource E f X ^ 2 := by ring
  have h₁ := cInt μ₃ (hD.pow 2)
  have h₂ := (cInt μ₃ (hD.mul hE)).const_mul (2:ℝ)
  simp_rw [hh]
  rw [integral_add (h₁.sub h₂) (cInt μ₃ (hE.pow 2)), integral_sub h₁ h₂,
    integral_const_mul, he]
  simp only [marginalEnergy,sq]
  ring

theorem innovation_sum {D E : Bits} (h : nested D E) {f : Ω → ℝ}
    (hf : Continuous f) (ho : outer E f) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ ¬ outside E n) :
    (∑ n ∈ S, mixedRow f n) ≤ marginalEnergy D f - marginalEnergy E f := by
  rw [← innovation_energy h hf ho]
  have he (n : Pattern) (hn : n ∈ S) :
      mixedRow f n = ∫ Y, readBlock
        (fun X ↦ marginalSource D f X - marginalSource E f X) n Y ^ 2 ∂μ₃ := by
    rw [read_eq hf]
    simp_rw [innovation_read h hf ho (hs n hn).1 (hs n hn).2]
  rw [Finset.sum_congr rfl he]
  exact read_sum ((source_cont hf D).sub (source_cont hf E)) S

def marginalTrace (D : Bits) (m : Pattern) : ℝ :=
  assignmentWeight m * ∫ Z, marginalEnergy D (physicalBlock m Z) ∂μ₃

private lemma energy_ct (D : Bits) (m : Pattern) :
    Continuous (fun Z ↦ marginalEnergy D (physicalBlock m Z)) := by
  have hc := continuous_integral_compact μ₃ (fun Z V ↦ density V * physicalBlock m Z V)
    ((den_ct.comp continuous_snd).mul (physical_ct m))
  exact continuous_integral_compact μ₃ (fun Z X ↦ marginalSource D (physicalBlock m Z) X ^ 2)
    ((((mass_ct D).comp continuous_snd).mul ((physical_ct m).sub
      (hc.comp continuous_fst))).pow 2)

set_option maxHeartbeats 1800000 in
-- Integrate the profile difference against the complete high-degree family.
/-- A whole row of the original covariance squares. There is no front
factor from the size of the set of distinct assignments. -/
theorem innovation_charge {D E : Bits} (h : nested D E) {m : Pattern} (ho : outside E m)
    (S : Finset Pattern) (hs : ∀ n ∈ S, outside D n ∧ ¬ outside E n)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ n ∈ S, assignmentWeight n ≤ r) :
    (∑ n ∈ S, actualCell m n) ≤ r * (marginalTrace D m - marginalTrace E m) := by
  have hi (n : Pattern) : Integrable
      (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
    (cInt μ₃ (mixed_row_ct m n)).const_mul _
  simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
  rw [marginalTrace, marginalTrace, ← mul_sub, mul_left_comm r]
  refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun n _ ↦ hi n),
    ← integral_sub (cInt μ₃ (energy_ct D m)) (cInt μ₃ (energy_ct E m)), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun n _ ↦ hi n))
    (((cInt μ₃ (energy_ct D m)).sub (cInt μ₃ (energy_ct E m))).const_mul _) fun Z ↦ ?_
  have hf := physical_col m Z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (innovation_sum h hf (outer_projected ho Z) S hs) hr)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hw n hn) ?_
  rw [read_eq hf]
  exact integral_nonneg fun _ ↦ sq_nonneg _

open scoped Classical in
/-- Distinct assignment indices removed at a step of the increasing mask. -/
noncomputable def lost (S : Finset Pattern) (H : ℕ → Bits) (i : ℕ) :=
  S.filter (fun n ↦ outside (H i) n ∧ ¬ outside (H (i+1)) n)

open scoped Classical in
noncomputable def leftOver (S : Finset Pattern) (D : Bits) :=
  S.filter (fun n ↦ outside D n)

theorem lost_disjoint (S : Finset Pattern) (H : ℕ → Bits)
    (h : ∀ i j, i ≤ j → nested (H i) (H j)) {i j : ℕ} (hij : i < j) :
    Disjoint (lost S H i) (lost S H j) := by
  classical
  refine Finset.disjoint_left.mpr fun n hi hj ↦ ?_
  exact (Finset.mem_filter.mp hi).2.2
    (fun e he ↦ (Finset.mem_filter.mp hj).2.1 e (h (i+1) j hij e he))

/-- The leftover sum is explicit. In particular labels supported entirely
on the original row are not included in a charge for a new link. -/
theorem staged_exact (S : Finset Pattern) (H : ℕ → Bits) (m : Pattern) (k : ℕ)
    (h : ∀ i j, i ≤ j → nested (H i) (H j)) :
    (∑ n ∈ leftOver S (H 0), actualCell m n) =
      (∑ i ∈ Finset.range k, ∑ n ∈ lost S H i, actualCell m n) +
        ∑ n ∈ leftOver S (H k), actualCell m n := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    have hd : Disjoint (lost S H k) (leftOver S (H (k+1))) :=
      Finset.disjoint_left.mpr fun _ hn hx ↦
        (Finset.mem_filter.mp hn).2.2 (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_union hd]
    have hu : lost S H k ∪ leftOver S (H (k+1)) = leftOver S (H k) := by
      ext n
      simp only [lost, leftOver, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hs,hn,_⟩|⟨hs,hn⟩)
        · exact ⟨hs,hn⟩
        · exact ⟨hs, fun e he ↦ hn e (h k (k+1) (Nat.le_succ k) e he)⟩
      · rintro ⟨hs,hn⟩
        by_cases ha : outside (H (k+1)) n
        · exact Or.inr ⟨hs,ha⟩
        · exact Or.inl ⟨hs,hn,ha⟩
    rw [hu]

theorem staged_charge (S : Finset Pattern) (H : ℕ → Bits) (m : Pattern) (k : ℕ)
    (h : ∀ i j, i ≤ j → nested (H i) (H j)) (ho : outside (H k) m)
    (r : ℕ → ℝ) (hr : ∀ i < k, 0 ≤ r i)
    (hw : ∀ i < k, ∀ n ∈ lost S H i, assignmentWeight n ≤ r i) :
    (∑ n ∈ leftOver S (H 0), actualCell m n) ≤
      (∑ i ∈ Finset.range k, r i * (marginalTrace (H i) m - marginalTrace (H (i+1)) m)) +
        ∑ n ∈ leftOver S (H k), actualCell m n := by
  rw [staged_exact S H m k h]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) le_rfl
  have hi' := Finset.mem_range.mp hi
  exact innovation_charge (h i (i+1) (Nat.le_succ i))
    (fun e he ↦ ho e (h (i+1) k hi' e he)) (lost S H i)
    (fun _ hn ↦ (Finset.mem_filter.mp hn).2) (hr i hi') (hw i hi')

open Aperanton.RaisedWilsonPairs4D (taylorTotal)

/-- The degree cutoff here is on the sum of the 192 temporal labels.
Every individual face retains the unshifted polynomial of degree twelve. -/
theorem half_tail244 :
    (taylorTotal endpoint (boxHalf4D 2) - 1.00488972 * fullRoot) * sliceTotal ^ 2 ≤
      vacuum ^ 2 * sliceTotal ^ 4 * (middleCharge 244 + 0.00000001) -
        (secondForm * sliceTotal / firstForm - firstForm) ^ 2 :=
  half_with_square_floor.trans signed_tail244

/-! ### One-link price with an arbitrary integrated exterior -/

open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.BallotMomentsOfSU2 (ballot abs_tiltB_sub_le tiltB_zero)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
  (spatW_update_eq restW continuous_update_pair)
open Aperanton.LinkOfSU2OnTheSlice4D (su2_exists_link_tilt)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open private two_copies pair diff from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private integral_mul_sq_le from
  Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D

local notation "μH" => probHaar SU2Group
local notation "M₁" => tiltZ χ₁

private lemma real_tilt (a : ℝ) : Continuous (fun x ↦ Real.exp (a * χ₁ x)) :=
  (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)).rexp

set_option maxHeartbeats 1200000 in
-- Apply the convexity comparison to ratios of positive exponential moments.
private lemma increasing_ratio (a b c : ℝ) (hab : a ≤ b) (hc : 0 ≤ c) :
    M₁ (a+c) * M₁ b ≤ M₁ a * M₁ (b+c) := by
  let F (v : ℝ) (x : SU2Group) := Real.exp (v * χ₁ x)
  have hp (x : SU2Group × SU2Group) :
      0 ≤ pair (F a) x * (diff (F c) x * diff (F (b-a)) x) := by
    apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    rcases le_total (χ₁ x.2) (χ₁ x.1) with h | h
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc)))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab))))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc)))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab))))
  have ht := (integral_nonneg (μ := μH.prod μH) hp).trans_eq
    (two_copies μH (ρ := F a) (f := F c) (g := F (b-a))
      (real_tilt a) (real_tilt c) (real_tilt (b-a)))
  have he (x : SU2Group) : F c x * F (b-a) x * F a x = F (b+c) x := by
    unfold F
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hd (x : SU2Group) : F (b-a) x * F a x = F b x := by
    unfold F
    rw [← Real.exp_add, ← add_mul, sub_add_cancel]
  have hf (x : SU2Group) : F c x * F a x = F (a+c) x := by
    unfold F
    rw [← Real.exp_add, ← add_mul, add_comm]
  unfold covariance at ht
  simp_rw [he,hd,hf] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (by norm_num : (0:ℝ) < 2))

set_option maxHeartbeats 4000000 in
-- The two rational Taylor polynomials have degrees sixteen and twenty-two.
set_option maxRecDepth 60000 in
private lemma link_numbers : 4.879 ≤ M₁ 2 ∧ M₁ 4 ≤ 100.1 := by
  have h₁ := abs_tiltB_sub_le 0 (K := 17) (κ := 2) (by norm_num)
  have h₂ := abs_tiltB_sub_le 0 (K := 23) (κ := 4) (by norm_num)
  have t : ballot 13 0 = 0 ∧ ballot 14 0 = 429 ∧ ballot 15 0 = 0 ∧
      ballot 16 0 = 1430 ∧ ballot 17 0 = 0 ∧ ballot 18 0 = 4862 ∧ ballot 19 0 = 0 ∧
      ballot 20 0 = 16796 ∧ ballot 21 0 = 0 ∧ ballot 22 0 = 58786 := by
    repeat' constructor
  rw [tiltB_zero] at h₁ h₂
  norm_num [tiltPoly, Finset.sum_range_succ, Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab,
    Aperanton.SquareMeanOfSU2AtTheSecondWindow4D.ballot_tab_high, t, Nat.factorial] at h₁ h₂
  constructor
  · linarith [(abs_le.mp h₁).1]
  · linarith [(abs_le.mp h₂).2]

private lemma link_ratio {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) :
    M₁ (2*a) ≤ (100.1 / 4.879^2) * M₁ a ^ 2 := by
  have h₁ := increasing_ratio a (2*a) (2-a) (by linarith) (by linarith)
  have h₂ := increasing_ratio a (a+2) (2-a) (by linarith) (by linarith)
  rw [show a+(2-a) = 2 by ring, show 2*a+(2-a) = a+2 by ring] at h₁
  rw [show a+(2-a) = 2 by ring, show a+2+(2-a) = 4 by ring] at h₂
  have hp := tiltZ_pos (continuous_charPlaq SU2Group su2FundRep)
  have he := mul_le_mul_of_nonneg_left h₁ (hp 2).le
  have hi := mul_le_mul_of_nonneg_left h₂ (hp a).le
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) link_numbers.1 2)
    (hp (2*a)).le
  have hu := mul_le_mul_of_nonneg_right link_numbers.2 (sq_nonneg (M₁ a))
  linarith only [he,hi,hl,hu]

private lemma update_cont {f : Ω → ℝ} (hf : Continuous f) (X : Ω) (e : Link3D Λ) :
    Continuous (fun u ↦ f (Function.update X e u)) :=
  hf.comp ((continuous_update_pair SU2Group e).comp (continuous_const.prodMk continuous_id))

set_option maxHeartbeats 1800000 in
-- Combine all four staples before taking the exponential moment.
private lemma exponential_link (X : Ω) (e : Link3D Λ) :
    (∫ u, expSpatial (Function.update X e u) ^ 2 ∂μH) ≤
      (100.1 / 4.879^2) * (∫ u, expSpatial (Function.update X e u) ∂μH) ^ 2 := by
  have hM : ∀ i, 2 ∣ Λ i := fun _ ↦ by decide
  let b : ℝ := endpoint
  obtain ⟨r,g,hr,hr',he⟩ := su2_exists_link_tilt hM b e X
  have h₄ : r ≤ 4 := hr'.trans (by exact_mod_cast card_starSet_le e)
  have ht := link_ratio (mul_nonneg (show 0 ≤ b by norm_num [b,endpoint]) hr)
    ((mul_le_mul_of_nonneg_left h₄ (by norm_num [b,endpoint] : 0 ≤ b)).trans
      (by norm_num [b,endpoint]))
  let c := restW (wilsonP χ₁ b) {e} X
  have hu (u : SU2Group) :
      expSpatial (Function.update X e u) = c * Real.exp (b*r * χ₁ (u*g)) := by
    unfold expSpatial
    rw [spatW_update_eq SU2Group hM,he]
  have ha (t : ℝ) : (∫ u, Real.exp (t * χ₁ (u*g)) ∂μH) = M₁ t :=
    integral_mul_right_eq_self (μ := μH) (fun u ↦ Real.exp (t * χ₁ u)) g
  have hs (u : SU2Group) : Real.exp (b*r * χ₁ (u*g)) ^ 2 =
      Real.exp (2*(b*r) * χ₁ (u*g)) := by
    rw [sq, ← Real.exp_add, ← two_mul, mul_assoc]
  simp only [hu,mul_pow,hs,integral_const_mul,ha]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg c)).trans_eq (by ring)

set_option maxHeartbeats 1800000 in
-- The two powers of the conditional normalizer are charged separately.
/-- Second moment on a single free link at every fixed exterior. Both
integrals include the original slice normalizer. -/
theorem density_link (X : Ω) (e : Link3D Λ) :
    (∫ u, density (Function.update X e u) ^ 2 ∂μH) ≤
      4.21 * (∫ u, density (Function.update X e u) ∂μH) ^ 2 := by
  let c : ℝ := 1.0000002
  have hc : 0 ≤ c := by norm_num [c]
  have hp (V : Ω) : 0 ≤ expSpatial V := by
    unfold expSpatial Aperanton.BondMoveDecimation4D.spatW wilsonP
    exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hf := update_cont sp_ct.1 X e
  have hg := update_cont sp_ct.2 X e
  have h₁ := integral_mono (cInt μH (hf.pow 2)) ((cInt μH (hg.pow 2)).const_mul (c^2))
    (fun u ↦ (pow_le_pow_left₀ (compare_sp _).1.le
      (compare_sp (Function.update X e u)).2.1 2).trans_eq
      (mul_pow _ _ _))
  have h₂ := integral_mono (cInt μH hg) ((cInt μH hf).const_mul c)
    (fun u ↦ (compare_sp (Function.update X e u)).2.2)
  rw [integral_const_mul] at h₁ h₂
  have h₃ := pow_le_pow_left₀ (integral_nonneg (μ := μH)
    (fun u ↦ hp (Function.update X e u))) h₂ 2
  rw [mul_pow] at h₃
  have hb := (exponential_link X e).trans
    (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  have hu := h₁.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg c))
  simp only [density,div_pow,integral_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  dsimp [c] at hu
  linarith only [hu, sq_nonneg (∫ u, spatial (Function.update X e u) ∂μH)]

theorem link_factor : fundamental * 4.21 ≤ 0.9904867 :=
  (mul_le_mul_of_nonneg_right fundamental_window.2 (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 2000000 in
-- Integrate the scalar product against the mixture itself before cancellation.
private lemma mixture {h : Ω → SU2Group → ℝ}
    (hc : Continuous (fun p : Ω × SU2Group ↦ h p.1 p.2))
    (hp : ∀ V u, 0 ≤ h V u)
    (hb : ∀ V, (∫ u, h V u ^ 2 ∂μH) ≤ 4.21 * (∫ u, h V u ∂μH)^2) :
    (∫ u, (∫ V, h V u ∂μ₃)^2 ∂μH) ≤ 4.21 * (∫ u, ∫ V, h V u ∂μ₃ ∂μH)^2 := by
  let M (u : SU2Group) := ∫ V, h V u ∂μ₃
  have hm : Continuous M :=
    continuous_integral_compact μ₃ (fun u V ↦ h V u) (hc.comp continuous_swap)
  let t := ∫ u, M u ^ 2 ∂μH
  have ht : 0 ≤ t := integral_nonneg fun _ ↦ sq_nonneg _
  have ht' : Real.sqrt (4.21*t)^2 = 4.21*t := Real.sq_sqrt (by positivity)
  have hi (V : Ω) : (∫ u, h V u * M u ∂μH) ≤
      (∫ u, h V u ∂μH) * Real.sqrt (4.21*t) := by
    have hV : Continuous (h V) := hc.comp (continuous_const.prodMk continuous_id)
    have hw := integral_mul_sq_le μH hV hm
    simp only [← sq] at hw
    have hn := integral_nonneg (μ := μH) (hp V)
    apply le_of_sq_le_sq _ (mul_nonneg hn (Real.sqrt_nonneg _))
    rw [mul_pow, ht']
    exact (hw.trans (mul_le_mul_of_nonneg_right (hb V) ht)).trans_eq (by ring)
  have hj := hc.mul (hm.comp continuous_snd)
  have hs := integral_mono (cInt μ₃ (continuous_integral_compact μH
    (fun V u ↦ h V u * M u) hj))
    ((cInt μ₃ (continuous_integral_compact μH h hc)).mul_const _) hi
  rw [integral_mul_const, integral_integral_swap (cInt ((μ₃).prod μH) hj),
    integral_integral_swap (cInt ((μ₃).prod μH) hc)] at hs
  simp_rw [integral_mul_const] at hs
  have hh : t ≤ (∫ u, M u ∂μH) * Real.sqrt (4.21*t) := by
    simpa only [t,M,sq] using hs
  change t ≤ 4.21 * (∫ u, M u ∂μH)^2
  rcases ht.eq_or_lt with he|he
  · rw [← he]
    positivity
  have ht₂ := pow_le_pow_left₀ ht hh 2
  rw [mul_pow, ht'] at ht₂
  exact le_of_mul_le_mul_right (by nlinarith only [ht₂]) he

def hide (D : Bits) (e : Link3D Λ) : Bits := Function.update D e true

theorem hide_nested (D : Bits) (e : Link3D Λ) : nested D (hide D e) := by
  intro a ha
  by_cases h : a = e <;> simp [hide,h,ha]

private lemma commute_link {D : Bits} {e : Link3D Λ} (he : D e = false)
    (X V : Ω) (u : SU2Group) :
    paste D (Function.update X e u) V = Function.update (paste D X V) e u := by
  funext a
  by_cases h : a = e
  · subst a
    simp [paste,he]
  · simp [paste,h]

private lemma next_mass {D : Bits} {e : Link3D Λ} (he : D e = false) (X : Ω) :
    (∫ u, heldMass D (Function.update X e u) ∂μH) = heldMass (hide D e) X := by
  let F (V : Ω) := density (paste (hide D e) X V)
  have hc : Continuous F := den_ct.comp ((paste_ct _).comp (continuous_const.prodMk continuous_id))
  have hp (V : Ω) (u : SU2Group) :
      paste (hide D e) X (Function.update V e u) = paste D (Function.update X e u) V := by
    funext a
    by_cases h : a = e
    · subst a
      simp [hide,paste,he]
    · simp [hide,paste,h]
  change _ = ∫ V, F V ∂μ₃
  rw [integral_eq_integral_integral_update μH e hc.measurable (cInt μ₃ hc),
    integral_integral_swap (cInt ((μ₃).prod μH)
      (hc.comp (continuous_update_pair SU2Group e)))]
  simp only [F,hp,heldMass]

set_option maxHeartbeats 1700000 in
-- Integrate the squared one-link estimate over the conditional marginal.
theorem marginal_link {D : Bits} {e : Link3D Λ} (he : D e = false) (X : Ω) :
    (∫ u, heldMass D (Function.update X e u) ^ 2 ∂μH) ≤
      4.21 * heldMass (hide D e) X ^ 2 := by
  rw [← next_mass he]
  have hc : Continuous fun p : Ω × SU2Group ↦ density (paste D (Function.update X e p.2) p.1) :=
    den_ct.comp ((paste_ct D).comp (((continuous_update_pair SU2Group e).comp
      (continuous_const.prodMk continuous_snd)).prodMk continuous_fst))
  refine mixture (h := fun V u ↦ density (paste D (Function.update X e u) V)) hc
    (fun _ _ ↦ density_nn _) fun V ↦ ?_
  simp_rw [commute_link he]
  exact density_link (paste D X V) e

set_option maxHeartbeats 1600000 in
-- Remove one retained coordinate and expand the centered conditional square.
private lemma marginal_energy_link {D : Bits} {e : Link3D Λ} (he : D e = false)
    {f : Ω → ℝ} (hf : Continuous f) (ho : outer (hide D e) f) :
    marginalEnergy D f ≤ 4.21 * marginalEnergy (hide D e) f := by
  have h (X : Ω) (u : SU2Group) :
      centered f (Function.update X e u) = centered f X := by
    have hp : paste (hide D e) X (Function.update X e u) = Function.update X e u := by
      funext a
      by_cases ha : a = e
      · subst a
        simp [paste,hide]
      · cases hd : D a <;> simp [paste,hide,ha,hd]
    have hg := ho X (Function.update X e u)
    rw [hp] at hg
    simp only [centered,hg]
  have hc := (source_cont hf D).pow 2
  have hc' := (source_cont hf (hide D e)).pow 2
  unfold marginalEnergy
  rw [integral_eq_integral_integral_update μH e hc.measurable (cInt μ₃ hc), ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _) ((cInt μ₃ hc').const_mul _)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  simp only [marginalSource,h,mul_pow,integral_mul_const]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (marginal_link he X) (sq_nonneg _)

theorem marginal_trace_link {D : Bits} {e : Link3D Λ} (he : D e = false)
    {m : Pattern} (ho : outside (hide D e) m) :
    marginalTrace D m ≤ 4.21 * marginalTrace (hide D e) m := by
  unfold marginalTrace
  rw [mul_left_comm (4.21 : ℝ), ← integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (cInt μ₃ (energy_ct D m)) ((cInt μ₃ (energy_ct (hide D e) m)).const_mul _)
      (fun Z ↦ marginal_energy_link he (physical_col m Z) (outer_projected ho Z)))
    (assignmentWeight_nn m)

set_option maxHeartbeats 1800000 in
-- Combine the one-link innovation with the total-degree coefficient.
/-- All selected ordered cells using a new link. K counts degrees on
the other links, including any repeats. The retained marginal is squared
in the remaining trace and its centering is the full spatial mean. -/
theorem extra_link {D : Bits} {e : Link3D Λ} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern) (K : ℕ)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0 ∧ K ≤ ∑ a ∈ Finset.univ.erase e, (n a : ℕ)) :
    (∑ n ∈ S, actualCell m n) ≤
      0.7552167 * 0.23527^K * marginalTrace (hide D e) m := by
  have hf (n : Pattern) (hn : n ∈ S) : outside D n ∧ ¬ outside (hide D e) n :=
    ⟨(hs n hn).1, fun h ↦ (hs n hn).2.1 (h e (by simp [hide]))⟩
  have hw (n : Pattern) (hn : n ∈ S) : assignmentWeight n ≤ 0.23527 ^ (K + 1) := by
    have hd : K + 1 ≤ labelDegree n := by
      have hp : (n e : ℕ) ≠ 0 := fun h ↦ (hs n hn).2.1 (Fin.ext h)
      unfold labelDegree
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
      exact Nat.add_le_add (hs n hn).2.2 (Nat.one_le_iff_ne_zero.mpr hp)
    exact (repeat_cap _ n hd).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  refine (innovation_charge (r := 0.23527 ^ (K+1)) (hide_nested D e) ho S hf
    (by positivity) hw).trans ?_
  have ht := marginal_trace_link he ho
  refine (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) (by positivity :
    (0.23527 : ℝ) ^ (K + 1) ≥ 0)).trans_eq ?_
  rw [pow_succ]
  ring

theorem extra_link_both {D : Bits} {e : Link3D Λ} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern) (K : ℕ)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0 ∧ K ≤ ∑ a ∈ Finset.univ.erase e, (n a : ℕ)) :
    (∑ n ∈ S, (actualCell m n + actualCell n m)) ≤
      1.5104334 * 0.23527^K * marginalTrace (hide D e) m := by
  have hw : (∑ n ∈ S, actualCell n m) = ∑ n ∈ S, actualCell m n :=
    Finset.sum_congr rfl (fun n _ ↦ actualCell_comm n m)
  rw [Finset.sum_add_distrib, hw]
  have hb := extra_link he ho S K hs
  linarith only [hb]

private lemma innovation_floor {D : Bits} {e : Link3D Λ} (he : D e = false)
    {m : Pattern} (ho : outside (hide D e) m) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0)
    (L : ℕ) (hl : ∀ n ∈ S, actualCell m n ≠ 0 → L ≤ labelDegree n) :
    (∑ n ∈ S, actualCell m n) ≤
      (3.21 * 0.23527 ^ L) * marginalTrace (hide D e) m := by
  classical
  let T := S.filter (fun n ↦ actualCell m n ≠ 0)
  have ht : (∑ n ∈ T, actualCell m n) = ∑ n ∈ S, actualCell m n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hn'
    exact Classical.byContradiction fun h ↦ hn' (Finset.mem_filter.mpr ⟨hn,h⟩)
  have hf (n : Pattern) (hn : n ∈ T) : outside D n ∧ ¬ outside (hide D e) n := by
    have hz := hs n (Finset.mem_filter.mp hn).1
    exact ⟨hz.1, fun h ↦ hz.2 (h e (by simp [hide]))⟩
  have hw (n : Pattern) (hn : n ∈ T) : assignmentWeight n ≤ 0.23527 ^ L := by
    obtain ⟨hs',hp⟩ := Finset.mem_filter.mp hn
    exact (repeat_cap L n (hl n hs' hp)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [← ht]
  refine (innovation_charge (r := 0.23527 ^ L) (hide_nested D e) ho T hf
    (by positivity) hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (marginal_trace_link he ho) le_rfl)
    (by positivity : (0.23527 : ℝ) ^ L ≥ 0)).trans_eq ?_
  ring

/-- Only the supported, nonzero covariance entries need the spin floor.
In particular this bound allows all labels on the new link. -/
theorem four_floor {D : Bits} {e : Link3D Λ} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0) :
    (∑ n ∈ S, actualCell m n) ≤
      0.009835 * marginalTrace (hide D e) m := by
  have hl (n : Pattern) (_ : n ∈ S) (hc : actualCell m n ≠ 0) : 4 ≤ labelDegree n := by
    by_contra! hlt
    rw [actualCell_comm] at hc
    obtain ⟨w,hw⟩ := low_is_walk hc hlt.le
    rw [← hw,labelDegree_walk] at hlt
    exact (lt_irrefl _ hlt)
  refine (innovation_floor he ho S hs 4 hl).trans (mul_le_mul_of_nonneg_right
    (by norm_num) ?_)
  exact mul_nonneg (assignmentWeight_nn m)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- In the column complement of the four-walk square the joint price is
smaller. When the row is selected, the reverse entries are distinct. -/
theorem outside_floor {D : Bits} {e : Link3D Λ} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0) (hu : Disjoint S fourList) :
    (∑ n ∈ S, actualCell m n) ≤
      0.000544383 * marginalTrace (hide D e) m := by
  have hl (n : Pattern) (hn : n ∈ S) (hc : actualCell m n ≠ 0) : 6 ≤ labelDegree n := by
    rw [actualCell_comm] at hc
    by_contra! hlt
    obtain ⟨k,hk⟩ := evenCell hc
    obtain ⟨w,hw⟩ := low_is_walk hc (by omega)
    exact Finset.disjoint_left.mp hu hn (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
  refine (innovation_floor he ho S hs 6 hl).trans (mul_le_mul_of_nonneg_right
    (by norm_num) ?_)
  exact mul_nonneg (assignmentWeight_nn m)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem outside_floor_both {D : Bits} {e : Link3D Λ} (he : D e = false) {m : Pattern}
    (ho : outside (hide D e) m) (S : Finset Pattern)
    (hs : ∀ n ∈ S, outside D n ∧ n e ≠ 0) (hu : Disjoint S fourList) :
    (∑ n ∈ S, (actualCell m n + actualCell n m)) ≤
      0.001088766 * marginalTrace (hide D e) m := by
  have hw : (∑ n ∈ S, actualCell n m) = ∑ n ∈ S, actualCell m n :=
    Finset.sum_congr rfl fun n _ ↦ actualCell_comm n m
  rw [Finset.sum_add_distrib,hw]
  linarith only [outside_floor he ho S hs hu]

/-! ### The exact support of the Haar response

A branch on a positive bond is a Haar average on that whole bond or its
orthogonal difference. A mixed read follows just one branch. The estimate
retains the repeat penalty when fewer bonds than the degree are occupied. -/

open private erase_ct erase_preserves erase_shift twist_ct cont_square_average from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

namespace BondResponse

local notation "Edge" => Link3D Λ

def cap (k a : ℕ) : ℝ := (0.23527 : ℝ) ^ max k a * (17/25) ^ (k-a)

theorem cap_uniform (k a : ℕ) : cap k a ≤ 0.23527 ^ k := by
  unfold cap
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num)
    (by norm_num))).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _))

def occupied (l : List Edge) (n : Pattern) : ℕ :=
  (l.toFinset.filter fun e ↦ n e ≠ 0).card

theorem weight_on (l : List Edge) (n : Pattern) {k : ℕ} (hk : k ≤ labelDegree n)
    (hl : ∀ e, n e ≠ 0 → e ∈ l) : assignmentWeight n ≤ cap k (occupied l n) := by
  have h (i : Fin 13) : 0 ≤ eigen i :=
    div_nonneg (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
      (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint])))
  have hu : l.toFinset.filter (fun e ↦ n e ≠ 0) =
      Finset.univ.filter (fun e ↦ n e ≠ 0) := by
    ext e
    simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_univ,true_and]
    exact ⟨And.right,fun he ↦ ⟨hl e he,he⟩⟩
  have he : labelDegree n = (∑ e, ((n e : ℕ) - 1)) + occupied l n := by
    have hx (e : Edge) : (n e : ℕ) =
        (n e : ℕ) - 1 + (if n e ≠ 0 then 1 else 0 : ℕ) := by
      split <;> omega
    unfold labelDegree occupied
    rw [Finset.sum_congr rfl (fun e _ ↦ hx e),Finset.sum_add_distrib,hu,
      ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  refine (Finset.prod_le_prod₀ (fun e _ ↦ h (n e)) (fun e _ ↦ eigen_repeated (n e))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
  have ha : max k (occupied l n) ≤ labelDegree n := by omega
  have hb : k - occupied l n ≤ ∑ e, ((n e : ℕ) - 1) := by omega
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) (by positivity) (by positivity)

private def flag (e : Edge) : Bits := fun b ↦ decide (b = e)

private lemma at_flag (e : Edge) (n : Pattern) :
    survives e.2 (flag e) n ↔ n e = 0 := by
  refine ⟨fun h ↦ h e ⟨rfl,by simp [flag]⟩, ?_⟩
  rintro hh b ⟨_,hb⟩
  have : b = e := by simpa [flag] using hb
  rw [this]
  exact hh

private def avg (e : Edge) (g : Ω → ℝ) := eraseMean g e.2 (flag e)

private lemma avg_test (e : Edge) {g : Ω → ℝ} (hg : Continuous g) :
    (∫ X, g X * avg e g X ∂μ₃) = ∫ X, avg e g X ^ 2 ∂μ₃ := by
  let _ : Measure.IsMulRightInvariant μ₃ := by unfold sliceHaar3D; infer_instance
  have hc : Continuous (avg e g) := erase_ct hg _ _
  have ht : Continuous fun p : Ω × Ω ↦ g (p.1 * twist e.2 (flag e) p.2) :=
    hg.comp (continuous_fst.mul ((twist_ct _ _).comp continuous_snd))
  have hx (X : Ω) : avg e g X ^ 2 =
      ∫ V, g (X * twist e.2 (flag e) V) * avg e g X ∂μ₃ := by
    rw [sq,integral_mul_const]
    rfl
  simp_rw [hx]
  rw [integral_integral_swap (cInt _ (ht.mul (hc.comp continuous_fst)))]
  symm
  refine integral_eq_const (Filter.Eventually.of_forall fun V ↦ ?_)
  have h := integral_mul_right_eq_self (μ := μ₃)
    (fun X ↦ g X * avg e g X) (twist e.2 (flag e) V)
  simp only [avg,erase_shift] at h
  exact h

private lemma split_energy (e : Edge) {g : Ω → ℝ} (hg : Continuous g) :
    (∫ X, avg e g X ^ 2 ∂μ₃) + (∫ X, (g X - avg e g X)^2 ∂μ₃) = ∫ X, g X ^ 2 ∂μ₃ := by
  have hc : Continuous (avg e g) := erase_ct hg _ _
  have hx (X : Ω) : (g X - avg e g X)^2 =
      g X ^ 2 - 2 * (g X * avg e g X) + avg e g X ^ 2 := by ring
  simp_rw [hx]
  have hi := cInt μ₃ (hg.pow 2)
  have hj := (cInt μ₃ (hg.mul hc)).const_mul (2 : ℝ)
  rw [integral_add (hi.sub hj) (cInt μ₃ (hc.pow 2)),integral_sub hi hj,
    integral_const_mul,avg_test e hg]
  ring

/-- The counter advances exactly on a nonconstant Haar component.
The initial function will be the difference of two normalized marginal sources. -/
def cost (k : ℕ) : List Edge → ℕ → (Ω → ℝ) → ℝ
  | [], a, g => cap k a * ∫ X, g X ^ 2 ∂μ₃
  | e :: l, a, g => cost k l a (avg e g) + cost k l (a+1) (fun X ↦ g X - avg e g X)

theorem cost_le (k : ℕ) (l : List Edge) (a : ℕ) {g : Ω → ℝ} (hg : Continuous g) :
    cost k l a g ≤ 0.23527 ^ k * ∫ X, g X ^ 2 ∂μ₃ := by
  induction l generalizing a g with
  | nil => exact mul_le_mul_of_nonneg_right (cap_uniform k a) (integral_nonneg fun _ ↦ sq_nonneg _)
  | cons e l ih =>
    have hc : Continuous (avg e g) := erase_ct hg _ _
    rw [cost]
    refine (add_le_add (ih a hc) (ih (a+1) (hg.sub hc))).trans_eq ?_
    rw [← mul_add,split_energy e hg]

private lemma read_diff (e : Edge) {g : Ω → ℝ} (hg : Continuous g)
    {n : Pattern} (hn : n e ≠ 0) (Y : Ω) :
    readBlock (fun X ↦ g X - avg e g X) n Y = readBlock g n Y := by
  have h0 : readBlock (avg e g) n Y = 0 :=
    erase_vanishes hg (fun h ↦ hn ((at_flag e n).mp h)) Y
  have ha : Continuous (avg e g) := erase_ct hg _ _
  have hc := block_slice_ct n Y
  unfold readBlock at h0 ⊢
  simp_rw [mul_sub]
  rw [integral_sub (cInt μ₃ (hc.mul hg)) (cInt μ₃ (hc.mul ha)),h0,sub_zero]

private lemma branches (l : List Edge) (hl : l.Nodup) (a k : ℕ) (S : Finset Pattern)
    {g : Ω → ℝ} (hg : Continuous g)
    (hw : ∀ n ∈ S, assignmentWeight n ≤ cap k (a + occupied l n)) :
    (∑ n ∈ S, assignmentWeight n * ∫ X, readBlock g n X ^ 2 ∂μ₃) ≤ cost k l a g := by
  induction l generalizing a S g with
  | nil =>
    rw [cost]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (read_sum hg S)
      (show 0 ≤ cap k a by unfold cap; positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun _ ↦ sq_nonneg _)
    simpa [occupied] using hw n hn
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hl
    have hc : Continuous (avg e g) := erase_ct hg _ _
    have occ (n : Pattern) : occupied (e :: l) n =
        occupied l n + if n e = 0 then 0 else 1 := by
      by_cases h : n e = 0 <;> simp [occupied, Finset.filter_insert, h, he]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n ↦ n e = 0), cost]
    refine add_le_add (le_trans (le_of_eq ?_) (ih hl a (S.filter fun n ↦ n e = 0) hc ?_))
      (le_trans (le_of_eq ?_) (ih hl (a+1) (S.filter fun n ↦ ¬ n e = 0) (hg.sub hc) ?_))
    · apply Finset.sum_congr rfl
      intro n hn
      have hv := (at_flag e n).mpr (Finset.mem_filter.mp hn).2
      simp only [avg,erase_preserves hg hv]
    · intro n hn
      obtain ⟨hn,hn'⟩ := Finset.mem_filter.mp hn
      simpa only [occ, if_pos hn', Nat.add_zero] using hw n hn
    · apply Finset.sum_congr rfl
      intro n hn
      simp only [read_diff e hg (Finset.mem_filter.mp hn).2]
    · intro n hn
      obtain ⟨hn,hn'⟩ := Finset.mem_filter.mp hn
      simpa only [occ, if_neg hn', Nat.add_assoc, Nat.add_comm 1] using hw n hn

private lemma cost_ct (k : ℕ) (l : List Edge) (a : ℕ) (F : Ω → Ω → ℝ)
    (hF : Continuous (fun p : Ω × Ω ↦ F p.1 p.2)) :
    Continuous fun Z ↦ cost k l a (F Z) := by
  induction l generalizing a F with
  | nil => exact continuous_const.mul (cont_square_average F hF)
  | cons e l ih =>
    have ht : Continuous fun p : (Ω × Ω) × Ω ↦ p.1.2 * twist e.2 (flag e) p.2 :=
      (continuous_snd.comp continuous_fst).mul ((twist_ct _ _).comp continuous_snd)
    have ha : Continuous fun p : Ω × Ω ↦ avg e (F p.1) p.2 :=
      continuous_integral_compact μ₃
        (fun p : Ω × Ω ↦ fun X ↦ F p.1 (p.2 * twist e.2 (flag e) X))
        (cont_pair_on F hF (fun p : (Ω × Ω) × Ω ↦ p.1.1) (fun p ↦ p.1.2 * twist e.2 (flag e) p.2)
          (continuous_fst.comp continuous_fst) ht)
    exact (ih a (fun Z ↦ avg e (F Z)) ha).add
      (ih (a+1) (fun Z X ↦ F Z X - avg e (F Z) X) (hF.sub ha))

private def dropField (D E : Bits) (m : Pattern) (Z X : Ω) : ℝ :=
  marginalSource D (physicalBlock m Z) X - marginalSource E (physicalBlock m Z) X

private lemma drop_ct (D E : Bits) (m : Pattern) :
    Continuous fun p : Ω × Ω ↦ dropField D E m p.1 p.2 := by
  have hc := continuous_integral_compact μ₃ (fun Z V ↦ density V * physicalBlock m Z V)
    ((den_ct.comp continuous_snd).mul (physical_ct m))
  have h (B : Bits) :
      Continuous fun p : Ω × Ω ↦ marginalSource B (physicalBlock m p.1) p.2 :=
    ((mass_ct B).comp continuous_snd).mul ((physical_ct m).sub (hc.comp continuous_fst))
  exact (h D).sub (h E)

/-- The first assignment weight occurs once. Both marginal densities
retain the full spatial normalizer and the same full-law mean. -/
def rowCost (D E : Bits) (m : Pattern) (k : ℕ) (l : List Edge) : ℝ :=
  assignmentWeight m * ∫ Z, cost k l 0 (dropField D E m Z) ∂μ₃

set_option maxHeartbeats 2200000 in
-- The Haar features are integrated after the split of the shared spatial source.
theorem both_orders {D E : Bits} (h : nested D E) {m : Pattern} (ho : outside E m)
    (S : Finset Pattern) (k : ℕ) (l : List Edge) (hl : l.Nodup)
    (hs : ∀ n ∈ S, outside D n ∧ ¬ outside E n ∧ k ≤ labelDegree n ∧
      ∀ e, n e ≠ 0 → e ∈ l) :
    (∑ n ∈ S, (actualCell m n + actualCell n m)) ≤ 2 * rowCost D E m k l ∧
      rowCost D E m k l ≤ 0.23527 ^ k * (marginalTrace D m - marginalTrace E m) := by
  have hc := cost_ct k l 0 (dropField D E m) (drop_ct D E m)
  have hf (Z : Ω) : Continuous (dropField D E m Z) :=
    (source_cont (physical_col m Z) D).sub (source_cont (physical_col m Z) E)
  constructor
  · have hs' : (∑ n ∈ S, actualCell n m) = ∑ n ∈ S, actualCell m n :=
      Finset.sum_congr rfl fun n _ ↦ actualCell_comm n m
    rw [Finset.sum_add_distrib,hs',← two_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hi (n : Pattern) : Integrable
        (fun Z ↦ assignmentWeight n * mixedRow (physicalBlock m Z) n) μ₃ :=
      (cInt μ₃ (mixed_row_ct m n)).const_mul _
    simp_rw [actualCell_row, mul_assoc, ← Finset.mul_sum]
    unfold rowCost
    refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun n _ ↦ hi n)]
    refine integral_mono (integrable_finsetSum _ (fun n _ ↦ hi n)) (cInt μ₃ hc) fun Z ↦ ?_
    refine le_trans (le_of_eq ?_) (branches l hl 0 k S (hf Z) fun n hn ↦ ?_)
    · apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hd,he,_⟩ := hs n hn
      rw [read_eq (physical_col m Z)]
      simp only [innovation_read h (physical_col m Z) (outer_projected ho Z) hd he, dropField]
    · rw [Nat.zero_add]
      exact weight_on l n (hs n hn).2.2.1 (hs n hn).2.2.2
  · unfold rowCost marginalTrace
    rw [← mul_sub, mul_left_comm (0.23527 ^ k : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (assignmentWeight_nn m)
    rw [← integral_sub (cInt μ₃ (energy_ct D m)) (cInt μ₃ (energy_ct E m)),← integral_const_mul]
    refine integral_mono (cInt μ₃ hc)
      (((cInt μ₃ (energy_ct D m)).sub (cInt μ₃ (energy_ct E m))).const_mul _) fun Z ↦ ?_
    exact (cost_le k l 0 (hf Z)).trans_eq (congrArg (fun a ↦ (0.23527:ℝ) ^ k * a)
      (innovation_energy h (physical_col m Z) (outer_projected ho Z)))

end BondResponse

end
end Aperanton.WilsonHaarContraction4D.HeldWilson
