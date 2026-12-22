import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
import Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
import Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

/-!
# The vacuum of the finite Wilson transfer matrix

Work at arbitrary Taylor degree on the continuous spatial SU(2) slice.
The Gram eigenvectors lift to continuous layer eigenfunctions. Positivity
of the integral kernel fixes the sign of the leading wave and makes its
eigenvalue simple. We retain the slice dependence of the gap estimate.
-/

noncomputable section

open MeasureTheory Filter Finset Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D (gramEigVec)
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
  (sum_avg_mul_raw_eq_integral sum_rawSliceFeat_mul)

namespace Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma quadratic {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (h : A.IsHermitian) {b : ℝ} (hmax : ∀ i, h.eigenvalues i ≤ b)
    (v : I → ℝ) : v ⬝ᵥ A *ᵥ v ≤ b * (v ⬝ᵥ v) := by
  let U : Matrix I I ℝ := h.eigenvectorUnitary.1
  have he : A = U * diagonal h.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      h.spectral_theorem
  have hu : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.eigenvectorUnitary.2).2
  let w := Uᵀ *ᵥ v
  have hn : w ⬝ᵥ w = v ⬝ᵥ v := by
    unfold w
    rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hu, one_mulVec]
  rw [he, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hn]
  change w ⬝ᵥ diagonal h.eigenvalues *ᵥ w ≤ b * (w ⬝ᵥ w)
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  exact sum_le_sum fun i _ ↦ by
    linarith only [mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (w i))]

abbrev Config (S : Fin 3 → ℕ) := Link3D S → G
abbrev Modes (S : Fin 3 → ℕ) (k : ℕ) := SliceMode S 2 k

variable (S : Fin 3 → ℕ) [∀ a, NeZero (S a)] (t : ℝ) (k : ℕ)

local notation "μS" => sliceHaar3D G S
local notation "T" => gramSlice G S R t (K := k)
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "φ" => avgSliceFeat G (M := S) R t (K := k)

def layer (x y : Config S) : ℝ := ∑ i : Modes S k, φ i x * φ i y

def transfer (f : Config S → ℝ) (x : Config S) :=
  ∫ y, layer S t k x y * f y ∂μS

private def liftVec (v : Modes S k → ℝ) (x : Config S) := ∑ i, v i * φ i x

private def takeVec (f : Config S → ℝ) (i : Modes S k) := ∫ x, φ i x * f x ∂μS

def wave (i : Modes S k) := liftVec S t k (gramEigVec G S R t k i)

theorem layer_symm (x y : Config S) : layer S t k x y = layer S t k y x :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem layer_cont (x : Config S) : Continuous (layer S t k x) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_avgSliceFeat G R t i)

private lemma lift_cont (v : Modes S k → ℝ) : Continuous (liftVec S t k v) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_avgSliceFeat G R t i)

theorem wave_cont (i : Modes S k) : Continuous (wave S t k i) := lift_cont S t k _

theorem wave_gauge (i : Modes S k) (g : Site3D S → G) (x : Config S) :
    wave S t k i (gauge3D g x) = wave S t k i x := by
  simp only [wave, liftVec, avgSliceFeat_gauge3D]

private lemma pairing (v : Modes S k → ℝ) {f : Config S → ℝ} (hf : Continuous f) :
    ∫ x, liftVec S t k v x * f x ∂μS = v ⬝ᵥ takeVec S t k f := by
  have hi (i : Modes S k) : Integrable (fun x ↦ v i * φ i x * f x) μS :=
    cInt ((continuous_const.mul (continuous_avgSliceFeat G R t i)).mul hf)
  simp only [liftVec, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp only [mul_assoc, integral_const_mul, dotProduct, takeVec]

private lemma take_lift (v : Modes S k → ℝ) :
    takeVec S t k (liftVec S t k v) = T *ᵥ v := by
  funext i
  have hi (l : Modes S k) : Integrable (fun x ↦ φ i x * (v l * φ l x)) μS :=
    cInt ((continuous_avgSliceFeat G R t i).mul
      (continuous_const.mul (continuous_avgSliceFeat G R t l)))
  simp only [takeVec, liftVec, Finset.mul_sum, mulVec, dotProduct]
  rw [integral_finsetSum _ (fun l _ ↦ hi l)]
  refine sum_congr rfl fun l _ ↦ ?_
  unfold gramSlice
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma transfer_eq {f : Config S → ℝ} (hf : Continuous f) :
    transfer S t k f = liftVec S t k (takeVec S t k f) := by
  funext x
  have h : layer S t k x = liftVec S t k (fun i ↦ φ i x) := rfl
  rw [transfer, h, pairing S t k _ hf]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

theorem transfer_cont {f : Config S → ℝ} (hf : Continuous f) :
    Continuous (transfer S t k f) := by
  rw [transfer_eq S t k hf]
  exact lift_cont S t k _

private lemma lift_eigen (i : Modes S k) :
    T *ᵥ gramEigVec G S R t k i = E i • gramEigVec G S R t k i := by
  let _ : DecidableEq (Modes S k) := Classical.decEq _
  exact (gramSlice_isHermitian G S R t (K := k)).mulVec_eigenvectorBasis i

theorem transfer_wave (i : Modes S k) (x : Config S) :
    transfer S t k (wave S t k i) x = E i * wave S t k i x := by
  rw [transfer_eq S t k (wave_cont S t k i), wave, take_lift, lift_eigen]
  simp only [liftVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

open Classical in
theorem wave_inner (i l : Modes S k) :
    ∫ x, wave S t k i x * wave S t k l x ∂μS = if i = l then E l else 0 := by
  let _ : DecidableEq (Modes S k) := Classical.decEq _
  let h := gramSlice_isHermitian G S R t (K := k)
  let U : Matrix (Modes S k) (Modes S k) ℝ := h.eigenvectorUnitary.1
  have hu : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp h.eigenvectorUnitary.2).1
  have hp := pairing S t k (gramEigVec G S R t k i) (wave_cont S t k l)
  unfold wave at hp ⊢
  rw [take_lift, lift_eigen, dotProduct_smul, smul_eq_mul] at hp
  rw [hp]
  have hq : gramEigVec G S R t k i ⬝ᵥ gramEigVec G S R t k l = (1 : Matrix _ _ ℝ) i l := by
    change (Uᵀ * U) i l = _
    rw [hu]
  rw [hq, Matrix.one_apply]
  split <;> simp only [mul_one, mul_zero]

private def truncExp (n : ℕ) (x : ℝ) :=
  ∑ a ∈ range (n + 1), x ^ a / (a.factorial : ℝ)

private lemma trunc_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (truncExp (n + 1)) (truncExp n x) x := by
  have he : truncExp (n + 1) = fun z : ℝ ↦
      (∑ a ∈ range (n + 1), z ^ (a + 1) / ((a + 1).factorial : ℝ)) + 1 := by
    funext z
    rw [truncExp, sum_range_succ']
    simp
  rw [he]
  apply HasDerivAt.add_const
  unfold truncExp
  refine HasDerivAt.fun_sum fun a _ ↦ ?_
  have h := ((hasDerivAt_id' x).pow (a + 1)).div_const ((a + 1).factorial : ℝ)
  simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one] at h
  convert h using 1
  · simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
  · field_simp

private lemma trunc_compare {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    truncExp n x ≤ Real.exp (x - y) * truncExp n y := by
  cases n with
  | zero =>
    simpa [truncExp] using Real.one_le_exp_iff.mpr (sub_nonneg.mpr hyx)
  | succ n =>
    let f := fun z : ℝ ↦ Real.exp (-z) * truncExp (n + 1) z
    have hd (z : ℝ) : HasDerivAt f
        (Real.exp (-z) * (-1) * truncExp (n + 1) z + Real.exp (-z) * truncExp n z) z :=
      (hasDerivAt_id' z).neg.exp.mul (trunc_deriv n z)
    have hm : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) ?_
      intro z hz
      have hz' : 0 ≤ z := interior_subset hz
      rw [(hd z).deriv]
      have he : truncExp (n + 1) z = truncExp n z +
          z ^ (n + 1) / ((n + 1).factorial : ℝ) := sum_range_succ _ _
      rw [he]
      linarith only [show 0 ≤ Real.exp (-z) * (z ^ (n + 1) / ((n + 1).factorial : ℝ))
        by positivity]
    have h := hm (show y ∈ Set.Ici (0 : ℝ) from hy) (hy.trans hyx) hyx
    unfold f at h
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    rwa [Real.exp_neg x, inv_mul_le_iff₀ (Real.exp_pos x)] at h

theorem wPoly_compare {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (g h : G) :
    wPoly G R b n g ≤ Real.exp (4 * b) * wPoly G R b n h := by
  have hg := shiftedChar_bounds G R g
  have hh := shiftedChar_bounds G R h
  norm_num at hg hh
  let x := b * shiftedChar G R g
  let y := b * shiftedChar G R h
  have hx : 0 ≤ x := mul_nonneg hb (zero_le_one.trans hg.1)
  have hy : 0 ≤ y := mul_nonneg hb (zero_le_one.trans hh.1)
  have hxy : x ≤ y + 4 * b := by
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left hg.2 hb, mul_le_mul_of_nonneg_left hh.1 hb]
  calc
    _ ≤ truncExp n (y + 4 * b) := sum_le_sum fun _ _ ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)
    _ ≤ _ := by
      have h := trunc_compare hy (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * b)) n
      rw [add_sub_cancel_left] at h
      exact h

local notation "α" => siteHaar3D G S
local notation "H" => halfSpat3D G R t k (M := S)

theorem spatial_pos (ht : 0 ≤ t) (x : Config S) : 0 < H x :=
  Real.sqrt_pos.mpr (prod_pos fun _ _ ↦ zero_lt_one.trans_le (wPoly_bounds G R ht k _).1)

private def mixed (x z : Config S) :=
  ∑ i : Modes S k, φ i x * rawSliceFeat G R t i z

omit [∀ a, NeZero (S a)] in
private lemma cgauge (x : Config S) :
    Continuous fun g : Site3D S → G ↦ gauge3D g x := by
  exact continuous_pi fun e ↦
    ((continuous_apply e.1).mul continuous_const).mul
      ((continuous_apply (shiftSite3D e.1 e.2)).inv)

private lemma mixed_cont (x z : Config S) :
    Continuous fun g : Site3D S → G ↦ mixed S t k x (gauge3D g z) := by
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((continuous_rawSliceFeat G R t i).comp
      (cgauge S z))

private lemma layer_mixed (x z : Config S) :
    layer S t k x z = ∫ g, mixed S t k x (gauge3D g z) ∂α := by
  have hi (i : Modes S k) : Integrable
      (fun g : Site3D S → G ↦ φ i x * rawSliceFeat G R t i (gauge3D g z)) α :=
    cInt (continuous_const.mul ((continuous_rawSliceFeat G R t i).comp
      (cgauge S z)))
  unfold mixed
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact sum_congr rfl fun _ _ ↦ (integral_const_mul _ _).symm

private def timeProd (x z : Config S) := ∏ e, wPoly G R t k (x e * (z e)⁻¹)

private lemma timeProd_cont (x z : Config S) :
    Continuous fun g : Site3D S → G ↦ timeProd S t k (gauge3D g x) z := by
  have hc : Continuous fun g : Site3D S → G ↦ gauge3D g x :=
    cgauge S x
  exact continuous_finsetProd _ fun e _ ↦ (continuous_wPoly G R t k).comp
    (((continuous_apply e).comp hc).mul continuous_const)

private lemma mixed_eq (ht : 0 ≤ t) (x z : Config S) :
    mixed S t k x z = H x * H z * ∫ g, timeProd S t k (gauge3D g x) z ∂α := by
  rw [mixed, sum_avg_mul_raw_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [sum_rawSliceFeat_mul G R ht, halfSpat3D_gauge3D]
  rfl

theorem layer_lower (ht : 0 ≤ t) (x z : Config S) :
    H x * H z ≤ layer S t k x z := by
  rw [layer_mixed]
  have hm : ∀ g : Site3D S → G, H x * H z ≤ mixed S t k x (gauge3D g z) := by
    intro g
    rw [mixed_eq S t k ht, halfSpat3D_gauge3D]
    apply le_mul_of_one_le_right (mul_nonneg (spatial_pos S t k ht x).le
      (spatial_pos S t k ht z).le)
    have h := integral_mono (integrable_const (1 : ℝ))
      (cInt (timeProd_cont S t k x (gauge3D g z)) (μ := α))
      (fun _ ↦ Finset.one_le_prod₀ fun _ _ ↦ (wPoly_bounds G R ht k _).1)
    simpa using h
  simpa using integral_mono (integrable_const (H x * H z) (μ := α))
    (cInt (mixed_cont S t k x z)) hm

theorem layer_pos (ht : 0 ≤ t) (x z : Config S) : 0 < layer S t k x z :=
  (mul_pos (spatial_pos S t k ht x) (spatial_pos S t k ht z)).trans_le
    (layer_lower S t k ht x z)

private lemma timeProd_ratio (ht : 0 ≤ t) (D : Finset (Link3D S))
    {x y : Config S} (he : ∀ e, e ∉ D → x e = y e) (z : Config S) :
    timeProd S t k x z ≤ Real.exp (4 * t * D.card) * timeProd S t k y z := by
  classical
  let a (e : Link3D S) := if e ∈ D then Real.exp (4 * t) else 1
  have hprod : ∏ e, a e = Real.exp (4 * t * D.card) := by
    unfold a
    rw [← Finset.prod_filter, show univ.filter (fun e ↦ e ∈ D) = D by ext; simp,
      prod_const, ← Real.exp_nat_mul, mul_comm]
  rw [← hprod, timeProd, timeProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (wPoly_bounds G R ht k _).1) ?_
  intro e _
  by_cases h : e ∈ D
  · rw [show a e = Real.exp (4 * t) by simp [a, h]]
    exact wPoly_compare ht k _ _
  · simp [a, h, he e h]

private lemma mixed_ratio (ht : 0 ≤ t) (D : Finset (Link3D S))
    {x y : Config S} (he : ∀ e, e ∉ D → x e = y e) (z : Config S) :
    mixed S t k x z * H y ≤ Real.exp (4 * t * D.card) * mixed S t k y z * H x := by
  have h := integral_mono (cInt (timeProd_cont S t k x z) (μ := α))
    ((cInt (timeProd_cont S t k y z) (μ := α)).const_mul (Real.exp (4 * t * D.card)))
    (fun g ↦ timeProd_ratio S t k ht D (x := gauge3D g x) (y := gauge3D g y)
      (fun e h ↦ by simp only [gauge3D, he e h]) z)
  rw [integral_const_mul] at h
  rw [mixed_eq S t k ht, mixed_eq S t k ht]
  have hm := mul_pos (mul_pos (spatial_pos S t k ht x) (spatial_pos S t k ht y))
    (spatial_pos S t k ht z)
  linarith only [mul_le_mul_of_nonneg_left h hm.le]

/-- Comparing two boundary slices costs only the temporal factors on
the links where those slices differ. The spatial factors stay explicit. -/
theorem layer_ratio (ht : 0 ≤ t) (D : Finset (Link3D S))
    {x y : Config S} (he : ∀ e, e ∉ D → x e = y e) (z : Config S) :
    layer S t k x z * H y ≤ Real.exp (4 * t * D.card) * layer S t k y z * H x := by
  rw [layer_mixed, layer_mixed, ← integral_mul_const, ← integral_const_mul,
    ← integral_mul_const]
  refine integral_mono ((cInt (mixed_cont S t k x z)).mul_const _)
    (((cInt (mixed_cont S t k y z)).const_mul _).mul_const _) ?_
  exact fun _ ↦ mixed_ratio S t k ht D he _

/-- The sharp quadratic estimate on the integral transform of a
continuous function. -/
theorem transfer_energy {f : Config S → ℝ} (hf : Continuous f) :
    (∫ x, transfer S t k f x * transfer S t k f x ∂μS) ≤
      Λ * ∫ x, transfer S t k f x * f x ∂μS := by
  let _ : DecidableEq (Modes S k) := Classical.decEq _
  rw [transfer_eq S t k hf, pairing S t k _ (lift_cont S t k _),
    take_lift, pairing S t k _ hf]
  exact quadratic (gramSlice_isHermitian G S R t (K := k))
    (gramEig_le_top G S R t k) _

def vacuum (i : Modes S k) (x : Config S) := |wave S t k i x|

theorem vacuum_cont (i : Modes S k) : Continuous (vacuum S t k i) :=
  (wave_cont S t k i).abs

theorem vacuum_norm (i : Modes S k) :
    ∫ x, vacuum S t k i x * vacuum S t k i x ∂μS = E i := by
  simp only [vacuum, ← sq, sq_abs]
  simpa only [sq, ite_true] using wave_inner S t k i i

private lemma transfer_abs (ht : 0 ≤ t) (i : Modes S k) (x : Config S) :
    E i * vacuum S t k i x ≤ transfer S t k (vacuum S t k i) x := by
  have hh := abs_integral_le_integral_abs
    (μ := μS) (f := fun y ↦ layer S t k x y * wave S t k i y)
  have e (y : Config S) : |layer S t k x y * wave S t k i y| =
      layer S t k x y * vacuum S t k i y := by
    rw [abs_mul, abs_of_pos (layer_pos S t k ht x y)]
    rfl
  simp_rw [e] at hh
  change |transfer S t k (wave S t k i) x| ≤ _ at hh
  rwa [transfer_wave, abs_mul, abs_of_nonneg (gramEig_nonneg G S R t k i)] at hh

theorem transfer_abs_pos (ht : 0 ≤ t) {i : Modes S k} (hi : 0 < E i) (x : Config S) :
    0 < transfer S t k (vacuum S t k i) x := by
  have : (sliceHaar3D G S).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  have h : ∃ y, vacuum S t k i y ≠ 0 := by
    by_contra! hz
    have he := vacuum_norm S t k i
    simp [hz] at he
    linarith
  obtain ⟨y, hy⟩ := h
  have hc := (layer_cont S t k x).mul (vacuum_cont S t k i)
  exact integral_pos_of_integrable_nonneg_nonzero hc (cInt hc)
    (fun z ↦ mul_nonneg (layer_pos S t k ht x z).le (abs_nonneg _))
    (mul_ne_zero (layer_pos S t k ht x y).ne' hy)

theorem vacuum_eigen (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (x : Config S) :
    transfer S t k (vacuum S t k b) x = Λ * vacuum S t k b x := by
  have : (sliceHaar3D G S).IsOpenPosMeasure := by unfold sliceHaar3D; infer_instance
  let u := vacuum S t k b
  let v := transfer S t k u
  have hu : Continuous u := vacuum_cont S t k b
  have hv : Continuous v := transfer_cont S t k hu
  have hvp (y) : 0 < v y := transfer_abs_pos S t k ht
    ((gramTopEig_pos G R ht S k).trans_eq hb.symm) y
  have hh (y) : Λ * u y ≤ v y := by
    rw [← hb]
    exact transfer_abs S t k ht b y
  let d := fun y ↦ v y * v y - Λ * (v y * u y)
  have hd : Continuous d := (hv.mul hv).sub (continuous_const.mul (hv.mul hu))
  have hn : 0 ≤ d := by
    intro y
    change 0 ≤ v y * v y - Λ * (v y * u y)
    linarith only [mul_le_mul_of_nonneg_left (hh y) (hvp y).le]
  have hz : (∫ y, d y ∂μS) ≤ 0 := by
    unfold d
    rw [integral_sub, integral_const_mul, sub_nonpos]
    · exact transfer_energy S t k hu
    · exact cInt (hv.mul hv)
    · exact cInt (continuous_const.mul (hv.mul hu))
  have h0 : d x = 0 := by
    by_contra h
    exact (not_lt_of_ge hz) (integral_pos_of_integrable_nonneg_nonzero hd (cInt hd) hn h)
  change v x = Λ * u x
  apply mul_left_cancel₀ (hvp x).ne'
  unfold d at h0
  linarith only [h0]

theorem vacuum_pos (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (x : Config S) :
    0 < vacuum S t k b x := by
  have hp := transfer_abs_pos S t k ht ((gramTopEig_pos G R ht S k).trans_eq hb.symm) x
  rw [vacuum_eigen S t k ht hb] at hp
  exact pos_of_mul_pos_right hp (gramTopEig_pos G R ht S k).le

def transition (b : Modes S k) (x z : Config S) :=
  layer S t k x z * vacuum S t k b z / (Λ * vacuum S t k b x)

def relative (b i : Modes S k) (x : Config S) :=
  wave S t k i x / vacuum S t k b x

theorem relative_cont (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (i : Modes S k) :
    Continuous (relative S t k b i) :=
  (wave_cont S t k i).div (vacuum_cont S t k b)
    (fun x ↦ (vacuum_pos S t k ht hb x).ne')

theorem transition_cont (b : Modes S k) (x : Config S) :
    Continuous (transition S t k b x) :=
  ((layer_cont S t k x).mul (vacuum_cont S t k b)).div_const _

theorem transition_pos (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (x z : Config S) :
    0 < transition S t k b x z :=
  div_pos (mul_pos (layer_pos S t k ht x z) (vacuum_pos S t k ht hb z))
    (mul_pos (gramTopEig_pos G R ht S k) (vacuum_pos S t k ht hb x))

theorem transition_mass (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (x : Config S) :
    ∫ z, transition S t k b x z ∂μS = 1 := by
  unfold transition
  rw [integral_div]
  change transfer S t k (vacuum S t k b) x / _ = 1
  rw [vacuum_eigen S t k ht hb, div_self
    (mul_pos (gramTopEig_pos G R ht S k) (vacuum_pos S t k ht hb x)).ne']

theorem relative_eigen (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ)
    (i : Modes S k) (x : Config S) :
    ∫ z, transition S t k b x z * relative S t k b i z ∂μS =
      E i / Λ * relative S t k b i x := by
  have he (z : Config S) :
      transition S t k b x z * relative S t k b i z =
        (layer S t k x z * wave S t k i z) / (Λ * vacuum S t k b x) := by
    unfold transition relative
    have hz := vacuum_pos S t k ht hb z
    field_simp
  simp_rw [he]
  rw [integral_div]
  change transfer S t k (wave S t k i) x / _ = _
  rw [transfer_wave, relative, div_mul_div_comm]

theorem reversible (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (x z : Config S) :
    vacuum S t k b x ^ 2 * transition S t k b x z =
      vacuum S t k b z ^ 2 * transition S t k b z x := by
  have hx := vacuum_pos S t k ht hb x
  have hz := vacuum_pos S t k ht hb z
  rw [transition, transition, layer_symm S t k x z]
  field_simp

def boundaryScale (b : Modes S k) (x : Config S) := vacuum S t k b x / H x

theorem boundaryScale_pos (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ) (x : Config S) :
    0 < boundaryScale S t k b x :=
  div_pos (vacuum_pos S t k ht hb x) (spatial_pos S t k ht x)

/-- Spatial weights and the vacuum cancel when the two inequalities
for the two boundary slices are multiplied. -/
theorem transition_ratio (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ)
    (D : Finset (Link3D S)) {x y : Config S} (he : ∀ e, e ∉ D → x e = y e) (z : Config S) :
    transition S t k b x z ≤
      (Real.exp (4 * t * D.card) * boundaryScale S t k b y / boundaryScale S t k b x) *
        transition S t k b y z := by
  have hx := vacuum_pos S t k ht hb x
  have hy := vacuum_pos S t k ht hb y
  have h₀ := gramTopEig_pos G R ht S k
  have hp := spatial_pos S t k ht x
  have hq := spatial_pos S t k ht y
  unfold transition boundaryScale
  field_simp
  have hh := layer_ratio S t k ht D he z
  linarith only [mul_le_mul_of_nonneg_right hh (vacuum_pos S t k ht hb z).le]

private lemma signed_oscillation {m M a b Q : ℝ} (hQ : 1 ≤ Q)
    (hm : m ≤ b) (hM : a ≤ M)
    (h : (a - m) * (M - b) ≤ Q ^ 2 * ((b - m) * (M - a))) :
    (Q + 1) * (a - b) ≤ (Q - 1) * (M - m) := by
  have hs : (M - m + (a - b)) ^ 2 ≤ (Q * (M - m - (a - b))) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (one_le_pow₀ hQ (n := 2)) (sq_nonneg (a + b - m - M))
    linarith only [h, hh]
  have hp : 0 ≤ Q * (M - m - (a - b)) :=
    mul_nonneg (zero_le_one.trans hQ) (by linarith only [hm, hM])
  have he := (sq_le_sq₀ (show 0 ≤ |M - m + (a - b)| by apply abs_nonneg) hp).mp
    (by rwa [sq_abs])
  linarith only [he, le_abs_self (M - m + (a - b))]

private lemma oscillation_bound (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ)
    (i : Modes S k) (x y : Config S)
    (hm : ∀ z, relative S t k b i y ≤ relative S t k b i z)
    (hM : ∀ z, relative S t k b i z ≤ relative S t k b i x)
    (hne : relative S t k b i y < relative S t k b i x) :
    let Q := Real.exp (4 * t * (Fintype.card (Link3D S) : ℝ))
    E i / Λ ≤ (Q - 1) / (Q + 1) := by
  intro Q
  let r := E i / Λ
  let f := relative S t k b i
  let p := transition S t k b
  let s := boundaryScale S t k b
  have hQ : 1 ≤ Q := Real.one_le_exp_iff.mpr (by positivity)
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hs (z) : 0 < s z := boundaryScale_pos S t k ht hb z
  have hc : Continuous f := relative_cont S t k ht hb i
  have hpc (z) : Continuous (p z) := transition_cont S t k b z
  have hpr (v w z) : p v z ≤ Q * s w / s v * p w z := by
    simpa only [card_univ] using transition_ratio S t k ht hb univ (x := v) (y := w)
      (fun e h ↦ (h (mem_univ e)).elim) z
  have hmean (z) : ∫ u, p z u * f u ∂μS = r * f z := relative_eigen S t k ht hb i z
  have mass (z) : ∫ u, p z u ∂μS = 1 := transition_mass S t k ht hb z
  have upper (z) : ∫ u, p z u * (f x - f u) ∂μS = f x - r * f z := by
    simp_rw [mul_sub]
    rw [integral_sub, integral_mul_const, mass, hmean, one_mul]
    · exact cInt ((hpc z).mul continuous_const)
    · exact cInt ((hpc z).mul hc)
  have lower (z) : ∫ u, p z u * (f u - f y) ∂μS = r * f z - f y := by
    simp_rw [mul_sub]
    rw [integral_sub, integral_mul_const, mass, hmean, one_mul]
    · exact cInt ((hpc z).mul hc)
    · exact cInt ((hpc z).mul continuous_const)
  have hcomp (v w : Config S) {g : Config S → ℝ} (hg : Continuous g) (hn : 0 ≤ g) :
      ∫ u, p v u * g u ∂μS ≤ Q * s w / s v * ∫ u, p w u * g u ∂μS := by
    rw [← integral_const_mul]
    refine integral_mono (cInt ((hpc v).mul hg))
      (cInt (continuous_const.mul ((hpc w).mul hg))) (fun u ↦ ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpr v w u) (hn u)
  have h₁ := hcomp x y (g := fun u ↦ f u - f y) (hc.sub continuous_const)
    (fun u ↦ sub_nonneg.mpr (hm u))
  have h₂ := hcomp y x (g := fun u ↦ f x - f u) (continuous_const.sub hc)
    (fun u ↦ sub_nonneg.mpr (hM u))
  have hn₁ (z) : 0 ≤ r * f z - f y := by
    rw [← lower]
    exact integral_nonneg fun u ↦ mul_nonneg (transition_pos S t k ht hb z u).le
      (sub_nonneg.mpr (hm u))
  have hn₂ (z) : 0 ≤ f x - r * f z := by
    rw [← upper]
    exact integral_nonneg fun u ↦ mul_nonneg (transition_pos S t k ht hb z u).le
      (sub_nonneg.mpr (hM u))
  rw [lower, lower] at h₁
  rw [upper, upper] at h₂
  have hpair := mul_le_mul h₁ h₂ (hn₂ y) ((hn₁ x).trans h₁)
  have hsx := hs x
  have hsy := hs y
  have he : Q * s y / s x * (r * f y - f y) * (Q * s x / s y * (f x - r * f x)) =
      Q ^ 2 * ((r * f y - f y) * (f x - r * f x)) := by field_simp
  rw [he] at hpair
  have h := signed_oscillation hQ (sub_nonneg.mp (hn₁ y)) (sub_nonneg.mp (hn₂ x)) hpair
  change r ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < f x - f y from sub_pos.mpr hne)
  linarith only [h]

def edgeFactor :=
  let Q := Real.exp (4 * t * (Fintype.card (Link3D S) : ℝ))
  (Q - 1) / (Q + 1)

theorem edgeFactor_range (ht : 0 ≤ t) :
    0 ≤ edgeFactor S t ∧ edgeFactor S t < 1 := by
  unfold edgeFactor
  dsimp only
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma collinear (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ)
    {i : Modes S k} (hi : edgeFactor S t < E i / Λ) :
    ∃ c : ℝ, ∀ z, wave S t k i z = c * vacuum S t k b z := by
  let f := relative S t k b i
  have hc : Continuous f := relative_cont S t k ht hb i
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hm (z) : f y ≤ f z := hy (Set.mem_univ z)
  have hM (z) : f z ≤ f x := hx (Set.mem_univ z)
  have h : f x ≤ f y := le_of_not_gt fun hne ↦
    (not_le_of_gt hi) (oscillation_bound S t k ht hb i x y hm hM hne)
  exact ⟨f x, fun z ↦ (div_eq_iff (vacuum_pos S t k ht hb z).ne').mp
    ((hM z).antisymm (h.trans (hm z)))⟩

/-- The bound treats every excited index and rules out a second copy of
the vacuum eigenvalue. No coldness bound is used. -/
theorem excited_bound (ht : 0 ≤ t) {b : Modes S k} (hb : E b = Λ)
    (i : Modes S k) (hi : i ≠ b) : E i / Λ ≤ edgeFactor S t := by
  have hp := gramTopEig_pos G R ht S k
  have htop : edgeFactor S t < E b / Λ := by
    rw [hb, div_self hp.ne']
    exact (edgeFactor_range S t ht).2
  by_contra! h
  obtain ⟨c, hc⟩ := collinear S t k ht hb h
  obtain ⟨a, ha⟩ := collinear S t k ht hb htop
  have him : 0 < E i := by
    have hh := (edgeFactor_range S t ht).1.trans_lt h
    rwa [lt_div_iff₀ hp, zero_mul] at hh
  have hm (l : Modes S k) {d : ℝ} (hd : ∀ z, wave S t k l z = d * vacuum S t k b z)
      (hl : 0 < E l) : d ≠ 0 := by
    intro hd₀
    have he := wave_inner S t k l l
    simp [hd, hd₀] at he
    linarith
  have hpair := wave_inner S t k i b
  have he (z : Config S) : wave S t k i z * wave S t k b z =
      (c * a) * (vacuum S t k b z * vacuum S t k b z) := by rw [hc, ha]; ring
  simp_rw [he] at hpair
  rw [integral_const_mul, vacuum_norm, ite_eq_right hi] at hpair
  exact (mul_ne_zero (mul_ne_zero (hm i hc him) (hm b ha (hp.trans_eq hb.symm)))
    (hp.trans_eq hb.symm).ne') hpair

theorem vacuum_simple (ht : 0 ≤ t) {b i : Modes S k} (hb : E b = Λ) (hi : E i = Λ) :
    i = b := by
  by_contra hne
  have h := (excited_bound S t k ht hb i hne).trans_lt (edgeFactor_range S t ht).2
  rw [hi, div_self (gramTopEig_pos G R ht S k).ne'] at h
  exact (lt_irrefl _) h

/-- Multiplicities are accounted for by the first normalized trace. -/
theorem trace_decay (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    normTrace G S R t k n ≤
      1 + edgeFactor S t ^ (n - 1) * (normTrace G S R t k 1 - 1) := by
  classical
  obtain ⟨b, hb⟩ := exists_gramEig_eq_top G S R t k
  let r := fun i ↦ E i / Λ
  have hr (i) : 0 ≤ r i := div_nonneg (gramEig_nonneg G S R t k i) (gramTopEig_pos G R ht S k).le
  have hsum (m : ℕ) :
      normTrace G S R t k m = 1 + ∑ i ∈ univ.erase b, r i ^ m := by
    rw [normTrace_eq_sum, ← add_sum_erase _ _ (mem_univ b)]
    simp only [hb, div_self (gramTopEig_pos G R ht S k).ne', one_pow, r]
  rw [hsum n, hsum 1, add_sub_cancel_left, Finset.mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun i hi ↦ ?_)
  have h : r i ≤ edgeFactor S t := excited_bound S t k ht hb i (mem_erase.mp hi).1
  rw [pow_one, show r i ^ n = r i ^ (n - 1) * r i by rw [← pow_succ, Nat.sub_add_cancel hn]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr i) h _) (hr i)

open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D

/-- A finite-volume upper bound for the surviving spectrum on the
prescribed sides. Its contraction factor depends on the spatial volume. -/
theorem lowTrace_decay (M : ℕ) [NeZero M] {j : ℕ} (hj : 120 ≤ j)
    {β : ℝ} (hβ : β ∈ band j) :
    let L := 2 ^ j * M
    lowTrace M j β ≤ 1 + edgeFactor (fun _ ↦ 2 * L) β ^ (L - 1) *
      (Real.exp (410 * (L : ℝ) ^ 3) - 1) := by
  intro L
  let P := fun _ : Fin 3 ↦ 2 * L
  have hb := (band_bound hj hβ).1.le
  have hL : j ≤ L := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  have h : lowTrace M j β ≤ normTrace G P R β (4 * j) L := by
    rw [normTrace_eq_sum]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ ↦ ?_)
    exact pow_nonneg (div_nonneg (gramEig_nonneg G P R β (4 * j) i)
      (gramTopEig_pos G R hb P (4 * j)).le) _
  refine h.trans ((trace_decay P β (4 * j) hb (NeZero.pos L)).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub
    (first_trace hj hL hβ) le_rfl) (pow_nonneg (edgeFactor_range P β hb).1 _))

end Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
