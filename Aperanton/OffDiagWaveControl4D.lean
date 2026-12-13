/-
  Aperanton/OffDiagWaveControl4D.lean -- THE LIVE SIDE OF THE TRANSLATIONS OF THE SPACE: A SIGN
  WITH A PHASE IN THE SPACE.  A FAMILY WITH THE FOUR PROPERTIES, NO TIME EVOLUTION, AND A
  TRANSLATION OF THE SPACE THAT CARRIES A VECTOR TO ITS NEGATIVE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 39
  (stake `fd407c3975`, alone; this file was written before that commit and first elaborated
  after it).

  The family.  `waveS κ n F = ∫ F(x) K_n(x) dx`,
    `K_n(x) = [n even] Σ_σ 1[the times increase along σ] exp(iκ Σ_l (−1)^l x¹_{σ l})`:
  the kernel of `OffDiagTelegraphControl4D` with the real weight in the time replaced by a phase in
  the first coordinate of the space.  It is the time-ordered expectation of the field
  `e^{iκx₁}|e⟩⟨Ω| + e^{−iκx₁}|Ω⟩⟨e|` of a two-level system with no Hamiltonian.

  What is proved.
   W1  `wave_osHyp`: the four properties of section 29.
   W2  `waveS_pair`, `waveS_pair_herm`: the value on the reflected product of two chains is
       `conj(a_{C₁}) a_{C₂}` at an even total order and `0` at an odd one.
   W3  `semigroup_eq_self_of_kern` (every family), `wave_semigroup_eq_self`,
       `wave_realTime_eq_one`: no time evolution.
   W4  `wave_spaceOp_neg`, `wave_vector_ne_zero`, `wave_spaceOp_moves`: at `κ = 1` the translation
       of the space by `(π, 0, 0)` carries the vector of the one-point generator of the witness
       function to its negative, and that vector is not `0`.
       `wave_control`: W1, W3 and W4 as one statement.

  What the family is: a control for the four properties and for `spaceOp`.  Its kernel alternates
  its phase along the order of the times; no field of `EuclideanFields` beyond the four properties
  is proved for it.

  NOT proved: anything on a lattice; the rotations, the boosts, the joint spectrum.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagSpaceTime4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OSRealTime

noncomputable section

/-! ## The phase -/

/-- The phase `e^{ic}` of a real number. -/
def ph (c : ℝ) : ℂ := Complex.exp (Complex.I * (c : ℂ))

lemma norm_ph (c : ℝ) : ‖ph c‖ = 1 := by
  unfold ph
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I c

lemma ph_zero : ph 0 = 1 := by
  unfold ph
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by
  unfold ph
  rw [← Complex.exp_add, Complex.ofReal_add, mul_add]

lemma ph_neg (c : ℝ) : ph (-c) = (starRingEnd ℂ) (ph c) := by
  unfold ph
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

lemma ph_pi : ph Real.pi = -1 := by
  unfold ph
  rw [mul_comm]
  exact Complex.exp_pi_mul_I

lemma ph_neg_pi : ph (-Real.pi) = -1 := by
  rw [ph_neg, ph_pi, map_neg, map_one]

lemma ph_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ph (∑ i ∈ s, g i) = ∏ i ∈ s, ph (g i) := by
  unfold ph
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

lemma ph_re (c : ℝ) : (ph c).re = Real.cos c := by
  unfold ph
  rw [mul_comm]
  exact Complex.exp_ofReal_mul_I_re c

lemma continuous_ph : Continuous ph :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-! ## The kernel -/

/-- **THE KERNEL OF THE SIGN WITH A PHASE IN THE SPACE**, on `n` points. -/
def waveKernel (κ : ℝ) (n : ℕ) (x : SpacetimeN n) : ℂ :=
  if Even n then
    ∑ σ : Equiv.Perm (Fin n),
      (if TimeOrdered σ x then ph (κ * ∑ l : Fin n, sg l * x (σ l) 1) else 0)
  else 0

lemma measurable_waveKernel (κ : ℝ) (n : ℕ) : Measurable (waveKernel κ n) := by
  by_cases hn : Even n
  · have h : waveKernel κ n = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (if TimeOrdered σ x then ph (κ * ∑ l : Fin n, sg l * x (σ l) 1) else 0) := by
      funext x
      unfold waveKernel
      rw [ite_eq_left hn]
    rw [h]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine Measurable.ite (isOpen_timeOrdered σ).measurableSet ?_ measurable_const
    refine continuous_ph.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun l _ ↦ measurable_const.mul ?_
    exact (measurable_pi_apply 1).comp (measurable_pi_apply (σ l))
  · have h : waveKernel κ n = fun _ ↦ 0 := by
      funext x
      unfold waveKernel
      rw [ite_eq_right hn]
    rw [h]
    exact measurable_const

lemma norm_waveKernel_le (κ : ℝ) (n : ℕ) (x : SpacetimeN n) :
    ‖waveKernel κ n x‖ ≤ (Nat.factorial n : ℝ) := by
  unfold waveKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    calc ‖∑ σ : Equiv.Perm (Fin n),
          (if TimeOrdered σ x then ph (κ * ∑ l : Fin n, sg l * x (σ l) 1) else 0)‖
        ≤ ∑ σ : Equiv.Perm (Fin n),
            ‖(if TimeOrdered σ x then ph (κ * ∑ l : Fin n, sg l * x (σ l) 1) else (0 : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          by_cases h : TimeOrdered σ x
          · rw [ite_eq_left h, norm_ph]
          · rw [ite_eq_right h, norm_zero]
            exact zero_le_one
      _ = (Nat.factorial n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          simp
  · rw [ite_eq_right hn, norm_zero]
    exact Nat.cast_nonneg _

lemma waveKernel_zero (κ : ℝ) (x : SpacetimeN 0) : waveKernel κ 0 x = 1 := by
  have hord : ∀ σ : Equiv.Perm (Fin 0), TimeOrdered σ x := fun σ l ↦ l.elim0
  unfold waveKernel
  have h0 : Even 0 := ⟨0, rfl⟩
  rw [ite_eq_left h0]
  have hterm : ∀ σ : Equiv.Perm (Fin 0),
      (if TimeOrdered σ x then ph (κ * ∑ l : Fin 0, sg l * x (σ l) 1) else 0) = 1 := by
    intro σ
    rw [ite_eq_left (hord σ), Finset.univ_eq_empty, Finset.sum_empty, mul_zero, ph_zero]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  simp

lemma waveKernel_sub_const (κ : ℝ) (n : ℕ) (x : SpacetimeN n) (c : Spacetime4) :
    waveKernel κ n (x - fun _ ↦ c) = waveKernel κ n x := by
  unfold waveKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left hn]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : TimeOrdered σ x
    · rw [ite_eq_left h, ite_eq_left ((timeOrdered_sub_const σ x c).mpr h)]
      have e : ∑ l : Fin n, sg l * (x - fun _ : Fin n ↦ c : SpacetimeN n) (σ l) 1 =
          ∑ l : Fin n, sg l * x (σ l) 1 - c 1 * ∑ l : Fin n, sg l := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Pi.sub_apply]
        ring
      rw [e, sum_fin_sg, ite_eq_left hn, mul_zero, sub_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((timeOrdered_sub_const σ x c).mp h'))]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-! ## The family -/

lemma integrable_mul_waveKernel (κ : ℝ) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun x : SpacetimeN n ↦ F x * waveKernel κ n x) volume :=
  ((F.integrable (μ := volume)).bdd_mul (measurable_waveKernel κ n).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_waveKernel_le κ n))).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **THE FAMILY OF THE SIGN WITH A PHASE IN THE SPACE.** -/
def waveS (κ : ℝ) (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN n, F.1 x * waveKernel κ n x
  map_add' F H := by
    show ∫ x : SpacetimeN n, (F.1 x + H.1 x) * waveKernel κ n x =
      (∫ x : SpacetimeN n, F.1 x * waveKernel κ n x) +
        ∫ x : SpacetimeN n, H.1 x * waveKernel κ n x
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans
      (integral_add (integrable_mul_waveKernel κ n F.1) (integrable_mul_waveKernel κ n H.1))
    exact add_mul _ _ _
  map_smul' c F := by
    show ∫ x : SpacetimeN n, (c * F.1 x) * waveKernel κ n x =
      c * ∫ x : SpacetimeN n, F.1 x * waveKernel κ n x
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans
      (integral_const_mul c _)
    exact mul_assoc _ _ _

lemma waveS_apply (κ : ℝ) (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    waveS κ n F = ∫ x : SpacetimeN n, F.1 x * waveKernel κ n x := rfl

lemma waveS_zero (κ : ℝ) (F : OffDiagSchwartzSubmodule 0) : waveS κ 0 F = F.1 0 := by
  rw [waveS_apply]
  have e : ∫ x : SpacetimeN 0, F.1 x * waveKernel κ 0 x = ∫ x : SpacetimeN 0, F.1 x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      show F.1 x * waveKernel κ 0 x = F.1 x
      rw [waveKernel_zero, mul_one])
  rw [e, ← Aperanton.Peristrophe.lebesgueTD_apply, Aperanton.Peristrophe.lebesgue_zero_apply]

lemma waveS_shift (κ : ℝ) (n : ℕ) (c : Spacetime4) (F : OffDiagSchwartzSubmodule n) :
    waveS κ n (offDiagShiftN n c F) = waveS κ n F := by
  rw [waveS_apply, waveS_apply]
  have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun y : SpacetimeN n ↦ F.1 y * waveKernel κ n y) (fun _ : Fin n ↦ c)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F.1 (x - fun _ : Fin n ↦ c) * waveKernel κ n x =
    F.1 (x - fun _ : Fin n ↦ c) * waveKernel κ n (x - fun _ : Fin n ↦ c)
  rw [waveKernel_sub_const]

lemma norm_waveS_le (κ : ℝ) (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    ‖waveS κ n F‖ ≤ (Nat.factorial n : ℝ) * ∫ x : SpacetimeN n, ‖F.1 x‖ := by
  rw [waveS_apply]
  calc ‖∫ x : SpacetimeN n, F.1 x * waveKernel κ n x‖
      ≤ ∫ x : SpacetimeN n, ‖F.1 x * waveKernel κ n x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN n, (Nat.factorial n : ℝ) * ‖F.1 x‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
          ((F.1.integrable (μ := volume)).norm.const_mul _)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        show ‖F.1 x * waveKernel κ n x‖ ≤ (Nat.factorial n : ℝ) * ‖F.1 x‖
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_waveKernel_le κ n x) (norm_nonneg _)
    _ = (Nat.factorial n : ℝ) * ∫ x : SpacetimeN n, ‖F.1 x‖ := integral_const_mul _ _

/-! ## The kernel on configurations whose times increase with the slot -/

lemma waveKernel_ordered (κ : ℝ) {n : ℕ} (hn : Even n) (x : SpacetimeN n)
    (hx : ∀ l l' : Fin n, l < l' → x l 0 < x l' 0) :
    waveKernel κ n x = ph (κ * ∑ l : Fin n, sg l * x l 1) := by
  have h1 : TimeOrdered (1 : Equiv.Perm (Fin n)) x := fun l l' hll ↦ hx l l' hll
  unfold waveKernel
  rw [ite_eq_left hn, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [ite_eq_left h1]
    rfl
  · intro σ _ hσ
    rw [ite_eq_right (fun h ↦ hσ (perm_eq_one_of_timeOrdered σ x hx h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The integral of one function against a phase in the space -/

/-- The integral of a test function against the phase `e^{i c v¹}`. -/
def cInt (c : ℝ) (f : SchwartzMap Spacetime4 ℂ) : ℂ :=
  ∫ v : Spacetime4, f v * ph (c * v 1)

/-- The time reflection does not move the first coordinate of the space. -/
lemma cInt_reflFn (c : ℝ) (f : SchwartzMap Spacetime4 ℂ) : cInt c (reflFn f) = cInt c f := by
  unfold cInt
  have h := integral_timeRefl (fun v : Spacetime4 ↦ f v * ph (c * v 1))
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f (timeReflEquiv4 v) * ph (c * v 1) =
    f (timeReflEquiv4 v) * ph (c * (timeReflEquiv4 v) 1)
  have e1 : (timeReflEquiv4 v) 1 = v 1 := by simp [timeRefl_apply]
  rw [e1]

/-- A translation of the time does not change the integral. -/
lemma cInt_shiftFn (c t : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    cInt c (shiftFn t f) = cInt c f := by
  unfold cInt
  have h := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun w : Spacetime4 ↦ f w * ph (c * w 1)) (timeVec t)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f (v - timeVec t) * ph (c * v 1) = f (v - timeVec t) * ph (c * (v - timeVec t) 1)
  have e1 : (v - timeVec t) 1 = v 1 := by simp [timeVec]
  rw [e1]

/-- A translation of the space turns the integral by a phase. -/
lemma cInt_transFn (c : ℝ) (s : Fin 3 → ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    cInt c (transFn (spaceVec s) f) = ph (c * s 0) * cInt c f := by
  unfold cInt
  have h := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun w : Spacetime4 ↦ f w * ph (c * (w 1 + s 0))) (spaceVec s)
  have e1 : ∫ v : Spacetime4, transFn (spaceVec s) f v * ph (c * v 1) =
      ∫ w : Spacetime4, f w * ph (c * (w 1 + s 0)) := by
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show f (v - spaceVec s) * ph (c * v 1) =
      f (v - spaceVec s) * ph (c * ((v - spaceVec s) 1 + s 0))
    have hs1 : spaceVec s 1 = s 0 := rfl
    have e0 : (v - spaceVec s) 1 + s 0 = v 1 := by
      show v 1 - spaceVec s 1 + s 0 = v 1
      rw [hs1]
      ring
    rw [e0]
  rw [e1]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)).trans
    (integral_const_mul _ _)
  show f w * ph (c * (w 1 + s 0)) = ph (c * s 0) * (f w * ph (c * w 1))
  rw [mul_add, ph_add]
  ring

/-- For a real function the integral at `−c` is the conjugate of the integral at `c`. -/
lemma cInt_neg_conj {f : SchwartzMap Spacetime4 ℂ} (hf : ∀ v : Spacetime4, (f v).im = 0)
    (c : ℝ) : cInt (-c) f = (starRingEnd ℂ) (cInt c f) := by
  unfold cInt
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f v * ph (-c * v 1) = (starRingEnd ℂ) (f v * ph (c * v 1))
  rw [map_mul, Complex.conj_eq_iff_im.mpr (hf v), ← ph_neg, neg_mul]

/-! ## The chain functional, and W2 -/

/-- The product over a chain of the integrals against the alternating phases
`e^{i ρ (−1)^j κ v¹}`. -/
def gWave (κ ρ : ℝ) {r : ℕ} (f : Fin r → SchwartzMap Spacetime4 ℂ) : ℂ :=
  ∏ i : Fin r, cInt (ρ * sg i * κ) (f i)

lemma gWave_neg_conj (κ ρ : ℝ) {r : ℕ} {f : Fin r → SchwartzMap Spacetime4 ℂ}
    (hf : ∀ (k : Fin r) (v : Spacetime4), (f k v).im = 0) :
    gWave κ (-ρ) f = (starRingEnd ℂ) (gWave κ ρ f) := by
  unfold gWave
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have e : -ρ * sg i * κ = -(ρ * sg i * κ) := by ring
  rw [e]
  exact cInt_neg_conj (hf i) _

/-- **W2: THE VALUE OF THE FAMILY ON THE REFLECTED PRODUCT OF TWO CHAINS.** -/
theorem waveS_pair (κ : ℝ) (C₁ C₂ : SlabOrderedChain4D) :
    waveS κ (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
      if Even (C₁.r + C₂.r) then gWave κ (-sg C₁.r) C₁.f * gWave κ (sg C₁.r) C₂.f else 0 := by
  rw [waveS_apply]
  by_cases hn : Even (C₁.r + C₂.r)
  · rw [ite_eq_left hn]
    have hpt : ∀ x : SpacetimeN (C₁.r + C₂.r),
        (timeOrderedOSPairOffDiag C₁ C₂).1 x * waveKernel κ (C₁.r + C₂.r) x =
          ∏ k : Fin (C₁.r + C₂.r),
            (osPairFactors C₁ C₂ k (x k) * ph (sg k * κ * x k 1)) := by
      intro x
      rw [Finset.prod_mul_distrib, ← timeOrderedOSPairOffDiag_apply C₁ C₂ x]
      by_cases hx : (timeOrderedOSPairOffDiag C₁ C₂).1 x = 0
      · rw [hx, zero_mul, zero_mul]
      · have hord := pair_support_ordered C₁ C₂ x hx
        rw [waveKernel_ordered κ hn x hord, Finset.mul_sum, ph_sum]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have e : κ * (sg k * x k 1) = sg k * κ * x k 1 := by ring
        rw [e]
    have h1 : ∫ x : SpacetimeN (C₁.r + C₂.r),
        (timeOrderedOSPairOffDiag C₁ C₂).1 x * waveKernel κ (C₁.r + C₂.r) x =
        ∫ x : SpacetimeN (C₁.r + C₂.r), ∏ k : Fin (C₁.r + C₂.r),
          (osPairFactors C₁ C₂ k (x k) * ph (sg k * κ * x k 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    have h2 := integral_fintype_prod_volume_eq_prod (ι := Fin (C₁.r + C₂.r))
      (E := fun _ ↦ Spacetime4) (𝕜 := ℂ)
      (fun (k : Fin (C₁.r + C₂.r)) (v : Spacetime4) ↦
        osPairFactors C₁ C₂ k v * ph (sg k * κ * v 1))
    have hleft : ∏ i : Fin C₁.r,
        cInt (sg ((Fin.castAdd C₂.r i : Fin (C₁.r + C₂.r)) : ℕ) * κ)
          (osPairFactors C₁ C₂ (Fin.castAdd C₂.r i)) = gWave κ (-sg C₁.r) C₁.f := by
      unfold gWave
      refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
        (Equiv.prod_comp Fin.revPerm
          (fun i' : Fin C₁.r ↦ cInt (-sg C₁.r * sg i' * κ) (C₁.f i')))
      rw [osPairFactors_left, cInt_reflFn]
      show cInt (sg (i : ℕ) * κ) (C₁.f (Fin.rev i)) =
        cInt (-sg C₁.r * sg ((Fin.rev i : Fin C₁.r) : ℕ) * κ) (C₁.f (Fin.rev i))
      have e : sg (i : ℕ) * κ = -sg C₁.r * sg ((Fin.rev i : Fin C₁.r) : ℕ) * κ := by
        have h := sg_rev i
        have h' : sg (i : ℕ) = -(sg C₁.r * sg ((Fin.rev i : Fin C₁.r) : ℕ)) := by linarith
        rw [h']
        ring
      rw [e]
    have hright : ∏ j : Fin C₂.r,
        cInt (sg ((Fin.natAdd C₁.r j : Fin (C₁.r + C₂.r)) : ℕ) * κ)
          (osPairFactors C₁ C₂ (Fin.natAdd C₁.r j)) = gWave κ (sg C₁.r) C₂.f := by
      unfold gWave
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [osPairFactors_right]
      show cInt (sg (C₁.r + (j : ℕ)) * κ) (C₂.f j) = cInt (sg C₁.r * sg j * κ) (C₂.f j)
      rw [sg_add]
    refine h1.trans (h2.trans ?_)
    rw [Fin.prod_univ_add]
    show (∏ i : Fin C₁.r,
        cInt (sg ((Fin.castAdd C₂.r i : Fin (C₁.r + C₂.r)) : ℕ) * κ)
          (osPairFactors C₁ C₂ (Fin.castAdd C₂.r i))) *
      (∏ j : Fin C₂.r,
        cInt (sg ((Fin.natAdd C₁.r j : Fin (C₁.r + C₂.r)) : ℕ) * κ)
          (osPairFactors C₁ C₂ (Fin.natAdd C₁.r j))) = _
    rw [hleft, hright]
  · rw [ite_eq_right hn]
    have h0 : ∀ x : SpacetimeN (C₁.r + C₂.r),
        (timeOrderedOSPairOffDiag C₁ C₂).1 x * waveKernel κ (C₁.r + C₂.r) x = 0 := by
      intro x
      have hk : waveKernel κ (C₁.r + C₂.r) x = 0 := by
        unfold waveKernel
        rw [ite_eq_right hn]
      rw [hk, mul_zero]
    exact (integral_congr_ae (Filter.Eventually.of_forall h0)).trans (integral_zero _ _)

/-- The value of a chain for the sign with a phase in the space. -/
def waveA (κ : ℝ) (C : SlabOrderedChain4D) : ℂ := gWave κ (sg C.r) C.f

/-- **W2 IN HERMITIAN FORM**: `conj(a_{C₁}) a_{C₂}` at an even total order, `0` at an odd one. -/
theorem waveS_pair_herm (κ : ℝ) (C₁ C₂ : SlabOrderedChain4D) :
    waveS κ (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
      if Even (C₁.r + C₂.r) then (starRingEnd ℂ) (waveA κ C₁) * waveA κ C₂ else 0 := by
  rw [waveS_pair]
  by_cases hn : Even (C₁.r + C₂.r)
  · have hsg : sg C₁.r = sg C₂.r := by
      have h1 : sg C₁.r * sg C₂.r = 1 := by
        rw [← sg_add]
        exact sg_even hn
      have h2 := sg_mul_self C₂.r
      calc sg C₁.r = sg C₁.r * (sg C₂.r * sg C₂.r) := by rw [h2, mul_one]
        _ = sg C₂.r := by rw [← mul_assoc, h1, one_mul]
    rw [ite_eq_left hn, ite_eq_left hn,
      gWave_neg_conj κ (sg C₁.r) (fun k v ↦ C₁.hReal k v)]
    unfold waveA
    rw [hsg]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-! ## W1. The positivity and the four properties -/

/-- **A FAMILY WHOSE VALUE ON THE REFLECTED PRODUCT IS `conj(a_{C₁}) a_{C₂}` AT AN EVEN TOTAL ORDER
AND `0` AT AN ODD ONE IS POSITIVE**: the double sum is the sum of two squared norms. -/
theorem herm_pos {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {a : SlabOrderedChain4D → ℂ}
    (hpair : ∀ C₁ C₂ : SlabOrderedChain4D,
      S (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
        if Even (C₁.r + C₂.r) then (starRingEnd ℂ) (a C₁) * a C₂ else 0)
    {M : ℕ} (C : Fin M → SlabOrderedChain4D) (α : Fin M → ℂ) :
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re := by
  have hterm : ∀ p q : Fin M,
      star (α p) * α q * S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)) =
        (starRingEnd ℂ) (if Even (C p).r then α p * a (C p) else 0) *
            (if Even (C q).r then α q * a (C q) else 0) +
          (starRingEnd ℂ) (if Even (C p).r then 0 else α p * a (C p)) *
            (if Even (C q).r then 0 else α q * a (C q)) := by
    intro p q
    rw [hpair]
    have hstar : star (α p) = (starRingEnd ℂ) (α p) := rfl
    rw [hstar]
    by_cases hp : Even (C p).r
    · by_cases hq : Even (C q).r
      · have hpq : Even ((C p).r + (C q).r) := hp.add hq
        rw [ite_eq_left hpq, ite_eq_left hp, ite_eq_left hq, ite_eq_left hp, ite_eq_left hq,
          map_mul, map_zero]
        ring
      · have hpq : ¬ Even ((C p).r + (C q).r) := fun h ↦ hq ((Nat.even_add.mp h).mp hp)
        rw [ite_eq_right hpq, ite_eq_left hp, ite_eq_right hq, ite_eq_left hp, ite_eq_right hq,
          map_mul, map_zero]
        ring
    · by_cases hq : Even (C q).r
      · have hpq : ¬ Even ((C p).r + (C q).r) := fun h ↦ hp ((Nat.even_add.mp h).mpr hq)
        rw [ite_eq_right hpq, ite_eq_right hp, ite_eq_left hq, ite_eq_right hp, ite_eq_left hq,
          map_mul, map_zero]
        ring
      · have hpq : Even ((C p).r + (C q).r) :=
          Nat.even_add.mpr ⟨fun h ↦ absurd h hp, fun h ↦ absurd h hq⟩
        rw [ite_eq_left hpq, ite_eq_right hp, ite_eq_right hq, ite_eq_right hp, ite_eq_right hq,
          map_mul, map_zero]
        ring
  have h1 : ∀ g : Fin M → ℂ, ((starRingEnd ℂ) (∑ p : Fin M, g p) * ∑ q : Fin M, g q) =
      ∑ p : Fin M, ∑ q : Fin M, (starRingEnd ℂ) (g p) * g q := fun g ↦ by
    rw [map_sum, Finset.sum_mul_sum]
  have h2 : ∀ z : ℂ, Complex.normSq z = ((starRingEnd ℂ) z * z).re := fun z ↦ by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have key : ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re =
      Complex.normSq (∑ p : Fin M, (if Even (C p).r then α p * a (C p) else 0)) +
        Complex.normSq (∑ p : Fin M, (if Even (C p).r then 0 else α p * a (C p))) := by
    rw [h2, h2, h1, h1, ← Complex.add_re, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hterm p q]
  rw [key]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- **W1: THE SIGN WITH A PHASE IN THE SPACE HAS THE FOUR PROPERTIES OF SECTION 29.** -/
theorem wave_osHyp (κ : ℝ) : OffDiagOSHyp (waveS κ) := by
  refine ⟨waveS_zero κ, waveS_shift κ, ?_, ?_⟩
  · intro n δ hδ
    exact ⟨(Nat.factorial n : ℝ), Nat.cast_nonneg _, fun F _ ↦ norm_waveS_le κ n F⟩
  · intro M C α
    exact herm_pos (waveS_pair_herm κ) C α

/-! ## W3. No time evolution -/

theorem wave_pairVal (κ : ℝ) (P Q : PChain) :
    pairVal (waveS κ) P Q =
      if Even (P.r + Q.r) then (starRingEnd ℂ) (waveA κ P.toChain) * waveA κ Q.toChain
      else 0 :=
  waveS_pair_herm κ P.toChain Q.toChain

lemma waveA_shiftT (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    waveA κ (shiftT t P).toChain = waveA κ P.toChain := by
  rw [shiftT_of_nonneg ht P]
  show (∏ i : Fin P.r, cInt (sg P.r * sg i * κ) (shiftFn t (P.f i))) =
    ∏ i : Fin P.r, cInt (sg P.r * sg i * κ) (P.f i)
  exact Finset.prod_congr rfl fun i _ ↦ cInt_shiftFn _ t (P.f i)

theorem wave_kern_shiftT (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (P Q : PChain) :
    kern (waveS κ) P (shiftT t Q) = kern (waveS κ) P Q := by
  have h1 : pairVal (waveS κ) P (shiftT t Q) = pairVal (waveS κ) P Q := by
    rw [wave_pairVal, wave_pairVal, waveA_shiftT κ ht Q, shiftT_r ht Q]
  have h2 : pairVal (waveS κ) (shiftT t Q) P = pairVal (waveS κ) Q P := by
    rw [wave_pairVal, wave_pairVal, waveA_shiftT κ ht Q, shiftT_r ht Q]
  unfold kern
  rw [h1, h2]

/-- A map of the generators that keeps the kernel in its second argument keeps the form in its
second argument. -/
theorem form_mapDomain_right_of_kern (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (τ : PChain → PChain) (hk : ∀ P Q : PChain, kern S P (τ Q) = kern S P Q)
    (y x : PChain →₀ ℝ) : form S y (Finsupp.mapDomain τ x) = form S y x := by
  rw [form_mapDomain_right, form_apply]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [hk P Q]

/-- **W3, FOR EVERY FAMILY**: if the shift of the second generator by the time `t` keeps the
kernel, the transfer operator at `t` is the identity. -/
theorem semigroup_eq_self_of_kern {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) {t : ℝ} (ht : 0 ≤ t)
    (hk : ∀ P Q : PChain, kern S P (shiftT t Q) = kern S P Q)
    (ψ : OSHilbert (osDataOfOffDiag hS)) :
    osSemigroup (osDataOfOffDiag hS) t ψ = ψ := by
  have hfix : ∀ x : PChain →₀ ℝ,
      osSemigroup (osDataOfOffDiag hS) t (osEmbed (osDataOfOffDiag hS) x) =
        osEmbed (osDataOfOffDiag hS) x := by
    intro x
    rw [osSemigroup_embed (osDataOfOffDiag hS) ht x]
    have hn : ‖osEmbed (osDataOfOffDiag hS) (shiftLin t x - x)‖ ^ 2 = 0 := by
      rw [osEmbed_norm_sq]
      show form S (shiftLin t x - x) (shiftLin t x - x) = 0
      have h1 : form S (shiftLin t x) (shiftLin t x) = form S (shiftLin t x) x :=
        form_mapDomain_right_of_kern S (shiftT t) hk (shiftLin t x) x
      have h2 : form S x (shiftLin t x) = form S x x :=
        form_mapDomain_right_of_kern S (shiftT t) hk x x
      simp only [map_sub, LinearMap.sub_apply]
      linarith
    have hz : osEmbed (osDataOfOffDiag hS) (shiftLin t x - x) = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  refine UniformSpace.Completion.induction_on ψ
    (isClosed_eq (osSemigroup (osDataOfOffDiag hS) t).continuous continuous_id) (fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hfix x

/-- **W3: THE SIGN WITH A PHASE IN THE SPACE HAS NO TIME EVOLUTION.** -/
theorem wave_semigroup_eq_self (κ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ψ : OSHilbert (osDataOfOffDiag (wave_osHyp κ))) :
    osSemigroup (osDataOfOffDiag (wave_osHyp κ)) t ψ = ψ :=
  semigroup_eq_self_of_kern (wave_osHyp κ) ht (fun P Q ↦ wave_kern_shiftT κ ht P Q) ψ

theorem wave_realTime_eq_one (κ : ℝ) (t : ℝ) :
    osRealTime (osDataOfOffDiag (wave_osHyp κ)) t = 1 :=
  os_realTime_eq_one_of_semigroup_fixed (osDataOfOffDiag (wave_osHyp κ))
    (fun {s} hs ψ ↦ wave_semigroup_eq_self κ hs ψ) t

/-! ## W4. A translation of the space carries a vector to its negative -/

lemma sg_one : sg 1 = -1 := by
  show (-1 : ℝ) ^ 1 = -1
  norm_num

lemma waveA_witnessP (κ : ℝ) : waveA κ witnessP.toChain = cInt (-κ) witnessF := by
  show (∏ i : Fin 1, cInt (sg 1 * sg i * κ) witnessF) = _
  rw [Fin.prod_univ_one]
  show cInt (sg 1 * sg 0 * κ) witnessF = _
  have e : sg 1 * sg 0 * κ = -κ := by
    rw [sg_zero, sg_one]
    ring
  rw [e]

lemma waveA_strans_witnessP (κ : ℝ) (s : Fin 3 → ℝ) :
    waveA κ (witnessP.strans s).toChain = ph (-(κ * s 0)) * cInt (-κ) witnessF := by
  show (∏ i : Fin 1, cInt (sg 1 * sg i * κ) (transFn (spaceVec s) witnessF)) = _
  rw [Fin.prod_univ_one]
  show cInt (sg 1 * sg 0 * κ) (transFn (spaceVec s) witnessF) = _
  have e : sg 1 * sg 0 * κ = -κ := by
    rw [sg_zero, sg_one]
    ring
  rw [e, cInt_transFn, neg_mul]

/-- The Fourier coefficient of the witness at the wave number `1` is not zero: its real part is
the integral of a non-negative bump against a cosine that is positive on its support. -/
lemma cInt_witnessF_re_pos : 0 < (cInt (-1) witnessF).re := by
  unfold cInt
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hcont : Continuous (fun v : Spacetime4 ↦ witnessF v * ph (-1 * v 1)) :=
    witnessF.continuous.mul (continuous_ph.comp (continuous_const.mul (continuous_apply 1)))
  have hsupp0 : HasCompactSupport (fun v : Spacetime4 ↦ witnessF v) :=
    cubeBump4DRaw_hasCompactSupport (1 / 2) hw witnessCentre
  have hsupp : HasCompactSupport (fun v : Spacetime4 ↦ witnessF v * ph (-1 * v 1)) :=
    hsupp0.mul_right
  have hint : Integrable (fun v : Spacetime4 ↦ witnessF v * ph (-1 * v 1)) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hpt : ∀ v : Spacetime4,
      (witnessF v * ph (-1 * v 1)).re = (witnessF v).re * Real.cos (v 1) := fun v ↦ by
    have him : (witnessF v).im = 0 :=
      cubeBump4D_im_eq_zero (1 / 2) (by norm_num) witnessCentre v
    have e : -1 * v 1 = -(v 1) := by ring
    rw [Complex.mul_re, him, zero_mul, sub_zero, ph_re, e, Real.cos_neg]
  have hre : (∫ v : Spacetime4, witnessF v * ph (-1 * v 1)).re =
      ∫ v : Spacetime4, (witnessF v).re * Real.cos (v 1) := by
    have h := (Complex.reCLM.integral_comp_comm hint).symm
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hpt v))
  rw [hre]
  have hc1 : witnessCentre 1 = 0 := by simp [witnessCentre]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := witnessCentre) ?_ ?_ ?_ ?_
  · exact (Complex.continuous_re.comp witnessF.continuous).mul
      (Real.continuous_cos.comp (continuous_apply 1))
  · exact (Complex.reCLM.integrable_comp hint).congr
      (Filter.Eventually.of_forall fun v ↦ hpt v)
  · intro v
    show 0 ≤ (witnessF v).re * Real.cos (v 1)
    by_cases hv : witnessF v = 0
    · rw [hv, Complex.zero_re, zero_mul]
    · have h1 := abs_lt.mp (witnessF_coord hv 1)
      rw [hc1, sub_zero] at h1
      have hpi := Real.pi_gt_three
      have hcos : 0 < Real.cos (v 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1], by linarith [h1.2]⟩
      exact mul_nonneg (cubeBump4D_re_nonneg (1 / 2) hw witnessCentre v) hcos.le
  · show (witnessF witnessCentre).re * Real.cos (witnessCentre 1) ≠ 0
    rw [hc1, Real.cos_zero, mul_one]
    exact (cubeBump4D_re_center_pos (1 / 2) hw witnessCentre).ne'

lemma cInt_witnessF_ne_zero : cInt (-1) witnessF ≠ 0 := by
  intro h
  have hp := cInt_witnessF_re_pos
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- The vector of the space `(π, 0, 0)`. -/
def sPi : Fin 3 → ℝ := fun k ↦ if k = 0 then Real.pi else 0

lemma sPi_zero : sPi 0 = Real.pi := by
  unfold sPi
  rw [ite_eq_left rfl]

/-- The kernel of the witness generator with itself: the squared modulus of its coefficient. -/
lemma wave_kern_witness :
    kern (waveS 1) witnessP witnessP = Complex.normSq (cInt (-1) witnessF) := by
  have h2 : Even (witnessP.r + witnessP.r) := ⟨1, rfl⟩
  have hp : pairVal (waveS 1) witnessP witnessP =
      (starRingEnd ℂ) (cInt (-1) witnessF) * cInt (-1) witnessF := by
    rw [wave_pairVal, ite_eq_left h2, waveA_witnessP]
  unfold kern
  rw [hp, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  ring

/-- The kernel of the witness generator with its translate by `(π, 0, 0)`: minus the squared
modulus. -/
lemma wave_kern_witness_strans :
    kern (waveS 1) witnessP (witnessP.strans sPi) = -Complex.normSq (cInt (-1) witnessF) := by
  have h2 : Even (witnessP.r + (witnessP.strans sPi).r) := ⟨1, rfl⟩
  have h2' : Even ((witnessP.strans sPi).r + witnessP.r) := ⟨1, rfl⟩
  have hphase : ph (-((1 : ℝ) * sPi 0)) = -1 := by
    rw [sPi_zero, one_mul]
    exact ph_neg_pi
  have hp1 : pairVal (waveS 1) witnessP (witnessP.strans sPi) =
      -((starRingEnd ℂ) (cInt (-1) witnessF) * cInt (-1) witnessF) := by
    rw [wave_pairVal, ite_eq_left h2, waveA_witnessP, waveA_strans_witnessP, hphase]
    ring
  have hp2 : pairVal (waveS 1) (witnessP.strans sPi) witnessP =
      -((starRingEnd ℂ) (cInt (-1) witnessF) * cInt (-1) witnessF) := by
    rw [wave_pairVal, ite_eq_left h2', waveA_witnessP, waveA_strans_witnessP, hphase, map_mul,
      map_neg, map_one]
    ring
  unfold kern
  rw [hp1, hp2, ← Complex.normSq_eq_conj_mul_self, Complex.neg_re, Complex.ofReal_re]
  ring

/-- The combination of the witness generator. -/
def xW : PChain →₀ ℝ := Finsupp.single witnessP 1

/-- **W4: AT `κ = 1` THE TRANSLATION OF THE SPACE BY `(π, 0, 0)` CARRIES THE VECTOR OF THE WITNESS
GENERATOR TO ITS NEGATIVE.** -/
theorem wave_spaceOp_neg :
    spaceOp (wave_osHyp 1) sPi (osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW) =
      -osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW := by
  rw [spaceOp_embed]
  have hx : stransLin sPi xW = Finsupp.single (witnessP.strans sPi) 1 := by
    unfold xW
    rw [stransLin_apply, Finsupp.mapDomain_single]
  have hn : ‖osEmbed (osDataOfOffDiag (wave_osHyp 1)) (stransLin sPi xW + xW)‖ ^ 2 = 0 := by
    rw [osEmbed_norm_sq]
    show form (waveS 1) (stransLin sPi xW + xW) (stransLin sPi xW + xW) = 0
    rw [hx]
    unfold xW
    simp only [map_add, LinearMap.add_apply, form_single]
    have k1 := kern_strans (wave_osHyp 1) sPi witnessP witnessP
    have k2 := kern_comm (waveS 1) (witnessP.strans sPi) witnessP
    have k3 := wave_kern_witness
    have k4 := wave_kern_witness_strans
    linarith
  have hz : osEmbed (osDataOfOffDiag (wave_osHyp 1)) (stransLin sPi xW + xW) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)
  rw [map_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The vector of the witness generator is not zero. -/
theorem wave_vector_ne_zero : osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW ≠ 0 := by
  intro h
  have hn := osEmbed_norm_sq (osDataOfOffDiag (wave_osHyp 1)) xW
  rw [h, norm_zero] at hn
  have hf : form (waveS 1) xW xW = Complex.normSq (cInt (-1) witnessF) := by
    unfold xW
    rw [form_single, wave_kern_witness]
    ring
  have hpos : 0 < Complex.normSq (cInt (-1) witnessF) :=
    Complex.normSq_pos.mpr cInt_witnessF_ne_zero
  have hn' : (0 : ℝ) ^ 2 = form (waveS 1) xW xW := hn
  rw [hf] at hn'
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  linarith

/-- **W4: THE TRANSLATIONS OF THE SPACE ARE NOT THE IDENTITY** on the sign with a phase in the
space: a vector that is not `0` is carried to its negative. -/
theorem wave_spaceOp_moves :
    ∃ ψ : OSHilbert (osDataOfOffDiag (wave_osHyp 1)), ψ ≠ 0 ∧
      spaceOp (wave_osHyp 1) sPi ψ = -ψ ∧ spaceOp (wave_osHyp 1) sPi ψ ≠ ψ := by
  refine ⟨osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW, wave_vector_ne_zero, wave_spaceOp_neg, ?_⟩
  rw [wave_spaceOp_neg]
  intro h
  have h2 : (2 : ℝ) • osEmbed (osDataOfOffDiag (wave_osHyp 1)) xW = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact wave_vector_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **THE CONTROL OF SECTION 39, AS ONE STATEMENT**: the sign with a phase in the space at `κ = 1`
has the four properties; its transfer operator is the identity at every time; and a translation of
its space carries a vector that is not `0` to its negative. -/
theorem wave_control :
    OffDiagOSHyp (waveS 1) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert (osDataOfOffDiag (wave_osHyp 1)),
      osSemigroup (osDataOfOffDiag (wave_osHyp 1)) t ψ = ψ) ∧
    ∃ ψ : OSHilbert (osDataOfOffDiag (wave_osHyp 1)), ψ ≠ 0 ∧
      spaceOp (wave_osHyp 1) sPi ψ = -ψ ∧ spaceOp (wave_osHyp 1) sPi ψ ≠ ψ :=
  ⟨wave_osHyp 1, fun {t} ht ψ ↦ wave_semigroup_eq_self 1 ht ψ, wave_spaceOp_moves⟩

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.waveS_pair
#print axioms Aperanton.OffDiagOSDatum.waveS_pair_herm
#print axioms Aperanton.OffDiagOSDatum.herm_pos
#print axioms Aperanton.OffDiagOSDatum.wave_osHyp
#print axioms Aperanton.OffDiagOSDatum.wave_kern_shiftT
#print axioms Aperanton.OffDiagOSDatum.semigroup_eq_self_of_kern
#print axioms Aperanton.OffDiagOSDatum.wave_semigroup_eq_self
#print axioms Aperanton.OffDiagOSDatum.wave_realTime_eq_one
#print axioms Aperanton.OffDiagOSDatum.cInt_witnessF_ne_zero
#print axioms Aperanton.OffDiagOSDatum.wave_kern_witness
#print axioms Aperanton.OffDiagOSDatum.wave_kern_witness_strans
#print axioms Aperanton.OffDiagOSDatum.wave_spaceOp_neg
#print axioms Aperanton.OffDiagOSDatum.wave_vector_ne_zero
#print axioms Aperanton.OffDiagOSDatum.wave_spaceOp_moves
#print axioms Aperanton.OffDiagOSDatum.wave_control
