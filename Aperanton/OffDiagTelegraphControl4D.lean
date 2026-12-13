/-
  Aperanton/OffDiagTelegraphControl4D.lean -- THE OTHER SIDE OF G2: A SIGN THAT FLIPS IN TIME, WITH
  THE FOUR PROPERTIES, THE CONTRACTION INEQUALITY, A GAP AND A VECTOR OUTSIDE THE LINE OF THE VACUUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 36
  (staked before this module, commit 54260be23a); predictions Y1 to Y4.

  The family.  One sign that depends on the time only, with the two-point function
  `e^{−Δ |t − s|}`.  Its kernel on `n` points is 0 for odd `n` and, for even `n`,
  `Σ_σ 1[the times increase along σ] · exp(Δ Σ_l (−1)^l x⁰_{σ l})`; `teleS Δ n F = ∫ F κ_n`.

  Y1.  `tele_osHyp`: the four properties of section 29, for `Δ ≥ 0`.
  Y2.  `teleS_pair`: on the reflected product of two chains the value is `a(C₁) a(C₂)` for an even
       number of slots and 0 otherwise, with `a = gSig Δ ((−1)^{r})`.
  Y3.  `tele_contraction_eq`: `form x (τ_t x) − (form x 1)² = e^{−Δ t} (form x x − (form x 1)²)`;
       `tele_hasMassGap`: for `Δ > 0`, `OSHasMassGap` with the gap `Δ`, through G2 of section 35.
  Y4.  `tele_excited`: a vector orthogonal to the vacuum and not 0.
  `tele_control` holds Y1, Y3 and Y4 together.

  WHAT THIS IS NOT.  The family depends on the time only: it is not invariant under `O(4)`, it is
  not a limit of the lattice, and it is not a field theory in four dimensions.  It is a control.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagCoinControl4D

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

noncomputable section

/-! ## The signs -/

/-- The sign `(−1)^i`. -/
def sg (i : ℕ) : ℝ := (-1) ^ i

lemma sg_zero : sg 0 = 1 := by
  show (-1 : ℝ) ^ 0 = 1
  exact pow_zero _

lemma sg_succ (i : ℕ) : sg (i + 1) = -sg i := by
  show (-1 : ℝ) ^ (i + 1) = -(-1 : ℝ) ^ i
  rw [pow_succ]
  ring

lemma sg_add (i j : ℕ) : sg (i + j) = sg i * sg j := by
  show (-1 : ℝ) ^ (i + j) = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j
  exact pow_add _ _ _

lemma sg_even {n : ℕ} (h : Even n) : sg n = 1 := by
  show (-1 : ℝ) ^ n = 1
  exact h.neg_one_pow

lemma sg_odd {n : ℕ} (h : ¬ Even n) : sg n = -1 := by
  show (-1 : ℝ) ^ n = -1
  exact (Nat.not_even_iff_odd.mp h).neg_one_pow

lemma sg_mul_self (i : ℕ) : sg i * sg i = 1 := by
  rw [← sg_add]
  exact sg_even ⟨i, rfl⟩

lemma sum_range_sg (r : ℕ) : ∑ i ∈ Finset.range r, sg i = if Even r then 0 else 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even r
    · have h1 : ¬ Even (r + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr h
      rw [ite_eq_left h, ite_eq_right h1, sg_even h, zero_add]
    · have h1 : Even (r + 1) := by
        rw [Nat.even_add_one]
        exact h
      rw [ite_eq_right h, ite_eq_left h1, sg_odd h]
      norm_num

lemma sum_fin_sg (r : ℕ) : ∑ i : Fin r, sg i = if Even r then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ sg i) r]
  exact sum_range_sg r

/-- For times that increase in pairs, the alternating sum over an even number of them is at most
0. -/
lemma alt_sum_range_le (t : ℕ → ℝ) (m : ℕ) (ht : ∀ k : ℕ, k < m → t (2 * k) ≤ t (2 * k + 1)) :
    ∑ l ∈ Finset.range (2 * m), sg l * t l ≤ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk))
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    have h2 := ht m (Nat.lt_succ_self m)
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, sg_succ, sg_even (even_two_mul m)]
    linarith

lemma alt_sum_fin_le {n : ℕ} (hn : Even n) (τ : Fin n → ℝ)
    (hτ : ∀ l l' : Fin n, l < l' → τ l < τ l') :
    ∑ l : Fin n, sg l * τ l ≤ 0 := by
  obtain ⟨m, rfl⟩ := hn
  let t : ℕ → ℝ := fun l ↦ if h : l < m + m then τ ⟨l, h⟩ else 0
  have e : ∑ l : Fin (m + m), sg l * τ l = ∑ l ∈ Finset.range (m + m), sg l * t l := by
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ sg l * t l) (m + m)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    show sg l * τ l = sg l * (if h : (l : ℕ) < m + m then τ ⟨l, h⟩ else 0)
    rw [dite_eq_left l.2]
  rw [e]
  have e2 : m + m = 2 * m := by ring
  rw [e2]
  refine alt_sum_range_le t m fun k hk ↦ ?_
  have h1 : 2 * k < m + m := by omega
  have h2 : 2 * k + 1 < m + m := by omega
  show (if h : 2 * k < m + m then τ ⟨2 * k, h⟩ else 0) ≤
    (if h : 2 * k + 1 < m + m then τ ⟨2 * k + 1, h⟩ else 0)
  rw [dite_eq_left h1, dite_eq_left h2]
  exact (hτ ⟨2 * k, h1⟩ ⟨2 * k + 1, h2⟩ (by
    show (2 * k : ℕ) < 2 * k + 1
    omega)).le

/-! ## The kernel -/

/-- The times of a configuration increase strictly along the order `σ`. -/
def TimeOrdered {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : SpacetimeN n) : Prop :=
  ∀ l l' : Fin n, l < l' → x (σ l) 0 < x (σ l') 0

lemma isOpen_timeOrdered {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsOpen {x : SpacetimeN n | TimeOrdered σ x} := by
  have h : {x : SpacetimeN n | TimeOrdered σ x} =
      ⋂ l : Fin n, ⋂ l' : Fin n, ⋂ (_ : l < l'),
        {x : SpacetimeN n | x (σ l) 0 < x (σ l') 0} := by
    ext x
    simp [TimeOrdered]
  rw [h]
  refine isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun l' ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt ((continuous_apply 0).comp (continuous_apply (σ l)))
    ((continuous_apply 0).comp (continuous_apply (σ l')))

/-- **THE KERNEL OF THE SIGN THAT FLIPS IN TIME**, on `n` points. -/
def teleKernel (Δ : ℝ) (n : ℕ) (x : SpacetimeN n) : ℝ :=
  if Even n then
    ∑ σ : Equiv.Perm (Fin n),
      (if TimeOrdered σ x then Real.exp (Δ * ∑ l : Fin n, sg l * x (σ l) 0) else 0)
  else 0

lemma measurable_teleKernel (Δ : ℝ) (n : ℕ) : Measurable (teleKernel Δ n) := by
  by_cases hn : Even n
  · have h : teleKernel Δ n = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (if TimeOrdered σ x then Real.exp (Δ * ∑ l : Fin n, sg l * x (σ l) 0) else 0) := by
      funext x
      unfold teleKernel
      rw [ite_eq_left hn]
    rw [h]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine Measurable.ite (isOpen_timeOrdered σ).measurableSet ?_ measurable_const
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun l _ ↦ measurable_const.mul ?_
    exact (measurable_pi_apply 0).comp (measurable_pi_apply (σ l))
  · have h : teleKernel Δ n = fun _ ↦ 0 := by
      funext x
      unfold teleKernel
      rw [ite_eq_right hn]
    rw [h]
    exact measurable_const

lemma teleKernel_nonneg (Δ : ℝ) (n : ℕ) (x : SpacetimeN n) : 0 ≤ teleKernel Δ n x := by
  unfold teleKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    refine Finset.sum_nonneg fun σ _ ↦ ?_
    by_cases h : TimeOrdered σ x
    · rw [ite_eq_left h]
      exact (Real.exp_pos _).le
    · rw [ite_eq_right h]
  · rw [ite_eq_right hn]

lemma teleKernel_le (Δ : ℝ) (hΔ : 0 ≤ Δ) (n : ℕ) (x : SpacetimeN n) :
    teleKernel Δ n x ≤ (Nat.factorial n : ℝ) := by
  unfold teleKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    calc ∑ σ : Equiv.Perm (Fin n),
          (if TimeOrdered σ x then Real.exp (Δ * ∑ l : Fin n, sg l * x (σ l) 0) else 0)
        ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          by_cases h : TimeOrdered σ x
          · rw [ite_eq_left h, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hΔ
              (alt_sum_fin_le hn (fun l ↦ x (σ l) 0) h)
          · rw [ite_eq_right h]
            exact zero_le_one
      _ = (Nat.factorial n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          simp
  · rw [ite_eq_right hn]
    exact Nat.cast_nonneg _

lemma teleKernel_zero (Δ : ℝ) (x : SpacetimeN 0) : teleKernel Δ 0 x = 1 := by
  have hord : ∀ σ : Equiv.Perm (Fin 0), TimeOrdered σ x := fun σ l ↦ l.elim0
  unfold teleKernel
  have h0 : Even 0 := ⟨0, rfl⟩
  rw [ite_eq_left h0]
  have hterm : ∀ σ : Equiv.Perm (Fin 0),
      (if TimeOrdered σ x then Real.exp (Δ * ∑ l : Fin 0, sg l * x (σ l) 0) else 0) = 1 := by
    intro σ
    rw [ite_eq_left (hord σ), Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  simp

lemma timeOrdered_sub_const {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : SpacetimeN n)
    (c : Spacetime4) : TimeOrdered σ (x - fun _ ↦ c) ↔ TimeOrdered σ x := by
  unfold TimeOrdered
  constructor
  · intro h l l' hll
    have h1 := h l l' hll
    simp only [Pi.sub_apply] at h1
    linarith
  · intro h l l' hll
    have h1 := h l l' hll
    simp only [Pi.sub_apply]
    linarith

lemma teleKernel_sub_const (Δ : ℝ) (n : ℕ) (x : SpacetimeN n) (c : Spacetime4) :
    teleKernel Δ n (x - fun _ ↦ c) = teleKernel Δ n x := by
  unfold teleKernel
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left hn]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : TimeOrdered σ x
    · rw [ite_eq_left h, ite_eq_left ((timeOrdered_sub_const σ x c).mpr h)]
      have e : ∑ l : Fin n, sg l * (x - fun _ : Fin n ↦ c : SpacetimeN n) (σ l) 0 =
          ∑ l : Fin n, sg l * x (σ l) 0 - c 0 * ∑ l : Fin n, sg l := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Pi.sub_apply]
        ring
      rw [e, sum_fin_sg, ite_eq_left hn, mul_zero, sub_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((timeOrdered_sub_const σ x c).mp h'))]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-! ## The family -/

lemma integrable_mul_teleKernel (Δ : ℝ) (hΔ : 0 ≤ Δ) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun x : SpacetimeN n ↦ F x * ((teleKernel Δ n x : ℝ) : ℂ)) volume := by
  have hmeas : Measurable (fun x : SpacetimeN n ↦ ((teleKernel Δ n x : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_teleKernel Δ n)
  have hbdd : ∀ x : SpacetimeN n,
      ‖((teleKernel Δ n x : ℝ) : ℂ)‖ ≤ (Nat.factorial n : ℝ) := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (teleKernel_nonneg Δ n x)]
    exact teleKernel_le Δ hΔ n x
  exact ((F.integrable (μ := volume)).bdd_mul hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **THE FAMILY OF THE SIGN THAT FLIPS IN TIME.** -/
def teleS (Δ : ℝ) (hΔ : 0 ≤ Δ) (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN n, F.1 x * ((teleKernel Δ n x : ℝ) : ℂ)
  map_add' F H := by
    show ∫ x : SpacetimeN n, (F.1 x + H.1 x) * ((teleKernel Δ n x : ℝ) : ℂ) =
      (∫ x : SpacetimeN n, F.1 x * ((teleKernel Δ n x : ℝ) : ℂ)) +
        ∫ x : SpacetimeN n, H.1 x * ((teleKernel Δ n x : ℝ) : ℂ)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans
      (integral_add (integrable_mul_teleKernel Δ hΔ n F.1)
        (integrable_mul_teleKernel Δ hΔ n H.1))
    exact add_mul _ _ _
  map_smul' c F := by
    show ∫ x : SpacetimeN n, (c * F.1 x) * ((teleKernel Δ n x : ℝ) : ℂ) =
      c * ∫ x : SpacetimeN n, F.1 x * ((teleKernel Δ n x : ℝ) : ℂ)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans
      (integral_const_mul c _)
    exact mul_assoc _ _ _

lemma teleS_apply (Δ : ℝ) (hΔ : 0 ≤ Δ) (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    teleS Δ hΔ n F = ∫ x : SpacetimeN n, F.1 x * ((teleKernel Δ n x : ℝ) : ℂ) := rfl

lemma teleS_zero (Δ : ℝ) (hΔ : 0 ≤ Δ) (F : OffDiagSchwartzSubmodule 0) :
    teleS Δ hΔ 0 F = F.1 0 := by
  rw [teleS_apply]
  have e : ∫ x : SpacetimeN 0, F.1 x * ((teleKernel Δ 0 x : ℝ) : ℂ) =
      ∫ x : SpacetimeN 0, F.1 x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      show F.1 x * ((teleKernel Δ 0 x : ℝ) : ℂ) = F.1 x
      rw [teleKernel_zero, Complex.ofReal_one, mul_one])
  rw [e, ← Aperanton.Peristrophe.lebesgueTD_apply, Aperanton.Peristrophe.lebesgue_zero_apply]

lemma teleS_shift (Δ : ℝ) (hΔ : 0 ≤ Δ) (n : ℕ) (c : Spacetime4)
    (F : OffDiagSchwartzSubmodule n) : teleS Δ hΔ n (offDiagShiftN n c F) = teleS Δ hΔ n F := by
  rw [teleS_apply, teleS_apply]
  have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun y : SpacetimeN n ↦ F.1 y * ((teleKernel Δ n y : ℝ) : ℂ)) (fun _ : Fin n ↦ c)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F.1 (x - fun _ : Fin n ↦ c) * ((teleKernel Δ n x : ℝ) : ℂ) =
    F.1 (x - fun _ : Fin n ↦ c) * ((teleKernel Δ n (x - fun _ : Fin n ↦ c) : ℝ) : ℂ)
  rw [teleKernel_sub_const]

lemma norm_teleS_le (Δ : ℝ) (hΔ : 0 ≤ Δ) (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    ‖teleS Δ hΔ n F‖ ≤ (Nat.factorial n : ℝ) * ∫ x : SpacetimeN n, ‖F.1 x‖ := by
  rw [teleS_apply]
  calc ‖∫ x : SpacetimeN n, F.1 x * ((teleKernel Δ n x : ℝ) : ℂ)‖
      ≤ ∫ x : SpacetimeN n, ‖F.1 x * ((teleKernel Δ n x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN n, (Nat.factorial n : ℝ) * ‖F.1 x‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg _)
          ((F.1.integrable (μ := volume)).norm.const_mul _)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        show ‖F.1 x * ((teleKernel Δ n x : ℝ) : ℂ)‖ ≤ (Nat.factorial n : ℝ) * ‖F.1 x‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (teleKernel_nonneg Δ n x), mul_comm]
        exact mul_le_mul_of_nonneg_right (teleKernel_le Δ hΔ n x) (norm_nonneg _)
    _ = (Nat.factorial n : ℝ) * ∫ x : SpacetimeN n, ‖F.1 x‖ := integral_const_mul _ _

/-! ## The kernel on configurations whose times increase with the slot -/

lemma perm_eq_one_of_timeOrdered {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : SpacetimeN n)
    (hx : ∀ l l' : Fin n, l < l' → x l 0 < x l' 0) (hσ : TimeOrdered σ x) : σ = 1 := by
  have hmono : StrictMono (σ : Fin n → Fin n) := by
    intro l l' hll
    by_contra hnot
    have hle : σ l' ≤ σ l := not_lt.mp hnot
    have h1 := hσ l l' hll
    rcases hle.lt_or_eq with hlt | heq
    · have h2 := hx (σ l') (σ l) hlt
      linarith
    · rw [heq] at h1
      exact lt_irrefl _ h1
  have hrange : Set.range (σ : Fin n → Fin n) = Set.range (id : Fin n → Fin n) := by
    rw [Set.range_id]
    exact σ.surjective.range_eq
  have h := (StrictMono.range_inj_of_wellFoundedLT hmono strictMono_id).mp hrange
  exact Equiv.ext fun l ↦ congrFun h l

lemma teleKernel_ordered (Δ : ℝ) {n : ℕ} (hn : Even n) (x : SpacetimeN n)
    (hx : ∀ l l' : Fin n, l < l' → x l 0 < x l' 0) :
    teleKernel Δ n x = Real.exp (Δ * ∑ l : Fin n, sg l * x l 0) := by
  have h1 : TimeOrdered (1 : Equiv.Perm (Fin n)) x := fun l l' hll ↦ hx l l' hll
  unfold teleKernel
  rw [ite_eq_left hn, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [ite_eq_left h1]
    rfl
  · intro σ _ hσ
    rw [ite_eq_right (fun h ↦ hσ (perm_eq_one_of_timeOrdered σ x hx h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pair_support_ordered (C₁ C₂ : SlabOrderedChain4D) (x : SpacetimeN (C₁.r + C₂.r))
    (hx : (timeOrderedOSPairOffDiag C₁ C₂).1 x ≠ 0) :
    ∀ l l' : Fin (C₁.r + C₂.r), l < l' → x l 0 < x l' 0 := by
  intro l l' hll
  rw [timeOrderedOSPairOffDiag_apply] at hx
  have hne : ∀ k : Fin (C₁.r + C₂.r), osPairFactors C₁ C₂ k (x k) ≠ 0 := fun k hk ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have h1 := (osPairFactors_slab C₁ C₂ l (x l) (hne l)).2
  have h2 := (osPairFactors_slab C₁ C₂ l' (x l') (hne l')).1
  have h3 := osPair_strict_order C₁ C₂ hll
  linarith

/-! ## Weighted integrals of one function -/

/-- The integral of a test function against the weight `e^{c v⁰}`. -/
def wInt (c : ℝ) (f : SchwartzMap Spacetime4 ℂ) : ℂ :=
  ∫ v : Spacetime4, f v * ((Real.exp (c * v 0) : ℝ) : ℂ)

lemma wInt_reflFn (c : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    wInt c (reflFn f) = wInt (-c) f := by
  unfold wInt
  have h := integral_timeRefl (fun v : Spacetime4 ↦ f v * ((Real.exp (-c * v 0) : ℝ) : ℂ))
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show f (timeReflEquiv4 v) * ((Real.exp (c * v 0) : ℝ) : ℂ) =
    f (timeReflEquiv4 v) * ((Real.exp (-c * (timeReflEquiv4 v) 0) : ℝ) : ℂ)
  have e0 : (timeReflEquiv4 v) 0 = -v 0 := by simp [timeRefl_apply]
  have e1 : -c * -v 0 = c * v 0 := by ring
  rw [e0, e1]

lemma wInt_shiftFn (c t : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    wInt c (shiftFn t f) = ((Real.exp (c * t) : ℝ) : ℂ) * wInt c f := by
  unfold wInt
  have h := integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
    (fun w : Spacetime4 ↦ f w * ((Real.exp (c * (w 0 + t)) : ℝ) : ℂ)) (timeVec t)
  have e1 : ∫ v : Spacetime4, shiftFn t f v * ((Real.exp (c * v 0) : ℝ) : ℂ) =
      ∫ w : Spacetime4, f w * ((Real.exp (c * (w 0 + t)) : ℝ) : ℂ) := by
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show f (v - timeVec t) * ((Real.exp (c * v 0) : ℝ) : ℂ) =
      f (v - timeVec t) * ((Real.exp (c * ((v - timeVec t) 0 + t)) : ℝ) : ℂ)
    have e0 : (v - timeVec t) 0 + t = v 0 := by simp [timeVec]
    rw [e0]
  rw [e1]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)).trans
    (integral_const_mul _ _)
  show f w * ((Real.exp (c * (w 0 + t)) : ℝ) : ℂ) =
    ((Real.exp (c * t) : ℝ) : ℂ) * (f w * ((Real.exp (c * w 0) : ℝ) : ℂ))
  rw [mul_add, Real.exp_add]
  push_cast
  ring

lemma wInt_im_eq_zero (c : ℝ) {f : SchwartzMap Spacetime4 ℂ}
    (hf : ∀ v : Spacetime4, (f v).im = 0) : (wInt c f).im = 0 := by
  unfold wInt
  by_cases hint : Integrable (fun v : Spacetime4 ↦ f v * ((Real.exp (c * v 0) : ℝ) : ℂ)) volume
  · have h := Complex.imCLM.integral_comp_comm hint
    have h2 : (∫ v : Spacetime4, f v * ((Real.exp (c * v 0) : ℝ) : ℂ)).im =
        ∫ v : Spacetime4, (f v * ((Real.exp (c * v 0) : ℝ) : ℂ)).im := h.symm
    rw [h2]
    have h3 : ∀ v : Spacetime4, (f v * ((Real.exp (c * v 0) : ℝ) : ℂ)).im = 0 := fun v ↦ by
      rw [Complex.mul_im, hf v, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
    simp only [h3, integral_zero]
  · rw [integral_undef hint]
    exact Complex.zero_im

lemma wInt_witnessF_re_pos (c : ℝ) : 0 < (wInt c witnessF).re := by
  unfold wInt
  have hw : (0 : ℝ) < 1 / 2 := by norm_num
  have hcont : Continuous (fun v : Spacetime4 ↦ witnessF v * ((Real.exp (c * v 0) : ℝ) : ℂ)) :=
    witnessF.continuous.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))))
  have hsupp0 : HasCompactSupport (fun v : Spacetime4 ↦ witnessF v) :=
    cubeBump4DRaw_hasCompactSupport (1 / 2) hw witnessCentre
  have hsupp : HasCompactSupport
      (fun v : Spacetime4 ↦ witnessF v * ((Real.exp (c * v 0) : ℝ) : ℂ)) :=
    hsupp0.mul_right
  have hint : Integrable
      (fun v : Spacetime4 ↦ witnessF v * ((Real.exp (c * v 0) : ℝ) : ℂ)) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hpt : ∀ v : Spacetime4, (witnessF v * ((Real.exp (c * v 0) : ℝ) : ℂ)).re =
      (witnessF v).re * Real.exp (c * v 0) := fun v ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre : (∫ v : Spacetime4, witnessF v * ((Real.exp (c * v 0) : ℝ) : ℂ)).re =
      ∫ v : Spacetime4, (witnessF v).re * Real.exp (c * v 0) := by
    have h := (Complex.reCLM.integral_comp_comm hint).symm
    exact h.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ hpt v))
  rw [hre]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := witnessCentre) ?_ ?_ ?_ ?_
  · exact (Complex.continuous_re.comp witnessF.continuous).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)))
  · exact (Complex.reCLM.integrable_comp hint).congr
      (Filter.Eventually.of_forall fun v ↦ hpt v)
  · intro v
    exact mul_nonneg (cubeBump4D_re_nonneg (1 / 2) hw witnessCentre v) (Real.exp_pos _).le
  · exact (mul_pos (cubeBump4D_re_center_pos (1 / 2) hw witnessCentre) (Real.exp_pos _)).ne'

/-! ## The chain functional, and Y2 -/

/-- The product over a chain of the weighted integrals with the alternating weights
`e^{ρ (−1)^i Δ v⁰}`. -/
def gSig (Δ ρ : ℝ) {r : ℕ} (f : Fin r → SchwartzMap Spacetime4 ℂ) : ℂ :=
  ∏ i : Fin r, wInt (ρ * sg i * Δ) (f i)

lemma gSig_im_eq_zero (Δ ρ : ℝ) {r : ℕ} {f : Fin r → SchwartzMap Spacetime4 ℂ}
    (hf : ∀ (k : Fin r) (v : Spacetime4), (f k v).im = 0) : (gSig Δ ρ f).im = 0 := by
  unfold gSig
  refine Finset.prod_induction (fun i : Fin r ↦ wInt (ρ * sg i * Δ) (f i))
    (fun z : ℂ ↦ z.im = 0) (fun a b ha hb ↦ ?_) Complex.one_im
    (fun i _ ↦ wInt_im_eq_zero _ (hf i))
  rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]

lemma sg_rev {r : ℕ} (i : Fin r) : -sg i = sg r * sg ((Fin.rev i : Fin r) : ℕ) := by
  have hv : ((Fin.rev i : Fin r) : ℕ) = r - ((i : ℕ) + 1) := rfl
  have hle : (i : ℕ) + 1 ≤ r := i.2
  have h1 : sg (r - ((i : ℕ) + 1)) * sg ((i : ℕ) + 1) = sg r := by
    rw [← sg_add, Nat.sub_add_cancel hle]
  have h2 := sg_mul_self ((i : ℕ) + 1)
  have h4 := sg_mul_self (r - ((i : ℕ) + 1))
  rw [hv, ← h1, sg_succ]
  have h5 : sg (r - ((i : ℕ) + 1)) * -sg (i : ℕ) * sg (r - ((i : ℕ) + 1)) =
      -sg (i : ℕ) * (sg (r - ((i : ℕ) + 1)) * sg (r - ((i : ℕ) + 1))) := by ring
  rw [h5, h4, mul_one]

/-- **Y2: THE VALUE OF THE FAMILY ON THE REFLECTED PRODUCT OF TWO CHAINS.** -/
theorem teleS_pair (Δ : ℝ) (hΔ : 0 ≤ Δ) (C₁ C₂ : SlabOrderedChain4D) :
    teleS Δ hΔ (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
      if Even (C₁.r + C₂.r) then gSig Δ (sg C₁.r) C₁.f * gSig Δ (sg C₁.r) C₂.f else 0 := by
  rw [teleS_apply]
  by_cases hn : Even (C₁.r + C₂.r)
  · rw [ite_eq_left hn]
    have hpt : ∀ x : SpacetimeN (C₁.r + C₂.r),
        (timeOrderedOSPairOffDiag C₁ C₂).1 x * ((teleKernel Δ (C₁.r + C₂.r) x : ℝ) : ℂ) =
          ∏ k : Fin (C₁.r + C₂.r),
            (osPairFactors C₁ C₂ k (x k) * ((Real.exp (sg k * Δ * x k 0) : ℝ) : ℂ)) := by
      intro x
      rw [Finset.prod_mul_distrib, ← timeOrderedOSPairOffDiag_apply C₁ C₂ x]
      by_cases hx : (timeOrderedOSPairOffDiag C₁ C₂).1 x = 0
      · rw [hx, zero_mul, zero_mul]
      · have hord := pair_support_ordered C₁ C₂ x hx
        rw [teleKernel_ordered Δ hn x hord, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have e : Δ * (sg k * x k 0) = sg k * Δ * x k 0 := by ring
        rw [e]
    have h1 : ∫ x : SpacetimeN (C₁.r + C₂.r),
        (timeOrderedOSPairOffDiag C₁ C₂).1 x * ((teleKernel Δ (C₁.r + C₂.r) x : ℝ) : ℂ) =
        ∫ x : SpacetimeN (C₁.r + C₂.r), ∏ k : Fin (C₁.r + C₂.r),
          (osPairFactors C₁ C₂ k (x k) * ((Real.exp (sg k * Δ * x k 0) : ℝ) : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    have h2 := integral_fintype_prod_volume_eq_prod (ι := Fin (C₁.r + C₂.r))
      (E := fun _ ↦ Spacetime4) (𝕜 := ℂ)
      (fun (k : Fin (C₁.r + C₂.r)) (v : Spacetime4) ↦
        osPairFactors C₁ C₂ k v * ((Real.exp (sg k * Δ * v 0) : ℝ) : ℂ))
    have hleft : ∏ i : Fin C₁.r,
        wInt (sg ((Fin.castAdd C₂.r i : Fin (C₁.r + C₂.r)) : ℕ) * Δ)
          (osPairFactors C₁ C₂ (Fin.castAdd C₂.r i)) = gSig Δ (sg C₁.r) C₁.f := by
      unfold gSig
      refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
        (Equiv.prod_comp Fin.revPerm
          (fun i' : Fin C₁.r ↦ wInt (sg C₁.r * sg i' * Δ) (C₁.f i')))
      rw [osPairFactors_left, wInt_reflFn]
      show wInt (-(sg (i : ℕ) * Δ)) (C₁.f (Fin.rev i)) =
        wInt (sg C₁.r * sg ((Fin.rev i : Fin C₁.r) : ℕ) * Δ) (C₁.f (Fin.rev i))
      have e : -(sg (i : ℕ) * Δ) = sg C₁.r * sg ((Fin.rev i : Fin C₁.r) : ℕ) * Δ := by
        rw [← sg_rev i]
        ring
      rw [e]
    have hright : ∏ j : Fin C₂.r,
        wInt (sg ((Fin.natAdd C₁.r j : Fin (C₁.r + C₂.r)) : ℕ) * Δ)
          (osPairFactors C₁ C₂ (Fin.natAdd C₁.r j)) = gSig Δ (sg C₁.r) C₂.f := by
      unfold gSig
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [osPairFactors_right]
      show wInt (sg (C₁.r + (j : ℕ)) * Δ) (C₂.f j) = wInt (sg C₁.r * sg j * Δ) (C₂.f j)
      rw [sg_add]
    refine h1.trans (h2.trans ?_)
    rw [Fin.prod_univ_add]
    show (∏ i : Fin C₁.r,
        wInt (sg ((Fin.castAdd C₂.r i : Fin (C₁.r + C₂.r)) : ℕ) * Δ)
          (osPairFactors C₁ C₂ (Fin.castAdd C₂.r i))) *
      (∏ j : Fin C₂.r,
        wInt (sg ((Fin.natAdd C₁.r j : Fin (C₁.r + C₂.r)) : ℕ) * Δ)
          (osPairFactors C₁ C₂ (Fin.natAdd C₁.r j))) = _
    rw [hleft, hright]
  · rw [ite_eq_right hn]
    have h0 : ∀ x : SpacetimeN (C₁.r + C₂.r),
        (timeOrderedOSPairOffDiag C₁ C₂).1 x * ((teleKernel Δ (C₁.r + C₂.r) x : ℝ) : ℂ) =
          0 := by
      intro x
      have hk : teleKernel Δ (C₁.r + C₂.r) x = 0 := by
        unfold teleKernel
        rw [ite_eq_right hn]
      rw [hk, Complex.ofReal_zero, mul_zero]
    exact (integral_congr_ae (Filter.Eventually.of_forall h0)).trans (integral_zero _ _)

/-- The real value of a chain for the sign that flips in time. -/
def teleA (Δ : ℝ) (C : SlabOrderedChain4D) : ℝ := (gSig Δ (sg C.r) C.f).re

lemma gSig_eq_ofReal (Δ : ℝ) (C : SlabOrderedChain4D) :
    gSig Δ (sg C.r) C.f = ((teleA Δ C : ℝ) : ℂ) := by
  have him : (gSig Δ (sg C.r) C.f).im = 0 :=
    gSig_im_eq_zero Δ (sg C.r) (fun k v ↦ C.hReal k v)
  exact Complex.ext (by simp [teleA]) (by simp [him])

/-- Y2 in real form: the value is `m_{r₁ + r₂} a(C₁) a(C₂)` with `m` the moments of a fair sign. -/
theorem teleS_pair_real (Δ : ℝ) (hΔ : 0 ≤ Δ) (C₁ C₂ : SlabOrderedChain4D) :
    teleS Δ hΔ (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
      ((ewR (C₁.r + C₂.r) * (teleA Δ C₁ * teleA Δ C₂) : ℝ) : ℂ) := by
  rw [teleS_pair]
  by_cases hn : Even (C₁.r + C₂.r)
  · have hsg : sg C₁.r = sg C₂.r := by
      have h1 : sg C₁.r * sg C₂.r = 1 := by
        rw [← sg_add]
        exact sg_even hn
      have h2 := sg_mul_self C₂.r
      calc sg C₁.r = sg C₁.r * (sg C₂.r * sg C₂.r) := by rw [h2, mul_one]
        _ = sg C₂.r := by rw [← mul_assoc, h1, one_mul]
    have e2 : gSig Δ (sg C₁.r) C₂.f = ((teleA Δ C₂ : ℝ) : ℂ) := by
      rw [hsg]
      exact gSig_eq_ofReal Δ C₂
    have hew : ewR (C₁.r + C₂.r) = 1 := by
      unfold ewR
      rw [ite_eq_left hn]
    rw [ite_eq_left hn, gSig_eq_ofReal Δ C₁, e2, hew]
    push_cast
    ring
  · have hew : ewR (C₁.r + C₂.r) = 0 := by
      unfold ewR
      rw [ite_eq_right hn]
    rw [ite_eq_right hn, hew]
    simp

/-! ## Families of rank two on a chain functional -/

section RankTwo

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {W u v : ℕ → ℝ}
  {A : SlabOrderedChain4D → ℝ}

/-- The functional of a weight `u` and a chain functional `A`. -/
def gA (u : ℕ → ℝ) (A : SlabOrderedChain4D → ℝ) (P : PChain) : ℝ := u P.r * A P.toChain

theorem rank2_kern
    (hpair : ∀ C₁ C₂ : SlabOrderedChain4D,
      S (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
        ((W (C₁.r + C₂.r) * (A C₁ * A C₂) : ℝ) : ℂ)) (P Q : PChain) :
    kern S P Q = W (P.r + Q.r) * (A P.toChain * A Q.toChain) := by
  have h1 : pairVal S P Q = ((W (P.r + Q.r) * (A P.toChain * A Q.toChain) : ℝ) : ℂ) :=
    hpair P.toChain Q.toChain
  have h2 : pairVal S Q P = ((W (Q.r + P.r) * (A Q.toChain * A P.toChain) : ℝ) : ℂ) :=
    hpair Q.toChain P.toChain
  unfold kern
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re, Nat.add_comm Q.r P.r]
  ring

theorem rank2_form
    (hpair : ∀ C₁ C₂ : SlabOrderedChain4D,
      S (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
        ((W (C₁.r + C₂.r) * (A C₁ * A C₂) : ℝ) : ℂ))
    (hW : ∀ m n : ℕ, W (m + n) = u m * u n + v m * v n) (x y : PChain →₀ ℝ) :
    form S x y =
      Finsupp.linearCombination ℝ (gA u A) x * Finsupp.linearCombination ℝ (gA u A) y +
        Finsupp.linearCombination ℝ (gA v A) x * Finsupp.linearCombination ℝ (gA v A) y := by
  rw [form_apply, linComb_mul, linComb_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [rank2_kern hpair P Q, hW]
  unfold gA
  ring

theorem rank2_pos
    (hpair : ∀ C₁ C₂ : SlabOrderedChain4D,
      S (C₁.r + C₂.r) (timeOrderedOSPairOffDiag C₁ C₂) =
        ((W (C₁.r + C₂.r) * (A C₁ * A C₂) : ℝ) : ℂ))
    (hW : ∀ m n : ℕ, W (m + n) = u m * u n + v m * v n)
    {M : ℕ} (C : Fin M → SlabOrderedChain4D) (α : Fin M → ℂ) :
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re := by
  have hval : ∀ p q : Fin M,
      S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)) =
        (((u (C p).r * A (C p)) * (u (C q).r * A (C q)) +
          (v (C p).r * A (C p)) * (v (C q).r * A (C q)) : ℝ) : ℂ) := fun p q ↦ by
    rw [hpair, hW]
    push_cast
    ring
  have hterm : ∀ p q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re =
        ((α p).re * (u (C p).r * A (C p))) * ((α q).re * (u (C q).r * A (C q))) +
        ((α p).im * (u (C p).r * A (C p))) * ((α q).im * (u (C q).r * A (C q))) +
        ((α p).re * (v (C p).r * A (C p))) * ((α q).re * (v (C q).r * A (C q))) +
        ((α p).im * (v (C p).r * A (C p))) * ((α q).im * (v (C q).r * A (C q))) := fun p q ↦ by
    rw [hval p q]
    have hstar : star (α p) = (starRingEnd ℂ) (α p) := rfl
    rw [hstar]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsq : ∀ g : Fin M → ℝ, (∑ p : Fin M, g p) ^ 2 = ∑ p : Fin M, ∑ q : Fin M, g p * g q :=
    fun g ↦ by rw [sq, Finset.sum_mul_sum]
  have key : ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q *
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re =
      (∑ p : Fin M, (α p).re * (u (C p).r * A (C p))) ^ 2 +
      (∑ p : Fin M, (α p).im * (u (C p).r * A (C p))) ^ 2 +
      (∑ p : Fin M, (α p).re * (v (C p).r * A (C p))) ^ 2 +
      (∑ p : Fin M, (α p).im * (v (C p).r * A (C p))) ^ 2 := by
    rw [hsq, hsq, hsq, hsq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ hterm p q
  rw [key]
  positivity

end RankTwo

lemma linComb_shiftLin_smul (g : PChain → ℝ) (c : ℝ) {t : ℝ}
    (hg : ∀ P : PChain, g (shiftT t P) = c * g P) (x : PChain →₀ ℝ) :
    Finsupp.linearCombination ℝ g (shiftLin t x) = c * Finsupp.linearCombination ℝ g x := by
  have hc : g ∘ shiftT t = fun P ↦ c * g P := funext hg
  rw [shiftLin_apply, Finsupp.linearCombination_mapDomain, hc, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-! ## Y1. The four properties -/

/-- **Y1: THE SIGN THAT FLIPS IN TIME HAS THE FOUR PROPERTIES OF SECTION 29.** -/
theorem tele_osHyp (Δ : ℝ) (hΔ : 0 ≤ Δ) : OffDiagOSHyp (teleS Δ hΔ) := by
  refine ⟨teleS_zero Δ hΔ, teleS_shift Δ hΔ, ?_, ?_⟩
  · intro n δ hδ
    exact ⟨(Nat.factorial n : ℝ), Nat.cast_nonneg _, fun F _ ↦ norm_teleS_le Δ hΔ n F⟩
  · intro M C α
    exact rank2_pos (teleS_pair_real Δ hΔ) ewR_add C α

theorem tele_form (Δ : ℝ) (hΔ : 0 ≤ Δ) (x y : PChain →₀ ℝ) :
    form (teleS Δ hΔ) x y =
      Finsupp.linearCombination ℝ (gA ewR (teleA Δ)) x *
          Finsupp.linearCombination ℝ (gA ewR (teleA Δ)) y +
        Finsupp.linearCombination ℝ (gA owR (teleA Δ)) x *
          Finsupp.linearCombination ℝ (gA owR (teleA Δ)) y :=
  rank2_form (teleS_pair_real Δ hΔ) ewR_add x y

/-! ## The action of the time translations -/

lemma gSig_shift (Δ ρ t : ℝ) {r : ℕ} (f : Fin r → SchwartzMap Spacetime4 ℂ) :
    gSig Δ ρ (fun k ↦ shiftFn t (f k)) =
      ((Real.exp (ρ * Δ * t * ∑ i : Fin r, sg i) : ℝ) : ℂ) * gSig Δ ρ f := by
  unfold gSig
  show ∏ i : Fin r, wInt (ρ * sg i * Δ) (shiftFn t (f i)) = _
  have h : ∀ i : Fin r, wInt (ρ * sg i * Δ) (shiftFn t (f i)) =
      ((Real.exp (ρ * sg i * Δ * t) : ℝ) : ℂ) * wInt (ρ * sg i * Δ) (f i) :=
    fun i ↦ wInt_shiftFn _ t (f i)
  have e : ∑ i : Fin r, ρ * sg i * Δ * t = ρ * Δ * t * ∑ i : Fin r, sg i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Finset.prod_congr rfl fun i _ ↦ h i, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
    ← Real.exp_sum, e]

lemma teleA_shiftT (Δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    teleA Δ (shiftT t P).toChain =
      (if Even P.r then 1 else Real.exp (-Δ * t)) * teleA Δ P.toChain := by
  rw [shiftT_of_nonneg ht P]
  show (gSig Δ (sg P.r) (fun k ↦ shiftFn t (P.f k))).re =
    (if Even P.r then 1 else Real.exp (-Δ * t)) * (gSig Δ (sg P.r) P.f).re
  rw [gSig_shift, sum_fin_sg, Complex.re_ofReal_mul]
  by_cases h : Even P.r
  · rw [ite_eq_left h, ite_eq_left h, mul_zero, Real.exp_zero]
  · rw [ite_eq_right h, ite_eq_right h, sg_odd h]
    have e : -1 * Δ * t * 1 = -Δ * t := by ring
    rw [e]

lemma gA_ewR_shiftT (Δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    gA ewR (teleA Δ) (shiftT t P) = gA ewR (teleA Δ) P := by
  unfold gA
  rw [shiftT_r ht P, teleA_shiftT Δ ht P]
  unfold ewR
  by_cases h : Even P.r <;> simp [h]

lemma gA_owR_shiftT (Δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    gA owR (teleA Δ) (shiftT t P) = Real.exp (-Δ * t) * gA owR (teleA Δ) P := by
  unfold gA
  rw [shiftT_r ht P, teleA_shiftT Δ ht P]
  unfold owR
  by_cases h : Even P.r <;> simp [h]

lemma teleA_vac (Δ : ℝ) : teleA Δ vac.toChain = 1 := by
  show (∏ i : Fin 0, wInt (sg 0 * sg i * Δ) (vac.f i)).re = 1
  rw [Fin.prod_univ_zero]
  exact Complex.one_re

lemma gA_ewR_vac (Δ : ℝ) : gA ewR (teleA Δ) vac = 1 := by
  show ewR 0 * teleA Δ vac.toChain = 1
  rw [teleA_vac, mul_one]
  unfold ewR
  simp

lemma gA_owR_vac (Δ : ℝ) : gA owR (teleA Δ) vac = 0 := by
  show owR 0 * teleA Δ vac.toChain = 0
  rw [teleA_vac, mul_one]
  unfold owR
  simp

/-! ## Y3. The contraction inequality, with equality, and the gap -/

lemma tele_variance_eq (Δ : ℝ) (hΔ : 0 ≤ Δ) (x : PChain →₀ ℝ) :
    form (teleS Δ hΔ) x x - (form (teleS Δ hΔ) x (Finsupp.single vac 1)) ^ 2 =
      (Finsupp.linearCombination ℝ (gA owR (teleA Δ)) x) ^ 2 := by
  have f2 := tele_form Δ hΔ x (Finsupp.single vac 1)
  have f3 := tele_form Δ hΔ x x
  have v1 : Finsupp.linearCombination ℝ (gA ewR (teleA Δ)) (Finsupp.single vac 1) = 1 := by
    rw [linComb_single_vac, gA_ewR_vac]
  have v2 : Finsupp.linearCombination ℝ (gA owR (teleA Δ)) (Finsupp.single vac 1) = 0 := by
    rw [linComb_single_vac, gA_owR_vac]
  rw [f2, f3, v1, v2]
  ring

/-- **Y3: THE CONTRACTION INEQUALITY HOLDS WITH EQUALITY.** -/
theorem tele_contraction_eq (Δ : ℝ) (hΔ : 0 ≤ Δ) (x : PChain →₀ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    form (teleS Δ hΔ) x (shiftLin t x) - (form (teleS Δ hΔ) x (Finsupp.single vac 1)) ^ 2 =
      Real.exp (-Δ * t) *
        (form (teleS Δ hΔ) x x - (form (teleS Δ hΔ) x (Finsupp.single vac 1)) ^ 2) := by
  have f1 := tele_form Δ hΔ x (shiftLin t x)
  have f2 := tele_form Δ hΔ x (Finsupp.single vac 1)
  have s1 := linComb_shiftLin (gA ewR (teleA Δ)) (fun P ↦ gA_ewR_shiftT Δ ht P) x
  have s2 := linComb_shiftLin_smul (gA owR (teleA Δ)) (Real.exp (-Δ * t))
    (fun P ↦ gA_owR_shiftT Δ ht P) x
  have v1 : Finsupp.linearCombination ℝ (gA ewR (teleA Δ)) (Finsupp.single vac 1) = 1 := by
    rw [linComb_single_vac, gA_ewR_vac]
  have v2 : Finsupp.linearCombination ℝ (gA owR (teleA Δ)) (Finsupp.single vac 1) = 0 := by
    rw [linComb_single_vac, gA_owR_vac]
  rw [tele_variance_eq, f1, f2, s1, s2, v1, v2]
  ring

/-- **Y3: THE SIGN THAT FLIPS IN TIME HAS THE GAP `Δ`**, through G2 of section 35 on the constant
sequence. -/
theorem tele_hasMassGap (Δ : ℝ) (hΔ : 0 < Δ) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) Δ := by
  refine offDiag_hasMassGap_of_contraction (tele_osHyp Δ hΔ.le)
    (Sk := fun _ ↦ teleS Δ hΔ.le) (fun n F ↦ tendsto_const_nhds) hΔ
    (fun x {t} ht ↦ Filter.Eventually.of_forall fun _ ↦ ?_)
  have h := tele_contraction_eq Δ hΔ.le x ht
  have hv := tele_variance_eq Δ hΔ.le x
  have hnn : 0 ≤ form (teleS Δ hΔ.le) x x -
      (form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2 := by
    rw [hv]
    exact sq_nonneg _
  show |form (teleS Δ hΔ.le) x (shiftLin t x) -
      (form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2| ≤
    (form (teleS Δ hΔ.le) x x - (form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2) *
      Real.exp (-Δ * t)
  rw [h, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), mul_comm]

/-! ## Y4. A vector outside the line of the vacuum -/

/-- The one-point generator of the witness of lane `ClaySpecEuclideanModel4D`. -/
def witnessP : PChain :=
  onePoint 3 three_pos' 1 one_pos witnessF
    (fun v ↦ cubeBump4D_im_eq_zero (1 / 2) (by norm_num) witnessCentre v) witnessF_bdd
    witnessF_pos

lemma teleA_witnessP (Δ : ℝ) : teleA Δ witnessP.toChain = (wInt (-Δ) witnessF).re := by
  show (∏ i : Fin 1, wInt (sg 1 * sg i * Δ) witnessF).re = _
  rw [Fin.prod_univ_one]
  show (wInt (sg 1 * sg 0 * Δ) witnessF).re = _
  have h1 : sg 1 = -1 := by
    show (-1 : ℝ) ^ 1 = -1
    norm_num
  have e : sg 1 * sg 0 * Δ = -Δ := by
    rw [sg_zero, h1]
    ring
  rw [e]

/-- **Y4: THE HILBERT SPACE OF THE SIGN THAT FLIPS IN TIME HAS A VECTOR OUTSIDE THE LINE OF THE
VACUUM.** -/
theorem tele_excited (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∃ ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ)),
      inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0 ∧ ψ ≠ 0 := by
  rw [offDiag_exists_excited_iff]
  refine ⟨Finsupp.single witnessP 1, ?_⟩
  have f2 := tele_form Δ hΔ (Finsupp.single vac 1) (Finsupp.single witnessP 1)
  have f3 := tele_form Δ hΔ (Finsupp.single witnessP 1) (Finsupp.single witnessP 1)
  have v1 : Finsupp.linearCombination ℝ (gA ewR (teleA Δ)) (Finsupp.single vac 1) = 1 := by
    rw [linComb_single_vac, gA_ewR_vac]
  have v2 : Finsupp.linearCombination ℝ (gA owR (teleA Δ)) (Finsupp.single vac 1) = 0 := by
    rw [linComb_single_vac, gA_owR_vac]
  have w2 : Finsupp.linearCombination ℝ (gA owR (teleA Δ)) (Finsupp.single witnessP 1) =
      (wInt (-Δ) witnessF).re := by
    rw [Finsupp.linearCombination_single, one_smul]
    show owR 1 * teleA Δ witnessP.toChain = _
    have ho : owR 1 = 1 := by
      unfold owR
      simp
    rw [ho, one_mul, teleA_witnessP]
  have hpos := wInt_witnessF_re_pos (-Δ)
  rw [f2, f3, v1, v2, w2]
  nlinarith [mul_pos hpos hpos]

/-! ## The control -/

/-- **THE YES SIDE OF G2: THE FOUR PROPERTIES, THE GAP `Δ` AND A VECTOR OUTSIDE THE LINE OF THE
VACUUM, FOR ONE FAMILY.** -/
theorem tele_control (Δ : ℝ) (hΔ : 0 < Δ) :
    OffDiagOSHyp (teleS Δ hΔ.le) ∧
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) Δ ∧
    ∃ ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ.le)),
      inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) ψ = 0 ∧ ψ ≠ 0 :=
  ⟨tele_osHyp Δ hΔ.le, tele_hasMassGap Δ hΔ, tele_excited Δ hΔ.le⟩

/-! ## The ring (page 36.4): on a rung that is periodic in time the rate needs a margin

For a transfer matrix with the eigenvalues `1` and `lam` on a ring of `N` steps and an observable
that exchanges the two levels, the connected correlation at the separation `t` is, by hand,
`(lam ^ t + lam ^ (N - t)) / (1 + lam ^ N)`.  The kernel checks the inequalities about that
expression, not the trace formula. -/

/-- **P1: THE RING'S CONNECTED CORRELATION EXCEEDS ITS OWN RATE** at every finite size and every
positive separation: the contraction inequality at the ring's own rate is false. -/
theorem ring_ratio_gt {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {N t : ℕ} (ht : 0 < t)
    (htN : t ≤ N) : lam ^ t < (lam ^ t + lam ^ (N - t)) / (1 + lam ^ N) := by
  have hden : 0 < 1 + lam ^ N := by positivity
  rw [lt_div_iff₀ hden]
  have hpow : lam ^ (t + N) < lam ^ (N - t) :=
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  have e : lam ^ t * (1 + lam ^ N) = lam ^ t + lam ^ (t + N) := by
    rw [pow_add]
    ring
  rw [e]
  linarith

/-- **P2: AT A RATE STRICTLY BELOW THE RING'S OWN, THE INEQUALITY HOLDS EVENTUALLY**, for each
separation. -/
theorem ring_ratio_eventually_le {lam mu : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hlm : lam < mu)
    {t : ℕ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, (lam ^ t + lam ^ (N - t)) / (1 + lam ^ N) ≤ mu ^ t := by
  have hgap : lam ^ t < mu ^ t := pow_lt_pow_left₀ hlm h0.le (Nat.pos_iff_ne_zero.mp ht)
  have htend : Tendsto (fun N : ℕ ↦ lam ^ (N - t)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_sub_atTop_nat t)
  have hev : ∀ᶠ N : ℕ in atTop, lam ^ (N - t) < mu ^ t - lam ^ t :=
    htend.eventually (gt_mem_nhds (sub_pos.mpr hgap))
  filter_upwards [hev] with N hN
  have hpN : 0 < lam ^ N := pow_pos h0 N
  have hden : 1 ≤ 1 + lam ^ N := by linarith
  have hnum : 0 ≤ lam ^ t + lam ^ (N - t) := by positivity
  calc (lam ^ t + lam ^ (N - t)) / (1 + lam ^ N)
      ≤ lam ^ t + lam ^ (N - t) := div_le_self hnum hden
    _ ≤ mu ^ t := by linarith

/-- **P3: THE MARGIN COSTS NOTHING IN THE CONCLUSION.**  A datum with the gap `Δ′` for every
`0 < Δ′ < Δ` has the gap `Δ`. -/
theorem osHasMassGap_of_forall_lt {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ Δ' : ℝ, 0 < Δ' → Δ' < Δ → Aperanton.W4Bridge.OSHasMassGap D Δ') :
    Aperanton.W4Bridge.OSHasMassGap D Δ := by
  have hev : ∀ᶠ d : ℝ in 𝓝[<] Δ, 0 < d ∧ d < Δ := by
    have h1 : ∀ᶠ d : ℝ in 𝓝[<] Δ, d < Δ := self_mem_nhdsWithin
    have h2 : ∀ᶠ d : ℝ in 𝓝[<] Δ, 0 < d :=
      (lt_mem_nhds hΔ).filter_mono nhdsWithin_le_nhds
    exact h2.and h1
  refine ⟨hΔ, ?_, (h (Δ / 2) (by positivity) (by linarith)).2.2⟩
  intro t ht ψ hψ
  have hc1 : Continuous (fun d : ℝ ↦ Real.exp (-d * t) * ‖ψ‖) := by fun_prop
  have hc2 : Continuous (fun d : ℝ ↦ Real.exp (-d * t) * ‖ψ‖ ^ 2) := by fun_prop
  have hlim1 : Tendsto (fun d : ℝ ↦ Real.exp (-d * t) * ‖ψ‖) (𝓝[<] Δ)
      (𝓝 (Real.exp (-Δ * t) * ‖ψ‖)) := (hc1.tendsto Δ).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun d : ℝ ↦ Real.exp (-d * t) * ‖ψ‖ ^ 2) (𝓝[<] Δ)
      (𝓝 (Real.exp (-Δ * t) * ‖ψ‖ ^ 2)) := (hc2.tendsto Δ).mono_left nhdsWithin_le_nhds
  exact ⟨ge_of_tendsto hlim1 (hev.mono fun d hd ↦ ((h d hd.1 hd.2).2.1 ht ψ hψ).1),
    ge_of_tendsto hlim2 (hev.mono fun d hd ↦ ((h d hd.1 hd.2).2.1 ht ψ hψ).2)⟩

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.teleS_pair
#print axioms Aperanton.OffDiagOSDatum.teleS_pair_real
#print axioms Aperanton.OffDiagOSDatum.rank2_form
#print axioms Aperanton.OffDiagOSDatum.rank2_pos
#print axioms Aperanton.OffDiagOSDatum.tele_osHyp
#print axioms Aperanton.OffDiagOSDatum.tele_form
#print axioms Aperanton.OffDiagOSDatum.tele_contraction_eq
#print axioms Aperanton.OffDiagOSDatum.tele_hasMassGap
#print axioms Aperanton.OffDiagOSDatum.tele_excited
#print axioms Aperanton.OffDiagOSDatum.tele_control
#print axioms Aperanton.OffDiagOSDatum.ring_ratio_gt
#print axioms Aperanton.OffDiagOSDatum.ring_ratio_eventually_le
#print axioms Aperanton.OffDiagOSDatum.osHasMassGap_of_forall_lt
