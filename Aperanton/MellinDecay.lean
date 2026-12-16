/-
  Aperanton/MellinDecay.lean -- THE DECAY: THE AVERAGE OF A WORD AGAINST WINDOWS AT THE MOMENTA
  `q_j` FALLS LIKE `exp(-ρ Σ ‖q_j‖)`, UNIFORMLY ON EVERY BOX OF THE TUBE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), row T8 of 51.3.  It is the
  sixth step of the node T of the wall W0.  No datum, no family of a field theory and no lattice
  in this file.

  THE BOX.  For `g > 0` and `Z`: the gaps `ζ` and the imaginary parts `b` with, in every gap `j`,
  `‖ζ j‖ ≤ Z` and `eucl (b j) + g ≤ Re (ζ j)`.  The margin `g` is asked in each gap separately.
  This is wider than the sets of the stake, which had one pair `b̄ < s̄` for all the gaps: a set
  of the stake is in the box of `g = s̄ - b̄`, and the boxes cover the whole product of the
  tubes, which the sets of the stake do not.

  What is proved.
   T8  `TubeHyp.cwf_decay`: under (O1) to (O5), for every `r`, `g > 0` and `Z ≥ 0` there are
       `ρ > 0` and `C : ℕ → ℝ`, monotone and at least `1`, with
       `‖cwf r a ζ (gw (q j) (u j) (b j))_j‖ ≤ C (Σ ord (a j)) · ∏ ν (a j) · exp(-ρ Σ eucl (q j))`
       for every word `a`, all momenta `q`, all real parts `u`, and all `ζ`, `b` of the box.
   Its ground: `TubeHyp.norm_cwf_gw_le`, the bound with no cone (the `L¹` norms of the windows
       times the bound of the word on the box), and the one inequality of T6 with the window of
       T7 in the first gap.

  Classical in its parts.  `W = 0`; the claim is the build.  NOT proved here: the rows T9 and
  T10, any statement about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinWindows

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## The bound of a word on a box -/

lemma contK_nonneg {c : ℝ} (hc : 0 ≤ c) (β r o : ℕ) : 0 ≤ contK c β r o := by
  unfold contK
  exact mul_nonneg (mellinBd_nonneg hc β r zero_le_one o) (by positivity)

/-- The bound of the vector of a word at complex gaps of the box, without the sizes. -/
def boxBd (c : ℝ) (β : ℕ) (Z g : ℝ) (r o : ℕ) : ℝ :=
  Real.exp (r * Z) * (contK c β r o * (g⁻¹ * (Z / g) ^ (β * o * r + 2)) ^ r)

lemma boxBd_nonneg {c : ℝ} (hc : 0 ≤ c) (β : ℕ) {Z g : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (r o : ℕ) :
    0 ≤ boxBd c β Z g r o := by
  unfold boxBd
  have h := contK_nonneg hc β r o
  positivity

/-- A monotone majorant of `boxBd` in the order. -/
def boxBdM (c : ℝ) (β : ℕ) (Z g : ℝ) (r o : ℕ) : ℝ :=
  ∑ o' ∈ Finset.range (o + 1), boxBd c β Z g r o'

lemma boxBdM_nonneg {c : ℝ} (hc : 0 ≤ c) (β : ℕ) {Z g : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (r o : ℕ) :
    0 ≤ boxBdM c β Z g r o :=
  Finset.sum_nonneg fun i _ ↦ boxBd_nonneg hc β hg hZ r i

lemma boxBd_le_boxBdM {c : ℝ} (hc : 0 ≤ c) (β : ℕ) {Z g : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z)
    (r o : ℕ) : boxBd c β Z g r o ≤ boxBdM c β Z g r o :=
  Finset.single_le_sum (f := fun i ↦ boxBd c β Z g r i)
    (fun i _ ↦ boxBd_nonneg hc β hg hZ r i) (Finset.self_mem_range_succ o)

lemma boxBdM_mono {c : ℝ} (hc : 0 ≤ c) (β : ℕ) {Z g : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (r : ℕ)
    {o₁ o₂ : ℕ} (h : o₁ ≤ o₂) : boxBdM c β Z g r o₁ ≤ boxBdM c β Z g r o₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun i _ _ ↦ boxBd_nonneg hc β hg hZ r i)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

/-- On a box the bound of a word is `boxBd` times the sizes. -/
lemma cwBd_le_boxBd {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} (β : ℕ) (hc : 0 ≤ c)
    (hnu : ∀ a, 0 ≤ nu a) {Z g : ℝ} (hg : 0 < g) (r : ℕ) (a : Fin (r + 1) → ι)
    {ζ : Fin r → ℂ} (hζ : ∀ j, ‖ζ j‖ ≤ Z ∧ g ≤ (ζ j).re) :
    WordSystem.cwBd c β ord nu r a ζ ≤ boxBd c β Z g r (∑ j, ord (a j)) * ∏ j, nu (a j) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = β * (∑ j, ord (a j)) * r + 2 := ⟨_, rfl⟩
  have hK := contK_nonneg hc β r (∑ j, ord (a j))
  have hN : 0 ≤ ∏ j, nu (a j) := Finset.prod_nonneg fun j _ ↦ hnu _
  have h1 : ∏ j, Real.exp (ζ j).re ≤ Real.exp (r * Z) := by
    have h : ∏ j : Fin r, Real.exp (ζ j).re ≤ ∏ _j : Fin r, Real.exp Z :=
      Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦
        Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hζ j).1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h
    exact h
  have h2 : ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ) ≤ (g⁻¹ * (Z / g) ^ κ) ^ r := by
    have h : ∏ j : Fin r, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ) ≤
        ∏ _j : Fin r, (g⁻¹ * (Z / g) ^ κ) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
      · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (pow_nonneg (div_nonneg (norm_nonneg _) (hg.le.trans (hζ j).2)) _)
      · have hre := (hζ j).2
        have hn := (hζ j).1
        have hzn : g ≤ ‖ζ j‖ := hre.trans (Complex.re_le_norm _)
        have hZ : 0 ≤ Z := (norm_nonneg _).trans hn
        exact mul_le_mul (inv_anti₀ hg hzn)
          (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hg.le.trans hre))
            (div_le_div₀ hZ hn hg hre) _)
          (pow_nonneg (div_nonneg (norm_nonneg _) (hg.le.trans hre)) _)
          (inv_nonneg.mpr hg.le)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hP2 : 0 ≤ ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ) :=
    Finset.prod_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hg.le.trans (hζ j).2)) _)
  unfold WordSystem.cwBd boxBd
  rw [← hκ]
  calc (∏ j, Real.exp (ζ j).re) *
        (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
          ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ κ))
      ≤ Real.exp (r * Z) *
        (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) * (g⁻¹ * (Z / g) ^ κ) ^ r) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hN))
          (mul_nonneg (mul_nonneg hK hN) hP2) (Real.exp_pos _).le
    _ = Real.exp (r * Z) * (contK c β r (∑ j, ord (a j)) * (g⁻¹ * (Z / g) ^ κ) ^ r) *
          ∏ j, nu (a j) := by ring

/-- The `L¹` norm of a window whose imaginary part is at most `Z`. -/
lemma integral_norm_gw_le {d : ℕ} (q u b : Fin d → ℝ) {Z : ℝ} (hb : eucl b ≤ Z) :
    ∫ y : Fin d → ℝ, ‖gw q u b y‖ ≤ Real.exp (Z ^ 2 / 4 + Z * eucl q) := by
  rw [integral_norm_gw]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ∑ k, (b k ^ 2 / 4 - q k * b k) = (∑ k, b k ^ 2) / 4 - ∑ k, q k * b k := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  have h2 := (abs_le.mp (abs_sum_mul_le_eucl q b)).1
  have hb0 := eucl_nonneg b
  have hq0 := eucl_nonneg q
  rw [h1, ← eucl_sq b]
  nlinarith [mul_le_mul_of_nonneg_left hb hq0, mul_le_mul hb hb hb0 (hb0.trans hb)]

namespace WordSystem

variable {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} {d : ℕ} {V : (Fin d → ℝ) → K →L[ℂ] K}
  {τ : (Fin d → ℝ) → ι → ι} {e : ι}

lemma mem_halfN_of_box {r : ℕ} {ζ : Fin r → ℂ} {b : Fin r → Fin d → ℝ} {Z g : ℝ} (hg : 0 < g)
    (hbox : ∀ j, ‖ζ j‖ ≤ Z ∧ eucl (b j) + g ≤ (ζ j).re) : ζ ∈ halfN r := fun j ↦
  lt_of_lt_of_le hg (le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2)

/-- The bound of an average against windows with no cone, on a box. -/
theorem TubeHyp.norm_cwf_gw_le (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    {Z g : ℝ} (hg : 0 < g) (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ}
    (q u b : Fin r → Fin d → ℝ) (hbox : ∀ j, ‖ζ j‖ ≤ Z ∧ eucl (b j) + g ≤ (ζ j).re) :
    ‖S.cwf τ r a ζ (fun j ↦ gw (q j) (u j) (b j))‖ ≤
      Real.exp (r * (Z ^ 2 / 4) + Z * ∑ j, eucl (q j)) *
        (boxBd c β Z g r (∑ j, ord (a j)) * ∏ j, nu (a j)) := by
  have hc0 : 0 ≤ c := by linarith [H.growth.one_le]
  have hζ := mem_halfN_of_box hg hbox
  have hgre : ∀ j, ‖ζ j‖ ≤ Z ∧ g ≤ (ζ j).re := fun j ↦
    ⟨(hbox j).1, le_trans (le_add_of_nonneg_left (eucl_nonneg _)) (hbox j).2⟩
  have hbZ : ∀ j, eucl (b j) ≤ Z := fun j ↦ by
    have h1 := (hbox j).2
    have h2 := (Complex.re_le_norm (ζ j)).trans (hbox j).1
    linarith
  have h0 := H.norm_cwf_le S r a hζ (f := fun j ↦ gw (q j) (u j) (b j))
    (fun j ↦ integrable_gw _ _ _)
  have hcw0 : 0 ≤ cwBd c β ord nu r a ζ :=
    (norm_nonneg _).trans (H.norm_cw_le S r a (fun _ ↦ 0) hζ)
  have hI : ∏ j, ∫ x, ‖gw (q j) (u j) (b j) x‖ ≤
      Real.exp (r * (Z ^ 2 / 4) + Z * ∑ j, eucl (q j)) := by
    have h : ∏ j, ∫ x, ‖gw (q j) (u j) (b j) x‖ ≤
        ∏ j : Fin r, Real.exp (Z ^ 2 / 4 + Z * eucl (q j)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun x ↦ norm_nonneg _)
        fun j _ ↦ integral_norm_gw_le (q j) (u j) (b j) (hbZ j)
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
    exact h
  refine h0.trans ?_
  exact mul_le_mul hI (cwBd_le_boxBd β hc0 H.growth.nu_nonneg hg r a hgre) hcw0
    (Real.exp_pos _).le

/-- **T8, THE DECAY.** -/
theorem TubeHyp.cwf_decay (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (hcone : ConeDecay S.T V) {g Z : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) :
    ∀ r : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℕ → ℝ, Monotone C ∧ (∀ o, 1 ≤ C o) ∧
      ∀ (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) (q u b : Fin r → Fin d → ℝ),
        (∀ j, ‖ζ j‖ ≤ Z ∧ eucl (b j) + g ≤ (ζ j).re) →
          ‖S.cwf τ r a ζ (fun j ↦ gw (q j) (u j) (b j))‖ ≤
            C (∑ j, ord (a j)) * (∏ j, nu (a j)) * Real.exp (-(ρ * ∑ j, eucl (q j))) := by
  have hc0 : 0 ≤ c := by linarith [H.growth.one_le]
  have hnu0 := H.growth.nu_nonneg
  intro r
  induction r with
  | zero =>
    refine ⟨1, one_pos, fun o ↦ 1 + boxBdM c β Z g 0 o, ?_, ?_, ?_⟩
    · intro o₁ o₂ h
      show 1 + boxBdM c β Z g 0 o₁ ≤ 1 + boxBdM c β Z g 0 o₂
      exact add_le_add le_rfl (boxBdM_mono hc0 β hg hZ 0 h)
    · intro o
      linarith [boxBdM_nonneg hc0 β hg hZ 0 o]
    · intro a ζ q u b hbox
      have h := H.norm_cwf_gw_le S hg 0 a q u b hbox
      have hsum : ∑ j : Fin 0, eucl (q j) = 0 := by
        rw [Finset.univ_eq_empty, Finset.sum_empty]
      rw [hsum] at h ⊢
      have he1 : Real.exp (((0 : ℕ) : ℝ) * (Z ^ 2 / 4) + Z * 0) = 1 := by
        rw [Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.exp_zero]
      have he2 : Real.exp (-(1 * (0 : ℝ))) = 1 := by
        rw [mul_zero, neg_zero, Real.exp_zero]
      rw [he1, one_mul] at h
      rw [he2, mul_one]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ hnu0 _))
      linarith [boxBd_le_boxBdM hc0 β hg hZ 0 (∑ j, ord (a j))]
  | succ r ih =>
    obtain ⟨ρ', hρ', C', hC'm, hC'1, hih⟩ := ih
    -- the order of the doubling
    obtain ⟨m, hm⟩ := exists_nat_gt (max (4 * (Z + g / 2) / g) (2 * (Z + ρ') / ρ'))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ m := ⟨_, rfl⟩
    have hNm : (m : ℝ) ≤ (N : ℝ) := by
      rw [hN]
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hN1 : 1 ≤ N := by
      rw [hN]
      exact Nat.one_le_two_pow
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNg : 4 * (Z + g / 2) / g ≤ N := ((le_max_left _ _).trans hm.le).trans hNm
    have hNρ : 2 * (Z + ρ') / ρ' ≤ N := ((le_max_right _ _).trans hm.le).trans hNm
    have hrate1 : (Z + g / 2) / N ≤ g / 4 := by
      rw [div_le_iff₀ hNpos]
      have h := (div_le_iff₀ hg).mp hNg
      linarith
    have hrate2 : (Z + ρ') / N ≤ ρ' / 2 := by
      rw [div_le_iff₀ hNpos]
      have h := (div_le_iff₀ hρ').mp hNρ
      linarith
    -- the constants
    obtain ⟨Eb, hEb⟩ : ∃ Eb : ℝ, Eb = 1 + 2 * Real.exp Z * (2 / g + 8 * Z / g ^ 2) := ⟨_, rfl⟩
    have hEb1 : 1 ≤ Eb := by
      rw [hEb]
      have : 0 ≤ 2 * Real.exp Z * (2 / g + 8 * Z / g ^ 2) := by positivity
      linarith
    obtain ⟨Mf, hMf⟩ : ∃ Mf : ℕ → ℝ, Mf = fun o ↦
        1 + Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) * boxBdM c β Z g (r + 1) (N * o + o) :=
      ⟨_, rfl⟩
    have hMf1 : ∀ o, 1 ≤ Mf o := by
      intro o
      rw [hMf]
      have : 0 ≤ Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) *
          boxBdM c β Z g (r + 1) (N * o + o) :=
        mul_nonneg (Real.exp_pos _).le (boxBdM_nonneg hc0 β hg hZ _ _)
      linarith
    have hMfm : Monotone Mf := by
      intro o₁ o₂ h
      rw [hMf]
      have h1 : N * o₁ + o₁ ≤ N * o₂ + o₂ := add_le_add (Nat.mul_le_mul_left N h) h
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (boxBdM_mono hc0 β hg hZ (r + 1) h1) (Real.exp_pos _).le)
    have hG1 : (1 : ℝ) ≤ Real.exp (g ^ 2 / 16) := Real.one_le_exp (by positivity)
    refine ⟨min (g / 4) (ρ' / 2), lt_min (by positivity) (by positivity),
      fun o ↦ Eb * Real.exp (g ^ 2 / 16) * C' o * Mf o, ?_, ?_, ?_⟩
    · intro o₁ o₂ h
      have hC0 : ∀ o, 0 ≤ C' o := fun o ↦ zero_le_one.trans (hC'1 o)
      have hM0 : ∀ o, 0 ≤ Mf o := fun o ↦ zero_le_one.trans (hMf1 o)
      have hpre : 0 ≤ Eb * Real.exp (g ^ 2 / 16) :=
        mul_nonneg (zero_le_one.trans hEb1) (Real.exp_pos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hC'm h) hpre) (hMfm h) (hM0 _)
        (mul_nonneg hpre (hC0 _))
    · intro o
      have h1 : 1 ≤ Eb * Real.exp (g ^ 2 / 16) := one_le_mul_of_one_le_of_one_le hEb1 hG1
      have h2 : 1 ≤ Eb * Real.exp (g ^ 2 / 16) * C' o :=
        one_le_mul_of_one_le_of_one_le h1 (hC'1 o)
      exact one_le_mul_of_one_le_of_one_le h2 (hMf1 o)
    · -- words that begin with a letter `b₀`
      have key : ∀ (b₀ : ι) (a' : Fin (r + 1) → ι) (ζ : Fin (r + 1) → ℂ)
          (q u b : Fin (r + 1) → Fin d → ℝ),
          (∀ j, ‖ζ j‖ ≤ Z ∧ eucl (b j) + g ≤ (ζ j).re) →
            ‖S.cwf τ (r + 1) (Fin.cons b₀ a') ζ (fun j ↦ gw (q j) (u j) (b j))‖ ≤
              Eb * Real.exp (g ^ 2 / 16) * C' (ord b₀ + ∑ j, ord (a' j)) *
                  Mf (ord b₀ + ∑ j, ord (a' j)) * (nu b₀ * ∏ j, nu (a' j)) *
                Real.exp (-(min (g / 4) (ρ' / 2) * (eucl (q 0) + ∑ j : Fin r, eucl (q j.succ)))) := by
        intro b₀ a' ζ q u b hbox
        obtain ⟨o', ho'⟩ : ∃ o' : ℕ, o' = ∑ j, ord (a' j) := ⟨_, rfl⟩
        obtain ⟨o, ho⟩ : ∃ o : ℕ, o = ord b₀ + o' := ⟨_, rfl⟩
        obtain ⟨Pν, hPν⟩ : ∃ Pν : ℝ, Pν = ∏ j, nu (a' j) := ⟨_, rfl⟩
        have hPν0 : 0 ≤ Pν := by
          rw [hPν]
          exact Finset.prod_nonneg fun j _ ↦ hnu0 _
        obtain ⟨Sq, hSq⟩ : ∃ Sq : ℝ, Sq = ∑ j : Fin r, eucl (q j.succ) := ⟨_, rfl⟩
        have hSq0 : 0 ≤ Sq := by
          rw [hSq]
          exact Finset.sum_nonneg fun j _ ↦ eucl_nonneg _
        have hq0 := eucl_nonneg (q 0)
        rw [← ho', ← ho, ← hPν, ← hSq]
        obtain ⟨f, hf⟩ : ∃ f : Fin (r + 1) → (Fin d → ℝ) → ℂ,
            f = fun j ↦ gw (q j) (u j) (b j) := ⟨_, rfl⟩
        have hfi : ∀ j, Integrable (f j) := by
          intro j
          rw [hf]
          exact integrable_gw _ _ _
        rw [← hf]
        have hζ := mem_halfN_of_box hg hbox
        have hbox0 := hbox 0
        -- the first gap
        obtain ⟨s, hs⟩ : ∃ s : ℝ, s = eucl (b 0) + g / 2 := ⟨_, rfl⟩
        have hb0 := eucl_nonneg (b 0)
        have hs0 : 0 < s := by
          rw [hs]
          positivity
        have hsζ : s < (ζ 0).re := by
          rw [hs]
          linarith [hbox0.2]
        have hsb : eucl (b 0) ≤ s := by
          rw [hs]
          linarith
        obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (-((g / 2) * eucl (q 0)) + g ^ 2 / 16) :=
          ⟨_, rfl⟩
        have hκp : ∀ p : Fin d → ℝ, Real.exp (-(s * eucl p)) * ‖fourierF (f 0) p‖ ≤ κ := by
          intro p
          have h := gw_decay (q 0) (u 0) (b 0) p hsb
          have e1 : -((s - eucl (b 0)) * eucl (q 0)) + (s - eucl (b 0)) ^ 2 / 4 =
              -((g / 2) * eucl (q 0)) + g ^ 2 / 16 := by
            rw [hs]
            ring
          rw [e1] at h
          rw [hκ, hf]
          exact h
        have hone := H.cwf_one_inequality S hcone r b₀ a' hζ hfi hs0 hsζ hκp m
        rw [← hN] at hone
        -- the constant of the semigroup
        have hzre : g / 2 ≤ (ζ 0 - (s : ℂ)).re := by
          rw [Complex.sub_re, Complex.ofReal_re, hs]
          linarith [hbox0.2]
        have hzre0 : 0 < (ζ 0 - (s : ℂ)).re := lt_of_lt_of_le (by positivity) hzre
        have hreZ : (ζ 0).re ≤ Z := (Complex.re_le_norm _).trans hbox0.1
        have hzreZ : (ζ 0 - (s : ℂ)).re ≤ Z := by
          rw [Complex.sub_re, Complex.ofReal_re]
          linarith
        have hznorm : ‖ζ 0 - (s : ℂ)‖ ≤ 2 * Z := by
          have h1 : ‖ζ 0 - (s : ℂ)‖ ≤ ‖ζ 0‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
          have h2 : ‖(s : ℂ)‖ = s := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
          rw [h2] at h1
          linarith [hbox0.1]
        have hcE : cE (ζ 0 - (s : ℂ)) ≤ Eb := by
          unfold cE
          rw [hEb]
          have hg2 : 0 < g / 2 := by positivity
          have h1 : Real.exp (ζ 0 - (s : ℂ)).re ≤ Real.exp Z := Real.exp_le_exp.mpr hzreZ
          have h2 : 1 / (ζ 0 - (s : ℂ)).re ≤ 2 / g := by
            rw [div_le_div_iff₀ hzre0 hg]
            linarith
          have h3 : ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2 ≤ 8 * Z / g ^ 2 := by
            have hsq : (g / 2) ^ 2 ≤ (ζ 0 - (s : ℂ)).re ^ 2 := pow_le_pow_left₀ hg2.le hzre 2
            have h4 : ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2 ≤ 2 * Z / (g / 2) ^ 2 :=
              div_le_div₀ (by positivity) hznorm (by positivity) hsq
            have e2 : 2 * Z / (g / 2) ^ 2 = 8 * Z / g ^ 2 := by
              field_simp
              ring
            rw [e2] at h4
            exact h4
          have h5 : 0 ≤ 1 / (ζ 0 - (s : ℂ)).re + ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2 := by
            positivity
          have h6 : 2 * Real.exp (ζ 0 - (s : ℂ)).re *
              (1 / (ζ 0 - (s : ℂ)).re + ‖ζ 0 - (s : ℂ)‖ / (ζ 0 - (s : ℂ)).re ^ 2) ≤
              2 * Real.exp Z * (2 / g + 8 * Z / g ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (add_le_add h2 h3) h5
              (by positivity)
          linarith
        -- the average of the rest
        have hboxt : ∀ j : Fin r, ‖(Fin.tail ζ : Fin r → ℂ) j‖ ≤ Z ∧
            eucl ((Fin.tail b : Fin r → Fin d → ℝ) j) + g ≤ ((Fin.tail ζ : Fin r → ℂ) j).re :=
          fun j ↦ hbox j.succ
        have hrest := hih a' (Fin.tail ζ) (Fin.tail q) (Fin.tail u) (Fin.tail b) hboxt
        have hrest' : ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ ≤
            C' o' * Pν * Real.exp (-(ρ' * Sq)) := by
          rw [ho', hPν, hSq, hf]
          exact hrest
        have hC'o : C' o' ≤ C' o := hC'm (by rw [ho]; omega)
        have hC'0 : 0 ≤ C' o' := zero_le_one.trans (hC'1 o')
        have hEb0 : 0 ≤ Eb := zero_le_one.trans hEb1
        -- `A` and `B`
        obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Eb * Real.exp (g ^ 2 / 16) * C' o * Pν *
            Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) := ⟨_, rfl⟩
        obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (Z + g / 2) * eucl (q 0) + (Z + ρ') * Sq := ⟨_, rfl⟩
        obtain ⟨B, hB⟩ : ∃ B : ℝ, B = nu b₀ * Mf o * Real.exp (E / N) := ⟨_, rfl⟩
        have hA0 : 0 ≤ A := by
          rw [hA]
          have := zero_le_one.trans (hC'1 o)
          positivity
        have hB0 : 0 ≤ B := by
          rw [hB]
          exact mul_nonneg (mul_nonneg (hnu0 _) (zero_le_one.trans (hMf1 o))) (Real.exp_pos _).le
        have hX0 : 0 ≤ cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ := by
          have := cE_nonneg hzre0
          have hκ0 : 0 ≤ κ := by
            rw [hκ]
            exact (Real.exp_pos _).le
          positivity
        have hXA : cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ ≤ A := by
          have hκ0 : 0 ≤ κ := by
            rw [hκ]
            exact (Real.exp_pos _).le
          have h1 : cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ ≤
              Eb * κ * (C' o * Pν * Real.exp (-(ρ' * Sq))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hcE hκ0) ?_ (norm_nonneg _)
              (mul_nonneg hEb0 hκ0)
            refine hrest'.trans ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'o hPν0)
              (Real.exp_pos _).le
          refine h1.trans (le_of_eq ?_)
          rw [hA, hκ]
          have e3 : Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) =
              Real.exp (-((g / 2) * eucl (q 0))) * Real.exp (-(ρ' * Sq)) := by
            rw [← Real.exp_add]
            congr 1
          have e4 : Real.exp (-((g / 2) * eucl (q 0)) + g ^ 2 / 16) =
              Real.exp (-((g / 2) * eucl (q 0))) * Real.exp (g ^ 2 / 16) := by
            rw [← Real.exp_add]
          rw [e3, e4]
          ring
        -- the word that begins with the doubled letter, with no cone
        have hcr := H.norm_cwf_gw_le S hg (r + 1) (Fin.cons (S.doubled b₀ m) a') q u b hbox
        rw [sum_cons_apply ord (S.doubled b₀ m) a', prod_cons_apply nu (S.doubled b₀ m) a',
          H.growth.ord_doubled b₀ m, ← hN, ← ho', ← hPν, Fin.sum_univ_succ, ← hSq, ← hf] at hcr
        have hfN : ‖S.cwf τ (r + 1) (Fin.cons (S.doubled b₀ m) a') ζ f‖ ≤ A * B ^ N := by
          refine hcr.trans ?_
          have hνd : nu (S.doubled b₀ m) ≤ nu b₀ ^ N := by
            rw [hN]
            exact H.growth.nu_doubled b₀ m
          have hbm : boxBd c β Z g (r + 1) (N * ord b₀ + o') ≤
              boxBdM c β Z g (r + 1) (N * o + o) :=
            (boxBd_le_boxBdM hc0 β hg hZ _ _).trans
              (boxBdM_mono hc0 β hg hZ _ (by
                rw [ho]
                have : N * ord b₀ ≤ N * (ord b₀ + o') := Nat.mul_le_mul_left N (by omega)
                omega))
          have hM : Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) *
              boxBdM c β Z g (r + 1) (N * o + o) ≤ Mf o ^ N := by
            have h1 : Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) *
                boxBdM c β Z g (r + 1) (N * o + o) ≤ Mf o := by
              rw [hMf]
              linarith
            exact h1.trans (le_self_pow₀ (hMf1 o) (by omega))
          have hBN : B ^ N = nu b₀ ^ N * Mf o ^ N * Real.exp E := by
            rw [hB, mul_pow, mul_pow, ← Real.exp_nat_mul]
            congr 2
            field_simp
          have hexp : Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4) + Z * (eucl (q 0) + Sq)) =
              Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) *
                (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E) := by
            rw [← Real.exp_add, ← Real.exp_add, hE]
            congr 1
            ring
          have hbox0' : 0 ≤ boxBd c β Z g (r + 1) (N * ord b₀ + o') :=
            boxBd_nonneg hc0 β hg hZ _ _
          have hνd0 : 0 ≤ nu (S.doubled b₀ m) := hnu0 _
          rw [hexp, hBN, hA]
          have hpre : 1 ≤ Eb * Real.exp (g ^ 2 / 16) * C' o :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hEb1 hG1) (hC'1 o)
          have hexpE : 0 ≤ Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E := by
            positivity
          calc Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) *
                (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E) *
                (boxBd c β Z g (r + 1) (N * ord b₀ + o') * (nu (S.doubled b₀ m) * Pν))
              = (Real.exp (((r + 1 : ℕ) : ℝ) * (Z ^ 2 / 4)) *
                  boxBd c β Z g (r + 1) (N * ord b₀ + o')) *
                (nu (S.doubled b₀ m) * Pν *
                  (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E)) := by ring
            _ ≤ (Mf o ^ N) *
                (nu b₀ ^ N * Pν *
                  (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E)) := by
                refine mul_le_mul ((mul_le_mul_of_nonneg_left hbm (Real.exp_pos _).le).trans hM)
                  ?_ (mul_nonneg (mul_nonneg hνd0 hPν0) hexpE)
                  (pow_nonneg (zero_le_one.trans (hMf1 o)) N)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνd hPν0) hexpE
            _ ≤ (Eb * Real.exp (g ^ 2 / 16) * C' o) * ((Mf o ^ N) *
                (nu b₀ ^ N * Pν *
                  (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp E))) := by
                refine le_mul_of_one_le_left ?_ hpre
                have := zero_le_one.trans (hMf1 o)
                have := hnu0 b₀
                positivity
            _ = Eb * Real.exp (g ^ 2 / 16) * C' o * Pν *
                  Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) *
                (nu b₀ ^ N * Mf o ^ N * Real.exp E) := by ring
        have hfin := le_of_pow_step hN1 (norm_nonneg _) hX0 (norm_nonneg _) hA0 hB0 hone hXA hfN
        refine hfin.trans ?_
        -- the rates
        have hrate : -((g / 2) * eucl (q 0)) - ρ' * Sq + E / N ≤
            -(min (g / 4) (ρ' / 2) * (eucl (q 0) + Sq)) := by
          have hE2 : E / N = (Z + g / 2) / N * eucl (q 0) + (Z + ρ') / N * Sq := by
            rw [hE]
            ring
          have h1 : (Z + g / 2) / N * eucl (q 0) ≤ g / 4 * eucl (q 0) :=
            mul_le_mul_of_nonneg_right hrate1 hq0
          have h2 : (Z + ρ') / N * Sq ≤ ρ' / 2 * Sq := mul_le_mul_of_nonneg_right hrate2 hSq0
          have h3 : min (g / 4) (ρ' / 2) * eucl (q 0) ≤ g / 4 * eucl (q 0) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hq0
          have h4 : min (g / 4) (ρ' / 2) * Sq ≤ ρ' / 2 * Sq :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hSq0
          rw [hE2]
          linarith
        have hexp2 : Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp (E / N) ≤
            Real.exp (-(min (g / 4) (ρ' / 2) * (eucl (q 0) + Sq))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hrate
        rw [hA, hB]
        have hpre0 : 0 ≤ Eb * Real.exp (g ^ 2 / 16) * C' o * Mf o * (nu b₀ * Pν) := by
          have := zero_le_one.trans (hC'1 o)
          have := zero_le_one.trans (hMf1 o)
          have := hnu0 b₀
          positivity
        calc Eb * Real.exp (g ^ 2 / 16) * C' o * Pν *
              Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) *
              (nu b₀ * Mf o * Real.exp (E / N))
            = Eb * Real.exp (g ^ 2 / 16) * C' o * Mf o * (nu b₀ * Pν) *
              (Real.exp (-((g / 2) * eucl (q 0)) - ρ' * Sq) * Real.exp (E / N)) := by ring
          _ ≤ Eb * Real.exp (g ^ 2 / 16) * C' o * Mf o * (nu b₀ * Pν) *
              Real.exp (-(min (g / 4) (ρ' / 2) * (eucl (q 0) + Sq))) :=
              mul_le_mul_of_nonneg_left hexp2 hpre0
      intro a ζ q u b hbox
      have h := key (a 0) (Fin.tail a) ζ q u b hbox
      rw [Fin.cons_self_tail] at h
      have hs1 : ∑ j, ord (a j) = ord (a 0) + ∑ j, ord (Fin.tail a j) := by
        conv_lhs => rw [← Fin.cons_self_tail a]
        exact sum_cons_apply ord (a 0) _
      have hs2 : ∏ j, nu (a j) = nu (a 0) * ∏ j, nu (Fin.tail a j) := by
        conv_lhs => rw [← Fin.cons_self_tail a]
        exact prod_cons_apply nu (a 0) _
      have hs3 : ∑ j, eucl (q j) = eucl (q 0) + ∑ j : Fin r, eucl (q j.succ) :=
        Fin.sum_univ_succ _
      rw [hs1, hs2, hs3]
      exact h

end WordSystem

end

end Aperanton.MellinGap
