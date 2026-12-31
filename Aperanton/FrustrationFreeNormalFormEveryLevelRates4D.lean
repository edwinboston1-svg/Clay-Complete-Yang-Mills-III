/-
  Aperanton/FrustrationFreeNormalFormEveryLevelRates4D.lean -- A NORMAL FORM IN WHICH EVERY LOCAL
  TERM IS FORM-BOUNDED BY THE LOCAL ELECTRIC ENERGY GIVES THE ONE-SIDED RATE OF EVERY LEVEL, WITH
  A CONSTANT THAT HOLDS THE LARGEST SUM THROUGH ONE LINK AND NOTHING OF THE NUMBER OF LINKS
  (FF0 TO FF6).

  The page: the pair-tensor page (s4/pinbox/PAIR_TENSOR_2026-12-05.md of the nullcone folder),
  section 34 (staked before the first compile of this module, commit faa19c00b4; the rows FF5
  and FF6 staked in its 34.9 before their first compile, commit ac1358b06f).

  (AFF) IS NOT PROVED.  (A) IS NOT PROVED.  (UNB) IS NOT PROVED.  This module proves one
  implication on an abstract real inner product space.  Its hypothesis for the slice of the gauge
  theory (the statement NF of the page's 34.4: a unitary frame in which `-log (T / λ₀)` is the
  electric lattice's `H₀` plus local terms that kill the electric vacuum, with sums through one
  link that do not see the slice) is NOT established here at any coupling.  The module binds
  neither `ymExpect4D` nor `swapDefect4D`, nor `gramEig`.

    FF0 `relative_sum_le`: for `q l ≥ 0` and regions `reg X`, if for every link the sum of the
        `a X` over the regions that hold it is at most `A`, then
        `∑ X, a X * ∑ l ∈ reg X, q l ≤ A * ∑ l, q l`.
    FF1 `form_le_of_annihilates`, `neg_form_le_of_annihilates`: a symmetric `φ` with `φ ∘ P = 0`
        for a symmetric idempotent `P`, bounded as a form by `c`, is bounded as a form by
        `c (1 - P)`.
    FF2 `one_sub_comp_form_le`: for two commuting symmetric idempotents, `1 - P R ≤ (1 - P) +
        (1 - R)` as forms.
        `rel_bound_of_frustrationFree`: with `e (1 - p l) ≤ h l` and `1 - P ≤ ∑ l ∈ s, (1 - p l)`
        (a hypothesis by name), a term that kills the range of `P` and is bounded by `c` has
        `|φ| ≤ (c / e) ∑ l ∈ s, h l` as forms.
    FF3 `normalForm_form_bounds`: THEOREM FF (i), (ii).  With `G = ∑ l, h l + ∑ X, φ X` and
        `Gd = H0d + ∑ X, φd X`: `(1 - A) ∑ l, ⟨x, h l x⟩ ≤ ⟨x, G x⟩` and
        `-((κ + B) / (1 - A)) ⟨x, G x⟩ ≤ ⟨x, Gd x⟩`.
    FF4 `normalForm_rate_of_eigenvector`: THEOREM FF (iii).  For `G v = E • v`:
        `-((κ + B) / (1 - A)) * E * ⟨v, v⟩ ≤ ⟨v, Gd v⟩`.
    FF5 `normalForm_affine_form_bounds`: THEOREM FF′.  With one more term `Δ ≥ -δ₀` in `G` and
        `Δd ≥ -δ₁` in `Gd` (bounded below in norm, not by the electric energy):
        `Gd ≥ -γ G - (γ δ₀ + δ₁)`, `γ = (κ + B) / (1 - A)`.
    FF6 `normalForm_affine_rate_of_eigenvector`: for `G v = E • v`:
        `-(γ E + γ δ₀ + δ₁) ⟨v, v⟩ ≤ ⟨v, Gd v⟩`, the affine bound `rate ≤ a + b * level` with
        `b = γ`, `a = γ δ₀ + δ₁` (the shape of the page's (AFF)).

  WHAT THIS IS NOT.  No frame is built.  The operators `Gd`, `H0d`, `φd` are data: the module
  does not say that they are derivatives of anything; a user supplies that.
  Technique: classical (the relative bound of a perturbation that kills the unperturbed ground
  state term by term: Bravyi, Hastings and Michalakis 2010; Michalakis and Zwolak 2013; quoted
  from memory, W = 0).  Its use on the derivative in the coupling, which gives the one-sided rate
  of every level, is the page's.  No proof holes, no added postulates, no kernel-bypass
  evaluators.
-/
import Aperanton.ElectricLatticeChainFormEverySliceRates4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.FrustrationFreeNormalFormEveryLevelRates4D

open Finset

/-! ## Part 1. FF0: the count on numbers -/

/-- **FF0 (`relative_sum_le`).** Each link is counted once for every region that holds it. -/
theorem relative_sum_le {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (a : 𝒳 → ℝ) (q : ι → ℝ) {A : ℝ} (hq : ∀ l, 0 ≤ q l)
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A) :
    ∑ X, a X * ∑ l ∈ reg X, q l ≤ A * ∑ l, q l := by
  have h1 : ∑ X, a X * ∑ l ∈ reg X, q l =
      ∑ l, (∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X) * q l := by
    have e1 : ∀ X, a X * ∑ l ∈ reg X, q l = ∑ l, if l ∈ reg X then a X * q l else 0 := by
      intro X
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    have e2 : ∀ l, (∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X) * q l =
        ∑ X, if l ∈ reg X then a X * q l else 0 := by
      intro l
      rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun X _ ↦ e1 X, Finset.sum_congr rfl fun l _ ↦ e2 l]
    exact Finset.sum_comm
  rw [h1, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hA l) (hq l)

/-- The step of Theorem FF on numbers: from `g ≥ (1 - A) Q` and `gd ≥ -(κ + B) Q`. -/
theorem ff_core {Q g gd A B κ : ℝ} (hA1 : A < 1) (hκB : 0 ≤ κ + B)
    (hg : (1 - A) * Q ≤ g) (hgd : -(κ + B) * Q ≤ gd) :
    -((κ + B) / (1 - A)) * g ≤ gd := by
  have h1A : 0 < 1 - A := by linarith
  have hQ : Q ≤ g / (1 - A) := by
    rw [le_div_iff₀ h1A]
    linarith
  have h2 : (κ + B) * Q ≤ (κ + B) * (g / (1 - A)) := mul_le_mul_of_nonneg_left hQ hκB
  have e : -((κ + B) / (1 - A)) * g = -((κ + B) * (g / (1 - A))) := by ring
  rw [e]
  linarith

/-! ## Part 2. FF1, FF2: where the form bounds come from -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form of `1 - P` for a symmetric idempotent `P`, on the vector `x - P x`. -/
lemma inner_sub_proj_self (P : E →ₗ[ℝ] E)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (hPP : ∀ x, P (P x) = P x) (x : E) :
    inner ℝ (x - P x) (x - P x) = inner ℝ x x - inner ℝ x (P x) := by
  have h1 : inner ℝ (P x) x = inner ℝ x (P x) := real_inner_comm _ _
  have h2 : inner ℝ (P x) (P x) = inner ℝ x (P x) := by rw [hP, hPP]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2]
  ring

/-- **FF1 (`form_le_of_annihilates`).** A symmetric `φ` that kills the range of a symmetric
    idempotent `P`, with the form bound `c`, has the form bound `c (1 - P)`. -/
theorem form_le_of_annihilates (φ P : E →ₗ[ℝ] E) {c : ℝ}
    (hφ : ∀ x y, inner ℝ (φ x) y = inner ℝ x (φ y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (hPP : ∀ x, P (P x) = P x)
    (hann : ∀ x, φ (P x) = 0) (hc : ∀ y, inner ℝ y (φ y) ≤ c * inner ℝ y y) (x : E) :
    inner ℝ x (φ x) ≤ c * (inner ℝ x x - inner ℝ x (P x)) := by
  have hy : φ (x - P x) = φ x := by rw [map_sub, hann, sub_zero]
  have h1 : inner ℝ x (φ x) = inner ℝ (x - P x) (φ (x - P x)) := by
    have e1 : inner ℝ (x - P x) (φ (x - P x)) = inner ℝ (φ (x - P x)) (x - P x) :=
      real_inner_comm _ _
    rw [e1, hy, hφ, hy]
  rw [h1, ← inner_sub_proj_self P hP hPP x]
  exact hc (x - P x)

/-- FF1 from below: with the lower form bound `-c`. -/
theorem neg_form_le_of_annihilates (φ P : E →ₗ[ℝ] E) {c : ℝ}
    (hφ : ∀ x y, inner ℝ (φ x) y = inner ℝ x (φ y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (hPP : ∀ x, P (P x) = P x)
    (hann : ∀ x, φ (P x) = 0) (hc : ∀ y, -(c * inner ℝ y y) ≤ inner ℝ y (φ y)) (x : E) :
    -(c * (inner ℝ x x - inner ℝ x (P x))) ≤ inner ℝ x (φ x) := by
  have h := form_le_of_annihilates (-φ) P (c := c)
    (fun x y ↦ by simp [inner_neg_left, inner_neg_right, hφ])
    hP hPP (fun x ↦ by simp [hann])
    (fun y ↦ by
      have := hc y
      simp only [LinearMap.neg_apply, inner_neg_right]
      linarith) x
  simp only [LinearMap.neg_apply, inner_neg_right] at h
  linarith

/-- **FF2 (`one_sub_comp_form_le`).** For two commuting symmetric idempotents,
    `1 - P R ≤ (1 - P) + (1 - R)` as forms: the difference is the form of `(1 - P)(1 - R)`. -/
theorem one_sub_comp_form_le (P R : E →ₗ[ℝ] E)
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (hPP : ∀ x, P (P x) = P x)
    (hR : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)) (hRR : ∀ x, R (R x) = R x)
    (hcomm : ∀ x, P (R x) = R (P x)) (x : E) :
    inner ℝ x x - inner ℝ x (P (R x)) ≤
      (inner ℝ x x - inner ℝ x (P x)) + (inner ℝ x x - inner ℝ x (R x)) := by
  -- with `y = x - R x`, the vector `y - P y` has the squared norm that is asked to be `≥ 0`
  have hnn : 0 ≤ inner ℝ ((x - R x) - P (x - R x)) ((x - R x) - P (x - R x)) :=
    real_inner_self_nonneg
  rw [inner_sub_proj_self P hP hPP (x - R x), inner_sub_proj_self R hR hRR x] at hnn
  have e1 : inner ℝ (x - R x) (P (x - R x)) = inner ℝ x (P x) - inner ℝ x (P (R x)) := by
    have a1 : inner ℝ (R x) (P x) = inner ℝ x (P (R x)) := by rw [hR, hcomm]
    have a2 : inner ℝ (R x) (P (R x)) = inner ℝ x (P (R x)) := by
      rw [hR, ← hcomm, hRR]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, a1, a2]
    ring
  rw [e1] at hnn
  linarith

/-- **FF2′ (`rel_bound_of_frustrationFree`).** A term that kills the range of `P`, with the form
    bounds `± c`, where `1 - P ≤ ∑ l ∈ s, (1 - p l)` and `e (1 - p l) ≤ h l` as forms, is bounded
    on both sides by `(c / e) ∑ l ∈ s, h l`. -/
theorem rel_bound_of_frustrationFree {ι : Type*} (s : Finset ι) (φ P : E →ₗ[ℝ] E)
    (p h : ι → E →ₗ[ℝ] E) {c e : ℝ} (hc0 : 0 ≤ c) (he : 0 < e)
    (hφ : ∀ x y, inner ℝ (φ x) y = inner ℝ x (φ y))
    (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (hPP : ∀ x, P (P x) = P x)
    (hann : ∀ x, φ (P x) = 0)
    (hup : ∀ y, inner ℝ y (φ y) ≤ c * inner ℝ y y)
    (hlo : ∀ y, -(c * inner ℝ y y) ≤ inner ℝ y (φ y))
    (hproj : ∀ x, inner ℝ x x - inner ℝ x (P x) ≤ ∑ l ∈ s, (inner ℝ x x - inner ℝ x (p l x)))
    (hgap : ∀ l ∈ s, ∀ x, e * (inner ℝ x x - inner ℝ x (p l x)) ≤ inner ℝ x (h l x)) (x : E) :
    -(c / e * ∑ l ∈ s, inner ℝ x (h l x)) ≤ inner ℝ x (φ x) ∧
      inner ℝ x (φ x) ≤ c / e * ∑ l ∈ s, inner ℝ x (h l x) := by
  have h1 := form_le_of_annihilates φ P hφ hP hPP hann hup x
  have h2 := neg_form_le_of_annihilates φ P hφ hP hPP hann hlo x
  have hsum : e * ∑ l ∈ s, (inner ℝ x x - inner ℝ x (p l x)) ≤ ∑ l ∈ s, inner ℝ x (h l x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl ↦ hgap l hl x
  have h3 : inner ℝ x x - inner ℝ x (P x) ≤ (∑ l ∈ s, inner ℝ x (h l x)) / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_right (hproj x) he.le
    linarith [mul_comm e (∑ l ∈ s, (inner ℝ x x - inner ℝ x (p l x)))]
  have h4 : c * (inner ℝ x x - inner ℝ x (P x)) ≤ c / e * ∑ l ∈ s, inner ℝ x (h l x) := by
    have := mul_le_mul_of_nonneg_left h3 hc0
    have e' : c * ((∑ l ∈ s, inner ℝ x (h l x)) / e) = c / e * ∑ l ∈ s, inner ℝ x (h l x) := by
      ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ## Part 3. FF3, FF4: Theorem FF -/

/-- **FF3 (`normalForm_form_bounds`). THEOREM FF (i), (ii).** Local terms `φ X`, `φd X` bounded
    below as forms by `-a X` and `-b X` times the electric energy of their own region, and
    `H0d ≥ -κ ∑ l, h l`: then `G = ∑ l, h l + ∑ X, φ X` is at least `(1 - A)` times the electric
    energy, and `Gd = H0d + ∑ X, φd X` is at least `-((κ + B) / (1 - A)) G`.  `A` and `B` are
    the largest sums of the constants over the regions through one link. -/
theorem normalForm_form_bounds {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hA1 : A < 1) (hκB : 0 ≤ κ + B) (x : E) :
    (1 - A) * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x ((∑ l, h l + ∑ X, φ X) x) ∧
      -((κ + B) / (1 - A)) * inner ℝ x ((∑ l, h l + ∑ X, φ X) x) ≤
        inner ℝ x ((H0d + ∑ X, φd X) x) := by
  have hq : ∀ l, 0 ≤ inner ℝ x (h l x) := fun l ↦ hh l x
  have hcountA := relative_sum_le reg a (fun l ↦ inner ℝ x (h l x)) hq hA
  have hcountB := relative_sum_le reg b (fun l ↦ inner ℝ x (h l x)) hq hB
  have eG : inner ℝ x ((∑ l, h l + ∑ X, φ X) x) =
      ∑ l, inner ℝ x (h l x) + ∑ X, inner ℝ x (φ X x) := by
    rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, inner_add_right,
      inner_sum, inner_sum]
  have eGd : inner ℝ x ((H0d + ∑ X, φd X) x) =
      inner ℝ x (H0d x) + ∑ X, inner ℝ x (φd X x) := by
    rw [LinearMap.add_apply, LinearMap.sum_apply, inner_add_right, inner_sum]
  have hφsum : -(∑ X, a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ ∑ X, inner ℝ x (φ X x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun X _ ↦ ha X x
  have hφdsum : -(∑ X, b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ ∑ X, inner ℝ x (φd X x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun X _ ↦ hb X x
  have hg : (1 - A) * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x ((∑ l, h l + ∑ X, φ X) x) := by
    rw [eG]
    linarith
  have hgd : -(κ + B) * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x ((H0d + ∑ X, φd X) x) := by
    rw [eGd]
    have := hκ x
    linarith
  exact ⟨hg, ff_core hA1 hκB hg hgd⟩

/-- **FF4 (`normalForm_rate_of_eigenvector`). THEOREM FF (iii).** On an eigenvector of `G` with
    the eigenvalue `Ev`, the form of `Gd` is at least `-((κ + B) / (1 - A)) Ev ⟨v, v⟩`: the
    one-sided rate of that level, with a constant that does not see the number of links. -/
theorem normalForm_rate_of_eigenvector {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hA1 : A < 1) (hκB : 0 ≤ κ + B) {v : E} {Ev : ℝ}
    (hv : (∑ l, h l + ∑ X, φ X) v = Ev • v) :
    -((κ + B) / (1 - A)) * (Ev * inner ℝ v v) ≤ inner ℝ v ((H0d + ∑ X, φd X) v) := by
  have h2 := (normalForm_form_bounds reg h H0d φ φd a b hh hκ ha hb hA hB hA1 hκB v).2
  rw [hv, inner_smul_right] at h2
  exact h2

/-! ## Part 4. FF5, FF6: Theorem FF with a remainder bounded in norm (the affine form) -/

/-- **FF5 (`normalForm_affine_form_bounds`). THEOREM FF′.** With one more term `Δ` in `G` and
    `Δd` in `Gd`, bounded below as forms by `-δ₀` and `-δ₁`:
    `Gd ≥ -γ G - (γ δ₀ + δ₁)`, `γ = (κ + B) / (1 - A)`. -/
theorem normalForm_affine_form_bounds {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d Δ Δd : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ δ₀ δ₁ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hΔ : ∀ x, -(δ₀ * inner ℝ x x) ≤ inner ℝ x (Δ x))
    (hΔd : ∀ x, -(δ₁ * inner ℝ x x) ≤ inner ℝ x (Δd x))
    (hA1 : A < 1) (hκB : 0 ≤ κ + B) (x : E) :
    -((κ + B) / (1 - A)) * inner ℝ x ((∑ l, h l + ∑ X, φ X + Δ) x) -
        ((κ + B) / (1 - A) * δ₀ + δ₁) * inner ℝ x x ≤
      inner ℝ x ((H0d + ∑ X, φd X + Δd) x) := by
  have hgd0 := (normalForm_form_bounds reg h H0d φ φd a b hh hκ ha hb hA hB hA1 hκB x).2
  have hγ : 0 ≤ (κ + B) / (1 - A) := div_nonneg hκB (by linarith)
  have eG : inner ℝ x ((∑ l, h l + ∑ X, φ X + Δ) x) =
      inner ℝ x ((∑ l, h l + ∑ X, φ X) x) + inner ℝ x (Δ x) := by
    rw [LinearMap.add_apply, inner_add_right]
  have eGd : inner ℝ x ((H0d + ∑ X, φd X + Δd) x) =
      inner ℝ x ((H0d + ∑ X, φd X) x) + inner ℝ x (Δd x) := by
    rw [LinearMap.add_apply, inner_add_right]
  have h3 : (κ + B) / (1 - A) * -(δ₀ * inner ℝ x x) ≤ (κ + B) / (1 - A) * inner ℝ x (Δ x) :=
    mul_le_mul_of_nonneg_left (hΔ x) hγ
  have h4 := hΔd x
  rw [eG, eGd]
  set γ := (κ + B) / (1 - A)
  linarith

/-- **FF6 (`normalForm_affine_rate_of_eigenvector`).** On an eigenvector of `G` with the
    eigenvalue `Ev`: the form of `Gd` is at least `-(γ Ev + γ δ₀ + δ₁) ⟨v, v⟩`.  This is the
    affine bound `rate ≤ a + b * level` with `b = γ` and `a = γ δ₀ + δ₁`. -/
theorem normalForm_affine_rate_of_eigenvector {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳]
    [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d Δ Δd : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ δ₀ δ₁ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hΔ : ∀ x, -(δ₀ * inner ℝ x x) ≤ inner ℝ x (Δ x))
    (hΔd : ∀ x, -(δ₁ * inner ℝ x x) ≤ inner ℝ x (Δd x))
    (hA1 : A < 1) (hκB : 0 ≤ κ + B) {v : E} {Ev : ℝ}
    (hv : (∑ l, h l + ∑ X, φ X + Δ) v = Ev • v) :
    -((κ + B) / (1 - A) * Ev + (κ + B) / (1 - A) * δ₀ + δ₁) * inner ℝ v v ≤
      inner ℝ v ((H0d + ∑ X, φd X + Δd) v) := by
  have h2 := normalForm_affine_form_bounds reg h H0d Δ Δd φ φd a b hh hκ ha hb hA hB hΔ hΔd
    hA1 hκB v
  rw [hv, inner_smul_right] at h2
  set γ := (κ + B) / (1 - A)
  linarith

end Aperanton.FrustrationFreeNormalFormEveryLevelRates4D
