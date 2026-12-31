import Aperanton.FrustrationFreeNormalFormEveryLevelRates4D

/-! Known answers of `FrustrationFreeNormalFormEveryLevelRates4D` (the pair-tensor page,
section 34.7): the degenerate instances staked there, and the rows at their statements. -/

open Aperanton.FrustrationFreeNormalFormEveryLevelRates4D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The step on numbers is sharp: `Q = 1`, `g = 1/2`, `gd = -3`, `A = 1/2`, `κ = 1`, `B = 2`
    give `-((κ + B)/(1 - A)) g = -3`. -/
example : -(((1 : ℝ) + 2) / (1 - 1 / 2)) * (1 / 2) ≤ -3 :=
  ff_core (Q := 1) (g := 1 / 2) (gd := -3) (A := 1 / 2) (B := 2) (κ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : -(((1 : ℝ) + 2) / (1 - 1 / 2)) * (1 / 2) = -3 := by norm_num

/-- NO REGIONS: `A = B = 0`, the constant is `κ`, and Theorem FF reads `H0d ≥ -κ H₀` again. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ι → E →ₗ[ℝ] E) (H0d : E →ₗ[ℝ] E) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x)) (x : E) :
    -((κ + 0) / (1 - 0)) *
        inner ℝ x ((∑ l, h l + ∑ X : Empty, (Empty.elim X : E →ₗ[ℝ] E)) x) ≤
      inner ℝ x ((H0d + ∑ X : Empty, (Empty.elim X : E →ₗ[ℝ] E)) x) :=
  (normalForm_form_bounds (𝒳 := Empty) (fun X ↦ X.elim) h H0d (fun X ↦ X.elim)
    (fun X ↦ X.elim) (fun X ↦ X.elim) (fun X ↦ X.elim) hh hκ (fun X ↦ X.elim)
    (fun X ↦ X.elim) (by simp) (by simp) (by norm_num) (by linarith) x).2

/-- FF1 at `P = 0`: it returns the form bound it was given. -/
example (φ : E →ₗ[ℝ] E) {c : ℝ} (hφ : ∀ x y, inner ℝ (φ x) y = inner ℝ x (φ y))
    (hc : ∀ y, inner ℝ y (φ y) ≤ c * inner ℝ y y) (x : E) :
    inner ℝ x (φ x) ≤ c * (inner ℝ x x - inner ℝ x ((0 : E →ₗ[ℝ] E) x)) :=
  form_le_of_annihilates φ 0 hφ (by simp) (by simp) (by simp) hc x

/-- FF1 at `P = 1`: a term that kills everything has a form that is at most zero. -/
example (φ : E →ₗ[ℝ] E) {c : ℝ} (hφ : ∀ x y, inner ℝ (φ x) y = inner ℝ x (φ y))
    (hann : ∀ x, φ x = 0) (hc : ∀ y, inner ℝ y (φ y) ≤ c * inner ℝ y y) (x : E) :
    inner ℝ x (φ x) ≤ 0 := by
  have h := form_le_of_annihilates φ LinearMap.id hφ (by simp) (by simp) (by simpa using hann)
    hc x
  simpa using h

/-- FF2 at `R = P`: `1 - P ≤ 2 (1 - P)`. -/
example (P : E →ₗ[ℝ] E) (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hPP : ∀ x, P (P x) = P x) (x : E) :
    inner ℝ x x - inner ℝ x (P (P x)) ≤
      (inner ℝ x x - inner ℝ x (P x)) + (inner ℝ x x - inner ℝ x (P x)) :=
  one_sub_comp_form_le P P hP hPP hP hPP (fun _ ↦ rfl) x

/-- FF4 on the vacuum (`Ev = 0`): the form of `Gd` on a vector that `G` kills is nonnegative. -/
example {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hA1 : A < 1) (hκB : 0 ≤ κ + B) {v : E}
    (hv : (∑ l, h l + ∑ X, φ X) v = (0 : ℝ) • v) :
    0 ≤ inner ℝ v ((H0d + ∑ X, φd X) v) := by
  have h0 := normalForm_rate_of_eigenvector reg h H0d φ φd a b hh hκ ha hb hA hB hA1 hκB hv
  simpa using h0


/-- FF5 with no remainder (`δ₀ = δ₁ = 0`, `Δ = Δd = 0`) is FF3 again. -/
example {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
    (reg : 𝒳 → Finset ι) (h : ι → E →ₗ[ℝ] E) (H0d : E →ₗ[ℝ] E) (φ φd : 𝒳 → E →ₗ[ℝ] E)
    (a b : 𝒳 → ℝ) {A B κ : ℝ}
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ x, -κ * ∑ l, inner ℝ x (h l x) ≤ inner ℝ x (H0d x))
    (ha : ∀ X x, -(a X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φ X x))
    (hb : ∀ X x, -(b X * ∑ l ∈ reg X, inner ℝ x (h l x)) ≤ inner ℝ x (φd X x))
    (hA : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), a X ≤ A)
    (hB : ∀ l, ∑ X ∈ Finset.univ.filter (fun X ↦ l ∈ reg X), b X ≤ B)
    (hA1 : A < 1) (hκB : 0 ≤ κ + B) (x : E) :
    -((κ + B) / (1 - A)) * inner ℝ x ((∑ l, h l + ∑ X, φ X) x) ≤
      inner ℝ x ((H0d + ∑ X, φd X) x) := by
  have h5 := normalForm_affine_form_bounds reg h H0d 0 0 φ φd a b (δ₀ := 0) (δ₁ := 0) hh hκ ha hb
    hA hB (by simp) (by simp) hA1 hκB x
  simpa using h5

/-- FF6 at its statement: the affine bound of a level. -/
example {ι 𝒳 : Type*} [Fintype ι] [Fintype 𝒳] [DecidableEq ι]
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
      inner ℝ v ((H0d + ∑ X, φd X + Δd) v) :=
  normalForm_affine_rate_of_eigenvector reg h H0d Δ Δd φ φd a b hh hκ ha hb hA hB hΔ hΔd hA1 hκB hv

