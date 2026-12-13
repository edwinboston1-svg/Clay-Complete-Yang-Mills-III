/-
  Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
  Root 891's three rules of a tower of conditional expectations (the centred reduction off a
  clean weight, the multiplicative step for a nonnegative pickup, the recursion over nested
  groups), for a tower whose conditional means are linear and monotone on a CLASS of functions.
-/
import Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D

/-!
# A tower of conditional expectations on a class of functions, and root 891's rules on it

Root 891's structure `CondExpectTower` asks its conditional means to be additive and monotone
on ALL real functions. A conditional mean given by an integral is additive on the integrable
functions only (the integral of a function that is not integrable is 0), so no tower of
integrals is an instance of it. Here the same rules are proved for a tower with a predicate
`Adm` of admissible functions: the class holds the constants, is closed under sums, products
and the conditional means, and linearity, monotonicity and the tower rule are asked on it.

WHAT THE MODULE PROVES.

* `CTR0` (`ClassCondExpectTower`, `ofCondExpectTower`, `adm_smul`, `adm_sub`, `E_sub`,
  `globalE_sub`, `abs_E_le`, `abs_globalE_le`, `E_nonneg`, `E_le_one`). The structure; every
  tower of root 891 is one, with every function admissible; the elementary rules.
* `CTR1` (`abs_E_centred_le_of_two_sided`, `cleanGroup_centered_reduction_on_class`). If
  `|E_m[Φ χ] - c E_m[χ]| ≤ ε E_m[χ]` at every point, with `0 ≤ χ ≤ 1` and `ε ≥ 0`, then
  `|E_m[(Φ - c) χ]| ≤ ε` at every point. THE CENTRED REDUCTION: for admissible `Φ`, `χ₁` with
  `|Φ| ≤ B`, `|c| ≤ B`, `0 ≤ χ₁ ≤ 1` and `|E_1[(Φ - c) χ₁]| ≤ ε₁` at every point, the residual
  `Ψ = (Φ - c)(1 - χ₁)` is admissible, `|Ψ| ≤ 2 B (1 - χ₁)`, and for `M ≥ 1`
  `|(E_M Φ - mean Φ) - (E_M Ψ - mean Ψ)| ≤ 2 ε₁`.
* `CTR2` (`multiplicativeRoughStep_split_bound_on_class`). THE MULTIPLICATIVE STEP: for
  admissible `g ≥ 0`, `0 ≤ χ ≤ 1`, `mean χ ≥ 1/2` and
  `exp(-δ) μ E_m[χ] ≤ E_m[g χ] ≤ exp(δ) μ E_m[χ]` at every point: `μ ≤ 2 exp(δ) mean g`, and
  for `M ≥ m` the centred value of `g` differs from the centred value of `g (1 - χ)` minus `μ`
  times the centred value of `1 - χ` by at most `4 exp(δ) (exp(δ) - 1) mean g`.
* `CTR3` (`nestedRoughGroups_joint_contraction_on_class`). THE RECURSION over `K` nested
  groups with `g (k + 1) = g k (1 - χ k)`:
  `|E_M (g 0) - mean (g 0)| ≤ Σ_{k<K} (4 e^{δ k}(e^{δ k} - 1) + 2 e^{δ k} r_tail k) mean (g k)
  + |E_M (g K) - mean (g K)|`.

THE DOMAIN OF THE THEOREMS. Every tower on a class of functions: maps `E m` and a functional
`globalE` that are linear and monotone on the class, fix the constants, keep the class, and
satisfy `E M (E m f) = E M f` for `m ≤ M` and `globalE (E m f) = globalE f` on it. The rules
are those of root 891, with the admissibility of the functions as hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D

open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D

/-! ## Section 0 (`CTR0`). The structure and its elementary rules -/

/-- A tower of conditional expectations on a class `Adm` of real functions on `Ω`. -/
structure ClassCondExpectTower (Ω : Type*) where
  /-- The admissible functions. -/
  Adm : (Ω → ℝ) → Prop
  /-- The conditional mean of the level `m`. -/
  E : ℕ → (Ω → ℝ) → (Ω → ℝ)
  /-- The mean. -/
  globalE : (Ω → ℝ) → ℝ
  adm_const : ∀ c : ℝ, Adm (fun _ ↦ c)
  adm_add : ∀ {f g : Ω → ℝ}, Adm f → Adm g → Adm (fun x ↦ f x + g x)
  adm_mul : ∀ {f g : Ω → ℝ}, Adm f → Adm g → Adm (fun x ↦ f x * g x)
  adm_E : ∀ (m : ℕ) {f : Ω → ℝ}, Adm f → Adm (E m f)
  E_const : ∀ (m : ℕ) (c : ℝ) (ω : Ω), E m (fun _ ↦ c) ω = c
  globalE_const : ∀ c : ℝ, globalE (fun _ ↦ c) = c
  E_add : ∀ (m : ℕ) {f g : Ω → ℝ}, Adm f → Adm g → ∀ ω : Ω,
    E m (fun x ↦ f x + g x) ω = E m f ω + E m g ω
  globalE_add : ∀ {f g : Ω → ℝ}, Adm f → Adm g →
    globalE (fun x ↦ f x + g x) = globalE f + globalE g
  E_smul : ∀ (m : ℕ) (c : ℝ) {f : Ω → ℝ}, Adm f → ∀ ω : Ω,
    E m (fun x ↦ c * f x) ω = c * E m f ω
  globalE_smul : ∀ (c : ℝ) {f : Ω → ℝ}, Adm f →
    globalE (fun x ↦ c * f x) = c * globalE f
  E_mono : ∀ (m : ℕ) {f g : Ω → ℝ}, Adm f → Adm g → (∀ x, f x ≤ g x) →
    ∀ ω : Ω, E m f ω ≤ E m g ω
  globalE_mono : ∀ {f g : Ω → ℝ}, Adm f → Adm g → (∀ x, f x ≤ g x) →
    globalE f ≤ globalE g
  E_tower : ∀ {m M : ℕ}, m ≤ M → ∀ {f : Ω → ℝ}, Adm f → ∀ ω : Ω,
    E M (E m f) ω = E M f ω
  globalE_tower : ∀ (m : ℕ) {f : Ω → ℝ}, Adm f → globalE (E m f) = globalE f

/-- **`CTR0` (`ofCondExpectTower`).** Every tower of root 891 is a tower on the class of all
    functions. -/
def ofCondExpectTower {Ω : Type*} (T : CondExpectTower Ω) : ClassCondExpectTower Ω where
  Adm := fun _ ↦ True
  E := T.E
  globalE := T.globalE
  adm_const := fun _ ↦ trivial
  adm_add := fun _ _ ↦ trivial
  adm_mul := fun _ _ ↦ trivial
  adm_E := fun _ _ _ ↦ trivial
  E_const := T.E_const
  globalE_const := T.globalE_const
  E_add := fun m f g _ _ ω ↦ T.E_add m f g ω
  globalE_add := fun {f g} _ _ ↦ T.globalE_add f g
  E_smul := fun m c f _ ω ↦ T.E_smul m c f ω
  globalE_smul := fun c f _ ↦ T.globalE_smul c f
  E_mono := fun m _ _ _ _ h ω ↦ T.E_mono m h ω
  globalE_mono := fun _ _ h ↦ T.globalE_mono h
  E_tower := fun hmM f _ ω ↦ T.E_tower hmM f ω
  globalE_tower := fun m f _ ↦ T.globalE_tower m f

namespace ClassCondExpectTower

variable {Ω : Type*} (T : ClassCondExpectTower Ω)

/-- A constant multiple of an admissible function is admissible. -/
theorem adm_smul (c : ℝ) {f : Ω → ℝ} (hf : T.Adm f) : T.Adm (fun x ↦ c * f x) :=
  T.adm_mul (T.adm_const c) hf

/-- A difference of admissible functions is admissible. -/
theorem adm_sub {f g : Ω → ℝ} (hf : T.Adm f) (hg : T.Adm g) :
    T.Adm (fun x ↦ f x - g x) := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x
    ring
  rw [heq]
  exact T.adm_add hf (T.adm_smul (-1) hg)

/-- The conditional mean of a difference. -/
theorem E_sub (m : ℕ) {f g : Ω → ℝ} (hf : T.Adm f) (hg : T.Adm g) (ω : Ω) :
    T.E m (fun x ↦ f x - g x) ω = T.E m f ω - T.E m g ω := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x
    ring
  rw [heq, T.E_add m hf (T.adm_smul (-1) hg), T.E_smul m (-1) hg]
  ring

/-- The mean of a difference. -/
theorem globalE_sub {f g : Ω → ℝ} (hf : T.Adm f) (hg : T.Adm g) :
    T.globalE (fun x ↦ f x - g x) = T.globalE f - T.globalE g := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℝ) * g x := by
    funext x
    ring
  rw [heq, T.globalE_add hf (T.adm_smul (-1) hg), T.globalE_smul (-1) hg]
  ring

/-- The conditional mean of a function bounded by `C` is bounded by `C`. -/
theorem abs_E_le (m : ℕ) {f : Ω → ℝ} {C : ℝ} (hf : T.Adm f) (hb : ∀ x, |f x| ≤ C) (ω : Ω) :
    |T.E m f ω| ≤ C := by
  have h1 := T.E_mono m (T.adm_const (-C)) hf (fun x ↦ (abs_le.mp (hb x)).1) ω
  rw [T.E_const] at h1
  have h2 := T.E_mono m hf (T.adm_const C) (fun x ↦ (abs_le.mp (hb x)).2) ω
  rw [T.E_const] at h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- The mean of a function bounded by `C` is bounded by `C`. -/
theorem abs_globalE_le {f : Ω → ℝ} {C : ℝ} (hf : T.Adm f) (hb : ∀ x, |f x| ≤ C) :
    |T.globalE f| ≤ C := by
  have h1 := T.globalE_mono (T.adm_const (-C)) hf (fun x ↦ (abs_le.mp (hb x)).1)
  rw [T.globalE_const] at h1
  have h2 := T.globalE_mono hf (T.adm_const C) (fun x ↦ (abs_le.mp (hb x)).2)
  rw [T.globalE_const] at h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- The conditional mean of a nonnegative admissible function is nonnegative. -/
theorem E_nonneg (m : ℕ) {f : Ω → ℝ} (hf : T.Adm f) (h0 : ∀ x, 0 ≤ f x) (ω : Ω) :
    0 ≤ T.E m f ω := by
  have h := T.E_mono m (T.adm_const 0) hf h0 ω
  rwa [T.E_const] at h

/-- The conditional mean of an admissible function below `1` is below `1`. -/
theorem E_le_one (m : ℕ) {f : Ω → ℝ} (hf : T.Adm f) (h1 : ∀ x, f x ≤ 1) (ω : Ω) :
    T.E m f ω ≤ 1 := by
  have h := T.E_mono m hf (T.adm_const 1) h1 ω
  rwa [T.E_const] at h

end ClassCondExpectTower

/-! ## Section 1 (`CTR1`). The centred reduction -/

/-- **`CTR1` (`abs_E_centred_le_of_two_sided`).** From the centred form relative to the
    conditional weight of the cutoff to the centred form itself. -/
theorem abs_E_centred_le_of_two_sided {Ω : Type*} (T : ClassCondExpectTower Ω) (m : ℕ)
    {Φ χ : Ω → ℝ} {c ε : ℝ} (hΦa : T.Adm Φ) (hχa : T.Adm χ)
    (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1) (hε : 0 ≤ ε)
    (h : ∀ ω₀, |T.E m (fun ω ↦ Φ ω * χ ω) ω₀ - c * T.E m χ ω₀| ≤ ε * T.E m χ ω₀) :
    ∀ ω₀, |T.E m (fun ω ↦ (Φ ω - c) * χ ω) ω₀| ≤ ε := by
  intro ω₀
  have hΦχ_a : T.Adm (fun ω ↦ Φ ω * χ ω) := T.adm_mul hΦa hχa
  have hcχ_a : T.Adm (fun ω ↦ c * χ ω) := T.adm_smul c hχa
  have heq : (fun ω ↦ (Φ ω - c) * χ ω) = fun ω ↦ Φ ω * χ ω - c * χ ω := by
    funext ω
    ring
  rw [heq, T.E_sub m hΦχ_a hcχ_a, T.E_smul m c hχa]
  have h1 := T.E_le_one m hχa (fun ω ↦ (hχ ω).2) ω₀
  exact (h ω₀).trans (mul_le_of_le_one_right hε h1)

/-- **`CTR1` (`cleanGroup_centered_reduction_on_class`).** THE CENTRED REDUCTION OFF A CLEAN
    WEIGHT, ON A CLASS OF FUNCTIONS. -/
theorem cleanGroup_centered_reduction_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    {Φ χ₁ : Ω → ℝ} {B c ε₁ : ℝ} (hΦa : T.Adm Φ) (hχa : T.Adm χ₁)
    (hΦ : ∀ ω, |Φ ω| ≤ B) (hc : |c| ≤ B)
    (hχ : ∀ ω, 0 ≤ χ₁ ω ∧ χ₁ ω ≤ 1)
    (hclean : ∀ ω₀, |T.E 1 (fun ω ↦ (Φ ω - c) * χ₁ ω) ω₀| ≤ ε₁) :
    let Ψ : Ω → ℝ := fun ω ↦ (Φ ω - c) * (1 - χ₁ ω)
    T.Adm Ψ ∧
    (∀ ω, |Ψ ω| ≤ 2 * B * (1 - χ₁ ω)) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ ω₀ : Ω,
      |((T.E M Φ ω₀ - T.globalE Φ) - (T.E M Ψ ω₀ - T.globalE Ψ))| ≤ 2 * ε₁) := by
  intro Ψ
  have hΦc_a : T.Adm (fun ω ↦ Φ ω - c) := T.adm_sub hΦa (T.adm_const c)
  have h1χ_a : T.Adm (fun ω ↦ 1 - χ₁ ω) := T.adm_sub (T.adm_const 1) hχa
  have hΨ_a : T.Adm Ψ := T.adm_mul hΦc_a h1χ_a
  let g_c : Ω → ℝ := fun ω ↦ (Φ ω - c) * χ₁ ω
  have hgc_a : T.Adm g_c := T.adm_mul hΦc_a hχa
  refine ⟨hΨ_a, fun ω ↦ ?_, fun {M} hM ω₀ ↦ ?_⟩
  · dsimp only [Ψ]
    have h1 : 0 ≤ 1 - χ₁ ω := by linarith [(hχ ω).2]
    rw [abs_mul, abs_of_nonneg h1]
    have h2 : |Φ ω - c| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hΦ ω, hc])
    exact mul_le_mul_of_nonneg_right h2 h1
  · have hcg_a : T.Adm (fun ω ↦ c + g_c ω) := T.adm_add (T.adm_const c) hgc_a
    have hdecomp : Φ = fun ω ↦ (c + g_c ω) + Ψ ω := by
      funext ω
      dsimp only [g_c, Ψ]
      ring
    have hEM : T.E M Φ ω₀ = c + T.E M g_c ω₀ + T.E M Ψ ω₀ := by
      conv_lhs => rw [hdecomp]
      rw [T.E_add M hcg_a hΨ_a, T.E_add M (T.adm_const c) hgc_a, T.E_const]
    have hgE : T.globalE Φ = c + T.globalE g_c + T.globalE Ψ := by
      conv_lhs => rw [hdecomp]
      rw [T.globalE_add hcg_a hΨ_a, T.globalE_add (T.adm_const c) hgc_a, T.globalE_const]
    have hdiff : (T.E M Φ ω₀ - T.globalE Φ) - (T.E M Ψ ω₀ - T.globalE Ψ) =
        T.E M g_c ω₀ - T.globalE g_c := by
      rw [hEM, hgE]
      ring
    rw [hdiff, ← T.E_tower hM hgc_a ω₀, ← T.globalE_tower 1 hgc_a]
    have b1 : |T.E M (T.E 1 g_c) ω₀| ≤ ε₁ := T.abs_E_le M (T.adm_E 1 hgc_a) hclean ω₀
    have b2 : |T.globalE (T.E 1 g_c)| ≤ ε₁ := T.abs_globalE_le (T.adm_E 1 hgc_a) hclean
    exact (abs_sub _ _).trans (by linarith)

/-! ## Section 2 (`CTR2`). The multiplicative step -/

/-- **`CTR2` (`multiplicativeRoughStep_split_bound_on_class`).** THE MULTIPLICATIVE STEP FOR A
    NONNEGATIVE PICKUP, ON A CLASS OF FUNCTIONS. -/
theorem multiplicativeRoughStep_split_bound_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m : ℕ) {g χ : Ω → ℝ} {μ_g δ : ℝ} (hga : T.Adm g) (hχa : T.Adm χ)
    (hμ : 0 ≤ μ_g) (hδ : 0 ≤ δ)
    (hg : ∀ ω, 0 ≤ g ω) (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1)
    (hχ_half : (1 / 2 : ℝ) ≤ T.globalE χ)
    (hlo : ∀ ω₀,
      Real.exp (-δ) * μ_g * T.E m χ ω₀ ≤ T.E m (fun ω ↦ g ω * χ ω) ω₀)
    (hhi : ∀ ω₀,
      T.E m (fun ω ↦ g ω * χ ω) ω₀ ≤ Real.exp δ * μ_g * T.E m χ ω₀) :
    μ_g ≤ 2 * Real.exp δ * T.globalE g ∧
    (∀ {M : ℕ}, m ≤ M → ∀ ω₀ : Ω,
      |((T.E M g ω₀ - T.globalE g) -
          ((T.E M (fun ω ↦ g ω * (1 - χ ω)) ω₀ -
              T.globalE (fun ω ↦ g ω * (1 - χ ω))) -
            μ_g * (T.E M (fun ω ↦ 1 - χ ω) ω₀ -
              T.globalE (fun ω ↦ 1 - χ ω))))| ≤
        4 * Real.exp δ * (Real.exp δ - 1) * T.globalE g) := by
  have hgχ_a : T.Adm (fun ω ↦ g ω * χ ω) := T.adm_mul hga hχa
  have hEχ_a : T.Adm (T.E m χ) := T.adm_E m hχa
  have hμ_le : μ_g ≤ 2 * Real.exp δ * T.globalE g := by
    have hm1 : T.globalE (fun ω₀ ↦ (Real.exp (-δ) * μ_g) * T.E m χ ω₀) ≤
        T.globalE (T.E m (fun ω ↦ g ω * χ ω)) :=
      T.globalE_mono (T.adm_smul (Real.exp (-δ) * μ_g) hEχ_a) (T.adm_E m hgχ_a) hlo
    rw [T.globalE_smul (Real.exp (-δ) * μ_g) hEχ_a, T.globalE_tower m hχa,
      T.globalE_tower m hgχ_a] at hm1
    have hm2 : T.globalE (fun ω ↦ g ω * χ ω) ≤ T.globalE g :=
      T.globalE_mono hgχ_a hga fun ω ↦ by
        nlinarith [hg ω, (hχ ω).1, (hχ ω).2]
    have hge : (Real.exp (-δ) * μ_g) * (1 / 2 : ℝ) ≤ T.globalE g :=
      (mul_le_mul_of_nonneg_left hχ_half (by positivity)).trans (hm1.trans hm2)
    have hexp_cancel : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 2 * Real.exp δ)
    linarith [show (2 * Real.exp δ) * ((Real.exp (-δ) * μ_g) * (1 / 2 : ℝ)) =
      (Real.exp δ * Real.exp (-δ)) * μ_g by ring,
      show (Real.exp δ * Real.exp (-δ)) * μ_g = μ_g by rw [hexp_cancel, one_mul]]
  refine ⟨hμ_le, fun {M} hmM ω₀ ↦ ?_⟩
  let g_cl : Ω → ℝ := fun ω ↦ (g ω - μ_g) * χ ω
  let g_jt : Ω → ℝ := fun ω ↦ g ω * (1 - χ ω)
  let r_ch : Ω → ℝ := fun ω ↦ 1 - χ ω
  have hμχ_a : T.Adm (fun ω ↦ μ_g * χ ω) := T.adm_smul μ_g hχa
  have hgcl_a : T.Adm g_cl := T.adm_mul (T.adm_sub hga (T.adm_const μ_g)) hχa
  have hrch_a : T.Adm r_ch := T.adm_sub (T.adm_const 1) hχa
  have hgjt_a : T.Adm g_jt := T.adm_mul hga hrch_a
  have hpt_cl : ∀ x : Ω, |T.E m g_cl x| ≤
      2 * Real.exp δ * (Real.exp δ - 1) * T.globalE g := fun x ↦ by
    have hEχ_nn : 0 ≤ T.E m χ x := T.E_nonneg m hχa (fun ω ↦ (hχ ω).1) x
    have hEχ_le1 : T.E m χ x ≤ 1 := T.E_le_one m hχa (fun ω ↦ (hχ ω).2) x
    have hexp_eq : T.E m g_cl x =
        T.E m (fun ω ↦ g ω * χ ω) x - μ_g * T.E m χ x := by
      have hsub : g_cl = fun ω ↦ g ω * χ ω - μ_g * χ ω := by
        funext ω
        dsimp only [g_cl]
        ring
      rw [hsub, T.E_sub m hgχ_a hμχ_a, T.E_smul m μ_g hχa]
    have hinv_diff : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
      have hprod : Real.exp (-δ) * (Real.exp δ - 1) = 1 - Real.exp (-δ) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hle1 : Real.exp (-δ) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hnn : 0 ≤ Real.exp δ - 1 := by
        linarith [Real.one_le_exp hδ]
      nlinarith
    have hub : T.E m g_cl x ≤ (Real.exp δ - 1) * μ_g * T.E m χ x := by
      linarith [hhi x]
    have hlb : -((Real.exp δ - 1) * μ_g * T.E m χ x) ≤ T.E m g_cl x := by
      have hm := mul_le_mul_of_nonneg_right hinv_diff (mul_nonneg hμ hEχ_nn)
      linarith [hlo x]
    have habs1 : |T.E m g_cl x| ≤ (Real.exp δ - 1) * μ_g * T.E m χ x :=
      abs_le.mpr ⟨hlb, hub⟩
    have hnn_fac : 0 ≤ Real.exp δ - 1 := by linarith [Real.one_le_exp hδ]
    have habs2 : (Real.exp δ - 1) * μ_g * T.E m χ x ≤ (Real.exp δ - 1) * μ_g :=
      mul_le_of_le_one_right (mul_nonneg hnn_fac hμ) hEχ_le1
    have habs3 : (Real.exp δ - 1) * μ_g ≤
        (Real.exp δ - 1) * (2 * Real.exp δ * T.globalE g) :=
      mul_le_mul_of_nonneg_left hμ_le hnn_fac
    linarith
  have hμr_a : T.Adm (fun ω ↦ μ_g * r_ch ω) := T.adm_smul μ_g hrch_a
  have hA1 : T.Adm (fun ω ↦ μ_g + g_cl ω) := T.adm_add (T.adm_const μ_g) hgcl_a
  have hA2 : T.Adm (fun ω ↦ g_jt ω - μ_g * r_ch ω) := T.adm_sub hgjt_a hμr_a
  have hdecomp : g = fun ω ↦ (μ_g + g_cl ω) + (g_jt ω - μ_g * r_ch ω) := by
    funext ω
    dsimp only [g_cl, g_jt, r_ch]
    ring
  have hEM : T.E M g ω₀ =
      μ_g + T.E M g_cl ω₀ + (T.E M g_jt ω₀ - μ_g * T.E M r_ch ω₀) := by
    conv_lhs => rw [hdecomp]
    rw [T.E_add M hA1 hA2, T.E_add M (T.adm_const μ_g) hgcl_a, T.E_const,
      T.E_sub M hgjt_a hμr_a, T.E_smul M μ_g hrch_a]
  have hgE : T.globalE g =
      μ_g + T.globalE g_cl + (T.globalE g_jt - μ_g * T.globalE r_ch) := by
    conv_lhs => rw [hdecomp]
    rw [T.globalE_add hA1 hA2, T.globalE_add (T.adm_const μ_g) hgcl_a, T.globalE_const,
      T.globalE_sub hgjt_a hμr_a, T.globalE_smul μ_g hrch_a]
  have hdiff : (T.E M g ω₀ - T.globalE g) -
      ((T.E M g_jt ω₀ - T.globalE g_jt) -
        μ_g * (T.E M r_ch ω₀ - T.globalE r_ch)) =
      T.E M g_cl ω₀ - T.globalE g_cl := by
    rw [hEM, hgE]
    ring
  dsimp only [g_jt, r_ch] at hdiff
  rw [hdiff, ← T.E_tower hmM hgcl_a ω₀, ← T.globalE_tower m hgcl_a]
  have b1 := T.abs_E_le M (T.adm_E m hgcl_a) hpt_cl ω₀
  have b2 := T.abs_globalE_le (T.adm_E m hgcl_a) hpt_cl
  exact (abs_sub _ _).trans (by linarith)

/-! ## Section 3 (`CTR3`). The recursion over nested groups -/

/-- **`CTR3` (`nestedRoughGroups_joint_contraction_on_class`).** THE RECURSION OVER `K` NESTED
    GROUPS, ON A CLASS OF FUNCTIONS. -/
theorem nestedRoughGroups_joint_contraction_on_class {Ω : Type*} (T : ClassCondExpectTower Ω)
    (m : ℕ) {g χ : ℕ → Ω → ℝ} {μ_seq δ r_tail : ℕ → ℝ}
    (hg0a : T.Adm (g 0)) (hχa : ∀ k, T.Adm (χ k))
    (hg0 : ∀ ω, 0 ≤ g 0 ω)
    (hstep_def : ∀ (k : ℕ) (ω : Ω), g (k + 1) ω = g k ω * (1 - χ k ω))
    (hχ : ∀ (k : ℕ) (ω : Ω), 0 ≤ χ k ω ∧ χ k ω ≤ 1)
    (hμ : ∀ k, 0 ≤ μ_seq k) (hδ : ∀ k, 0 ≤ δ k)
    (hχ_half : ∀ k, (1 / 2 : ℝ) ≤ T.globalE (χ k))
    (hlo : ∀ (k : ℕ) (ω₀ : Ω),
      Real.exp (-δ k) * μ_seq k * T.E (m + k) (χ k) ω₀ ≤
        T.E (m + k) (fun ω ↦ g k ω * χ k ω) ω₀)
    (hhi : ∀ (k : ℕ) (ω₀ : Ω),
      T.E (m + k) (fun ω ↦ g k ω * χ k ω) ω₀ ≤
        Real.exp (δ k) * μ_seq k * T.E (m + k) (χ k) ω₀) :
    ∀ (K : ℕ) {M : ℕ}, m + K ≤ M → ∀ ω₀ : Ω,
      (∀ k < K,
        |T.E M (fun ω ↦ 1 - χ k ω) ω₀ -
          T.globalE (fun ω ↦ 1 - χ k ω)| ≤ r_tail k) →
      |T.E M (g 0) ω₀ - T.globalE (g 0)| ≤
        (∑ k ∈ Finset.range K,
          (4 * Real.exp (δ k) * (Real.exp (δ k) - 1) +
            2 * Real.exp (δ k) * r_tail k) * T.globalE (g k)) +
        |T.E M (g K) ω₀ - T.globalE (g K)| := by
  have hg_nn : ∀ (k : ℕ) (ω : Ω), 0 ≤ g k ω := by
    intro k
    induction k with
    | zero => exact hg0
    | succ k ih =>
        intro ω
        rw [hstep_def k ω]
        exact mul_nonneg (ih ω) (by linarith [(hχ k ω).2])
  have hg_a : ∀ k : ℕ, T.Adm (g k) := by
    intro k
    induction k with
    | zero => exact hg0a
    | succ k ih =>
        have heq : g (k + 1) = fun ω ↦ g k ω * (1 - χ k ω) := funext (hstep_def k)
        rw [heq]
        exact T.adm_mul ih (T.adm_sub (T.adm_const 1) (hχa k))
  intro K
  induction K with
  | zero =>
      intro M _ ω₀ _
      simp
  | succ K ih =>
      intro M hM ω₀ htail
      have hMK : m + K ≤ M := by omega
      have prev := ih hMK ω₀ (fun k hk ↦ htail k (Nat.lt_succ_of_lt hk))
      have hsp := multiplicativeRoughStep_split_bound_on_class T (m + K) (hg_a K) (hχa K)
        (hμ K) (hδ K) (hg_nn K) (hχ K) (hχ_half K) (hlo K) (hhi K)
      have hK_bd := hsp.2 hMK ω₀
      have hg_next : (fun ω ↦ g K ω * (1 - χ K ω)) = g (K + 1) := by
        funext ω
        exact (hstep_def K ω).symm
      rw [hg_next] at hK_bd
      have hrt_K := htail K (Nat.lt_succ_self K)
      have hgK_nn : 0 ≤ T.globalE (g K) := by
        have h0 := T.globalE_mono (T.adm_const 0) (hg_a K) (hg_nn K)
        rwa [T.globalE_const] at h0
      have hμ_prod : |μ_seq K * (T.E M (fun ω ↦ 1 - χ K ω) ω₀ -
            T.globalE (fun ω ↦ 1 - χ K ω))| ≤
          (2 * Real.exp (δ K) * r_tail K) * T.globalE (g K) := by
        rw [abs_mul, abs_of_nonneg (hμ K)]
        have hm1 := mul_le_mul hsp.1 hrt_K (abs_nonneg _) (by positivity)
        linarith [show (2 * Real.exp (δ K) * T.globalE (g K)) * r_tail K =
          (2 * Real.exp (δ K) * r_tail K) * T.globalE (g K) by ring]
      have htri : |T.E M (g K) ω₀ - T.globalE (g K)| ≤
          (4 * Real.exp (δ K) * (Real.exp (δ K) - 1) +
            2 * Real.exp (δ K) * r_tail K) * T.globalE (g K) +
          |T.E M (g (K + 1)) ω₀ - T.globalE (g (K + 1))| := by
        set X := T.E M (g K) ω₀ - T.globalE (g K)
        set Y := T.E M (g (K + 1)) ω₀ - T.globalE (g (K + 1))
        set Z := μ_seq K * (T.E M (fun ω ↦ 1 - χ K ω) ω₀ -
          T.globalE (fun ω ↦ 1 - χ K ω))
        have hid : X = (X - (Y - Z)) + Y - Z := by ring
        have h1 : |X| ≤ |X - (Y - Z)| + |Y| + |Z| := by
          conv_lhs => rw [hid]
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      rw [Finset.sum_range_succ]
      linarith

end Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
