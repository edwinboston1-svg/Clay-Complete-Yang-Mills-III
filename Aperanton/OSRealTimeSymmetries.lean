/-
  Aperanton/OSRealTimeSymmetries.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7,
    third module: the symmetries that fix the time.

  Serves: `DOCS/III-CHRONOSTROPHE-ADDENDUM-II-THE-SYMMETRIES-THAT-FIX-THE-TIME.md`.

  What is built on `Aperanton/OSRealTimeReconstruction.lean`:
    1. `eq_of_eq_ofReal_of_differentiableOn`: two functions holomorphic on the right half plane
       that agree on the positive reals agree; `commute_evo_of_commute_real`: an operator that
       commutes with the real powers of a positive contraction commutes with the whole evolution
       on the closed right half plane;
    2. `osSymmOp D α hα`: a linear map that preserves the OS form acts on the OS Hilbert space by
       an operator that preserves the inner product; if it commutes with the Euclidean shift it
       commutes with `osEvolve D z` for every `0 ≤ Re z`, in particular with the real-time
       evolution (`osSymmOp_commute_osEvolve`, `osSymmOp_commute_osRealTime`);
    3. `IsTimeFixingSymm 𝔇 σ`: an algebra map of the observables of a Euclidean datum that
       preserves the expectation, commutes with the reflection and the time translations and
       maps the observables of positive time to themselves; `symmOp 𝔇 h` its operator; the
       covariance of the fields of the bounded time-zero observables (`symmOp_tzOp`);
    4. `isTimeFixingSymm_tr4`: the space translations of a datum are such symmetries once they
       map the observables of positive time to themselves.

  Scope (Law 51). Classical (Osterwalder–Schrader 1973), `W = 0`; the claim is the build. The
  stability of `Pos` under the space translations is a hypothesis: `EuclideanDatum` asks it for
  the time translations only. The rotations that mix time and space, hence the boosts, are not
  treated; nothing here is the Lorentz invariance or the locality of `ClayYangMillsDefs`.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.OSRealTimeReconstruction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.OSRealTime

noncomputable section

section Abstract

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Two functions holomorphic on the open right half plane that agree on the positive reals
agree on the half plane. -/
theorem eq_of_eq_ofReal_of_differentiableOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {F G : ℂ → X} (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.re})
    (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.re})
    (h : ∀ t : ℝ, 0 < t → F (t : ℂ) = G (t : ℂ)) {z : ℂ} (hz : 0 < z.re) : F z = G z := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show (0 : ℝ) < (1 : ℂ).re
    rw [Complex.one_re]
    exact one_pos
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z :=
    tendsto_ofReal_seq.frequently
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ h _ (by positivity)))
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hU) hconn h1
    hfreq hz

/-- An operator that commutes with the real powers of a positive contraction commutes with the
whole evolution on the closed right half plane. -/
theorem commute_evo_of_commute_real {A W : K →L[ℂ] K} (hA : 0 ≤ A) (hA1 : ‖A‖ ≤ 1)
    (hW : ∀ t : ℝ, 0 < t → W * hpow A (t : ℂ) = hpow A (t : ℂ) * W) {z : ℂ} (hz : 0 ≤ z.re) :
    W * evo A z = evo A z * W := by
  have hpos : ∀ {w : ℂ}, 0 < w.re → W * hpow A w = hpow A w * W := by
    intro w hw
    exact eq_of_eq_ofReal_of_differentiableOn
      (F := fun w ↦ W * hpow A w) (G := fun w ↦ hpow A w * W)
      ((differentiableOn_hpow hA hA1).const_mul W) ((differentiableOn_hpow hA hA1).mul_const W)
      hW hw
  rcases hz.eq_or_lt with h0 | hp
  · rw [evo_of_re_eq_zero h0.symm]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    show W (bdryOp A z.im x) = bdryOp A z.im (W x)
    have h1 : Tendsto (fun ε : ℝ ↦ W (hpow A ⟨ε, z.im⟩ x)) (𝓝[>] (0 : ℝ))
        (𝓝 (W (bdryOp A z.im x))) :=
      (W.continuous.tendsto _).comp (tendsto_bdryOp hA hA1 z.im x)
    refine tendsto_nhds_unique h1 ((tendsto_bdryOp hA hA1 z.im (W x)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h2 := hpos (w := ⟨ε, z.im⟩) (Set.mem_Ioi.mp hε)
    exact (congrArg (fun T : K →L[ℂ] K ↦ T x) h2).symm
  · rw [evo_of_pos hp]
    exact hpos hp

end Abstract

section OSSymmetry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The operator of the OS Hilbert space induced by a linear map that preserves the OS
form.** -/
def osSymmOp (D : OSData E) (α : E →ₗ[ℝ] E) (hα : ∀ x y, D.S (α x) (α y) = D.S x y) :
    OSHilbert D →L[ℝ] OSHilbert D :=
  osOp D α 1 zero_le_one (fun x ↦ by rw [hα, one_pow, one_mul])

theorem osSymmOp_embed (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y) (x : E) :
    osSymmOp D α hα (osEmbed D x) = osEmbed D (α x) :=
  osOp_embed _ _ _ _ _ x

/-- It preserves the inner product. -/
theorem inner_osSymmOp (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y) (φ ψ : OSHilbert D) :
    ⟪osSymmOp D α hα φ, osSymmOp D α hα ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ := by
  induction φ, ψ using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (UniformSpace.Completion.Continuous.inner (by fun_prop) (by fun_prop))
      (UniformSpace.Completion.Continuous.inner continuous_fst continuous_snd)
  | ih q₁ q₂ =>
    refine Quotient.inductionOn₂' q₁ q₂ fun x y ↦ ?_
    change ⟪osSymmOp D α hα (osEmbed D x), osSymmOp D α hα (osEmbed D y)⟫_ℝ =
      ⟪osEmbed D x, osEmbed D y⟫_ℝ
    rw [osSymmOp_embed, osSymmOp_embed, osEmbed_inner, osEmbed_inner, hα]

/-- It preserves the norm. -/
theorem norm_osSymmOp (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y) (ψ : OSHilbert D) :
    ‖osSymmOp D α hα ψ‖ = ‖ψ‖ := by
  have h := inner_osSymmOp D α hα ψ ψ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Two form-preserving maps inverse to each other give operators inverse to each other. -/
theorem osSymmOp_mul_of_comp_eq_id (D : OSData E) {α β : E →ₗ[ℝ] E}
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y) (hβ : ∀ x y, D.S (β x) (β y) = D.S x y)
    (h : ∀ x, α (β x) = x) : osSymmOp D α hα * osSymmOp D β hβ = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osSymmOp D α hα (osSymmOp D β hβ (osEmbed D x)) = osEmbed D x
    rw [osSymmOp_embed, osSymmOp_embed, h]

/-- If the map commutes with the Euclidean shift, its operator commutes with the semigroup. -/
theorem osSymmOp_semigroup (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y)
    (hshift : ∀ {t : ℝ}, 0 ≤ t → ∀ x, α (D.shift t x) = D.shift t (α x)) {t : ℝ} (ht : 0 ≤ t) :
    osSymmOp D α hα * osSemigroup D t = osSemigroup D t * osSymmOp D α hα := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osSymmOp D α hα (osSemigroup D t (osEmbed D x)) =
      osSemigroup D t (osSymmOp D α hα (osEmbed D x))
    rw [osSemigroup_embed D ht, osSymmOp_embed, osSymmOp_embed, osSemigroup_embed D ht,
      hshift ht]

theorem osSymmOp_vacuum (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y) (hu : α D.u0 = D.u0) :
    osSymmOp D α hα (osVacuum D) = osVacuum D := by
  rw [osVacuum, osSymmOp_embed, hu]

/-- **A symmetry of the OS data that commutes with the Euclidean shift commutes with the whole
evolution** on the closed right half plane. -/
theorem osSymmOp_commute_osEvolve (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y)
    (hshift : ∀ {t : ℝ}, 0 ≤ t → ∀ x, α (D.shift t x) = D.shift t (α x)) {z : ℂ}
    (hz : 0 ≤ z.re) :
    Cx.map (osSymmOp D α hα) * osEvolve D z = osEvolve D z * Cx.map (osSymmOp D α hα) := by
  refine commute_evo_of_commute_real (osGen_nonneg D) (osGen_norm_le D) (fun t ht ↦ ?_) hz
  rw [hpow_osGen_ofReal D ht, ← Cx.map_mul, ← Cx.map_mul,
    osSymmOp_semigroup D α hα hshift ht.le]

/-- In particular it commutes with the real-time evolution. -/
theorem osSymmOp_commute_osRealTime (D : OSData E) (α : E →ₗ[ℝ] E)
    (hα : ∀ x y, D.S (α x) (α y) = D.S x y)
    (hshift : ∀ {t : ℝ}, 0 ≤ t → ∀ x, α (D.shift t x) = D.shift t (α x)) (t : ℝ) :
    Cx.map (osSymmOp D α hα) * osRealTime D t = osRealTime D t * Cx.map (osSymmOp D α hα) := by
  have h := osSymmOp_commute_osEvolve D α hα hshift (z := ⟨0, t⟩) le_rfl
  rwa [osEvolve_imag] at h

end OSSymmetry

section DatumSymmetry

variable (𝔇 : EuclideanDatum)

/-- **A symmetry of a Euclidean datum that fixes the time**: an algebra map of the observables
that preserves the expectation, commutes with the reflection and with the time translations, and
maps the observables of positive time to themselves. -/
structure IsTimeFixingSymm (σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs) : Prop where
  ev_eq : ∀ a : 𝔇.Obs, 𝔇.ev (σ a) = 𝔇.ev a
  refl_comm : ∀ a : 𝔇.Obs, σ (𝔇.refl a) = 𝔇.refl (σ a)
  trans_comm : ∀ (t : ℝ) (a : 𝔇.Obs), σ (𝔇.trans t a) = 𝔇.trans t (σ a)
  pos : ∀ a ∈ 𝔇.Pos, σ a ∈ 𝔇.Pos

/-- The action of such a symmetry on the observables of positive time. -/
def symmPos {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) : 𝔇.Pos →ₗ[ℝ] 𝔇.Pos where
  toFun x := ⟨σ (x : 𝔇.Obs), h.pos _ x.2⟩
  map_add' x y := Subtype.ext (map_add σ _ _)
  map_smul' c x := Subtype.ext (map_smul σ c _)

theorem symmPos_coe {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) (x : 𝔇.Pos) :
    ((symmPos 𝔇 h x : 𝔇.Pos) : 𝔇.Obs) = σ (x : 𝔇.Obs) := rfl

theorem symmPos_form {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) (x y : 𝔇.Pos) :
    𝔇.toOSData.S (symmPos 𝔇 h x) (symmPos 𝔇 h y) = 𝔇.toOSData.S x y := by
  show 𝔇.ev (𝔇.refl (σ (x : 𝔇.Obs)) * σ (y : 𝔇.Obs)) =
    𝔇.ev (𝔇.refl (x : 𝔇.Obs) * (y : 𝔇.Obs))
  rw [← h.refl_comm, ← map_mul σ, h.ev_eq]

theorem symmPos_shift {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) (t : ℝ) (x : 𝔇.Pos) :
    symmPos 𝔇 h (𝔇.toOSData.shift t x) = 𝔇.toOSData.shift t (symmPos 𝔇 h x) :=
  Subtype.ext (h.trans_comm _ _)

/-- **The operator of a symmetry that fixes the time** on the OS Hilbert space of the datum. -/
def symmOp {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) :
    OSHilbert 𝔇.toOSData →L[ℝ] OSHilbert 𝔇.toOSData :=
  osSymmOp 𝔇.toOSData (symmPos 𝔇 h) (symmPos_form 𝔇 h)

theorem symmOp_embed {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) (x : 𝔇.Pos) :
    symmOp 𝔇 h (osEmbed 𝔇.toOSData x) = osEmbed 𝔇.toOSData (symmPos 𝔇 h x) :=
  osSymmOp_embed _ _ _ x

theorem inner_symmOp {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ)
    (φ ψ : OSHilbert 𝔇.toOSData) : ⟪symmOp 𝔇 h φ, symmOp 𝔇 h ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
  inner_osSymmOp _ _ _ φ ψ

theorem norm_symmOp {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ)
    (ψ : OSHilbert 𝔇.toOSData) : ‖symmOp 𝔇 h ψ‖ = ‖ψ‖ :=
  norm_osSymmOp _ _ _ ψ

/-- The vacuum is invariant. -/
theorem symmOp_vacuum {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) :
    symmOp 𝔇 h (osVacuum 𝔇.toOSData) = osVacuum 𝔇.toOSData :=
  osSymmOp_vacuum _ _ _ (Subtype.ext (map_one σ))

/-- Two symmetries inverse to each other give operators inverse to each other. -/
theorem symmOp_mul_of_inverse {σ τ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (hσ : IsTimeFixingSymm 𝔇 σ)
    (hτ : IsTimeFixingSymm 𝔇 τ) (hστ : ∀ a : 𝔇.Obs, σ (τ a) = a) :
    symmOp 𝔇 hσ * symmOp 𝔇 hτ = 1 :=
  osSymmOp_mul_of_comp_eq_id _ _ _ (fun x ↦ Subtype.ext (hστ _))

/-- **A symmetry that fixes the time commutes with the whole evolution**, in particular with
the real-time evolution. -/
theorem symmOp_commute_osEvolve {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) {z : ℂ}
    (hz : 0 ≤ z.re) :
    Cx.map (symmOp 𝔇 h) * osEvolve 𝔇.toOSData z =
      osEvolve 𝔇.toOSData z * Cx.map (symmOp 𝔇 h) :=
  osSymmOp_commute_osEvolve _ _ _ (fun {t} _ x ↦ symmPos_shift 𝔇 h t x) hz

theorem symmOp_commute_osRealTime {σ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (h : IsTimeFixingSymm 𝔇 σ) (t : ℝ) :
    Cx.map (symmOp 𝔇 h) * osRealTime 𝔇.toOSData t =
      osRealTime 𝔇.toOSData t * Cx.map (symmOp 𝔇 h) :=
  osSymmOp_commute_osRealTime _ _ _ (fun {t} _ x ↦ symmPos_shift 𝔇 h t x) t

/-- A symmetry with an inverse maps the bounded time-zero observables to themselves, with the
same bound. -/
theorem isTimeZeroBounded_map {σ τ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (hσ : IsTimeFixingSymm 𝔇 σ)
    (hστ : ∀ a : 𝔇.Obs, σ (τ a) = a) {y : 𝔇.Obs} {M : ℝ} (hy : IsTimeZeroBounded 𝔇 y M) :
    IsTimeZeroBounded 𝔇 (σ y) M where
  mem_pos := hσ.pos y hy.mem_pos
  refl_eq := by rw [← hσ.refl_comm, hy.refl_eq]
  nonneg := hy.nonneg
  bound := fun a ↦ by
    have h1 := hy.bound (τ a)
    have e1 : a * a * (σ y * σ y) = σ (τ a * τ a * (y * y)) := by
      rw [map_mul σ, map_mul σ, map_mul σ, hστ]
    have e2 : a * a = σ (τ a * τ a) := by
      rw [map_mul σ, hστ]
    rw [e1, e2, hσ.ev_eq, hσ.ev_eq]
    exact h1

/-- **Covariance of the time-zero fields**: `V_σ ŷ = (σ y)^ V_σ`. -/
theorem symmOp_tzOp {σ τ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (hσ : IsTimeFixingSymm 𝔇 σ)
    (hστ : ∀ a : 𝔇.Obs, σ (τ a) = a) {y : 𝔇.Obs} {M : ℝ} (hy : IsTimeZeroBounded 𝔇 y M) :
    symmOp 𝔇 hσ * tzOp 𝔇 hy = tzOp 𝔇 (isTimeZeroBounded_map 𝔇 hσ hστ hy) * symmOp 𝔇 hσ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change symmOp 𝔇 hσ (tzOp 𝔇 hy (osEmbed 𝔇.toOSData x)) =
      tzOp 𝔇 (isTimeZeroBounded_map 𝔇 hσ hστ hy) (symmOp 𝔇 hσ (osEmbed 𝔇.toOSData x))
    rw [tzOp_embed, symmOp_embed, symmOp_embed, tzOp_embed]
    congr 1
    apply Subtype.ext
    show σ (y * (x : 𝔇.Obs)) = σ y * σ (x : 𝔇.Obs)
    exact map_mul σ _ _

/-- The reflection fixes the vectors with vanishing time component. -/
theorem θmat_mulVec_of_time_zero {v : Fin 4 → ℝ} (hv : v 0 = 0) : 𝔇.θmat.1.mulVec v = v := by
  rw [𝔇.θmat_eq]
  funext i
  rw [Matrix.mulVec_diagonal]
  by_cases hi : i = 0
  · subst hi
    rw [hv, mul_zero]
  · rw [ite_eq_right hi, one_mul]

/-- **The space translations are symmetries that fix the time**, once they map the observables
of positive time to themselves. -/
theorem isTimeFixingSymm_tr4 {v : Fin 4 → ℝ} (hv : v 0 = 0)
    (hpos : ∀ a ∈ 𝔇.Pos, 𝔇.tr4 v a ∈ 𝔇.Pos) : IsTimeFixingSymm 𝔇 (𝔇.tr4 v) where
  ev_eq := 𝔇.ev_tr4 v
  refl_comm := fun a ↦ by
    rw [𝔇.refl_eq, 𝔇.refl_eq, 𝔇.rot_tr4, θmat_mulVec_of_time_zero 𝔇 hv]
  trans_comm := fun t a ↦ by
    rw [𝔇.trans_eq, 𝔇.trans_eq, ← 𝔇.tr4_add, ← 𝔇.tr4_add, add_comm]
  pos := hpos

/-- The operators of the space translations by `v` and by `-v` are inverse to each other. -/
theorem symmOp_tr4_mul_neg {v : Fin 4 → ℝ} (hv : v 0 = 0)
    (hpos : ∀ a ∈ 𝔇.Pos, 𝔇.tr4 v a ∈ 𝔇.Pos) (hpos' : ∀ a ∈ 𝔇.Pos, 𝔇.tr4 (-v) a ∈ 𝔇.Pos) :
    symmOp 𝔇 (isTimeFixingSymm_tr4 𝔇 hv hpos) *
      symmOp 𝔇 (isTimeFixingSymm_tr4 𝔇 (v := -v) (by rw [Pi.neg_apply, hv, neg_zero]) hpos') =
      1 :=
  symmOp_mul_of_inverse 𝔇 _ _ (fun a ↦ by rw [← 𝔇.tr4_add, add_neg_cancel, 𝔇.tr4_zero])

end DatumSymmetry

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.eq_of_eq_ofReal_of_differentiableOn
#print axioms Aperanton.OSRealTime.commute_evo_of_commute_real
#print axioms Aperanton.OSRealTime.inner_osSymmOp
#print axioms Aperanton.OSRealTime.norm_osSymmOp
#print axioms Aperanton.OSRealTime.osSymmOp_mul_of_comp_eq_id
#print axioms Aperanton.OSRealTime.osSymmOp_semigroup
#print axioms Aperanton.OSRealTime.osSymmOp_vacuum
#print axioms Aperanton.OSRealTime.osSymmOp_commute_osEvolve
#print axioms Aperanton.OSRealTime.osSymmOp_commute_osRealTime
#print axioms Aperanton.OSRealTime.symmOp_embed
#print axioms Aperanton.OSRealTime.inner_symmOp
#print axioms Aperanton.OSRealTime.norm_symmOp
#print axioms Aperanton.OSRealTime.symmOp_vacuum
#print axioms Aperanton.OSRealTime.symmOp_mul_of_inverse
#print axioms Aperanton.OSRealTime.symmOp_commute_osEvolve
#print axioms Aperanton.OSRealTime.symmOp_commute_osRealTime
#print axioms Aperanton.OSRealTime.isTimeZeroBounded_map
#print axioms Aperanton.OSRealTime.symmOp_tzOp
#print axioms Aperanton.OSRealTime.isTimeFixingSymm_tr4
#print axioms Aperanton.OSRealTime.symmOp_tr4_mul_neg
