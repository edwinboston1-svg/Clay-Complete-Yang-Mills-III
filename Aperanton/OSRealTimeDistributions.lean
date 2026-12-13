/-
  Aperanton/OSRealTimeDistributions.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7,
    second module: the real-time functions as tempered distributions in the time variables, their
    positivity, and the smeared two-point function of a `WightmanQFT4D`.

  Serves: `DOCS/III-CHRONOSTROPHE-ADDENDUM-I-THE-TIME-DISTRIBUTIONS.md`.

  What is built on `Aperanton/OSRealTimeReconstruction.lean`:
    1. `osTubeDist D m A φ ψ ε`, `osWightmanDist D m A φ ψ`: the tube function on the lines
       `Re z_j = ε` and the real-time function as tempered distributions on `ℝ^m`, for every `m`;
       `tendsto_osTubeDist`: the real-time distribution is the limit in `𝓢'` of the tube
       distributions as `ε → 0+`;
    2. `osRealTime_posDef`: the real-time two-point function is of positive type in the time;
    3. `tzOp_commute`: the field operators of two bounded time-zero observables commute;
    4. `smeared_twoPoint_eq_osTube`: in a `WightmanQFT4D`, the Euclidean two-point function of two
       fields smeared with test functions of positive time is the Euclidean point of a tube
       function; `smearedWightmanTwoPoint` is its real-time distribution in the time variable.

  Scope (Law 51). Classical mathematics (Osterwalder–Schrader 1973/1975; Bochner), `W = 0`; the
  claim is the build. Only the time variable is treated: nothing here is a distribution on
  `(ℝ^4)^n`, and the Lorentz invariance and the locality of `ClayYangMillsDefs` are not derived.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.ClayYangMillsDefs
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

open Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.OSRealTime

noncomputable section

section TimeDistributions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The points `z_j = ε + i t_j` of the tube. -/
def linePt {m : ℕ} (ε : ℝ) (t : Fin m → ℝ) : Fin m → ℂ := fun j ↦ ⟨ε, t j⟩

theorem continuous_linePt {m : ℕ} (ε : ℝ) : Continuous (linePt (m := m) ε) :=
  continuous_pi fun j ↦ (continuous_mk_right ε).comp (continuous_apply j)

theorem osWightman_eq_osTube_linePt (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) (t : Fin m → ℝ) :
    osWightman D m A φ ψ t = osTube D m A φ ψ (linePt 0 t) := rfl

/-- The tube function is continuous along the lines `Re z_j = ε ≥ 0`. -/
theorem continuous_osTube_line (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) {ε : ℝ} (hε : 0 ≤ ε) :
    Continuous fun t : Fin m → ℝ ↦ osTube D m A φ ψ (linePt ε t) :=
  (continuousOn_osTube D m A φ ψ).comp_continuous (continuous_linePt ε) (fun t j ↦ hε)

/-- The real-time function is continuous in the times. -/
theorem continuous_osWightman (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) :
    Continuous (osWightman D m A φ ψ) :=
  continuous_osTube_line D m A φ ψ le_rfl

theorem memLp_osTube_line (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D) {ε : ℝ} (hε : 0 ≤ ε) :
    MemLp (fun t : Fin m → ℝ ↦ osTube D m A φ ψ (linePt ε t)) ⊤
      (volume : Measure (Fin m → ℝ)) :=
  memLp_top_of_bound (continuous_osTube_line D m A φ ψ hε).aestronglyMeasurable
    (‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖))
    (Filter.Eventually.of_forall fun t ↦ norm_osTube_le D m A φ ψ (fun j ↦ hε))

/-- **The tube function on the lines `Re z_j = ε` as a tempered distribution** in the `m` time
variables (zero for `ε < 0`). -/
def osTubeDist (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) (ε : ℝ) : TemperedDistribution (Fin m → ℝ) ℂ :=
  haveI : Decidable (0 ≤ ε) := Classical.propDecidable _
  if hε : 0 ≤ ε then
    MeasureTheory.Lp.toTemperedDistribution
      ((memLp_osTube_line D m A φ ψ hε).toLp _ : Lp ℂ ⊤ (volume : Measure (Fin m → ℝ)))
  else 0

/-- **The real-time `m`-point function as a tempered distribution** in the `m` time variables. -/
def osWightmanDist (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) : TemperedDistribution (Fin m → ℝ) ℂ :=
  osTubeDist D m A φ ψ 0

theorem osTubeDist_apply (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) {ε : ℝ} (hε : 0 ≤ ε) (g : SchwartzMap (Fin m → ℝ) ℂ) :
    osTubeDist D m A φ ψ ε g = ∫ t, g t * osTube D m A φ ψ (linePt ε t) := by
  unfold osTubeDist
  rw [dite_eq_left hε, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(memLp_osTube_line D m A φ ψ hε).coeFn_toLp] with t ht
  rw [ht]
  rfl

/-- The real-time distribution acts by integration against the real-time function. -/
theorem osWightmanDist_apply (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D)
    (g : SchwartzMap (Fin m → ℝ) ℂ) :
    osWightmanDist D m A φ ψ g = ∫ t, g t * osWightman D m A φ ψ t :=
  osTubeDist_apply D m A φ ψ le_rfl g

theorem tendsto_osTubeDist_apply (D : OSData E) (m : ℕ)
    (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (φ ψ : OSHilbert D)
    (g : SchwartzMap (Fin m → ℝ) ℂ) :
    Tendsto (fun ε : ℝ ↦ osTubeDist D m A φ ψ ε g) (𝓝[>] (0 : ℝ))
      (𝓝 (osWightmanDist D m A φ ψ g)) := by
  rw [osWightmanDist_apply]
  have hint : Integrable (fun t : Fin m → ℝ ↦ ‖g t‖ * (‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖)))
      (volume : Measure (Fin m → ℝ)) :=
    (g.integrable (μ := (volume : Measure (Fin m → ℝ)))).norm.mul_const _
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Fin m → ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := fun (ε : ℝ) (t : Fin m → ℝ) ↦ g t * osTube D m A φ ψ (linePt ε t))
    (f := fun t : Fin m → ℝ ↦ g t * osWightman D m A φ ψ t)
    (fun t : Fin m → ℝ ↦ ‖g t‖ * (‖φ‖ * ((∏ j, ‖A j‖) * ‖ψ‖)))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (g.continuous.mul (continuous_osTube_line D m A φ ψ
        (le_of_lt (Set.mem_Ioi.mp hε)))).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_osTube_le D m A φ ψ (fun j ↦ le_of_lt (Set.mem_Ioi.mp hε))) (norm_nonneg _))
    hint
    (Filter.Eventually.of_forall fun t ↦
      (tendsto_osTube_osWightman D m A φ ψ t).const_mul (g t))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (osTubeDist_apply D m A φ ψ (le_of_lt (Set.mem_Ioi.mp hε)) g).symm

/-- **The real-time distribution is the boundary value of the tube function in `𝓢'`**: the
tempered distributions of the tube function on the lines `Re z_j = ε` converge to it as
`ε → 0+`, for every `m`. -/
theorem tendsto_osTubeDist (D : OSData E) (m : ℕ) (A : Fin m → (OSHilbert D →L[ℝ] OSHilbert D))
    (φ ψ : OSHilbert D) :
    Tendsto (fun ε : ℝ ↦ osTubeDist D m A φ ψ ε) (𝓝[>] (0 : ℝ))
      (𝓝 (osWightmanDist D m A φ ψ)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr (tendsto_osTubeDist_apply D m A φ ψ)

/-- **Positivity in the time.** The real-time two-point function `t ↦ ⟪x, U(t) x⟫` is of positive
type: `∑ conj ξ_p ξ_q ⟪x, U(s_q − s_p) x⟫ = ‖∑ ξ_q U(s_q) x‖² ≥ 0`. -/
theorem osRealTime_posDef (D : OSData E) (x : OSHilbertC D) (n : ℕ) (s : Fin n → ℝ)
    (ξ : Fin n → ℂ) :
    0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q * ⟪x, osRealTime D (s q - s p) x⟫_ℂ).re := by
  have key : ∀ p q, ⟪osRealTime D (s p) x, osRealTime D (s q) x⟫_ℂ =
      ⟪x, osRealTime D (s q - s p) x⟫_ℂ := by
    intro p q
    have h1 : osRealTime D (s q - s p) = osRealTime D (-(s p)) * osRealTime D (s q) := by
      rw [← osRealTime_add]
      congr 1
      ring
    rw [h1, ← osRealTime_star, ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right (osRealTime D (s p)) x
      (osRealTime D (s q) x)).symm
  have hsum : (∑ p, ∑ q, conj (ξ p) * ξ q * ⟪x, osRealTime D (s q - s p) x⟫_ℂ) =
      ⟪∑ p, ξ p • osRealTime D (s p) x, ∑ q, ξ q • osRealTime D (s q) x⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, key p q]
    ring
  rw [hsum]
  exact inner_self_nonneg (𝕜 := ℂ) (x := ∑ q, ξ q • osRealTime D (s q) x)

end TimeDistributions

section EqualTime

/-- **Equal-time commutativity.** The field operators of two bounded time-zero observables of a
Euclidean datum commute. -/
theorem tzOp_commute (𝔇 : EuclideanDatum) {y y' : 𝔇.Obs} {M M' : ℝ}
    (h : IsTimeZeroBounded 𝔇 y M) (h' : IsTimeZeroBounded 𝔇 y' M') :
    tzOp 𝔇 h * tzOp 𝔇 h' = tzOp 𝔇 h' * tzOp 𝔇 h := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change tzOp 𝔇 h (tzOp 𝔇 h' (osEmbed 𝔇.toOSData x)) =
      tzOp 𝔇 h' (tzOp 𝔇 h (osEmbed 𝔇.toOSData x))
    rw [tzOp_embed, tzOp_embed, tzOp_embed, tzOp_embed]
    congr 1
    apply Subtype.ext
    show y * (y' * (x : 𝔇.Obs)) = y' * (y * (x : 𝔇.Obs))
    ring

end EqualTime

section SmearedTwoPoint

open Aperanton.ClayYangMillsDefs

variable {G : Type*}

/-- The class in the OS Hilbert space of the field of a `WightmanQFT4D` smeared with a test
function of positive time. -/
def smearVec (𝒬 : WightmanQFT4D G) (f : SchwartzMap Spacetime4 ℝ)
    (hf : ∀ x : Spacetime4, f x ≠ 0 → 0 < x 0) : OSHilbert 𝒬.datum.toOSData :=
  osEmbed 𝒬.datum.toOSData ⟨𝒬.smearObs f, 𝒬.hSmear_pos f hf⟩

/-- **The smeared Euclidean two-point function is the Euclidean point of a tube function.** For
test functions `f`, `g` of positive time and a time separation `t > 0`, the expectation
`ev (smearObs (θ f) · trans t (smearObs g))` of a `WightmanQFT4D` is the value at `z = t` of the
function `z ↦ ⟪[f], E(z) [g]⟫`, holomorphic on `Re z > 0` and continuous on `Re z ≥ 0`. -/
theorem smeared_twoPoint_eq_osTube (𝒬 : WightmanQFT4D G) (f g : SchwartzMap Spacetime4 ℝ)
    (hf : ∀ x : Spacetime4, f x ≠ 0 → 0 < x 0) (hg : ∀ x : Spacetime4, g x ≠ 0 → 0 < x 0)
    {t : ℝ} (ht : 0 < t) :
    ((𝒬.datum.ev (𝒬.smearObs (schwartzTimeReflR f) * 𝒬.datum.trans t (𝒬.smearObs g)) : ℝ) : ℂ) =
      osTube 𝒬.datum.toOSData 1 (fun _ ↦ 1) (smearVec 𝒬 f hf) (smearVec 𝒬 g hg)
        (fun _ ↦ ((t : ℝ) : ℂ)) := by
  rw [osTube_ofReal 𝒬.datum.toOSData 1 (fun _ ↦ 1) _ _ (fun _ ↦ t) (fun _ ↦ ht)]
  have h := osReconstruction_smeared_twoPoint 𝒬 f g ht.le hf hg
  congr 1
  exact h.symm

/-- **The real-time two-point distribution of two smeared fields** of a `WightmanQFT4D`, in the
time variable: the boundary value of the tube function of `smeared_twoPoint_eq_osTube`. -/
def smearedWightmanTwoPoint (𝒬 : WightmanQFT4D G) (f g : SchwartzMap Spacetime4 ℝ)
    (hf : ∀ x : Spacetime4, f x ≠ 0 → 0 < x 0) (hg : ∀ x : Spacetime4, g x ≠ 0 → 0 < x 0) :
    TemperedDistribution (Fin 1 → ℝ) ℂ :=
  osWightmanDist 𝒬.datum.toOSData 1 (fun _ ↦ 1) (smearVec 𝒬 f hf) (smearVec 𝒬 g hg)

/-- It is the limit in `𝓢'` of the tube distributions on the lines `Re z = ε`. -/
theorem tendsto_smearedWightmanTwoPoint (𝒬 : WightmanQFT4D G) (f g : SchwartzMap Spacetime4 ℝ)
    (hf : ∀ x : Spacetime4, f x ≠ 0 → 0 < x 0) (hg : ∀ x : Spacetime4, g x ≠ 0 → 0 < x 0) :
    Tendsto (fun ε : ℝ ↦ osTubeDist 𝒬.datum.toOSData 1 (fun _ ↦ 1) (smearVec 𝒬 f hf)
      (smearVec 𝒬 g hg) ε) (𝓝[>] (0 : ℝ)) (𝓝 (smearedWightmanTwoPoint 𝒬 f g hf hg)) :=
  tendsto_osTubeDist 𝒬.datum.toOSData 1 (fun _ ↦ 1) (smearVec 𝒬 f hf) (smearVec 𝒬 g hg)

/-- The real-time two-point function of a smeared field with itself is of positive type. -/
theorem smeared_realTime_posDef (𝒬 : WightmanQFT4D G) (f : SchwartzMap Spacetime4 ℝ)
    (hf : ∀ x : Spacetime4, f x ≠ 0 → 0 < x 0) (n : ℕ) (s : Fin n → ℝ) (ξ : Fin n → ℂ) :
    0 ≤ (∑ p, ∑ q, conj (ξ p) * ξ q *
      ⟪Cx.ofReal (smearVec 𝒬 f hf),
        osRealTime 𝒬.datum.toOSData (s q - s p) (Cx.ofReal (smearVec 𝒬 f hf))⟫_ℂ).re :=
  osRealTime_posDef 𝒬.datum.toOSData (Cx.ofReal (smearVec 𝒬 f hf)) n s ξ

end SmearedTwoPoint

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.continuous_osWightman
#print axioms Aperanton.OSRealTime.osTubeDist_apply
#print axioms Aperanton.OSRealTime.osWightmanDist_apply
#print axioms Aperanton.OSRealTime.tendsto_osTubeDist_apply
#print axioms Aperanton.OSRealTime.tendsto_osTubeDist
#print axioms Aperanton.OSRealTime.osRealTime_posDef
#print axioms Aperanton.OSRealTime.tzOp_commute
#print axioms Aperanton.OSRealTime.smeared_twoPoint_eq_osTube
#print axioms Aperanton.OSRealTime.tendsto_smearedWightmanTwoPoint
#print axioms Aperanton.OSRealTime.smeared_realTime_posDef
