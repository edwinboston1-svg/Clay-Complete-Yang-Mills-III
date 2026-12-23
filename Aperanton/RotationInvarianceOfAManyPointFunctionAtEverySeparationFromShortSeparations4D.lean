/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Mathlib

/-!
# Rotation invariance of a many-point function at every separation, from short separations

WHAT IT BINDS. A real function `S` of a configuration `x : κ → ι → ℝ` of points (`κ` the finite
set of the points, `ι` the finite set of the coordinates; `Fin k` and `Fin 4` for the `k`-point
function of a limit of Wilson's lattice); the configuration `scaleCoord j c x` with the
coordinate `j` of every point multiplied by `c`; the configuration `rotPlane μ ν θ x` with every
point turned by the angle `θ` in the plane of the coordinates `μ`, `ν`. No lattice object
appears: the module imports Mathlib alone.

WHAT IT PROVES.
* `AnalyticAlongSines h`: at every `t₀`, for every small `a > 0`, `φ ↦ h (t₀ + a sin φ)` is
  analytic on the line. `analyticAlongSines_of_analytic`: an analytic function is analytic along
  sines. `eq_of_analyticAlongSines_of_eq_below`: two functions analytic along sines that agree
  below one `T` agree everywhere.
* `eq_on_Ioi_of_eq_small`: two functions analytic on the positive half line that agree on
  `(0, ε)` agree on the half line.
* `scalePt`, `rotPt`, `scaleCoord`, `rotPlane` with their rules: `rotPt_neg_rotPt` (the turn by
  `-θ` undoes the turn by `θ`), `rotPt_scalePt` (a turn in the plane `μ`, `ν` commutes with the
  scaling of another coordinate), `rotPt_scalePt_scalePt` (it commutes with the scaling of both
  coordinates of its plane by one factor), injectivity, continuity, and
  `isOpen_setOf_injective` (the configurations of distinct points are an open set).
* `rot_eq_of_small_outside`: THE FIRST STEP, COORDINATE BY COORDINATE. For a finite set `J` of
  coordinates that holds neither `μ` nor `ν`: the turn is a symmetry of `S` at every
  configuration of distinct points whose coordinates outside `J` are under `r₁`.
* `rot_eq_of_planar_analyticAlongSines`: ROTATION INVARIANCE OF A MANY-POINT FUNCTION AT EVERY
  SEPARATION. `S (rotPlane μ ν θ x) = S x` at every configuration `x` of distinct points.
* `controlFn`, `rot_eq_cannot_drop_planar_analyticity`: THE CONTROL. One point in the plane, the
  quarter turn: a continuous function that meets `hC`, `hR` and (with no third coordinate)
  `hA1`, and takes the values `12` and `0` at a point and at its turn.

FROM WHICH HYPOTHESES (of `rot_eq_of_planar_analyticAlongSines`).
* `hA1`: for every coordinate `j` other than `μ`, `ν` and every configuration `x` of distinct
  points, `c ↦ S (scaleCoord j c x)` is analytic on the positive half line. For a reflection
  positive function this is the analyticity of the transfer semigroup in the direction `j`: the
  levels of the coordinate `j` move apart in proportion.
* `hA2`: on a set `D` of configurations of distinct points, dense in them and mapped to itself
  by the turn: `t ↦ S (scaleCoord μ (exp t) (scaleCoord ν (exp t) x))` is analytic along sines.
  This is analyticity in TWO coordinates at once, along the ray that scales both by one factor.
* `hC`: `S` is continuous on the configurations of distinct points.
* `hR`: the turn is a symmetry of `S` at the configurations of distinct points all of whose
  coordinates are under `r₁` in absolute value.

THE PROOF. The turn commutes with the scaling of a coordinate outside its plane, so both sides
of the claim are analytic in that scaling; they agree where the coordinate is small, hence at
every scale (the identity theorem on the half line), one coordinate at a time. This leaves the
two coordinates of the plane. The turn commutes with the scaling of both by one factor; along
that ray both sides are analytic along sines by `hA2` and agree where the factor is small; the
set where they agree near a point is open, not empty and closed (the identity theorem along a
sine through a point of its closure), so it is the line. Density of `D` and continuity give
every configuration of distinct points.

THE FIELD IT WORKS TOWARDS. The second conjunct of `CoverSpanningCutSetLayer2AHyp` (the midpoint
statement) at every number of points `k`: that conjunct asks kernels invariant under `O(4)` at
EVERY separation and radius. With `hA1`, `hA2`, `hC`, a `k`-point function that is invariant
under the turns in the coordinate planes at the configurations under one `r₁` is invariant under
them at every configuration of distinct points. The root
`RotationInvarianceOfATwoPointFunctionAtEverySeparationFromShortSeparations4D` holds the case of
two points with no hypothesis in two coordinates at once.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D

open Set Filter Topology

noncomputable section

/-! ## The identity theorem on the half line, and along sines -/

/-- Two real functions analytic on the positive half line that agree on `(0, ε)` agree on the
    half line. -/
theorem eq_on_Ioi_of_eq_small {g h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : AnalyticOnNhd ℝ g (Ioi 0)) (hh : AnalyticOnNhd ℝ h (Ioi 0))
    (hsmall : ∀ c : ℝ, 0 < c → c < ε → g c = h c) {c : ℝ} (hc : 0 < c) : g c = h c := by
  have hz : ε / 2 ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    linarith
  have hV : Ioo 0 ε ∈ 𝓝 (ε / 2) := Ioo_mem_nhds (by linarith) (by linarith)
  have hev : g =ᶠ[𝓝 (ε / 2)] h := by
    filter_upwards [hV] with u hu using hsmall u hu.1 hu.2
  exact hg.eqOn_of_preconnected_of_eventuallyEq hh isPreconnected_Ioi hz hev hc

/-- `h` is analytic along sines: at every `t₀`, for every small `a > 0`, the function
    `φ ↦ h (t₀ + a * sin φ)` is analytic on the line. -/
def AnalyticAlongSines (h : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), AnalyticOnNhd ℝ (fun φ : ℝ ↦ h (t₀ + a * Real.sin φ)) univ

/-- An analytic function is analytic along sines. -/
theorem analyticAlongSines_of_analytic {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h univ) :
    AnalyticAlongSines h := by
  intro t₀
  refine Filter.Eventually.of_forall fun a φ _ ↦ ?_
  have h1 : AnalyticAt ℝ (fun φ : ℝ ↦ t₀ + a * Real.sin φ) φ :=
    analyticAt_const.add (analyticAt_const.mul Real.analyticAt_sin)
  exact (hh _ (mem_univ _)).comp_of_eq h1 rfl

/-- **Uniqueness along sines.** Two functions analytic along sines that agree below one `T`
    agree everywhere. -/
theorem eq_of_analyticAlongSines_of_eq_below {h₁ h₂ : ℝ → ℝ}
    (hh₁ : AnalyticAlongSines h₁) (hh₂ : AnalyticAlongSines h₂) {T : ℝ}
    (hT : ∀ t < T, h₁ t = h₂ t) (t : ℝ) : h₁ t = h₂ t := by
  have hZopen : IsOpen {t : ℝ | ∀ᶠ u in 𝓝 t, h₁ u = h₂ u} := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    exact hs.eventually_nhds
  have hZne : {t : ℝ | ∀ᶠ u in 𝓝 t, h₁ u = h₂ u}.Nonempty := by
    refine ⟨T - 1, ?_⟩
    change ∀ᶠ u in 𝓝 (T - 1), h₁ u = h₂ u
    filter_upwards [Iio_mem_nhds (by linarith : T - 1 < T)] with u hu using hT u hu
  have hZclosed : IsClosed {t : ℝ | ∀ᶠ u in 𝓝 t, h₁ u = h₂ u} := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀
    obtain ⟨a, ha₁, ha₂, ha_pos⟩ :=
      ((hh₁ t₀).and ((hh₂ t₀).and self_mem_nhdsWithin)).exists
    have ha_pos' : 0 < a := ha_pos
    obtain ⟨t₁, ht₁ball, ht₁Z⟩ :=
      mem_closure_iff_nhds.mp ht₀ (Metric.ball t₀ a) (Metric.ball_mem_nhds t₀ ha_pos')
    have habs : ∀ u : ℝ, u ∈ Metric.ball t₀ a →
        -1 ≤ (u - t₀) / a ∧ (u - t₀) / a ≤ 1 ∧ t₀ + a * ((u - t₀) / a) = u := by
      intro u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have h1 := abs_lt.mp hu
      refine ⟨?_, ?_, ?_⟩
      · rw [le_div_iff₀ ha_pos']
        linarith [h1.1]
      · rw [div_le_iff₀ ha_pos']
        linarith [h1.2]
      · field_simp
        ring
    have hcont : ContinuousAt (fun φ : ℝ ↦ t₀ + a * Real.sin φ)
        (Real.arcsin ((t₁ - t₀) / a)) :=
      (continuous_const.add (continuous_const.mul Real.continuous_sin)).continuousAt
    have hφ₁ : t₀ + a * Real.sin (Real.arcsin ((t₁ - t₀) / a)) = t₁ := by
      rw [Real.sin_arcsin (habs t₁ ht₁ball).1 (habs t₁ ht₁ball).2.1]
      exact (habs t₁ ht₁ball).2.2
    have hev : (fun φ : ℝ ↦ h₁ (t₀ + a * Real.sin φ)) =ᶠ[𝓝 (Real.arcsin ((t₁ - t₀) / a))]
        fun φ : ℝ ↦ h₂ (t₀ + a * Real.sin φ) := by
      have hZ₁ : ∀ᶠ u in 𝓝 (t₀ + a * Real.sin (Real.arcsin ((t₁ - t₀) / a))), h₁ u = h₂ u := by
        rw [hφ₁]
        exact ht₁Z
      exact hcont.eventually hZ₁
    have hall := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ isPreconnected_univ
      (mem_univ (Real.arcsin ((t₁ - t₀) / a))) hev
    change ∀ᶠ u in 𝓝 t₀, h₁ u = h₂ u
    filter_upwards [Metric.ball_mem_nhds t₀ ha_pos'] with u hu
    have hu' := hall (mem_univ (Real.arcsin ((u - t₀) / a)))
    have hsin : t₀ + a * Real.sin (Real.arcsin ((u - t₀) / a)) = u := by
      rw [Real.sin_arcsin (habs u hu).1 (habs u hu).2.1]
      exact (habs u hu).2.2
    have hu'' : h₁ (t₀ + a * Real.sin (Real.arcsin ((u - t₀) / a))) =
        h₂ (t₀ + a * Real.sin (Real.arcsin ((u - t₀) / a))) := hu'
    rwa [hsin] at hu''
  have huniv : {t : ℝ | ∀ᶠ u in 𝓝 t, h₁ u = h₂ u} = univ :=
    IsClopen.eq_univ ⟨hZclosed, hZopen⟩ hZne
  have ht : t ∈ {t : ℝ | ∀ᶠ u in 𝓝 t, h₁ u = h₂ u} := by
    rw [huniv]
    exact mem_univ t
  have ht' : ∀ᶠ u in 𝓝 t, h₁ u = h₂ u := ht
  exact ht'.self_of_nhds

/-! ## One point: the scaling of a coordinate and the turn in a plane -/

variable {ι : Type*} [DecidableEq ι]

/-- The coordinate `j` of a point multiplied by `c`. -/
def scalePt (j : ι) (c : ℝ) (p : ι → ℝ) : ι → ℝ := fun m ↦ if m = j then c * p m else p m

/-- A point turned by the angle `θ` in the plane of the coordinates `μ`, `ν`. -/
def rotPt (μ ν : ι) (θ : ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun m ↦ if m = μ then Real.cos θ * p μ - Real.sin θ * p ν
    else if m = ν then Real.sin θ * p μ + Real.cos θ * p ν else p m

theorem scalePt_self (j : ι) (c : ℝ) (p : ι → ℝ) : scalePt j c p j = c * p j := by
  simp [scalePt]

theorem scalePt_of_ne {j m : ι} (h : m ≠ j) (c : ℝ) (p : ι → ℝ) : scalePt j c p m = p m := by
  simp [scalePt, h]

theorem scalePt_one (j : ι) (p : ι → ℝ) : scalePt j 1 p = p := by
  funext m
  by_cases h : m = j
  · rw [h, scalePt_self, one_mul]
  · rw [scalePt_of_ne h]

theorem scalePt_injective {j : ι} {c : ℝ} (hc : c ≠ 0) : Function.Injective (scalePt j c) := by
  intro p q h
  funext m
  have hm := congrFun h m
  by_cases hmj : m = j
  · rw [hmj] at hm ⊢
    rw [scalePt_self, scalePt_self] at hm
    exact mul_left_cancel₀ hc hm
  · rwa [scalePt_of_ne hmj, scalePt_of_ne hmj] at hm

theorem rotPt_fst (μ ν : ι) (θ : ℝ) (p : ι → ℝ) :
    rotPt μ ν θ p μ = Real.cos θ * p μ - Real.sin θ * p ν := by
  simp [rotPt]

theorem rotPt_snd {μ ν : ι} (h : μ ≠ ν) (θ : ℝ) (p : ι → ℝ) :
    rotPt μ ν θ p ν = Real.sin θ * p μ + Real.cos θ * p ν := by
  simp [rotPt, h.symm]

theorem rotPt_of_ne {μ ν m : ι} (h1 : m ≠ μ) (h2 : m ≠ ν) (θ : ℝ) (p : ι → ℝ) :
    rotPt μ ν θ p m = p m := by
  simp [rotPt, h1, h2]

/-- The turn by `-θ` undoes the turn by `θ`. -/
theorem rotPt_neg_rotPt {μ ν : ι} (h : μ ≠ ν) (θ : ℝ) (p : ι → ℝ) :
    rotPt μ ν (-θ) (rotPt μ ν θ p) = p := by
  funext m
  by_cases h1 : m = μ
  · rw [h1, rotPt_fst, rotPt_fst, rotPt_snd h, Real.cos_neg, Real.sin_neg]
    linear_combination (p μ) * Real.cos_sq_add_sin_sq θ
  · by_cases h2 : m = ν
    · rw [h2, rotPt_snd h, rotPt_fst, rotPt_snd h, Real.cos_neg, Real.sin_neg]
      linear_combination (p ν) * Real.cos_sq_add_sin_sq θ
    · rw [rotPt_of_ne h1 h2, rotPt_of_ne h1 h2]

theorem rotPt_injective {μ ν : ι} (h : μ ≠ ν) (θ : ℝ) : Function.Injective (rotPt μ ν θ) :=
  Function.LeftInverse.injective (rotPt_neg_rotPt h θ)

/-- A turn in the plane `μ`, `ν` commutes with the scaling of another coordinate. -/
theorem rotPt_scalePt {μ ν j : ι} (hjμ : j ≠ μ) (hjν : j ≠ ν) (θ c : ℝ) (p : ι → ℝ) :
    rotPt μ ν θ (scalePt j c p) = scalePt j c (rotPt μ ν θ p) := by
  funext m
  by_cases h1 : m = μ
  · rw [h1, rotPt_fst, scalePt_of_ne hjμ.symm, scalePt_of_ne hjν.symm, scalePt_of_ne hjμ.symm,
      rotPt_fst]
  · by_cases h2 : m = ν
    · have hμν : μ ≠ ν := fun h ↦ h1 (h2.trans h.symm)
      rw [h2, rotPt_snd hμν, scalePt_of_ne hjμ.symm, scalePt_of_ne hjν.symm,
        scalePt_of_ne hjν.symm, rotPt_snd hμν]
    · by_cases h3 : m = j
      · rw [h3, rotPt_of_ne hjμ hjν, scalePt_self, scalePt_self, rotPt_of_ne hjμ hjν]
      · rw [rotPt_of_ne h1 h2, scalePt_of_ne h3, scalePt_of_ne h3, rotPt_of_ne h1 h2]

/-- A turn in the plane `μ`, `ν` commutes with the scaling of both coordinates of the plane by
    one factor. -/
theorem rotPt_scalePt_scalePt {μ ν : ι} (h : μ ≠ ν) (θ c : ℝ) (p : ι → ℝ) :
    rotPt μ ν θ (scalePt μ c (scalePt ν c p)) = scalePt μ c (scalePt ν c (rotPt μ ν θ p)) := by
  funext m
  by_cases h1 : m = μ
  · rw [h1, rotPt_fst, scalePt_self, scalePt_of_ne h, scalePt_of_ne h.symm, scalePt_self,
      scalePt_self, scalePt_of_ne h, rotPt_fst]
    ring
  · by_cases h2 : m = ν
    · rw [h2, rotPt_snd h, scalePt_self, scalePt_of_ne h, scalePt_of_ne h.symm, scalePt_self,
        scalePt_of_ne h.symm, scalePt_self, rotPt_snd h]
      ring
    · rw [rotPt_of_ne h1 h2, scalePt_of_ne h1, scalePt_of_ne h2, scalePt_of_ne h1,
        scalePt_of_ne h2, rotPt_of_ne h1 h2]

/-! ## A configuration of points -/

variable {κ : Type*}

/-- The coordinate `j` of every point of a configuration multiplied by `c`. -/
def scaleCoord (j : ι) (c : ℝ) (x : κ → ι → ℝ) : κ → ι → ℝ := fun i ↦ scalePt j c (x i)

/-- Every point of a configuration turned by the angle `θ` in the plane of the coordinates `μ`,
    `ν`. -/
def rotPlane (μ ν : ι) (θ : ℝ) (x : κ → ι → ℝ) : κ → ι → ℝ := fun i ↦ rotPt μ ν θ (x i)

theorem scaleCoord_one (j : ι) (x : κ → ι → ℝ) : scaleCoord j 1 x = x := by
  funext i
  exact scalePt_one j (x i)

theorem scaleCoord_injective {j : ι} {c : ℝ} (hc : c ≠ 0) {x : κ → ι → ℝ}
    (hx : Function.Injective x) : Function.Injective (scaleCoord j c x) :=
  (scalePt_injective hc).comp hx

theorem rotPlane_injective {μ ν : ι} (h : μ ≠ ν) (θ : ℝ) {x : κ → ι → ℝ}
    (hx : Function.Injective x) : Function.Injective (rotPlane μ ν θ x) :=
  (rotPt_injective h θ).comp hx

theorem rotPlane_scaleCoord {μ ν j : ι} (hjμ : j ≠ μ) (hjν : j ≠ ν) (θ c : ℝ)
    (x : κ → ι → ℝ) :
    rotPlane μ ν θ (scaleCoord j c x) = scaleCoord j c (rotPlane μ ν θ x) := by
  funext i
  exact rotPt_scalePt hjμ hjν θ c (x i)

theorem rotPlane_scalePlane {μ ν : ι} (h : μ ≠ ν) (θ c : ℝ) (x : κ → ι → ℝ) :
    rotPlane μ ν θ (scaleCoord μ c (scaleCoord ν c x)) =
      scaleCoord μ c (scaleCoord ν c (rotPlane μ ν θ x)) := by
  funext i
  exact rotPt_scalePt_scalePt h θ c (x i)

theorem continuous_rotPlane (μ ν : ι) (θ : ℝ) :
    Continuous (rotPlane (κ := κ) μ ν θ) := by
  refine continuous_pi fun i ↦ continuous_pi fun m ↦ ?_
  change Continuous fun x : κ → ι → ℝ ↦
    (if m = μ then Real.cos θ * x i μ - Real.sin θ * x i ν
      else if m = ν then Real.sin θ * x i μ + Real.cos θ * x i ν else x i m)
  split_ifs <;> fun_prop

omit [DecidableEq ι] in
/-- The configurations of distinct points are an open set. -/
theorem isOpen_setOf_injective [Finite κ] :
    IsOpen {x : κ → ι → ℝ | Function.Injective x} := by
  have hset : {x : κ → ι → ℝ | Function.Injective x} =
      ⋂ i : κ, ⋂ i' : κ, {x : κ → ι → ℝ | i ≠ i' → x i ≠ x i'} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro h i
      rw [mem_iInter]
      intro i' hii' he
      exact hii' (h he)
    · intro h i i' he
      by_contra hne
      exact (mem_iInter.mp (h i) i') hne he
  rw [hset]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun i' ↦ ?_
  by_cases hii' : i = i'
  · have huniv : {x : κ → ι → ℝ | i ≠ i' → x i ≠ x i'} = univ :=
      eq_univ_of_forall fun x hne ↦ absurd hii' hne
    rw [huniv]
    exact isOpen_univ
  · have hne : {x : κ → ι → ℝ | i ≠ i' → x i ≠ x i'} = {x : κ → ι → ℝ | x i ≠ x i'} :=
      Set.ext fun x ↦ ⟨fun h ↦ h hii', fun h _ ↦ h⟩
    rw [hne]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply i')

/-! ## The first step, coordinate by coordinate -/

/-- **The first step, coordinate by coordinate.** For a finite set `J` of coordinates that holds
    neither `μ` nor `ν`: the turn is a symmetry of `S` at every configuration of distinct points
    whose coordinates outside `J` are under `r₁` in absolute value. -/
theorem rot_eq_of_small_outside [Finite κ] {μ ν : ι} (hμν : μ ≠ ν) (θ : ℝ)
    {S : (κ → ι → ℝ) → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hA1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0))
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = S x)
    (J : Finset ι) :
    μ ∉ J → ν ∉ J → ∀ x : κ → ι → ℝ, Function.Injective x →
      (∀ i m, m ∉ J → |x i m| < r₁) → S (rotPlane μ ν θ x) = S x := by
  have hκ : Fintype κ := Fintype.ofFinite κ
  induction J using Finset.induction_on with
  | empty =>
    intro _ _ x hx hsmall
    exact hR x hx fun i m ↦ hsmall i m (Finset.notMem_empty m)
  | insert j J hj ih =>
    intro hμ hν x hx hsmall
    have hjμ : j ≠ μ := fun h ↦ hμ (h ▸ Finset.mem_insert_self j J)
    have hjν : j ≠ ν := fun h ↦ hν (h ▸ Finset.mem_insert_self j J)
    have hμJ : μ ∉ J := fun h ↦ hμ (Finset.mem_insert_of_mem h)
    have hνJ : ν ∉ J := fun h ↦ hν (Finset.mem_insert_of_mem h)
    -- a bound of the coordinate `j` of the points
    obtain ⟨B, hBpos, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, |x i j| ≤ B := by
      refine ⟨∑ i, |x i j| + 1, by positivity, fun i ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun i ↦ |x i j|) (fun i _ ↦ abs_nonneg (x i j))
        (Finset.mem_univ i)
      linarith
    have hg : AnalyticOnNhd ℝ (fun c : ℝ ↦ S (rotPlane μ ν θ (scaleCoord j c x))) (Ioi 0) := by
      have h1 := hA1 j hjμ hjν (rotPlane μ ν θ x) (rotPlane_injective hμν θ hx)
      simpa only [rotPlane_scaleCoord hjμ hjν] using h1
    have hh : AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0) := hA1 j hjμ hjν x hx
    have hsm : ∀ c : ℝ, 0 < c → c < r₁ / B →
        S (rotPlane μ ν θ (scaleCoord j c x)) = S (scaleCoord j c x) := by
      intro c hc hcB
      have hcB' : c * B < r₁ := (lt_div_iff₀ hBpos).mp hcB
      refine ih hμJ hνJ (scaleCoord j c x) (scaleCoord_injective hc.ne' hx) fun i m hm ↦ ?_
      by_cases hmj : m = j
      · rw [hmj]
        change |scalePt j c (x i) j| < r₁
        rw [scalePt_self, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i) hc.le) hcB'
      · change |scalePt j c (x i) m| < r₁
        rw [scalePt_of_ne hmj]
        refine hsmall i m fun hmem ↦ ?_
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hmj h
        · exact hm h
    have key : S (rotPlane μ ν θ (scaleCoord j 1 x)) = S (scaleCoord j 1 x) :=
      eq_on_Ioi_of_eq_small (div_pos hr₁ hBpos) hg hh hsm one_pos
    rwa [scaleCoord_one] at key

/-! ## Every configuration of distinct points -/

/-- **Rotation invariance of a many-point function at every separation.** Under `hA1` (analytic
    in the scaling of each coordinate outside the plane), `hA2` (analytic along sines in the
    scaling of both coordinates of the plane by one factor, on a dense set mapped to itself by
    the turn), `hC` (continuity) and `hR` (the turn is a symmetry at the configurations under
    `r₁`): the turn by `θ` in the plane `μ`, `ν` is a symmetry of `S` at every configuration of
    distinct points. -/
theorem rot_eq_of_planar_analyticAlongSines [Finite κ] [Finite ι] {μ ν : ι} (hμν : μ ≠ ν)
    (θ : ℝ) {S : (κ → ι → ℝ) → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁) {D : Set (κ → ι → ℝ)}
    (hDinj : ∀ x ∈ D, Function.Injective x)
    (hDrot : ∀ x ∈ D, rotPlane μ ν θ x ∈ D)
    (hDdense : ∀ x : κ → ι → ℝ, Function.Injective x → x ∈ closure D)
    (hA1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ S (scaleCoord j c x)) (Ioi 0))
    (hA2 : ∀ x ∈ D, AnalyticAlongSines
      (fun t : ℝ ↦ S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) x))))
    (hC : ContinuousOn S {x : κ → ι → ℝ | Function.Injective x})
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = S x)
    {x : κ → ι → ℝ} (hx : Function.Injective x) : S (rotPlane μ ν θ x) = S x := by
  have hκ : Fintype κ := Fintype.ofFinite κ
  have hι : Fintype ι := Fintype.ofFinite ι
  -- where the two coordinates of the plane are small
  have hJ : ∀ y : κ → ι → ℝ, Function.Injective y → (∀ i, |y i μ| < r₁ ∧ |y i ν| < r₁) →
      S (rotPlane μ ν θ y) = S y := by
    intro y hy hsm
    refine rot_eq_of_small_outside hμν θ hr₁ hA1 hR ((Finset.univ.erase μ).erase ν)
      (fun h ↦ Finset.notMem_erase μ Finset.univ (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase ν _) y hy fun i m hm ↦ ?_
    by_cases hmμ : m = μ
    · rw [hmμ]
      exact (hsm i).1
    · by_cases hmν : m = ν
      · rw [hmν]
        exact (hsm i).2
      · exact absurd
          (Finset.mem_erase.mpr ⟨hmν, Finset.mem_erase.mpr ⟨hmμ, Finset.mem_univ m⟩⟩) hm
  -- on the dense set
  have hD : ∀ y ∈ D, S (rotPlane μ ν θ y) = S y := by
    intro y hyD
    have hy : Function.Injective y := hDinj y hyD
    obtain ⟨B, hBpos, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, |y i μ| ≤ B ∧ |y i ν| ≤ B := by
      refine ⟨∑ i, (|y i μ| + |y i ν|) + 1, by positivity, fun i ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun i ↦ |y i μ| + |y i ν|)
        (fun i _ ↦ add_nonneg (abs_nonneg (y i μ)) (abs_nonneg (y i ν))) (Finset.mem_univ i)
      have h2 := abs_nonneg (y i μ)
      have h3 := abs_nonneg (y i ν)
      constructor <;> linarith
    have heq : ∀ t < Real.log (r₁ / B),
        S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) (rotPlane μ ν θ y))) =
          S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) y)) := by
      intro t ht
      have hc : 0 < Real.exp t := Real.exp_pos t
      have hcB : Real.exp t * B < r₁ := by
        have h1 : Real.exp t < r₁ / B := by
          have h2 := Real.exp_lt_exp.mpr ht
          rwa [Real.exp_log (div_pos hr₁ hBpos)] at h2
        exact (lt_div_iff₀ hBpos).mp h1
      rw [← rotPlane_scalePlane hμν]
      refine hJ _ (scaleCoord_injective hc.ne' (scaleCoord_injective hc.ne' hy))
        fun i ↦ ⟨?_, ?_⟩
      · change |scalePt μ (Real.exp t) (scalePt ν (Real.exp t) (y i)) μ| < r₁
        rw [scalePt_self, scalePt_of_ne hμν, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i).1 hc.le) hcB
      · change |scalePt μ (Real.exp t) (scalePt ν (Real.exp t) (y i)) ν| < r₁
        rw [scalePt_of_ne hμν.symm, scalePt_self, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i).2 hc.le) hcB
    have key : S (scaleCoord μ (Real.exp 0) (scaleCoord ν (Real.exp 0) (rotPlane μ ν θ y))) =
        S (scaleCoord μ (Real.exp 0) (scaleCoord ν (Real.exp 0) y)) :=
      eq_of_analyticAlongSines_of_eq_below (hA2 _ (hDrot y hyD)) (hA2 y hyD) heq 0
    simp only [Real.exp_zero, scaleCoord_one] at key
    exact key
  -- everywhere, by density and continuity
  have hopen : IsOpen {x : κ → ι → ℝ | Function.Injective x} := isOpen_setOf_injective
  have hS : ContinuousAt S x := hC.continuousAt (hopen.mem_nhds hx)
  have hSr : ContinuousAt S (rotPlane μ ν θ x) :=
    hC.continuousAt (hopen.mem_nhds (rotPlane_injective hμν θ hx))
  have hΦ : ContinuousAt (fun y : κ → ι → ℝ ↦ S (rotPlane μ ν θ y)) x :=
    hSr.comp_of_eq (continuous_rotPlane μ ν θ).continuousAt rfl
  have hfreq : ∃ᶠ y in 𝓝 x, S (rotPlane μ ν θ y) = S y :=
    (mem_closure_iff_frequently.mp (hDdense x hx)).mono fun y hy ↦ hD y hy
  exact tendsto_nhds_unique_of_frequently_eq hΦ hS hfreq

/-! ## The control: without `hA2` the statement is false -/

/-- The control, for one point in the plane: zero where the sum of the squares of the two
    coordinates is at most `1`, and beyond it the excess over `1` times the square of the
    coordinate `0`. -/
def controlFn (x : Fin 1 → Fin 2 → ℝ) : ℝ :=
  max 0 (x 0 0 ^ 2 + x 0 1 ^ 2 - 1) * x 0 0 ^ 2

/-- The point `(2, 0)` of the control. -/
def controlPt : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, 0]

theorem continuous_controlFn : Continuous controlFn :=
  (continuous_const.max ((((continuous_apply_apply 0 0).pow 2).add
    ((continuous_apply_apply 0 1).pow 2)).sub continuous_const)).mul
    ((continuous_apply_apply 0 0).pow 2)

theorem controlFn_eq_zero_of_small {x : Fin 1 → Fin 2 → ℝ} (hx : x 0 0 ^ 2 + x 0 1 ^ 2 ≤ 1) :
    controlFn x = 0 := by
  unfold controlFn
  rw [max_eq_left (by linarith), zero_mul]

theorem rotPlane_quarter_fst (x : Fin 1 → Fin 2 → ℝ) :
    rotPlane 0 1 (Real.pi / 2) x 0 0 = -x 0 1 := by
  change rotPt 0 1 (Real.pi / 2) (x 0) 0 = -x 0 1
  rw [rotPt_fst, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

theorem rotPlane_quarter_snd (x : Fin 1 → Fin 2 → ℝ) :
    rotPlane 0 1 (Real.pi / 2) x 0 1 = x 0 0 := by
  change rotPt 0 1 (Real.pi / 2) (x 0) 1 = x 0 0
  rw [rotPt_snd (by decide), Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- **The control.** `controlFn` is continuous, it meets `hA1` (the plane has no third
    coordinate) and `hR` at `r₁ = 1 / 2` for the quarter turn, and it takes different values at
    the point `(2, 0)` and at its quarter turn: the conclusion of
    `rot_eq_of_planar_analyticAlongSines` does not follow from `hA1`, `hC` and `hR`. -/
theorem rot_eq_cannot_drop_planar_analyticity :
    ContinuousOn controlFn {x : Fin 1 → Fin 2 → ℝ | Function.Injective x} ∧
    (∀ j : Fin 2, j ≠ 0 → j ≠ 1 → ∀ x : Fin 1 → Fin 2 → ℝ, Function.Injective x →
      AnalyticOnNhd ℝ (fun c : ℝ ↦ controlFn (scaleCoord j c x)) (Ioi 0)) ∧
    (∀ x : Fin 1 → Fin 2 → ℝ, Function.Injective x → (∀ i m, |x i m| < 1 / 2) →
      controlFn (rotPlane 0 1 (Real.pi / 2) x) = controlFn x) ∧
    Function.Injective controlPt ∧
    controlFn (rotPlane 0 1 (Real.pi / 2) controlPt) ≠ controlFn controlPt := by
  refine ⟨continuous_controlFn.continuousOn, ?_, ?_, Function.injective_of_subsingleton _, ?_⟩
  · intro j h0 h1
    exact absurd ((@Fin.forall_fin_two fun j : Fin 2 ↦ j = 0 ∨ j = 1).mpr
      ⟨Or.inl rfl, Or.inr rfl⟩ j) (not_or.mpr ⟨h0, h1⟩)
  · intro x _ hsmall
    have h00 := abs_lt.mp (hsmall 0 0)
    have h01 := abs_lt.mp (hsmall 0 1)
    have hsq0 : x 0 0 ^ 2 < 1 / 4 := by nlinarith [h00.1, h00.2]
    have hsq1 : x 0 1 ^ 2 < 1 / 4 := by nlinarith [h01.1, h01.2]
    have hs : x 0 0 ^ 2 + x 0 1 ^ 2 ≤ 1 := by linarith
    rw [controlFn_eq_zero_of_small hs, controlFn_eq_zero_of_small]
    rw [rotPlane_quarter_fst, rotPlane_quarter_snd, neg_sq]
    linarith
  · have h1 : controlFn controlPt = 12 := by
      have h3 : max (0 : ℝ) ((2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 1) = 3 := by
        rw [max_eq_right (by norm_num)]
        norm_num
      change max (0 : ℝ) ((2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 1) * (2 : ℝ) ^ 2 = 12
      rw [h3]
      norm_num
    have h2 : controlFn (rotPlane 0 1 (Real.pi / 2) controlPt) = 0 := by
      unfold controlFn
      rw [rotPlane_quarter_fst, rotPlane_quarter_snd]
      change max (0 : ℝ) ((-(0 : ℝ)) ^ 2 + (2 : ℝ) ^ 2 - 1) * (-(0 : ℝ)) ^ 2 = 0
      norm_num
    rw [h1, h2]
    norm_num

end

end Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
