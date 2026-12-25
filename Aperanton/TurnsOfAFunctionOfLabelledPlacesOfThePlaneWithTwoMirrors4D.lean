/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TurnsOfThePlaneFromTwoMirrorsAndFewerThanFourPowersForEachInsertion4D
import Aperanton.ConeOfTheSpectrumOfAVectorThatASecondMirrorReads4D

/-!
# The turns of a function of labelled places of the plane with two mirrors

Namespace `Aperanton.PlaneFamily4D`.

* `Motion k`: a symmetric kernel `k` on a type of points with positive sums over the pairs, a point
  `o` with `k o o = 1`, a motion in the time that the kernel carries from one side to the other, and
  a motion along the first axis of the space that leaves the kernel as it is. `Motion.datum`: its
  datum on the finite combinations of points; `Motion.laws`: the laws of the translations of space
  and time on the complexified space; `Motion.insOp`: a map of the points that the kernel carries
  from one side to the other, with a growth of at most `R ^ (2 n)` along its iterates, is a bounded
  operator of the size `R`.
* `OneMirror g κ`: a function `g` of the finite lists of labelled places of the plane with a mirror
  of the time: `g [] = 1`; invariant under the order of the list, the moves of the plane and the
  mirror; positive sums over the pairs of words; bounded and continuous as a word is moved on; and
  the growth of its value at a word with `n` new letters at the time `q` at most the power `2 n` of
  `R (1 + q ^ (-κ))`.
* `OneMirror.cone`: THE CONE: if the function turned by an eighth of a turn has a mirror too, and
  `g` is invariant under a quarter turn, no vector of the datum of `g` has more momentum along the
  axis of the space than energy.
* `OneMirror.lightSystem`: the light system of `g`.
* `OneMirror.turn_of_two_mirrors`: THE STATEMENT: a function with a mirror, whose turn by an eighth
  of a turn has one too, invariant under a quarter turn and continuous along the turns, with
  `κ < 4`, is invariant under every turn, at every list of pairwise distinct places.

FROM WHICH HYPOTHESES: the fields of `OneMirror` for the function and for its turn by an eighth,
with one `κ < 4`. No spectrum, no operator and no continuous symmetry is among them.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: only `κ < 4` enters; the rate `R` of an insertion
is any number, one for each label.

THE CONTROLS: a function that is `1` at every list satisfies the hypotheses with `κ = 0`; the
hypothesis `κ < 4` is the one of `turn_invariant`, whose control stands there.

THE FIELD IT WORKS TOWARDS: the invariance of the limits of the correlators under `O(4)`
(`InvariantLimits` of `MidpointClauseIsTheInvarianceOfTheLimitsOfTheCorrelators4D`), and with it
the midpoint clause of the premise `h2A` of the end theorems.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.PlaneFamily4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.LightRayEvolutions4D
open Aperanton.TurnFromTwoMirrors4D Aperanton.ConeFromAReading4D

noncomputable section
/-! ## 1. The datum of a kernel that a mirror makes positive -/

section Kernel

variable {X : Type*}

/-- the bilinear form of a kernel on the finite combinations -/
def kform (k : X → X → ℝ) : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x ↦ Finsupp.linearCombination ℝ fun y ↦ k x y

lemma kform_single (k : X → X → ℝ) (x y : X) (a b : ℝ) :
    kform k (Finsupp.single x a) (Finsupp.single y b) = a * b * k x y := by
  unfold kform
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single,
    smul_eq_mul, smul_eq_mul]
  ring

/-- a map of the points, on the finite combinations -/
def push (τ : X → X) : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ τ

lemma push_single (τ : X → X) (x : X) (a : ℝ) :
    push τ (Finsupp.single x a) = Finsupp.single (τ x) a := Finsupp.mapDomain_single

lemma push_push (τ σ : X → X) (u : X →₀ ℝ) : push τ (push σ u) = push (τ ∘ σ) u :=
  Finsupp.mapDomain_comp.symm

lemma push_id (u : X →₀ ℝ) : push id u = u := Finsupp.mapDomain_id

lemma kform_push_apply (k : X → X → ℝ) (τ : X → X) (u v : X →₀ ℝ) :
    kform k u (push τ v) = ∑ x ∈ u.support, ∑ y ∈ v.support, u x * v y * k x (τ y) := by
  change kform k u (Finsupp.mapDomain τ v) = _
  unfold kform
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, Function.comp_apply]
  ring

lemma kform_apply (k : X → X → ℝ) (u v : X →₀ ℝ) :
    kform k u v = ∑ x ∈ u.support, ∑ y ∈ v.support, u x * v y * k x y := by
  have h := kform_push_apply k id u v
  rwa [push_id] at h

/-- Two bilinear forms on the finite combinations are equal when they agree on the points. -/
lemma form_ext {A B : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ x y, A (Finsupp.single x 1) (Finsupp.single y 1)
      = B (Finsupp.single x 1) (Finsupp.single y 1)) : A = B := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
  exact h x y

lemma kform_push {k : X → X → ℝ} {τ σ : X → X} (h : ∀ x y, k (τ x) y = k x (σ y))
    (u v : X →₀ ℝ) : kform k (push τ u) v = kform k u (push σ v) := by
  have e : (kform k).comp (push τ) = (kform k).compl₂ (push σ) := form_ext fun x y ↦ by
    change kform k (push τ (Finsupp.single x 1)) (Finsupp.single y 1)
      = kform k (Finsupp.single x 1) (push σ (Finsupp.single y 1))
    rw [push_single, push_single, kform_single, kform_single, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun e u) v

lemma kform_push_push {k : X → X → ℝ} {τ : X → X} (h : ∀ x y, k (τ x) (τ y) = k x y)
    (u v : X →₀ ℝ) : kform k (push τ u) (push τ v) = kform k u v := by
  have e : ((kform k).comp (push τ)).compl₂ (push τ) = kform k := form_ext fun x y ↦ by
    change kform k (push τ (Finsupp.single x 1)) (push τ (Finsupp.single y 1)) = _
    rw [push_single, push_single, kform_single, kform_single, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun e u) v

/-- **A kernel that a mirror makes positive**, with the motion in the time and the motion along the
    first axis of the space. -/
structure Motion (k : X → X → ℝ) where
  symm : ∀ x y, k x y = k y x
  nonneg : ∀ u : X →₀ ℝ, 0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y * k x y
  o : X
  k_o : k o o = 1
  mvt : ℝ → X → X
  mvt_zero : ∀ x, mvt 0 x = x
  mvt_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, mvt (s + t) x = mvt s (mvt t x)
  mvt_o : ∀ t : ℝ, 0 ≤ t → mvt t o = o
  mvt_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y, k (mvt t x) y = k x (mvt t y)
  bdd : ∀ x y, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |k x (mvt t y)| ≤ M
  cont_t : ∀ x y, Tendsto (fun t : ℝ ↦ k x (mvt t y)) (𝓝[>] 0) (𝓝 (k x y))
  mvs : ℝ → X → X
  mvs_zero : ∀ x, mvs 0 x = x
  mvs_add : ∀ (a b : ℝ) (x : X), mvs (a + b) x = mvs a (mvs b x)
  mvs_o : ∀ a : ℝ, mvs a o = o
  mvs_iso : ∀ (a : ℝ) (x y : X), k (mvs a x) (mvs a y) = k x y
  mvs_mvt : ∀ a t : ℝ, 0 ≤ t → ∀ x, mvs a (mvt t x) = mvt t (mvs a x)
  cont_s : ∀ x y, Continuous fun a : ℝ ↦ k x (mvs a y)

namespace Motion

variable {k : X → X → ℝ} (M : Motion k)

/-- **the datum of a kernel that a mirror makes positive** -/
def datum : OSData (X →₀ ℝ) where
  S := kform k
  S_symm := fun u v ↦ by
    have e : kform k = (kform k).flip := form_ext fun x y ↦ by
      rw [LinearMap.flip_apply, kform_single, kform_single, M.symm x y]
    exact LinearMap.congr_fun (LinearMap.congr_fun e u) v
  S_nonneg := fun u ↦ by
    rw [kform_apply]
    exact M.nonneg u
  u0 := Finsupp.single M.o 1
  S_u0 := by
    rw [kform_single, M.k_o]
    norm_num
  shift := fun t ↦ push (M.mvt t)
  shift_zero := fun u ↦ by
    have h : M.mvt 0 = id := funext M.mvt_zero
    rw [h, push_id]
  shift_add := fun {s t} hs ht u ↦ by
    have h : M.mvt (s + t) = M.mvt s ∘ M.mvt t := funext fun x ↦ M.mvt_add s t hs ht x
    rw [push_push, h]
  shift_u0 := fun {t} ht ↦ by rw [push_single, M.mvt_o t ht]
  shift_symm := fun {t} ht u v ↦ kform_push (M.mvt_symm t ht) u v
  shift_bdd := fun u ↦ by
    choose B hB using M.bdd
    have hB0 : ∀ x y, 0 ≤ B x y := fun x y ↦ (abs_nonneg _).trans (hB x y 0 le_rfl)
    refine ⟨∑ x ∈ u.support, ∑ y ∈ u.support, |u x * u y| * B x y,
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (abs_nonneg _) (hB0 x y), fun {t} ht ↦ ?_⟩
    have h : M.mvt t ∘ M.mvt t = M.mvt (t + t) := funext fun x ↦ (M.mvt_add t t ht ht x).symm
    rw [kform_push (M.mvt_symm t ht), push_push, h, kform_push_apply]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    calc u x * u y * k x (M.mvt (t + t) y) ≤ |u x * u y * k x (M.mvt (t + t) y)| := le_abs_self _
      _ = |u x * u y| * |k x (M.mvt (t + t) y)| := abs_mul _ _
      _ ≤ |u x * u y| * B x y :=
          mul_le_mul_of_nonneg_left (hB x y _ (add_nonneg ht ht)) (abs_nonneg _)

/-- the vector of a point -/
def vec (x : X) : OSHilbertC M.datum := Cx.ofReal (osEmbed M.datum (Finsupp.single x 1))

lemma inner_vec (x y : X) : inner ℂ (M.vec x) (M.vec y) = ((k x y : ℝ) : ℂ) := by
  unfold vec
  rw [Cx.inner_ofReal, osEmbed_inner]
  change ((kform k (Finsupp.single x 1) (Finsupp.single y 1) : ℝ) : ℂ) = _
  rw [kform_single, one_mul, one_mul]

lemma vec_o : M.vec M.o = osVacuumC M.datum := rfl

lemma hcont (u : X →₀ ℝ) : Tendsto (fun ε : ℝ ↦ M.datum.S u (M.datum.shift ε u)) (𝓝[>] (0 : ℝ))
    (𝓝 (M.datum.S u u)) := by
  change Tendsto (fun ε : ℝ ↦ kform k u (push (M.mvt ε) u)) (𝓝[>] (0 : ℝ)) (𝓝 (kform k u u))
  simp_rw [kform_push_apply, kform_apply]
  exact tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦ (M.cont_t x y).const_mul _

/-! ### The translations along the first axis -/

/-- the translation along the first axis, on the real space of the datum -/
def spc (a : ℝ) : OSHilbert M.datum →L[ℝ] OSHilbert M.datum :=
  osSymmOp M.datum (push (M.mvs a)) (kform_push_push (M.mvs_iso a))

lemma spc_embed (a : ℝ) (u : X →₀ ℝ) :
    M.spc a (osEmbed M.datum u) = osEmbed M.datum (push (M.mvs a) u) := osSymmOp_embed _ _ _ u

lemma norm_spc (a : ℝ) (ψ : OSHilbert M.datum) : ‖M.spc a ψ‖ = ‖ψ‖ := norm_osSymmOp _ _ _ ψ

lemma spc_zero : M.spc 0 = 1 := os_clm_ext _ fun u ↦ by
  have h : M.mvs 0 = id := funext M.mvs_zero
  rw [spc_embed, h, push_id]
  rfl

lemma spc_add (a b : ℝ) : M.spc (a + b) = M.spc a * M.spc b := os_clm_ext _ fun u ↦ by
  have h : M.mvs (a + b) = M.mvs a ∘ M.mvs b := funext fun x ↦ M.mvs_add a b x
  change _ = M.spc a (M.spc b (osEmbed M.datum u))
  rw [spc_embed, spc_embed, spc_embed, push_push, h]

lemma denseRange_embed : DenseRange (osEmbed M.datum) :=
  UniformSpace.Completion.denseRange_coe.comp (Submodule.mkQ_surjective _).denseRange
    (UniformSpace.Completion.continuous_coe _)

lemma tendsto_spc_embed (u : X →₀ ℝ) :
    Tendsto (fun a : ℝ ↦ M.spc a (osEmbed M.datum u)) (𝓝 0) (𝓝 (osEmbed M.datum u)) := by
  have h1 : Tendsto (fun a : ℝ ↦ 2 * kform k u u - 2 * kform k u (push (M.mvs a) u)) (𝓝 0)
      (𝓝 0) := by
    have h2 : Tendsto (fun a : ℝ ↦ kform k u (push (M.mvs a) u)) (𝓝 0) (𝓝 (kform k u u)) := by
      have h3 : Continuous fun a : ℝ ↦ kform k u (push (M.mvs a) u) := by
        simp_rw [kform_push_apply]
        exact continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun y _ ↦
          continuous_const.mul (M.cont_s x y)
      have h4 := h3.tendsto 0
      have h5 : M.mvs 0 = id := funext M.mvs_zero
      rwa [h5, push_id] at h4
    have h6 := (h2.const_mul 2).const_sub (2 * kform k u u)
    rwa [sub_self] at h6
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h7 : ∀ a : ℝ, ‖M.spc a (osEmbed M.datum u) - osEmbed M.datum u‖ ^ 2
      = 2 * kform k u u - 2 * kform k u (push (M.mvs a) u) := by
    intro a
    rw [spc_embed, ← map_sub, osEmbed_norm_sq]
    change kform k (push (M.mvs a) u - u) (push (M.mvs a) u - u) = _
    have h8 := kform_push_push (M.mvs_iso a) u u
    have h9 : kform k (push (M.mvs a) u) u = kform k u (push (M.mvs a) u) :=
      M.datum.S_symm (push (M.mvs a) u) u
    simp only [map_sub, LinearMap.sub_apply]
    rw [h8, h9]
    ring
  refine tendsto_zero_of_sq_tendsto_zero (fun _ ↦ norm_nonneg _) ?_
  simp_rw [h7]
  exact h1

lemma continuous_spc (ψ : OSHilbert M.datum) : Continuous fun a : ℝ ↦ M.spc a ψ := by
  have h0 : Tendsto (fun a : ℝ ↦ M.spc a ψ) (𝓝 0) (𝓝 ψ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp M.denseRange_embed ψ (ε / 3) (by linarith)
    filter_upwards [Metric.tendsto_nhds.mp (M.tendsto_spc_embed u) (ε / 3) (by linarith)] with a ha
    have h1 : dist (M.spc a ψ) (M.spc a (osEmbed M.datum u)) = dist ψ (osEmbed M.datum u) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_spc]
    calc dist (M.spc a ψ) ψ
        ≤ dist (M.spc a ψ) (M.spc a (osEmbed M.datum u))
          + dist (M.spc a (osEmbed M.datum u)) (osEmbed M.datum u)
          + dist (osEmbed M.datum u) ψ := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [h1, dist_comm (osEmbed M.datum u) ψ]
          linarith
      _ = ε := by ring
  rw [continuous_iff_continuousAt]
  intro b
  have h2 : Tendsto (fun a : ℝ ↦ a - b) (𝓝 b) (𝓝 0) := by
    have hc : Continuous fun a : ℝ ↦ a - b := by fun_prop
    have hl := hc.tendsto b
    rwa [sub_self] at hl
  have h3 := ((M.spc b).continuous.tendsto ψ).comp (h0.comp h2)
  refine h3.congr fun a ↦ ?_
  change M.spc b (M.spc (a - b) ψ) = M.spc a ψ
  have e := M.spc_add b (a - b)
  rw [add_sub_cancel] at e
  rw [e]
  rfl

/-- the translations of the space: only the first axis moves a point -/
def rep (s : Fin 3 → ℝ) : OSHilbert M.datum →L[ℝ] OSHilbert M.datum := M.spc (s 0)

lemma spaceRep : OSSpaceRep M.datum M.rep where
  zero := M.spc_zero
  add := fun s s' ↦ M.spc_add (s 0) (s' 0)
  norm := fun s ψ ↦ M.norm_spc (s 0) ψ
  vacuum := fun s ↦ osSymmOp_vacuum _ _ (kform_push_push (M.mvs_iso (s 0))) (by
    change push (M.mvs (s 0)) (Finsupp.single M.o 1) = Finsupp.single M.o 1
    rw [push_single, M.mvs_o])
  cont := fun ψ ↦ (M.continuous_spc ψ).comp (continuous_apply 0)
  comm := fun s t ↦ osSymmOp_commute_osRealTime _ _ (kform_push_push (M.mvs_iso (s 0)))
    (fun {r} hr u ↦ by
    have e : M.mvs (s 0) ∘ M.mvt r = M.mvt r ∘ M.mvs (s 0) :=
      funext fun x ↦ M.mvs_mvt (s 0) r hr x
    change push (M.mvs (s 0)) (push (M.mvt r) u) = push (M.mvt r) (push (M.mvs (s 0)) u)
    rw [push_push, push_push, e]) t

/-- the translations of space and time on the complexified space of the datum -/
abbrev uni : ℝ → (Fin 3 → ℝ) → (OSHilbertC M.datum →L[ℂ] OSHilbertC M.datum) :=
  osST M.datum M.rep

lemma laws : OSSpaceTimeLaws M.datum M.uni := osSpaceTimeLaws M.datum M.hcont M.spaceRep

lemma massless (w : OSHilbertC M.datum) :
    energyMeasure M.datum w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0 :=
  energyMeasure_zero_eq_zero M.datum M.hcont w

lemma time_vec {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Cx.map (osSemigroup M.datum t) (M.vec x) = M.vec (M.mvt t x) := by
  unfold vec
  rw [Cx.map_ofReal, osSemigroup_embed _ ht]
  congr 2
  exact push_single _ _ _

lemma space_vec (a : ℝ) (x : X) : stOp M.uni (alongAxis a) (M.vec x) = M.vec (M.mvs a x) := by
  have e0 : alongAxis a 0 = 0 := rfl
  have e1 : spacePart (alongAxis a) 0 = a := rfl
  change osRealTime M.datum (-(alongAxis a 0)) (Cx.map (M.spc (spacePart (alongAxis a) 0))
    (M.vec x)) = _
  rw [e0, e1, neg_zero, osRealTime_zero _ M.hcont]
  unfold vec
  rw [Cx.map_ofReal, spc_embed, push_single]
  rfl

/-- Two operators that agree on the vectors of the points are equal. -/
lemma clm_ext_vec {A B : OSHilbertC M.datum →L[ℂ] OSHilbertC M.datum}
    (h : ∀ x, A (M.vec x) = B (M.vec x)) : A = B := by
  have h1 : ∀ u : X →₀ ℝ,
      A (Cx.ofReal (osEmbed M.datum u)) = B (Cx.ofReal (osEmbed M.datum u)) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero =>
      have e : Cx.ofReal (osEmbed M.datum (0 : X →₀ ℝ)) = (0 : OSHilbertC M.datum) := by
        rw [map_zero]
        rfl
      rw [e, map_zero, map_zero]
    | add u v hu hv => rw [map_add, Cx.ofReal_add, map_add, map_add, hu, hv]
    | single x c =>
      have e : Finsupp.single x c = c • Finsupp.single x (1 : ℝ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, map_smul, Cx.ofReal_smul, map_smul, map_smul]
      congr 1
      exact h x
  have h2 : ∀ ψ : OSHilbert M.datum, A (Cx.ofReal ψ) = B (Cx.ofReal ψ) := by
    intro ψ
    refine UniformSpace.Completion.induction_on ψ (isClosed_eq
      (A.continuous.comp continuous_cxOfReal) (B.continuous.comp continuous_cxOfReal)) fun y ↦ ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact h1 u
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have e : v = Cx.ofReal v.re + Complex.I • Cx.ofReal v.im := by ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, h2, h2]

/-- If the measures of the vectors of the points give no mass to a set, no measure does. -/
lemma null_of_vec (N : Set Spacetime4) (h : ∀ x, momentumMeasure M.laws (M.vec x) N = 0)
    (v : OSHilbertC M.datum) : momentumMeasure M.laws v N = 0 := by
  refine cone_of_dense M.laws N (fun u ↦ ?_) v
  change Cx.ofReal (osEmbed M.datum u) ∈ nullSub M.laws N
  induction u using Finsupp.induction_linear with
  | zero =>
    have e : Cx.ofReal (osEmbed M.datum (0 : X →₀ ℝ)) = (0 : OSHilbertC M.datum) := by
      rw [map_zero]
      rfl
    rw [e]
    exact (nullSub M.laws N).zero_mem
  | add u v hu hv =>
    rw [map_add, Cx.ofReal_add]
    exact (nullSub M.laws N).add_mem hu hv
  | single x c =>
    have e : Finsupp.single x c = c • Finsupp.single x (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, Cx.ofReal_smul]
    exact (nullSub M.laws N).smul_mem _ (h x)

/-! ### An insertion -/

section Insertion

variable {τ : X → X} (hτ : ∀ x y, k (τ x) y = k x (τ y)) {R : ℝ} (hR : 0 ≤ R)
  (hgr : ∀ x, ∃ C : ℝ, ∀ n : ℕ, k (τ^[n] x) (τ^[n] x) ≤ C * R ^ (2 * n))

lemma push_pow (n : ℕ) (u : X →₀ ℝ) : (push τ ^ n) u = push (τ^[n]) u := by
  induction n generalizing u with
  | zero => rw [pow_zero, Function.iterate_zero, push_id]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (push τ ^ n) (push τ u) = _
    rw [ih, push_push, ← Function.iterate_succ]

lemma push_eq_sum (σ : X → X) (u : X →₀ ℝ) :
    push σ u = ∑ x ∈ u.support, u x • Finsupp.single (σ x) (1 : ℝ) := by
  change Finsupp.mapDomain σ u = _
  rw [Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

include hτ hR hgr in
lemma ins_bdd (u : X →₀ ℝ) :
    M.datum.S (push τ u) (push τ u) ≤ R ^ 2 * M.datum.S u u := by
  choose C hC using hgr
  have hC0 : ∀ x, 0 ≤ C x := fun x ↦ by
    have h1 := hC x 0
    rw [Function.iterate_zero, id_eq, mul_zero, pow_zero, mul_one] at h1
    have h2 := M.datum.S_nonneg (Finsupp.single x 1)
    change 0 ≤ kform k (Finsupp.single x 1) (Finsupp.single x 1) at h2
    rw [kform_single, one_mul, one_mul] at h2
    linarith
  refine os_symm_bounded M.datum (L := push τ) (kform_push hτ) hR
    (fun u ↦ (∑ x ∈ u.support, |u x| * Real.sqrt (C x)) ^ 2) (fun u n ↦ ?_) u
  have h1 : ‖osEmbed M.datum (push (τ^[n]) u)‖
      ≤ R ^ n * ∑ x ∈ u.support, |u x| * Real.sqrt (C x) := by
    rw [push_eq_sum, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    have h2 : ‖osEmbed M.datum (Finsupp.single (τ^[n] x) (1 : ℝ))‖ ≤ Real.sqrt (C x) * R ^ n := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [osEmbed_norm_sq, mul_pow, Real.sq_sqrt (hC0 x), ← pow_mul, mul_comm n 2]
      change kform k (Finsupp.single (τ^[n] x) 1) (Finsupp.single (τ^[n] x) 1) ≤ _
      rw [kform_single, one_mul, one_mul]
      exact hC x n
    calc |u x| * ‖osEmbed M.datum (Finsupp.single (τ^[n] x) (1 : ℝ))‖
        ≤ |u x| * (Real.sqrt (C x) * R ^ n) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = R ^ n * (|u x| * Real.sqrt (C x)) := by ring
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [osEmbed_norm_sq, mul_pow, ← pow_mul, mul_comm n 2] at h3
  rw [push_pow]
  exact h3

/-- **an insertion as a bounded operator** -/
def insOp : OSHilbertC M.datum →L[ℂ] OSHilbertC M.datum :=
  Cx.map (osOp M.datum (push τ) R hR (M.ins_bdd hτ hR hgr))

lemma norm_insOp_le : ‖M.insOp hτ hR hgr‖ ≤ R :=
  (Cx.norm_map_le _).trans (norm_osOp_le _ _ _ _ _)

lemma insOp_vec (x : X) : M.insOp hτ hR hgr (M.vec x) = M.vec (τ x) := by
  unfold insOp vec
  rw [Cx.map_ofReal, osOp_embed, push_single]

lemma insOp_star : star (M.insOp hτ hR hgr) = M.insOp hτ hR hgr := by
  refine Cx.map_isSelfAdjoint fun φ ψ ↦ ?_
  induction φ, ψ using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (UniformSpace.Completion.Continuous.inner (by fun_prop) (by fun_prop))
      (UniformSpace.Completion.Continuous.inner (by fun_prop) (by fun_prop))
  | ih q₁ q₂ =>
    refine Quotient.inductionOn₂' q₁ q₂ fun u v ↦ ?_
    change inner ℝ (osOp M.datum (push τ) R hR _ (osEmbed M.datum u)) (osEmbed M.datum v)
      = inner ℝ (osEmbed M.datum u) (osOp M.datum (push τ) R hR _ (osEmbed M.datum v))
    rw [osOp_embed, osOp_embed, osEmbed_inner, osEmbed_inner]
    exact kform_push hτ u v

end Insertion

end Motion

end Kernel

/-! ## 2. The words of labelled places of the plane -/

section Words

variable {ι : Type*}

/-- the points of the datum: the words of labelled places of positive time -/
abbrev Word (ι : Type*) := {l : List (ℂ × ι) // IsWord l}

/-- a new first letter at the time `q`, and the word moved on by `2 q` -/
def ins (i : ι) (q : ℝ) (l : List (ℂ × ι)) : List (ℂ × ι) :=
  ((q : ℂ), i) :: l.map (mv (2 * (q : ℂ)))

/-- the kernel of a function of lists: the first word in the mirror of the time -/
def kern (g : List (ℂ × ι) → ℝ) (x y : Word ι) : ℝ := g (x.1.map mir ++ y.1)

/-- **A FUNCTION OF LABELLED PLACES OF THE PLANE WITH A MIRROR OF THE TIME**: one at the empty list,
    invariant under the order of the list, the moves of the plane and the mirror at every list of
    pairwise distinct places, with positive sums over the pairs of words, bounded as a word is moved
    on in time, continuous there at the time `0` and along the axis of the space, and with the
    growth of its values at a word with `n` new letters at the time `q` at most the power `2 n` of
    `R (1 + q ^ (-κ))`. -/
structure OneMirror (g : List (ℂ × ι) → ℝ) (κ : ℝ) : Prop where
  nil : g [] = 1
  perm : ∀ l l' : List (ℂ × ι), l.Perm l' → (l.map Prod.fst).Nodup → g l = g l'
  move : ∀ (l : List (ℂ × ι)) (a : ℂ), (l.map Prod.fst).Nodup → g (l.map (mv a)) = g l
  mirror : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map mir) = g l
  pos : ∀ u : Word ι →₀ ℝ, 0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y * kern g x y
  bdd : ∀ l l' : List (ℂ × ι), IsWord l → IsWord l' → ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
    |g (l.map mir ++ l'.map (mv (t : ℂ)))| ≤ M
  cont_t : ∀ l l' : List (ℂ × ι), IsWord l → IsWord l' →
    Tendsto (fun t : ℝ ↦ g (l.map mir ++ l'.map (mv (t : ℂ)))) (𝓝[>] 0) (𝓝 (g (l.map mir ++ l')))
  cont_s : ∀ l l' : List (ℂ × ι), IsWord l → IsWord l' →
    Continuous fun a : ℝ ↦ g (l.map mir ++ l'.map (mv ((a : ℂ) * Complex.I)))
  chain : ∀ i : ι, ∃ R : ℝ, 0 ≤ R ∧ ∀ q : ℝ, 0 < q → ∀ l : List (ℂ × ι), IsWord l →
    ∃ C : ℝ, ∀ n : ℕ, g (((ins i q)^[n] l).map mir ++ (ins i q)^[n] l)
      ≤ C * (R * (1 + q ^ (-κ))) ^ (2 * n)

lemma isWord_mv {l : List (ℂ × ι)} (h : IsWord l) {a : ℂ} (ha : 0 ≤ a.re) :
    IsWord (l.map (mv a)) := by
  refine ⟨fun p hp ↦ ?_, nodup_mv h.apart a⟩
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  change 0 < (p'.1 + a).re
  rw [Complex.add_re]
  linarith [h.pos p' hp']

lemma map_mir_mv (a : ℂ) (l : List (ℂ × ι)) :
    (l.map (mv a)).map mir = (l.map mir).map (mv (-conj a)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  change (-conj (p.1 + a), p.2) = (-conj p.1 + -conj a, p.2)
  rw [map_add, neg_add]

lemma map_mir_mir (l : List (ℂ × ι)) : (l.map mir).map mir = l := by
  rw [List.map_map]
  have h : (mir ∘ mir : ℂ × ι → ℂ × ι) = id := by
    funext p
    change (-conj (-conj p.1), p.2) = p
    rw [map_neg, Complex.conj_conj, neg_neg]
  rw [h, List.map_id]

lemma neg_conj_ofReal (t : ℝ) : -conj (t : ℂ) = ((-t : ℝ) : ℂ) := by
  rw [Complex.conj_ofReal, Complex.ofReal_neg]

lemma neg_conj_axis (a : ℝ) : -conj ((a : ℂ) * Complex.I) = (a : ℂ) * Complex.I := by
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

/-- a word, moved on by the time `t` when `t ≥ 0` -/
def tmv (t : ℝ) (x : Word ι) : Word ι :=
  ⟨x.1.map (mv ((max t 0 : ℝ) : ℂ)), isWord_mv x.2 (by
    rw [Complex.ofReal_re]
    exact le_max_right _ _)⟩

/-- a word, moved by `a` along the axis of the space -/
def smv (a : ℝ) (x : Word ι) : Word ι :=
  ⟨x.1.map (mv ((a : ℂ) * Complex.I)), isWord_mv x.2 (by simp)⟩

lemma tmv_coe {t : ℝ} (ht : 0 ≤ t) (x : Word ι) : (tmv t x).1 = x.1.map (mv (t : ℂ)) := by
  change x.1.map (mv ((max t 0 : ℝ) : ℂ)) = _
  rw [max_eq_left ht]

/-- a new first letter in a word -/
def insW (i : ι) {q : ℝ} (hq : 0 < q) (x : Word ι) : Word ι := ⟨ins i q x.1, isWord_ins hq x.2 i⟩

lemma insW_iterate (i : ι) {q : ℝ} (hq : 0 < q) (x : Word ι) (n : ℕ) :
    ((insW i hq)^[n] x).1 = (ins i q)^[n] x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

namespace OneMirror

variable {g : List (ℂ × ι) → ℝ} {κ : ℝ} (h : OneMirror g κ)

include h in
lemma kern_symm (x y : Word ι) : kern g x y = kern g y x := by
  have h2 : (x.1.map mir ++ y.1).map mir = x.1 ++ y.1.map mir := by
    rw [List.map_append, map_mir_mir]
  have h3 := h.mirror _ (nodup_mirror x.2 y.2)
  rw [h2] at h3
  exact h3.symm.trans (h.perm _ _ List.perm_append_comm (nodup_mirror y.2 x.2)).symm

include h in
lemma kern_tmv (t : ℝ) (x y : Word ι) : kern g (tmv t x) y = kern g x (tmv t y) := by
  have h1 := h.move _ ((max t 0 : ℝ) : ℂ) (nodup_mirror (tmv t x).2 y.2)
  have e : ((tmv t x).1.map mir ++ y.1).map (mv ((max t 0 : ℝ) : ℂ))
      = x.1.map mir ++ (tmv t y).1 := by
    change ((x.1.map (mv ((max t 0 : ℝ) : ℂ))).map mir ++ y.1).map (mv ((max t 0 : ℝ) : ℂ)) = _
    rw [List.map_append, map_mir_mv, map_mv_mv, neg_conj_ofReal, ← Complex.ofReal_add,
      neg_add_cancel, Complex.ofReal_zero, map_mv_zero]
    rfl
  rw [e] at h1
  exact h1.symm

include h in
lemma kern_insW (i : ι) {q : ℝ} (hq : 0 < q) (x y : Word ι) :
    kern g (insW i hq x) y = kern g x (insW i hq y) := by
  have h1 := h.move _ (2 * (q : ℂ)) (nodup_mirror (insW i hq x).2 y.2)
  have c : -conj (2 * (q : ℂ)) = -(2 * (q : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal]
    congr 2
    exact Complex.conj_ofNat 2
  have e : ((insW i hq x).1.map mir ++ y.1).map (mv (2 * (q : ℂ)))
      = ((q : ℂ), i) :: (x.1.map mir ++ y.1.map (mv (2 * (q : ℂ)))) := by
    change ((((q : ℂ), i) :: x.1.map (mv (2 * (q : ℂ)))).map mir ++ y.1).map (mv (2 * (q : ℂ))) = _
    rw [List.map_cons, List.cons_append, List.map_cons, List.map_append, map_mir_mv, map_mv_mv, c,
      neg_add_cancel, map_mv_zero]
    congr 1
    change (-conj (q : ℂ) + 2 * (q : ℂ), i) = ((q : ℂ), i)
    rw [Complex.conj_ofReal]
    congr 1
    ring
  have hp : (((insW i hq x).1.map mir ++ y.1).map (mv (2 * (q : ℂ)))).Perm
      (x.1.map mir ++ (insW i hq y).1) := by
    rw [e]
    exact List.perm_middle.symm
  exact h1.symm.trans (h.perm _ _ hp (nodup_mv (nodup_mirror (insW i hq x).2 y.2) _))

/-- **the motions of the kernel of a function with a mirror** -/
def motion : Motion (kern g) where
  symm := h.kern_symm
  nonneg := h.pos
  o := ⟨[], isWord_nil⟩
  k_o := h.nil
  mvt := tmv
  mvt_zero := fun x ↦ Subtype.ext (by
    rw [tmv_coe le_rfl, Complex.ofReal_zero, map_mv_zero])
  mvt_add := fun s t hs ht x ↦ Subtype.ext (by
    rw [tmv_coe (add_nonneg hs ht), tmv_coe hs, tmv_coe ht, map_mv_mv, ← Complex.ofReal_add,
      add_comm s t])
  mvt_o := fun _ _ ↦ rfl
  mvt_symm := fun t _ ↦ h.kern_tmv t
  bdd := fun x y ↦ by
    obtain ⟨M, hM⟩ := h.bdd x.1 y.1 x.2 y.2
    refine ⟨M, fun t ht ↦ ?_⟩
    unfold kern
    rw [tmv_coe ht]
    exact hM t ht
  cont_t := fun x y ↦ by
    refine (h.cont_t x.1 y.1 x.2 y.2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold kern
    rw [tmv_coe (le_of_lt ht)]
  mvs := smv
  mvs_zero := fun x ↦ Subtype.ext (by
    change x.1.map (mv (((0 : ℝ) : ℂ) * Complex.I)) = x.1
    rw [Complex.ofReal_zero, zero_mul, map_mv_zero])
  mvs_add := fun a b x ↦ Subtype.ext (by
    change x.1.map (mv (((a + b : ℝ) : ℂ) * Complex.I))
      = (x.1.map (mv ((b : ℂ) * Complex.I))).map (mv ((a : ℂ) * Complex.I))
    rw [map_mv_mv, Complex.ofReal_add, ← add_mul, add_comm (a : ℂ)])
  mvs_o := fun _ ↦ rfl
  mvs_iso := fun a x y ↦ by
    have h1 := h.move _ ((a : ℂ) * Complex.I) (nodup_mirror x.2 y.2)
    have e : (x.1.map mir ++ y.1).map (mv ((a : ℂ) * Complex.I))
        = (smv a x).1.map mir ++ (smv a y).1 := by
      change _ = (x.1.map (mv ((a : ℂ) * Complex.I))).map mir ++ y.1.map (mv ((a : ℂ) * Complex.I))
      rw [List.map_append, map_mir_mv, neg_conj_axis]
    rw [e] at h1
    exact h1
  mvs_mvt := fun a t _ x ↦ Subtype.ext (by
    change (x.1.map (mv ((max t 0 : ℝ) : ℂ))).map (mv ((a : ℂ) * Complex.I))
      = (x.1.map (mv ((a : ℂ) * Complex.I))).map (mv ((max t 0 : ℝ) : ℂ))
    rw [map_mv_mv, map_mv_mv, add_comm])
  cont_s := fun x y ↦ h.cont_s x.1 y.1 x.2 y.2

/-! ### The cone from the second mirror -/

section TwoMirrors

variable {g' : List (ℂ × ι) → ℝ} {κ' : ℝ} (h' : OneMirror g' κ')
  (hg : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g' l = g (l.map (turn (Real.pi / 4))))
  (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)

/-- a place within an eighth of a turn of the axis of the time stays at positive times when it is
    turned by an eighth of a turn, either way -/
lemma front_eighth {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : |w.im| < w.re) :
    0 < front (σ * (Real.pi / 4)) w := by
  have h1 := abs_lt.mp hw
  have h2 : 0 < Real.sqrt 2 / 2 := by positivity
  unfold front
  rcases hσ with rfl | rfl
  · rw [one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four, ← mul_sub]
    exact mul_pos h2 (by linarith)
  · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      neg_mul, sub_neg_eq_add, ← mul_add]
    exact mul_pos h2 (by linarith)

lemma isWord_eighth {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {l : List (ℂ × ι)} (hl : IsWord l)
    (hc : ∀ p ∈ l, |p.1.im| < p.1.re) : IsWord (l.map (turn (σ * (Real.pi / 4)))) := by
  refine ⟨fun p hp ↦ ?_, nodup_turn _ hl.apart⟩
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  rw [re_turn]
  exact front_eighth hσ (hc p' hp')

/-- the shift of the two light rays, turned by an eighth of a turn -/
lemma turned_shift {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u s : ℝ) :
    Complex.exp (((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)
      * ((((u + s) / 2 : ℝ) : ℂ) + ((-(σ * ((u - s) / 2)) : ℝ) : ℂ) * Complex.I)
      = ((-(σ * -(s / Real.sqrt 2)) : ℝ) : ℂ) * Complex.I + ((u / Real.sqrt 2 : ℝ) : ℂ) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  have d : ∀ x : ℝ, x / Real.sqrt 2 = Real.sqrt 2 / 2 * x := by
    intro x
    rw [div_eq_iff h0]
    linear_combination (-(x / 2)) * h2
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : Real.cos (σ * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
    rcases hσ with rfl | rfl
    · rw [one_mul, Real.cos_pi_div_four]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_pi_div_four]
  have hn : Real.sin (σ * (Real.pi / 4)) = σ * (Real.sqrt 2 / 2) := by
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, Real.sin_pi_div_four]
    · rw [neg_one_mul, neg_one_mul, Real.sin_neg, Real.sin_pi_div_four]
  have he : Complex.exp (((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((σ * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hn]
  rw [he, d, d]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    linear_combination (Real.sqrt 2 / 2 * ((u - s) / 2)) * hs
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring

include h hg hq in
/-- **THE SECOND READING OF A WORD**: the kernel of a word with itself, moved on along the two light
    rays, is the kernel of the turned function between the word turned by an eighth of a turn one
    way and the word turned the other way. -/
lemma second_reading {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : Word ι) {c : ℝ} (hc0 : 0 ≤ c)
    {A B : Word ι} (hA : A.1 = (x.1.map (mv (c : ℂ))).map (turn (-(σ * (Real.pi / 4)))))
    (hB : B.1 = (x.1.map (mv (c : ℂ))).map (turn (σ * (Real.pi / 4)))) {u s : ℝ} (hu : 0 < u)
    (hs : 0 < s) :
    kern g x (tmv (2 * c + (u + s) / 2) (smv (-(σ * ((u - s) / 2))) x))
      = kern g' A (tmv (u / Real.sqrt 2) (smv (-(σ * -(s / Real.sqrt 2))) B)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = x.1.map (mv (c : ℂ)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w
      = (((u + s) / 2 : ℝ) : ℂ) + ((-(σ * ((u - s) / 2)) : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have wW : IsWord W := by
    rw [hW]
    exact isWord_mv x.2 (by rw [Complex.ofReal_re]; exact hc0)
  have wre : 0 ≤ w.re := by
    rw [hw]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = W.map mir ++ W.map (mv w) := ⟨_, rfl⟩
  have nL : (L.map Prod.fst).Nodup := by
    rw [hL]
    exact nodup_mirror wW (isWord_mv wW wre)
  -- the first reading
  have e1 : kern g x (tmv (2 * c + (u + s) / 2) (smv (-(σ * ((u - s) / 2))) x)) = g L := by
    rw [← h.move L (c : ℂ) nL]
    unfold kern
    rw [tmv_coe (by linarith)]
    change g (x.1.map mir ++ (x.1.map (mv (((-(σ * ((u - s) / 2)) : ℝ) : ℂ) * Complex.I))).map
      (mv ((2 * c + (u + s) / 2 : ℝ) : ℂ))) = _
    congr 1
    rw [hL, hW, List.map_append, map_mir_mv, map_mv_mv, map_mv_mv, map_mv_mv, map_mv_mv,
      neg_conj_ofReal, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, map_mv_zero, hw]
    congr 3
    push_cast
    ring
  -- the second reading
  have e2 : kern g' A (tmv (u / Real.sqrt 2) (smv (-(σ * -(s / Real.sqrt 2))) B))
      = g' (L.map (turn (σ * (Real.pi / 4)))) := by
    unfold kern
    rw [tmv_coe (by positivity)]
    change g' (A.1.map mir ++ (B.1.map (mv (((-(σ * -(s / Real.sqrt 2)) : ℝ) : ℂ)
      * Complex.I))).map (mv ((u / Real.sqrt 2 : ℝ) : ℂ))) = _
    congr 1
    rw [hA, hB, ← hW, hL, List.map_append, map_mv_mv, ← turned_shift hσ, ← hw]
    congr 1
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ mir_turn _ p
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ ↦ (turn_mv _ _ p).symm
  rw [e1, e2, hg _ (nodup_turn _ nL), map_turn_turn]
  rcases hσ with rfl | rfl
  · have e : 1 * (Real.pi / 4) + Real.pi / 4 = Real.pi / 2 := by ring
    rw [e, hq _ nL]
  · have e : -1 * (Real.pi / 4) + Real.pi / 4 = 0 := by ring
    rw [e, map_turn_zero]

lemma exists_into_cone (x : Word ι) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ p ∈ x.1.map (mv (c : ℂ)), |p.1.im| < p.1.re := by
  have h0 : ∀ a ∈ x.1.map fun p ↦ |p.1.im|, 0 ≤ a := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact abs_nonneg _
  refine ⟨(x.1.map fun p ↦ |p.1.im|).sum, List.sum_nonneg h0, fun p hp ↦ ?_⟩
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
  change |(p'.1 + ((_ : ℝ) : ℂ)).im| < (p'.1 + ((_ : ℝ) : ℂ)).re
  rw [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, add_zero]
  have h1 := List.single_le_sum h0 _ (List.mem_map_of_mem (f := fun p : ℂ × ι ↦ |p.1.im|) hp')
  linarith [x.2.pos p' hp']

include hg hq h' in
/-- one side of the cone, for the vector of a word -/
lemma cone_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : Word ι) :
    ∀ᵐ q ∂(momentumMeasure h.motion.laws (h.motion.vec x)), σ * q 1 ≤ q 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_into_cone x
  have wW : IsWord (x.1.map (mv (c : ℂ))) :=
    isWord_mv x.2 (by rw [Complex.ofReal_re]; exact hc0)
  have hσ' : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have wA : IsWord ((x.1.map (mv (c : ℂ))).map (turn (-(σ * (Real.pi / 4))))) := by
    rw [← neg_mul]
    exact isWord_eighth hσ' wW hc
  refine cone_of_matrix_element h.motion.laws h.motion.massless h'.motion.laws h'.motion.massless
    (h.motion.vec x) (h'.motion.vec ⟨_, wA⟩) (h'.motion.vec ⟨_, isWord_eighth hσ wW hc⟩)
    (c := 2 * c) (by linarith) σ fun u s hu hs ↦ ?_
  rw [Motion.space_vec, Motion.time_vec _ (by linarith), Motion.inner_vec, Motion.space_vec,
    Motion.time_vec _ (by positivity), Motion.inner_vec]
  congr 1
  exact h.second_reading hg hq hσ x hc0 rfl rfl hu hs

include hg hq h' in
/-- **THE SPECTRUM LIES IN THE CONE**: with the second mirror, no vector of the datum has more
    momentum along the axis of the space than energy. -/
theorem cone (v : OSHilbertC h.motion.datum) :
    ∀ᵐ q ∂(momentumMeasure h.motion.laws v), |q 1| ≤ q 0 := by
  rw [ae_iff]
  refine h.motion.null_of_vec _ (fun x ↦ ?_) v
  have h1 := h.cone_side h' hg hq (Or.inl rfl) x
  have h2 := h.cone_side h' hg hq (Or.inr rfl) x
  rw [← ae_iff]
  filter_upwards [h1, h2] with q hq1 hq2
  rw [abs_le]
  constructor <;> linarith

end TwoMirrors

end OneMirror

end Words

/-! ## 3. The light system of a function with two mirrors, and its turns -/

namespace OneMirror

section System

variable {ι : Type*} {g : List (ℂ × ι) → ℝ} {κ : ℝ} (h : OneMirror g κ)

/-- the rate of the insertion of a label -/
def rateOf (i : ι) : ℝ := (h.chain i).choose

lemma rateOf_nonneg (i : ι) : 0 ≤ h.rateOf i := (h.chain i).choose_spec.1

lemma rate_nonneg (i : ι) {q : ℝ} (hq : 0 < q) : 0 ≤ h.rateOf i * (1 + q ^ (-κ)) :=
  mul_nonneg (h.rateOf_nonneg i) (add_nonneg zero_le_one (Real.rpow_nonneg hq.le _))

lemma growth (i : ι) {q : ℝ} (hq : 0 < q) (x : Word ι) : ∃ C : ℝ, ∀ n : ℕ,
    kern g ((insW i hq)^[n] x) ((insW i hq)^[n] x)
      ≤ C * (h.rateOf i * (1 + q ^ (-κ))) ^ (2 * n) := by
  obtain ⟨C, hC⟩ := (h.chain i).choose_spec.2 q hq x.1 x.2
  refine ⟨C, fun n ↦ ?_⟩
  unfold kern
  rw [insW_iterate]
  exact hC n

/-- **the insertion of a label**, spread over the time `q` before and after -/
def insB (i : ι) (q : ℝ) : OSHilbertC h.motion.datum →L[ℂ] OSHilbertC h.motion.datum :=
  if hq : 0 < q then
    h.motion.insOp (h.kern_insW i hq) (h.rate_nonneg i hq) (h.growth i hq) else 0

lemma insB_eq (i : ι) {q : ℝ} (hq : 0 < q) : h.insB i q
    = h.motion.insOp (h.kern_insW i hq) (h.rate_nonneg i hq) (h.growth i hq) := dite_eq_left hq

lemma insB_vec (i : ι) {q : ℝ} (hq : 0 < q) (x : Word ι) :
    h.insB i q (h.motion.vec x) = h.motion.vec (insW i hq x) := by
  rw [h.insB_eq i hq, Motion.insOp_vec]

lemma insB_star (i : ι) {q : ℝ} (hq : 0 < q) : star (h.insB i q) = h.insB i q := by
  rw [h.insB_eq i hq, Motion.insOp_star]

lemma norm_insB_le (hκ : 0 ≤ κ) (i : ι) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ‖h.insB i q‖ ≤ 2 * h.rateOf i * q ^ (-κ) := by
  rw [h.insB_eq i hq]
  refine (h.motion.norm_insOp_le _ _ _).trans ?_
  have h1 : 1 ≤ q ^ (-κ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq hq1 (neg_nonpos.mpr hκ)
  calc h.rateOf i * (1 + q ^ (-κ)) ≤ h.rateOf i * (q ^ (-κ) + q ^ (-κ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (h.rateOf_nonneg i)
    _ = 2 * h.rateOf i * q ^ (-κ) := by ring

/-- the evolution along the first light ray -/
def evp (z : ℂ) : OSHilbertC h.motion.datum →L[ℂ] OSHilbertC h.motion.datum :=
  along h.motion.laws ray₁ z

/-- the evolution along the second light ray -/
def evm (z : ℂ) : OSHilbertC h.motion.datum →L[ℂ] OSHilbertC h.motion.datum :=
  along h.motion.laws ray₂ z

section Cone

variable (hcone : ∀ v : OSHilbertC h.motion.datum,
  ∀ᵐ q ∂(momentumMeasure h.motion.laws v), |q 1| ≤ q 0)

include hcone in
lemma ev_time {s : ℝ} (hs : 0 < s) :
    h.evp ((s : ℂ) / 2) * h.evm ((s : ℂ) / 2) = Cx.map (osSemigroup h.motion.datum s) := by
  have h1 := along_light h.motion.laws h.motion.massless hcone hs 0
  have e : alongAxis 0 = 0 := by
    funext j
    fin_cases j <;> rfl
  rw [e, stOp_zero h.motion.laws, mul_one, Complex.ofReal_zero, zero_mul, sub_zero, add_zero] at h1
  exact h1

include hcone in
lemma ev_move (x : Word ι) {w : ℂ} (hw : 0 < w.re) :
    (h.evp (conj w / 2) * h.evm (w / 2)) (h.motion.vec x)
      = h.motion.vec ⟨x.1.map (mv w), isWord_mv x.2 hw.le⟩ := by
  have h1 := along_light h.motion.laws h.motion.massless hcone hw w.im
  have e1 : (w.re : ℂ) - w.im * Complex.I = conj w := by
    apply Complex.ext <;> simp
  rw [e1, Complex.re_add_im] at h1
  have h2 : h.evp (conj w / 2) * h.evm (w / 2)
      = Cx.map (osSemigroup h.motion.datum w.re) * stOp h.motion.uni (alongAxis w.im) := h1
  rw [h2]
  change Cx.map (osSemigroup h.motion.datum w.re)
    (stOp h.motion.uni (alongAxis w.im) (h.motion.vec x)) = _
  rw [Motion.space_vec, Motion.time_vec _ hw.le]
  congr 1
  refine Subtype.ext ?_
  change (tmv w.re (smv w.im x)).1 = x.1.map (mv w)
  rw [tmv_coe hw.le]
  change (x.1.map (mv ((w.im : ℂ) * Complex.I))).map (mv (w.re : ℂ)) = _
  rw [map_mv_mv, add_comm, Complex.re_add_im]

include hcone in
lemma insB_shift (i : ι) {q s : ℝ} (hq : 0 < q) (hs : 0 < s) : h.insB i (q + s)
    = h.evp ((s : ℂ) / 2) * h.evm ((s : ℂ) / 2) * h.insB i q
      * (h.evp ((s : ℂ) / 2) * h.evm ((s : ℂ) / 2)) := by
  rw [h.ev_time hcone hs]
  refine h.motion.clm_ext_vec fun x ↦ ?_
  change _ = Cx.map (osSemigroup h.motion.datum s) (h.insB i q
    (Cx.map (osSemigroup h.motion.datum s) (h.motion.vec x)))
  rw [Motion.time_vec _ hs.le, insB_vec _ _ hq, Motion.time_vec _ hs.le,
    insB_vec _ _ (add_pos hq hs)]
  congr 1
  refine Subtype.ext ?_
  change ins i (q + s) x.1 = (tmv s (insW i hq (tmv s x))).1
  rw [tmv_coe hs.le]
  change ins i (q + s) x.1 = (((q : ℂ), i) :: (tmv s x).1.map (mv (2 * (q : ℂ)))).map (mv (s : ℂ))
  rw [tmv_coe hs.le, List.map_cons, map_mv_mv, map_mv_mv]
  unfold ins
  congr 1
  · change (((q + s : ℝ) : ℂ), i) = ((q : ℂ) + (s : ℂ), i)
    rw [Complex.ofReal_add]
  · congr 2
    push_cast
    ring

open Classical in
/-- **THE LIGHT SYSTEM OF A FUNCTION WITH A MIRROR**, when the spectrum of its datum lies in the
    cone. -/
def lightSystem (hκ : 0 ≤ κ) : LightSystem ι g κ (OSHilbertC h.motion.datum) where
  Ep := h.evp
  Em := h.evm
  Ep_diff := differentiableOn_along _ _
  Em_diff := differentiableOn_along _ _
  Ep_norm := fun _ hz ↦ norm_along_le _ _ hz
  Em_norm := fun _ hz ↦ norm_along_le _ _ hz
  Ep_add := fun _ _ hz hw ↦ along_add _ _ hz hw
  Em_add := fun _ _ hz hw ↦ along_add _ _ hz hw
  Ep_star := fun _ hz ↦ along_star _ _ hz
  Em_star := fun _ hz ↦ along_star _ _ hz
  comm := fun _ _ hz hw ↦ along_comm _ (nonneg_ray₁ _ hcone) (nonneg_ray₂ _ hcone) hz hw
  Om := osVacuumC h.motion.datum
  Ep_Om := fun _ hz ↦ along_vacuum _ _ hz
  Em_Om := fun _ hz ↦ along_vacuum _ _ hz
  B := h.insB
  B_star := fun i _ hq ↦ h.insB_star i hq
  B_shift := fun i _ _ hq hs ↦ h.insB_shift hcone i hq hs
  size := fun i ↦ 2 * h.rateOf i
  size_nonneg := fun i ↦ mul_nonneg zero_le_two (h.rateOf_nonneg i)
  B_norm := fun i _ hq hq1 ↦ h.norm_insB_le hκ i hq hq1
  emb := fun l ↦ if hl : IsWord l then h.motion.vec ⟨l, hl⟩ else 0
  emb_nil := (dite_eq_left isWord_nil).trans h.motion.vec_o
  emb_move := fun l hl w hw ↦ by
    rw [dite_eq_left hl, dite_eq_left (isWord_mv hl hw.le)]
    exact h.ev_move hcone ⟨l, hl⟩ hw
  emb_ins := fun l hl i q hq ↦ by
    rw [dite_eq_left hl, dite_eq_left (isWord_ins hq hl i)]
    exact h.insB_vec i hq ⟨l, hl⟩
  emb_inner := fun l l' hl hl' ↦ by
    rw [dite_eq_left hl, dite_eq_left hl']
    exact h.motion.inner_vec ⟨l, hl⟩ ⟨l', hl'⟩

end Cone

end System

/-- **THE TURNS OF A FUNCTION WITH TWO MIRRORS**: a function of labelled places of the plane with a
    mirror of the time, whose turn by an eighth of a turn has one too, invariant under a quarter
    turn and continuous along the turns, is invariant under every turn, at every list of pairwise
    distinct places, when each insertion costs fewer than four powers of its spread. -/
theorem turn_of_two_mirrors {ι : Type*} {g g' : List (ℂ × ι) → ℝ} {κ : ℝ} (h : OneMirror g κ)
    (h' : OneMirror g' κ) (hκ0 : 0 ≤ κ) (hκ : κ < 4)
    (hg : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g' l = g (l.map (turn (Real.pi / 4))))
    (hq : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup → g (l.map (turn (Real.pi / 2))) = g l)
    (hcont : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      Continuous fun θ : ℝ ↦ g (l.map (turn θ)))
    {l : List (ℂ × ι)} (hl : (l.map Prod.fst).Nodup) (θ : ℝ) : g (l.map (turn θ)) = g l := by
  have e4 : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
  have hg2 : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      g l = g' (l.map (turn (Real.pi / 4))) := by
    intro l hl
    rw [hg _ (nodup_turn _ hl), map_turn_turn, e4, hq l hl]
  have hq2 : ∀ l : List (ℂ × ι), (l.map Prod.fst).Nodup →
      g' (l.map (turn (Real.pi / 2))) = g' l := by
    intro l hl
    rw [hg _ (nodup_turn _ hl), hg l hl, map_turn_turn, add_comm, ← map_turn_turn,
      hq _ (nodup_turn _ hl)]
  exact turn_invariant (h.lightSystem (h.cone h' hg hq) hκ0)
    (h'.lightSystem (h'.cone h hg2 hq2) hκ0) hκ0 hκ hg hq h.move h.perm hcont hl θ

end OneMirror

end

end Aperanton.PlaneFamily4D
