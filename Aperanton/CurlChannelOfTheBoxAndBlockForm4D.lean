/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.WeitzenbockSplitAndHaarJacobian4D
import Aperanton.BalabanBlockPropagatorCoercivity4D

/-!
# The curl channel of the second order of the mismatch is the curl form of the whole box, and the
# flat form with a block average bounds it from both sides

Namespace `Aperanton.CurlChannelOfTheBoxAndBlockForm4D`. The module joins three modules of the
library: the second order of the mismatch square by square
(`ExactCurvedWilsonHessianAndParamagneticSplit4D`), the forms of the whole box
(`WeitzenbockSplitAndHaarJacobian4D`), and the flat form with a block average
(`BalabanBlockPropagatorCoercivity4D`).

## What it proves
* `plaqCovCurlExact_eq_plaqCurlTrans`. At the square with corner `x` in the plane `μ < ν`, for
  every field `U` of unitary matrices on the links and every field `X` of matrices on the links,
  the sum of the four transported directions of the square, `plaqCovCurlExact U X`, is
  `plaqCurlTrans U X x μ ν = (A1 - Ad A3) + (A2 - Ad A4)`.
* `wilsonPlaqQuadCurl_eq`, `sum_wilsonPlaqQuadCurl_eq_totalCurlForm`. The curl term of a square
  is the square norm of `plaqCurlTrans`, and the sum of the curl terms over all squares of the
  box is `totalCurlForm U X`.
* `curl_channel_add_gaugeFix_eq_bochner_add_weitzenbock`. For every `U` and `X`:
  `∑ p, wilsonPlaqQuadCurl U X p + covGaugeFixForm U X = bochnerForm U X + weitzenbockForm U X`.
* `blockNormSq_eq`, `linkL2NormSq_eq`, `flatFeynmanForm_eq`. The square norm of the block module
  is `frobNormSqC`; its norm of a field is `∑ e, frobNormSqC (X e)`; its flat form is
  `totalCurlForm 1 X + covGaugeFixForm 1 X`, the two forms at the field of unit matrices.
* `block_form_bounds_the_flat_curl_and_gaugeFix_forms`. On every periodic box with even sides
  `2 N μ`, for `γ ≥ 0` and every field `X` of matrices on the links:
  `min 2 γ * ∑ e, frobNormSqC (X e) ≤ totalCurlForm 1 X + covGaugeFixForm 1 X + blockAvgPenalty γ X`
  and that sum is at most `(16 + γ) * ∑ e, frobNormSqC (X e)`.
* `trace_inv_mul_wilsonHessMatWeitz_eq_zero`. For every `U`, every family `T` of matrices and
  every real matrix `K` on the pairs (link, index) with `det K ≠ 0` whose entries between links
  of different directions vanish: `Tr (K⁻¹ * wilsonHessMatWeitz U T) = 0`.
-/

set_option autoImplicit false

namespace Aperanton.CurlChannelOfTheBoxAndBlockForm4D

open scoped BigOperators Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D (frobInner frobNorm frobInner_apply_sum
  frobInner_self_eq_frobNorm_sq unitary_conjTranspose_mul_self)
open Aperanton.GeneralSimpleLieParaSplit4D (frobNormSqC)
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D (plaqBaseTransportedLinks
  plaqCovCurlExact wilsonPlaqQuadCurl)
open Aperanton.WeitzenbockSplitAndHaarJacobian4D

noncomputable section

variable {N : Fin 4 → ℕ} {d : ℕ}

/-! ## The four transported directions of a square -/

private lemma tl0 (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqBaseTransportedLinks U X (x, ⟨(μ, ν), h⟩) 0 =
      (U (x, μ)).1 * X (x, μ) * (U (x, μ)).1ᴴ := rfl

private lemma tl1 (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqBaseTransportedLinks U X (x, ⟨(μ, ν), h⟩) 1 =
      (U (x, μ) * U (shiftSite4D x μ, ν)).1 * X (shiftSite4D x μ, ν) *
        (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ := rfl

private lemma tl2 (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqBaseTransportedLinks U X (x, ⟨(μ, ν), h⟩) 2 =
      -((U (x, μ) * U (shiftSite4D x μ, ν)).1 * X (shiftSite4D x ν, μ) *
        (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ) := rfl

private lemma tl3 (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqBaseTransportedLinks U X (x, ⟨(μ, ν), h⟩) 3 =
      -((U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 * X (x, ν) *
        (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1ᴴ) := rfl

/-- At the square with corner `x` in the plane `μ < ν`, the sum of the four transported
    directions of the square is `(A1 - Ad A3) + (A2 - Ad A4)`. -/
theorem plaqCovCurlExact_eq_plaqCurlTrans [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqCovCurlExact U X (x, ⟨(μ, ν), h⟩) = plaqCurlTrans U X x μ ν := by
  have hinv : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, (V⁻¹).1 = V.1ᴴ := by
    intro V
    simp [Matrix.star_eq_conjTranspose]
  have hcancel : ∀ (V : Matrix.unitaryGroup (Fin d) ℂ) (Z : Matrix (Fin d) (Fin d) ℂ),
      V.1ᴴ * (V.1 * Z) = Z := fun V Z ↦ by
    rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self, Matrix.one_mul]
  unfold plaqCovCurlExact
  rw [tl0, tl1, tl2, tl3]
  unfold plaqCurlTrans plaqA1 plaqA2 plaqA3 plaqA4 adPlaq plaqHol Xtilde
  simp only [stepFwd, shiftSite4D, Submonoid.coe_mul, hinv, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hcancel]
  abel

/-- The curl term of a square is the square norm of `plaqCurlTrans`. -/
theorem wilsonPlaqQuadCurl_eq [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    wilsonPlaqQuadCurl U X (x, ⟨(μ, ν), h⟩) = frobNormSqC (plaqCurlTrans U X x μ ν) := by
  unfold wilsonPlaqQuadCurl
  rw [← frobInner_self_eq_frobNorm_sq, plaqCovCurlExact_eq_plaqCurlTrans]
  rfl

/-! ## The sum over the squares of the box -/

/-- A sum over the squares of the box is a sum over the corners and the planes `μ < ν`. -/
theorem sum_plaquettes [∀ μ, NeZero (N μ)] (F : Site4D N → Fin 4 → Fin 4 → ℝ)
    (G : Plaquette4D N → ℝ)
    (hG : ∀ (x : Site4D N) (μ ν : Fin 4) (h : μ < ν), G (x, ⟨(μ, ν), h⟩) = F x μ ν) :
    ∑ p : Plaquette4D N, G p = ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, F x μ ν := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : ∑ q : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, G (x, q) =
      ∑ q : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, F x q.1.1 q.1.2 :=
    Finset.sum_congr rfl fun q _ ↦ by
      obtain ⟨⟨μ, ν⟩, h⟩ := q
      exact hG x μ ν h
  calc ∑ q : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, G (x, q)
      = ∑ q : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, F x q.1.1 q.1.2 := h1
    _ = ∑ pq ∈ Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2), F x pq.1 pq.2 :=
        (Finset.sum_subtype _ (fun pq ↦ by simp)
          (fun pq : Fin 4 × Fin 4 ↦ F x pq.1 pq.2)).symm
    _ = ∑ pq : Fin 4 × Fin 4, if pq.1 < pq.2 then F x pq.1 pq.2 else 0 :=
        Finset.sum_filter _ _
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then F x μ ν else 0 := Fintype.sum_prod_type _
    _ = ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, F x μ ν := Finset.sum_congr rfl fun μ _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- The sum of the curl terms over all squares of the box is the curl form of the box. -/
theorem sum_wilsonPlaqQuadCurl_eq_totalCurlForm [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    ∑ p : Plaquette4D N, wilsonPlaqQuadCurl U X p = totalCurlForm U X :=
  sum_plaquettes (fun x μ ν ↦ frobNormSqC (plaqCurlTrans U X x μ ν)) _
    (fun x μ ν h ↦ wilsonPlaqQuadCurl_eq U X x μ ν h)

/-- The curl channel of the box plus the gauge-fixing form is the Bochner form plus the
    Weitzenböck form, at every field of unitary matrices on the links. -/
theorem curl_channel_add_gaugeFix_eq_bochner_add_weitzenbock [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    ∑ p : Plaquette4D N, wilsonPlaqQuadCurl U X p + covGaugeFixForm U X =
      bochnerForm U X + weitzenbockForm U X := by
  rw [sum_wilsonPlaqQuadCurl_eq_totalCurlForm]
  exact exact_lattice_weitzenbock_bochner_split U X

/-! ## The flat form with a block average on the forms of the box -/

/-- The square norm of the block module is `frobNormSqC`. -/
theorem blockNormSq_eq (A : Matrix (Fin d) (Fin d) ℂ) :
    BalabanBlockPropagatorCoercivity4D.frobNormSqC A = frobNormSqC A := by
  have h := frobInner_apply_sum A A
  unfold BalabanBlockPropagatorCoercivity4D.frobNormSqC
  change _ = frobInner A A
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The norm of a field in the block module is the sum of `frobNormSqC` over the links. -/
theorem linkL2NormSq_eq [∀ μ, NeZero (N μ)] (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    BalabanBlockPropagatorCoercivity4D.linkL2NormSq X = ∑ e : Link4D N, frobNormSqC (X e) := by
  unfold BalabanBlockPropagatorCoercivity4D.linkL2NormSq
  exact Finset.sum_congr rfl fun e _ ↦ blockNormSq_eq _

/-- The flat form of the block module is the curl form plus the gauge-fixing form at the field
    of unit matrices. -/
theorem flatFeynmanForm_eq [∀ μ, NeZero (N μ)] (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    BalabanBlockPropagatorCoercivity4D.flatFeynmanForm X =
      totalCurlForm (unitConfig (N := N) (d := d)) X +
        covGaugeFixForm (unitConfig (N := N) (d := d)) X := by
  rw [(flat_feynman_gauge_eq_four_scalar_laplacians X).2]
  unfold BalabanBlockPropagatorCoercivity4D.flatFeynmanForm
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun x _ ↦ ?_
  exact blockNormSq_eq _

/-- On every periodic box with even sides, the curl form plus the gauge-fixing form at the
    field of unit matrices, plus the block average with the weight `γ ≥ 0`, lies between
    `min 2 γ` and `16 + γ` times the square norm of the field. -/
theorem block_form_bounds_the_flat_curl_and_gaugeFix_forms [∀ μ, NeZero (N μ)] {γ : ℝ}
    (hγ : 0 ≤ γ) (X : Link4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    letI : ∀ μ, NeZero (2 * N μ) := fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩
    min 2 γ * ∑ e : Link4D (fun μ ↦ 2 * N μ), frobNormSqC (X e) ≤
        totalCurlForm unitConfig X + covGaugeFixForm unitConfig X +
          BalabanBlockPropagatorCoercivity4D.blockAvgPenalty γ X ∧
      totalCurlForm unitConfig X + covGaugeFixForm unitConfig X +
          BalabanBlockPropagatorCoercivity4D.blockAvgPenalty γ X ≤
        (16 + γ) * ∑ e : Link4D (fun μ ↦ 2 * N μ), frobNormSqC (X e) := by
  have : ∀ μ, NeZero (2 * N μ) := fun μ ↦ ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩
  obtain ⟨h1, h2⟩ :=
    BalabanBlockPropagatorCoercivity4D.flat_balaban_block_coercivity_and_ceiling hγ X
  rw [← linkL2NormSq_eq X, ← flatFeynmanForm_eq X]
  exact ⟨h1, h2⟩

/-! ## The Weitzenböck matrix against an inverse that keeps the direction -/

/-- For a real matrix `K` on the pairs (link, index) with `det K ≠ 0` whose entries between
    links of different directions vanish, the trace of `K⁻¹` times the Weitzenböck matrix is
    zero, at every field of unitary matrices on the links. -/
theorem trace_inv_mul_wilsonHessMatWeitz_eq_zero [∀ μ, NeZero (N μ)] {m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {K : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hdet : K.det ≠ 0)
    (hK : ∀ i j : Link4D N × Fin m, i.1.2 ≠ j.1.2 → K i j = 0) :
    Matrix.trace (K⁻¹ * wilsonHessMatWeitz U T) = 0 :=
  BalabanBlockPropagatorCoercivity4D.trace_inv_lorentzBlockDiag_mul_offDiag_eq_zero
    (fun i : Link4D N × Fin m ↦ i.1.2) hdet hK
    (fun i j h ↦ wilsonHessMatWeitz_lorentzOffDiag U T i.1.1 j.1.1 i.1.2 j.1.2 h i.2 j.2)

end

end Aperanton.CurlChannelOfTheBoxAndBlockForm4D
