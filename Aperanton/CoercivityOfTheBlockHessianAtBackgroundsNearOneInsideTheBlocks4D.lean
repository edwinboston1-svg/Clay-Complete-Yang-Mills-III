import Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# The block Hessian is coercive at every background whose links inside the blocks are near one, and at the smooth background of a coarse field with small Wilson deficit

Namespace `Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D`. The
module imports root 1389 `UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D`.

PROVEN: the covariant form of the tree-gauge coercivity of root 485; the lower bound of the
matrix `curvedQuadHessMat` at a curved background; the two coercivity hypotheses `hco_V` and
`hco_1` of the determinant-ratio sandwich `CGDE2c` of root 1321.

* `covariant_nonTree_plaq_stapled_sum_le`: for a background `U` on the fine torus with
  `frobNorm (ρ (U e) - 1) ≤ δ` on every link `e` inside a block, `52 * δ ≤ 1`, and a fluctuation
  field `Y` that vanishes on the tree links,
  `∑_e ‖Y e‖² ≤ 192 * ∑_ℓ ‖covStapledMeanCurl ℓ‖² + 2691840 * ∑_p ‖covPlaqCurl p‖²`.
  The links that leave a block carry no hypothesis: the coarse field may be any field.
* `curvedQuadHessMat_coercive_of_intraBlock_near_one`: for `β > 0`, `a > 0` and such a
  background, `(min (β / 2691840) (a / 192) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_U x`.
* `curvedQuadHessMat_smoothBackground_coercive`: the same bound at the tree-fixed smooth
  background of a coarse field `V` whose quarter-angle shifts are bounded by `s`,
  `702 * s ≤ 1`.
* `curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit`: the same bound at the
  tree-fixed smooth background of a coarse field all of whose plaquettes have Wilson deficit at
  most `δ_V`, with `2 * sqrt (2 * δ_V)` inside the chart radius and
  `1053 * sqrt (2 * δ_V) ≤ 1`. This is the hypothesis `hco_V` of `CGDE2c`.
* `covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_smallDeficit`: the
  statement of `CGDE2c` with its two coercivity hypotheses proved, at the constant
  `c = min (β / 2691840) (a / 192) + F.c_R / 12`; it takes the remaining hypotheses of
  `CGDE2c` and `1053 * sqrt (2 * δ_V) ≤ 1`.
* `nonTree_sub_smoothBackground_le_of_plaq_and_stapled` (the rigidity of the tree gauge): for
  a coarse field `V` whose quarter-angle shifts are bounded by `s ≤ 1 / 10` and a field `W` on
  the non-tree links whose plaquette holonomies are within `ε` of one and whose stapled
  deficits at the coarse links of `V` are at most `a * τ ^ 2`, on every non-tree link `W` is
  within `20 * τ + 3 * ε + 27 / 2 * s` of the tree-fixed smooth background of `V`.
* `mem_chartSet_of_plaq_and_stapled`: with `20 * τ + 3 * ε + 27 / 2 * s < r_f / 2` such a `W`
  is in the chart set of radius `r_f` around the smooth background of `V`, the set over which
  the block integral of `CGDE2c` is taken. A field outside that set has a plaquette farther
  than `ε` from one or a coarse link with stapled deficit above `a * τ ^ 2`.
* `blockIntegrand_le_of_not_mem_chartSet`: for every field `W` outside that chart set the
  integrand of the block integral, the stapled block kernel times the Wilson weight, is at
  most `exp (2 * a * d * |L_c|) * exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2)))`.
* `frobNorm_smoothBackground_sub_coarseBlockBg_le`: for a coarse field whose quarter-angle
  shifts are bounded by `s ≤ 1 / 10`, the tree-fixed smooth background is within `27 / 2 * s`
  of the block background `coarseBlockBg` on every non-tree link.
* `mem_nonTreeChartRegion_of_mem_chartSet`, `mem_chartSet_of_mem_nonTreeChartRegion`: the
  chart set of radius `r₁` around the smooth background lies in the chart set
  `nonTreeChartRegion` of radius `r_w` around the block background when
  `3 * r₁ + 27 * s < r_w`, and that one lies in the chart set of radius `r₂` around the smooth
  background when `3 * r_w + 27 * s < r₂`.
* `setIntegral_compl_chartSet_le_stepStapledNonChartTail`: the integral of the block integrand
  over the complement of the chart set of radius `r₂` around the smooth background is at most
  the tail `stepStapledNonChartTail` of root 1314 at the radius `r_w`; the integral of that
  tail over the coarse fields is bounded in root 1314 (`stepStapledNonChartTail_l1_le`).
* `stepStapledChartPart_between_chartSet_integrals`: the chart part `stepStapledChartPart` of
  the step at the radius `r_w` lies between the block integrals over the chart sets of the
  radii `r₁` and `r₂` around the smooth background; the weight `stepStapledWeight` of the step
  is at least the first and at most the second plus the tail.

## The proof

Inside a block every link is at most three plaquettes away from the tree, and the covariant
curl of a plaquette is a sum of four transported terms of the norms of its four links; so every
link inside a block is bounded by three times the root of the sum of the squared covariant
curls of the plaquettes of the block. The transported sum along a stapled path of the coarse
link `(x, μ)` is the transported fluctuation of the link that leaves the block at the offset of
the path, plus nine terms on links inside the blocks `x` and `x + μ`. Two links that leave the
block at offsets that differ in one bit are related by the plaquette between them. The
transports along links inside a block differ from the identity by at most twice their distance
from one, and this is the one place where the background enters.

For the rigidity: a field that is one on the tree links and has plaquette holonomies within
`ε` of one is within `3 * ε` of one on every link inside a block; its stapled path of the tree
order at an offset is the product of the two links along the coarse link at that offset; and
the deficit of the stapled action of a coarse link is `a / 192` times the sum over the 192
stapled paths of half the squared distance of the path from the coarse link variable, so it
bounds each of them. The smooth background is within `27 / 2 * s` of one on the links inside
a block and of the coarse link variable on the links that leave a block.

For the integrand: the Wilson character lies between `-d` and `d`, so the stapled action of a
coarse link lies between `-a * d` and `a * d`, its normalizing integral is at least
`exp (-a * d)`, and the kernel of a coarse link is at most `exp (2 * a * d)` times the
exponential of minus its deficit; the Wilson deficit of a plaquette is half its squared
distance from one.

For the two chart sets: an element of the exponential ball of radius `r ≤ 1 / 10` is within
`3 / 2 * r` of one, and an element within `r / 2` of one lies in the exponential ball of radius
`r`; the two backgrounds are within `27 / 2 * s` of each other. The chart part of the step is
the integral of the block integrand over the chart set of the block background, since the
weight of the step is the integral over all fields on the non-tree links and the tail is the
integral over the complement.
-/

set_option autoImplicit false

namespace Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix.Norms.Frobenius
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.SmoothQuarterAngleBackgroundAndSaddleRelaxation4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CovariantQuarterSaddleActionAndNonlinearRelaxation4D
open Aperanton.CurvedQuarterSaddleFluctuationExpansion4D
open Aperanton.CurvedStapledKernelNormalizationAndGaussianSaddle4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CurvedGaussianDetEvaluationAndOddTaylorFlow4D
open Aperanton.UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D

noncomputable section

/-! ### Transports of matrices by group elements -/

/-- The adjoint action of a group element on the matrices of the carrier. -/
private def adMat {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  F.rep.ρ g * M * (F.rep.ρ g)ᴴ

/-- The distance of a group element from one, in the carrier. -/
private def linkDev {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : ℝ :=
  frobNorm (F.rep.ρ g - 1)

private lemma rho_conj_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : (F.rep.ρ g)ᴴ * F.rep.ρ g = 1 :=
  F.rep.ρ_conjTranspose_mul g

private lemma rho_inv_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : F.rep.ρ g⁻¹ = (F.rep.ρ g)ᴴ := by
  calc F.rep.ρ g⁻¹ = F.rep.ρ g⁻¹ * (F.rep.ρ g * (F.rep.ρ g)ᴴ) := by
        rw [F.rep.ρ_unitary g, Matrix.mul_one]
    _ = (F.rep.ρ g⁻¹ * F.rep.ρ g) * (F.rep.ρ g)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (F.rep.ρ g)ᴴ := by
        rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]

private lemma frobNorm_rho_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * M) = frobNorm M := by
  have hu : F.rep.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact F.rep.ρ_unitary g
  exact frobNorm_unitary_mul_left ⟨F.rep.ρ g, hu⟩ M

private lemma frobNorm_mul_rho_conj {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (M * (F.rep.ρ g)ᴴ) = frobNorm M := by
  have hu : (F.rep.ρ g)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact rho_conj_mul F g
  exact frobNorm_unitary_mul_right M ⟨(F.rep.ρ g)ᴴ, hu⟩

private lemma frobNorm_adMat {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adMat F g M) = frobNorm M := by
  unfold adMat
  rw [frobNorm_mul_rho_conj, frobNorm_rho_mul]

private lemma adMat_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    adMat F (g * h) M = adMat F g (adMat F h M) := by
  unfold adMat
  rw [F.rep.ρ_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma linkDev_nonneg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : 0 ≤ linkDev F g :=
  frobNorm_nonneg _

private lemma linkDev_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : linkDev F (1 : G) = 0 := by
  unfold linkDev
  rw [F.rep.ρ_one, sub_self, frobNorm_zero]

private lemma linkDev_mul_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    linkDev F (g * h) ≤ linkDev F g + linkDev F h := by
  unfold linkDev
  have h1 : F.rep.ρ (g * h) - 1 = F.rep.ρ g * (F.rep.ρ h - 1) + (F.rep.ρ g - 1) := by
    rw [F.rep.ρ_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [h1]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_rho_mul]
  linarith

private lemma frobNorm_conj_sub_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm ((F.rep.ρ g)ᴴ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have h : (F.rep.ρ g)ᴴ - 1 = (F.rep.ρ g - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [h, frobNorm_conjTranspose]

private lemma linkDev_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : linkDev F g⁻¹ = linkDev F g := by
  unfold linkDev
  rw [rho_inv_eq, frobNorm_conj_sub_one]

private lemma frobNorm_adMat_sub_self_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adMat F g M - M) ≤ 2 * linkDev F g * frobNorm M := by
  unfold adMat linkDev
  have hsplit : F.rep.ρ g * M * (F.rep.ρ g)ᴴ - M =
      (F.rep.ρ g - 1) * M * (F.rep.ρ g)ᴴ + M * ((F.rep.ρ g)ᴴ - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hsplit]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_mul_rho_conj]
  have h1 := frobNorm_mul_le (F.rep.ρ g - 1) M
  have h2 := frobNorm_mul_le M ((F.rep.ρ g)ᴴ - 1)
  rw [frobNorm_conj_sub_one] at h2
  linarith

/-! ### The covariant curl of a plaquette as a sum of four transported terms -/

private lemma covPlaqCurl_eq_adMat {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ} (U : Link4D N → G)
    (X : Link4D N →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (Y : Link4D N → F.lieAlg)
    (hXY : ∀ e, (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 = (Y e).1)
    (y : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    covPlaqCurl F U X (y, ⟨(μ, ν), h⟩) =
      adMat F (U (y, μ)) (Y (y, μ)).1 +
        adMat F (U (y, μ) * U (shiftSite4D y μ, ν)) (Y (shiftSite4D y μ, ν)).1 -
        adMat F (U (y, ν) * U (shiftSite4D y ν, μ)) (Y (shiftSite4D y ν, μ)).1 -
        adMat F (U (y, ν)) (Y (y, ν)).1 := by
  unfold covPlaqCurl adMat
  simp only [rho_inv_eq, hXY]

/-! ### Site arithmetic of the blocks -/

private lemma shiftSite4D_eq_add_single_cbh {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma shiftSite4D_blockSite4D_of_false_cbh {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) x (Function.update ξ ν true) := by
  rw [shiftSite4D_eq_add_single_cbh]
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [blockSite4D, fineOffset, boolStep, hξ]
  · simp [blockSite4D, fineOffset, boolStep, h]

private lemma condStepSite_blockSite4D_of_false_cbh {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool) (hξ : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ξ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp [condStepSite]
  · have hf : ξ ν = false := hξ rfl
    simp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_of_false_cbh x hf

private lemma shift2_dblSite4D_eq_cbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    let s : ℕ := (x ν).val + 1
    have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
          2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]
      dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma mem_blockPlaqFinset_of_blockSite_cbh {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    ((blockSite4D (Nf := Nf) x ξ, pq) : Plaquette4D Nf) ∈ blockPlaqFinset hNf x := by
  unfold blockPlaqFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  dsimp only
  have heq : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← heq, Equiv.symm_apply_apply]

/-- Two steps along `μ` from a site of the block `x` land on the site of the block `x + μ` with
    the same offset. -/
private lemma shift2_blockSite4D_cbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) :
    shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η) μ) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) η := by
  unfold blockSite4D
  rw [← shift2_dblSite4D_eq_cbh hNf x μ]
  simp only [shiftSite4D_eq_add_single_cbh]
  abel

/-- The sites of the four transverse steps of a stapled path are sites of the block, and the
    step at each of them goes along an axis whose bit is not yet set. -/
private lemma fwd_sites_cbh {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ∃ ξ0 ξ1 ξ2 ξ3 : Fin 4 → Bool,
      dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x ξ0 ∧
      condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) = blockSite4D (Nf := Nf) x ξ1 ∧
      condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) =
        blockSite4D (Nf := Nf) x ξ2 ∧
      condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
        (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) = blockSite4D (Nf := Nf) x ξ3 ∧
      ξ0 (σ 0) = false ∧ ξ1 (σ 1) = false ∧ ξ2 (σ 2) = false ∧ ξ3 (σ 3) = false := by
  have h01 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  have h02 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have h03 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
  have h12 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  have h13 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
  have h23 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
  have e0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x (fun _ ↦ false) :=
    (blockSite4D_zeroParity x).symm
  have b0 : (fun _ : Fin 4 ↦ false) (σ 0) = false := rfl
  have e1 := condStepSite_blockSite4D_of_false_cbh (Nf := Nf) x (ξ := fun _ ↦ false)
    (ν := σ 0) (η (σ 0)) (fun _ ↦ rfl)
  have b1 : Function.update (fun _ : Fin 4 ↦ false) (σ 0) (η (σ 0) || false) (σ 1) = false := by
    rw [Function.update_of_ne h01]
  have e2 := condStepSite_blockSite4D_of_false_cbh (Nf := Nf) x (ν := σ 1) (η (σ 1))
    (fun _ ↦ b1)
  have b2 : Function.update (Function.update (fun _ : Fin 4 ↦ false) (σ 0) (η (σ 0) || false))
      (σ 1) (η (σ 1) || Function.update (fun _ : Fin 4 ↦ false) (σ 0) (η (σ 0) || false) (σ 1))
      (σ 2) = false := by
    rw [Function.update_of_ne h12, Function.update_of_ne h02]
  have e3 := condStepSite_blockSite4D_of_false_cbh (Nf := Nf) x (ν := σ 2) (η (σ 2))
    (fun _ ↦ b2)
  have b3 : Function.update (Function.update (Function.update (fun _ : Fin 4 ↦ false) (σ 0)
      (η (σ 0) || false)) (σ 1)
      (η (σ 1) || Function.update (fun _ : Fin 4 ↦ false) (σ 0) (η (σ 0) || false) (σ 1))) (σ 2)
      (η (σ 2) || Function.update (Function.update (fun _ : Fin 4 ↦ false) (σ 0)
        (η (σ 0) || false)) (σ 1)
        (η (σ 1) || Function.update (fun _ : Fin 4 ↦ false) (σ 0) (η (σ 0) || false) (σ 1))
        (σ 2)) (σ 3) = false := by
    rw [Function.update_of_ne h23, Function.update_of_ne h13, Function.update_of_ne h03]
  refine ⟨_, _, _, _, e0, ?_, ?_, ?_, b0, b1, b2, b3⟩
  · rw [e0]; exact e1
  · rw [e0, e1]; exact e2
  · rw [e0, e1, e2]; exact e3

/-! ### The links inside a block: at most three plaquettes away from the tree -/

private lemma clear_bit_cbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (n : Link4D Nf → ℝ) (c : Plaquette4D Nf → ℝ)
    (hn0 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), n e = 0)
    (hP : ∀ (y : Site4D Nf) (μ ν : Fin 4) (h : μ < ν),
      n (shiftSite4D y ν, μ) ≤
        n (y, μ) + n (shiftSite4D y μ, ν) + n (y, ν) + c (y, ⟨(μ, ν), h⟩))
    (x : Site4D Nc) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hc : ∀ q ∈ blockPlaqFinset hNf x, c q ≤ R₀)
    {ξ : Fin 4 → Bool} {μ ν : Fin 4}
    (hξμ : ξ μ = false) (hμν : μ < ν) (habove : ∀ ρ : Fin 4, ν < ρ → ξ ρ = false) :
    let ξ' := Function.update ξ ν false
    (ξ' μ = false ∧ ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false) ∧
    n (blockSite4D (Nf := Nf) x ξ, μ) ≤ n (blockSite4D (Nf := Nf) x ξ', μ) + R₀ := by
  intro ξ'
  have hne_μν : μ ≠ ν := ne_of_lt hμν
  have hξ'μ : ξ' μ = false := by simp [ξ', hne_μν, hξμ]
  have htail' : ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false := by
    intro ρ hνρ
    rcases eq_or_lt_of_le hνρ with rfl | hlt
    · simp [ξ']
    · have hne_ρν : ρ ≠ ν := ne_of_gt hlt
      simp [ξ', hne_ρν, habove ρ hlt]
  refine ⟨⟨hξ'μ, htail'⟩, ?_⟩
  by_cases hξν : ξ ν = true
  · have hp_mem : ((blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩) : Plaquette4D Nf) ∈
        blockPlaqFinset hNf x :=
      mem_blockPlaqFinset_of_blockSite_cbh hNf x ξ' ⟨(μ, ν), hμν⟩
    have hrail1 : n (blockSite4D (Nf := Nf) x ξ', ν) = 0 :=
      hn0 _ (mem_treeLinkFinset_of_tail_false x htail')
    have hshift_μ : shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ =
        blockSite4D (Nf := Nf) x (Function.update ξ' μ true) :=
      shiftSite4D_blockSite4D_of_false_cbh x hξ'μ
    have hrail2 : n (shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ, ν) = 0 := by
      rw [hshift_μ]
      refine hn0 _ (mem_treeLinkFinset_of_tail_false x fun ρ hνρ ↦ ?_)
      have hρμ : ρ ≠ μ := ne_of_gt (lt_of_lt_of_le hμν hνρ)
      simp [hρμ, htail' ρ hνρ]
    have hshift_ν : shiftSite4D (blockSite4D (Nf := Nf) x ξ') ν =
        blockSite4D (Nf := Nf) x ξ := by
      rw [shiftSite4D_blockSite4D_of_false_cbh x (by simp [ξ'])]
      congr 1
      funext ρ
      by_cases h : ρ = ν
      · subst h; simp [ξ', hξν]
      · simp [ξ', h]
    have hPp := hP (blockSite4D (Nf := Nf) x ξ') μ ν hμν
    rw [hrail1, hrail2, hshift_ν] at hPp
    have hc_le : c (blockSite4D (Nf := Nf) x ξ', ⟨(μ, ν), hμν⟩) ≤ R₀ := hc _ hp_mem
    linarith
  · have hξν_f : ξ ν = false := Bool.eq_false_iff.mpr hξν
    have hξ'_eq : ξ' = ξ := by
      funext ρ
      by_cases h : ρ = ν
      · subst h; simp [ξ', hξν_f]
      · simp [ξ', h]
    rw [hξ'_eq]
    linarith

private lemma intra_le_three_cbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (n : Link4D Nf → ℝ) (c : Plaquette4D Nf → ℝ)
    (hn0 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), n e = 0)
    (hP : ∀ (y : Site4D Nf) (μ ν : Fin 4) (h : μ < ν),
      n (shiftSite4D y ν, μ) ≤
        n (y, μ) + n (shiftSite4D y μ, ν) + n (y, ν) + c (y, ⟨(μ, ν), h⟩))
    (x : Site4D Nc) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hc : ∀ q ∈ blockPlaqFinset hNf x, c q ≤ R₀)
    {ξ : Fin 4 → Bool} {μ : Fin 4} (hξμ : ξ μ = false) :
    n (blockSite4D (Nf := Nf) x ξ, μ) ≤ 3 * R₀ := by
  rcases (show μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 by fin_cases μ <;> simp) with rfl | rfl | rfl | rfl
  · obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := clear_bit_cbh hNf n c hn0 hP x hR₀ hc hξμ (ν := 3) (by decide)
      (fun ρ hρ ↦ by omega)
    obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := clear_bit_cbh hNf n c hn0 hP x hR₀ hc h3μ (ν := 2) (by decide)
      (fun ρ hρ ↦ h3t ρ (by omega))
    obtain ⟨⟨h1μ, h1t⟩, hb1⟩ := clear_bit_cbh hNf n c hn0 hP x hR₀ hc h2μ (ν := 1) (by decide)
      (fun ρ hρ ↦ h2t ρ (by omega))
    have h0_tree : n (blockSite4D (Nf := Nf) x
        (Function.update (Function.update (Function.update ξ 3 false) 2 false) 1 false), 0) =
        0 := by
      refine hn0 _ (mem_treeLinkFinset_of_tail_false x fun ρ _ ↦ ?_)
      rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with
        rfl | rfl | rfl | rfl
      · exact h1μ
      · exact h1t 1 (by decide)
      · exact h1t 2 (by decide)
      · exact h1t 3 (by decide)
    linarith
  · obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := clear_bit_cbh hNf n c hn0 hP x hR₀ hc hξμ (ν := 3) (by decide)
      (fun ρ hρ ↦ by omega)
    obtain ⟨⟨h2μ, h2t⟩, hb2⟩ := clear_bit_cbh hNf n c hn0 hP x hR₀ hc h3μ (ν := 2) (by decide)
      (fun ρ hρ ↦ h3t ρ (by omega))
    have h1_tree : n (blockSite4D (Nf := Nf) x
        (Function.update (Function.update ξ 3 false) 2 false), 1) = 0 := by
      refine hn0 _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ ?_)
      rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with
        rfl | rfl | rfl | rfl
      · exact absurd hρ (by decide)
      · exact h2μ
      · exact h2t 2 (by decide)
      · exact h2t 3 (by decide)
    linarith
  · obtain ⟨⟨h3μ, h3t⟩, hb3⟩ := clear_bit_cbh hNf n c hn0 hP x hR₀ hc hξμ (ν := 3) (by decide)
      (fun ρ hρ ↦ by omega)
    have h2_tree : n (blockSite4D (Nf := Nf) x (Function.update ξ 3 false), 2) = 0 := by
      refine hn0 _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ ?_)
      rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with
        rfl | rfl | rfl | rfl
      · exact absurd hρ (by decide)
      · exact absurd hρ (by decide)
      · exact h3μ
      · exact h3t 3 (by decide)
    linarith
  · have h3_tree : n (blockSite4D (Nf := Nf) x ξ, 3) = 0 := by
      refine hn0 _ (mem_treeLinkFinset_of_tail_false x fun ρ hρ ↦ ?_)
      rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with
        rfl | rfl | rfl | rfl
      · exact absurd hρ (by decide)
      · exact absurd hρ (by decide)
      · exact absurd hρ (by decide)
      · exact hξμ
    linarith

/-! ### Lists of signed steps -/

/-- The holonomy of a list of signed steps. -/
private def stepsHol {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : List (G × F.lieAlg × Bool) → G
  | [] => 1
  | (g, _, true) :: rest => g * stepsHol F rest
  | (g, _, false) :: rest => g⁻¹ * stepsHol F rest

private lemma transportList_append {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (W : G) (l₁ l₂ : List (G × F.lieAlg × Bool)) :
    signedStepsTransportList F W (l₁ ++ l₂) =
      signedStepsTransportList F W l₁ ++
        signedStepsTransportList F (W * stepsHol F l₁) l₂ := by
  induction l₁ generalizing W with
  | nil => simp [signedStepsTransportList, stepsHol]
  | cons s r ih =>
    obtain ⟨g, X, b⟩ := s
    cases b
    · simp only [List.cons_append, signedStepsTransportList, stepsHol, ih, _root_.mul_assoc]
    · simp only [List.cons_append, signedStepsTransportList, stepsHol, ih, _root_.mul_assoc]

private lemma transportList_cons_true {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (W g : G) (X : F.lieAlg)
    (rest : List (G × F.lieAlg × Bool)) :
    signedStepsTransportList F W ((g, X, true) :: rest) =
      faithfulAdjointConj F (W * g) X :: signedStepsTransportList F (W * g) rest := by
  simp only [signedStepsTransportList]

private lemma frobNorm_transportList_sum_le {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) (W : G)
    (l : List (G × F.lieAlg × Bool)) :
    frobNorm ((signedStepsTransportList F W l).sum).1 ≤
      (l.map fun s ↦ frobNorm s.2.1.1).sum := by
  induction l generalizing W with
  | nil => simp [signedStepsTransportList, frobNorm_zero]
  | cons s r ih =>
    obtain ⟨g, X, b⟩ := s
    cases b
    · simp only [signedStepsTransportList, List.sum_cons, List.map_cons, Submodule.coe_add]
      have hn : frobNorm (faithfulAdjointConj F W (-X)).1 = frobNorm X.1 := by
        have h : (faithfulAdjointConj F W (-X)).1 = adMat F W (-X).1 := rfl
        rw [h, frobNorm_adMat, Submodule.coe_neg, frobNorm_neg]
      exact (frobNorm_add_le _ _).trans (add_le_add hn.le (ih _))
    · simp only [signedStepsTransportList, List.sum_cons, List.map_cons, Submodule.coe_add]
      have hn : frobNorm (faithfulAdjointConj F (W * g) X).1 = frobNorm X.1 := by
        have h : (faithfulAdjointConj F (W * g) X).1 = adMat F (W * g) X.1 := rfl
        rw [h, frobNorm_adMat]
      exact (frobNorm_add_le _ _).trans (add_le_add hn.le (ih _))

private lemma linkDev_stepsHol_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (l : List (G × F.lieAlg × Bool)) :
    linkDev F (stepsHol F l) ≤ (l.map fun s ↦ linkDev F s.1).sum := by
  induction l with
  | nil => simp [stepsHol, linkDev_one]
  | cons s r ih =>
    obtain ⟨g, X, b⟩ := s
    cases b
    · simp only [stepsHol, List.map_cons, List.sum_cons]
      exact (linkDev_mul_le F _ _).trans (add_le_add (linkDev_inv F g).le ih)
    · simp only [stepsHol, List.map_cons, List.sum_cons]
      exact (linkDev_mul_le F _ _).trans (add_le_add le_rfl ih)

/-- The transported sum along a list of steps with one marked forward step: the sum minus the
    marked term is bounded by the norms of the other steps. -/
private lemma transportList_split_bound {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (first rest : List (G × F.lieAlg × Bool)) (g : G) (X : F.lieAlg) :
    frobNorm (((signedStepsTransportList F 1 (first ++ (g, X, true) :: rest)).sum).1 -
        adMat F (stepsHol F first) (adMat F g X.1)) ≤
      (first.map fun s ↦ frobNorm s.2.1.1).sum + (rest.map fun s ↦ frobNorm s.2.1.1).sum := by
  rw [transportList_append, transportList_cons_true, List.sum_append, List.sum_cons,
    _root_.one_mul]
  have hT : (faithfulAdjointConj F (stepsHol F first * g) X).1 =
      adMat F (stepsHol F first) (adMat F g X.1) := by
    rw [← adMat_mul]
    rfl
  rw [Submodule.coe_add, Submodule.coe_add, hT]
  have hsplit : ((signedStepsTransportList F 1 first).sum).1 +
      (adMat F (stepsHol F first) (adMat F g X.1) +
        ((signedStepsTransportList F (stepsHol F first * g) rest).sum).1) -
      adMat F (stepsHol F first) (adMat F g X.1) =
      ((signedStepsTransportList F 1 first).sum).1 +
        ((signedStepsTransportList F (stepsHol F first * g) rest).sum).1 := by abel
  rw [hsplit]
  exact (frobNorm_add_le _ _).trans
    (add_le_add (frobNorm_transportList_sum_le F 1 first)
      (frobNorm_transportList_sum_le F _ rest))

private lemma pathSteps_gen_cbh {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (f0 f1 f2 f3 f4 k3 k2 k1 k0 : G × F.lieAlg × Bool) (g : G) (X : F.lieAlg) {B B' δ : ℝ}
    (hn0 : frobNorm f0.2.1.1 ≤ B) (hn1 : frobNorm f1.2.1.1 ≤ B) (hn2 : frobNorm f2.2.1.1 ≤ B)
    (hn3 : frobNorm f3.2.1.1 ≤ B) (hn4 : frobNorm f4.2.1.1 ≤ B)
    (hm3 : frobNorm k3.2.1.1 ≤ B') (hm2 : frobNorm k2.2.1.1 ≤ B')
    (hm1 : frobNorm k1.2.1.1 ≤ B') (hm0 : frobNorm k0.2.1.1 ≤ B')
    (hd0 : linkDev F f0.1 ≤ δ) (hd1 : linkDev F f1.1 ≤ δ) (hd2 : linkDev F f2.1 ≤ δ)
    (hd3 : linkDev F f3.1 ≤ δ) (hd4 : linkDev F f4.1 ≤ δ) :
    linkDev F (stepsHol F [f0, f1, f2, f3, f4]) ≤ 5 * δ ∧
      frobNorm (((signedStepsTransportList F 1
        [f0, f1, f2, f3, f4, (g, X, true), k3, k2, k1, k0]).sum).1 -
        adMat F (stepsHol F [f0, f1, f2, f3, f4]) (adMat F g X.1)) ≤ 5 * B + 4 * B' := by
  constructor
  · refine (linkDev_stepsHol_le F _).trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  · refine (transportList_split_bound F [f0, f1, f2, f3, f4] [k3, k2, k1, k0] g X).trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith

/-- One conditional step of a stapled path. -/
private def fwdStep {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (Y : Link4D Nf → F.lieAlg) (s : Site4D Nf) (α : Fin 4) (b t : Bool) :
    G × F.lieAlg × Bool :=
  if b then (U (s, α), Y (s, α), t) else ((1 : G), (0 : F.lieAlg), t)

private lemma frobNorm_fwdStep_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (Y : Link4D Nf → F.lieAlg) (s : Site4D Nf) (α : Fin 4) (b t : Bool) {B : ℝ}
    (hB : 0 ≤ B) (h : frobNorm (Y (s, α)).1 ≤ B) :
    frobNorm (fwdStep F U Y s α b t).2.1.1 ≤ B := by
  unfold fwdStep
  cases b
  · simpa [frobNorm_zero] using hB
  · simpa using h

private lemma linkDev_fwdStep_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (Y : Link4D Nf → F.lieAlg) (s : Site4D Nf) (α : Fin 4) (b t : Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : linkDev F (U (s, α)) ≤ δ) :
    linkDev F (fwdStep F U Y s α b t).1 ≤ δ := by
  unfold fwdStep
  cases b
  · simpa [linkDev_one] using hδ
  · simpa using h

/-! ### The links that leave a block -/

/-- The fluctuation on the link that leaves the block `x` along `μ` at the offset `η`, carried
    to the start of that link. -/
private def exitZ {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (Y : Link4D Nf → F.lieAlg) (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  adMat F (U (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ))
    (Y (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ)).1

/-- The root of the sum of the squared covariant curls of the plaquettes of a block. -/
private def blockRoot {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (X : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (x : Site4D Nc) : ℝ :=
  Real.sqrt (∑ q ∈ blockPlaqFinset hNf x, frobNorm (covPlaqCurl F U X q) ^ 2)

/-- The transported sum along a stapled path is, up to the links inside the two blocks, the
    transported fluctuation of the link that leaves the block at the offset of the path. -/
private lemma pathCurl_sites_cbh {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (Y : Link4D Nf → F.lieAlg) (Rf : Site4D Nc → ℝ) {δ : ℝ}
    (hRf : ∀ x, 0 ≤ Rf x) (hδ : 0 ≤ δ)
    (hI : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      frobNorm (Y (blockSite4D (Nf := Nf) x ξ, α)).1 ≤ 3 * Rf x)
    (hU : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      linkDev F (U (blockSite4D (Nf := Nf) x ξ, α)) ≤ δ)
    (x : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η μ = false) (σ : Equiv.Perm (Fin 4))
    (y0 y1 y2 y3 z0 z1 z2 z3 : Site4D Nf) (ξ0 ξ1 ξ2 ξ3 ζ0 ζ1 ζ2 ζ3 : Fin 4 → Bool)
    (hy0 : y0 = blockSite4D (Nf := Nf) x ξ0) (hy1 : y1 = blockSite4D (Nf := Nf) x ξ1)
    (hy2 : y2 = blockSite4D (Nf := Nf) x ξ2) (hy3 : y3 = blockSite4D (Nf := Nf) x ξ3)
    (hz0 : z0 = blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ0)
    (hz1 : z1 = blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ1)
    (hz2 : z2 = blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ2)
    (hz3 : z3 = blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ3)
    (hb0 : ξ0 (σ 0) = false) (hb1 : ξ1 (σ 1) = false) (hb2 : ξ2 (σ 2) = false)
    (hb3 : ξ3 (σ 3) = false) (hc0 : ζ0 (σ 0) = false) (hc1 : ζ1 (σ 1) = false)
    (hc2 : ζ2 (σ 2) = false) (hc3 : ζ3 (σ 3) = false) :
    ∃ W : G, linkDev F W ≤ 5 * δ ∧
      frobNorm (((signedStepsTransportList F 1
        [fwdStep F U Y y0 (σ 0) (η (σ 0)) true, fwdStep F U Y y1 (σ 1) (η (σ 1)) true,
         fwdStep F U Y y2 (σ 2) (η (σ 2)) true, fwdStep F U Y y3 (σ 3) (η (σ 3)) true,
         (U (blockSite4D (Nf := Nf) x η, μ), Y (blockSite4D (Nf := Nf) x η, μ), true),
         (U (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ),
           Y (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ), true),
         fwdStep F U Y z3 (σ 3) (η (σ 3)) false, fwdStep F U Y z2 (σ 2) (η (σ 2)) false,
         fwdStep F U Y z1 (σ 1) (η (σ 1)) false,
         fwdStep F U Y z0 (σ 0) (η (σ 0)) false]).sum).1 -
        adMat F W (exitZ F U Y x μ η)) ≤ 15 * Rf x + 12 * Rf (shiftSite4D x μ) := by
  subst hy0 hy1 hy2 hy3 hz0 hz1 hz2 hz3
  have h3 : (0 : ℝ) ≤ 3 * Rf x := by have := hRf x; linarith
  have h3' : (0 : ℝ) ≤ 3 * Rf (shiftSite4D x μ) := by
    have := hRf (shiftSite4D x μ); linarith
  obtain ⟨hW, hb⟩ := pathSteps_gen_cbh F
    (fwdStep F U Y (blockSite4D (Nf := Nf) x ξ0) (σ 0) (η (σ 0)) true)
    (fwdStep F U Y (blockSite4D (Nf := Nf) x ξ1) (σ 1) (η (σ 1)) true)
    (fwdStep F U Y (blockSite4D (Nf := Nf) x ξ2) (σ 2) (η (σ 2)) true)
    (fwdStep F U Y (blockSite4D (Nf := Nf) x ξ3) (σ 3) (η (σ 3)) true)
    (U (blockSite4D (Nf := Nf) x η, μ), Y (blockSite4D (Nf := Nf) x η, μ), true)
    (fwdStep F U Y (blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ3) (σ 3) (η (σ 3)) false)
    (fwdStep F U Y (blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ2) (σ 2) (η (σ 2)) false)
    (fwdStep F U Y (blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ1) (σ 1) (η (σ 1)) false)
    (fwdStep F U Y (blockSite4D (Nf := Nf) (shiftSite4D x μ) ζ0) (σ 0) (η (σ 0)) false)
    (U (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ))
    (Y (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ))
    (B := 3 * Rf x) (B' := 3 * Rf (shiftSite4D x μ)) (δ := δ)
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3 (hI x ξ0 (σ 0) hb0))
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3 (hI x ξ1 (σ 1) hb1))
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3 (hI x ξ2 (σ 2) hb2))
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3 (hI x ξ3 (σ 3) hb3))
    (hI x η μ hη)
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3' (hI (shiftSite4D x μ) ζ3 (σ 3) hc3))
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3' (hI (shiftSite4D x μ) ζ2 (σ 2) hc2))
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3' (hI (shiftSite4D x μ) ζ1 (σ 1) hc1))
    (frobNorm_fwdStep_le F U Y _ _ _ _ h3' (hI (shiftSite4D x μ) ζ0 (σ 0) hc0))
    (linkDev_fwdStep_le F U Y _ _ _ _ hδ (hU x ξ0 (σ 0) hb0))
    (linkDev_fwdStep_le F U Y _ _ _ _ hδ (hU x ξ1 (σ 1) hb1))
    (linkDev_fwdStep_le F U Y _ _ _ _ hδ (hU x ξ2 (σ 2) hb2))
    (linkDev_fwdStep_le F U Y _ _ _ _ hδ (hU x ξ3 (σ 3) hb3))
    (hU x η μ hη)
  refine ⟨_, hW, ?_⟩
  have hsum : 5 * (3 * Rf x) + 4 * (3 * Rf (shiftSite4D x μ)) =
      15 * Rf x + 12 * Rf (shiftSite4D x μ) := by ring
  rw [← hsum]
  exact hb

private lemma pathCurl_sub_exit_le_cbh {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (Y : Link4D Nf → F.lieAlg) (Rf : Site4D Nc → ℝ) {δ : ℝ}
    (hRf : ∀ x, 0 ≤ Rf x) (hδ : 0 ≤ δ)
    (hI : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      frobNorm (Y (blockSite4D (Nf := Nf) x ξ, α)).1 ≤ 3 * Rf x)
    (hU : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      linkDev F (U (blockSite4D (Nf := Nf) x ξ, α)) ≤ δ)
    (x : Site4D Nc) (μ : Fin 4) {η : Fin 4 → Bool} (hη : η μ = false)
    (σ : Equiv.Perm (Fin 4)) :
    ∃ W : G, linkDev F W ≤ 5 * δ ∧
      frobNorm ((covStapledPathCurl F U Y (x, μ) η σ).1 - adMat F W (exitZ F U Y x μ η)) ≤
        15 * Rf x + 12 * Rf (shiftSite4D x μ) := by
  obtain ⟨ξ0, ξ1, ξ2, ξ3, hy0, hy1, hy2, hy3, hb0, hb1, hb2, hb3⟩ :=
    fwd_sites_cbh (Nf := Nf) x η σ
  obtain ⟨ζ0, ζ1, ζ2, ζ3, hz0, hz1, hz2, hz3, hc0, hc1, hc2, hc3⟩ :=
    fwd_sites_cbh (Nf := Nf) (shiftSite4D x μ) η σ
  exact pathCurl_sites_cbh F U Y Rf hRf hδ hI hU x μ hη σ _ _ _ _ _ _ _ _
    ξ0 ξ1 ξ2 ξ3 ζ0 ζ1 ζ2 ζ3 hy0 hy1 hy2 hy3 hz0 hz1 hz2 hz3 hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3

/-- Two links that leave a block at offsets that differ in one bit: the plaquette between them
    relates their transported fluctuations. -/
private lemma exit_flip_cbh {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (X : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (Y : Link4D Nf → F.lieAlg)
    (hXY : ∀ e, (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 = (Y e).1)
    (x : Site4D Nc) {μ ν : Fin 4} (hμν : μ ≠ ν) {η' : Fin 4 → Bool}
    (hη'μ : η' μ = false) (hη'ν : η' ν = false) :
    frobNorm (exitZ F U Y x μ η' -
        adMat F (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν))
          (exitZ F U Y x μ (Function.update η' ν true))) ≤
      blockRoot F hNf U X x +
        frobNorm (Y (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν)).1 +
        frobNorm (Y (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η') μ) μ, ν)).1 := by
  have hs_block : shiftSite4D (blockSite4D (Nf := Nf) x η') μ =
      blockSite4D (Nf := Nf) x (Function.update η' μ true) :=
    shiftSite4D_blockSite4D_of_false_cbh x hη'μ
  have hsν : shiftSite4D (blockSite4D (Nf := Nf) x (Function.update η' ν true)) μ =
      shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η') μ) ν := by
    rw [← shiftSite4D_blockSite4D_of_false_cbh x hη'ν]
    exact shiftSite4D_comm _ hμν.symm
  have hR : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      frobNorm (covPlaqCurl F U X (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, pq)) ≤
        blockRoot F hNf U X x := fun pq ↦ by
    unfold blockRoot
    apply Real.le_sqrt_of_sq_le
    refine Finset.single_le_sum (f := fun q ↦ frobNorm (covPlaqCurl F U X q) ^ 2)
      (fun q _ ↦ sq_nonneg _) ?_
    rw [hs_block]
    exact mem_blockPlaqFinset_of_blockSite_cbh hNf x _ pq
  have hZ : exitZ F U Y x μ (Function.update η' ν true) =
      adMat F (U (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η') μ) ν, μ))
        (Y (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η') μ) ν, μ)).1 := by
    unfold exitZ
    rw [hsν]
  rw [hZ]
  unfold exitZ
  generalize shiftSite4D (blockSite4D (Nf := Nf) x η') μ = s at hR ⊢
  rcases lt_or_gt_of_ne hμν with h | h
  · have hC := covPlaqCurl_eq_adMat F U X Y hXY s μ ν h
    have hid : adMat F (U (s, μ)) (Y (s, μ)).1 -
        adMat F (U (s, ν)) (adMat F (U (shiftSite4D s ν, μ)) (Y (shiftSite4D s ν, μ)).1) =
        covPlaqCurl F U X (s, ⟨(μ, ν), h⟩) -
          adMat F (U (s, μ) * U (shiftSite4D s μ, ν)) (Y (shiftSite4D s μ, ν)).1 +
          adMat F (U (s, ν)) (Y (s, ν)).1 := by
      rw [hC, adMat_mul F (U (s, ν))]
      abel
    rw [hid]
    have t1 := frobNorm_add_le (covPlaqCurl F U X (s, ⟨(μ, ν), h⟩) -
      adMat F (U (s, μ) * U (shiftSite4D s μ, ν)) (Y (shiftSite4D s μ, ν)).1)
      (adMat F (U (s, ν)) (Y (s, ν)).1)
    have t2 := frobNorm_sub_le (covPlaqCurl F U X (s, ⟨(μ, ν), h⟩))
      (adMat F (U (s, μ) * U (shiftSite4D s μ, ν)) (Y (shiftSite4D s μ, ν)).1)
    rw [frobNorm_adMat] at t1 t2
    have t3 := hR ⟨(μ, ν), h⟩
    linarith
  · have hC := covPlaqCurl_eq_adMat F U X Y hXY s ν μ h
    have hid : adMat F (U (s, μ)) (Y (s, μ)).1 -
        adMat F (U (s, ν)) (adMat F (U (shiftSite4D s ν, μ)) (Y (shiftSite4D s ν, μ)).1) =
        -covPlaqCurl F U X (s, ⟨(ν, μ), h⟩) + adMat F (U (s, ν)) (Y (s, ν)).1 -
          adMat F (U (s, μ) * U (shiftSite4D s μ, ν)) (Y (shiftSite4D s μ, ν)).1 := by
      rw [hC, adMat_mul F (U (s, ν))]
      abel
    rw [hid]
    have t1 := frobNorm_sub_le (-covPlaqCurl F U X (s, ⟨(ν, μ), h⟩) +
      adMat F (U (s, ν)) (Y (s, ν)).1)
      (adMat F (U (s, μ) * U (shiftSite4D s μ, ν)) (Y (shiftSite4D s μ, ν)).1)
    have t2 := frobNorm_add_le (-covPlaqCurl F U X (s, ⟨(ν, μ), h⟩))
      (adMat F (U (s, ν)) (Y (s, ν)).1)
    rw [frobNorm_adMat] at t1 t2
    rw [frobNorm_neg] at t2
    have t3 := hR ⟨(ν, μ), h⟩
    linarith

private lemma frobNorm_sub_le_four {d : ℕ} (A B C D E : Matrix (Fin d) (Fin d) ℂ) {K : ℝ}
    (h1 : frobNorm (B - A) ≤ K) (h2 : frobNorm (C - B) ≤ K) (h3 : frobNorm (D - C) ≤ K)
    (h4 : frobNorm (E - D) ≤ K) : frobNorm (A - E) ≤ 4 * K := by
  have e : A - E = -(B - A) - (C - B) - (D - C) - (E - D) := by abel
  rw [e]
  have t1 := frobNorm_sub_le (-(B - A) - (C - B) - (D - C)) (E - D)
  have t2 := frobNorm_sub_le (-(B - A) - (C - B)) (D - C)
  have t3 := frobNorm_sub_le (-(B - A)) (C - B)
  have t4 := frobNorm_neg (B - A)
  linarith

/-- The links inside a block are bounded by three times the root of the block. -/
private lemma intra_le_cov_cbh {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (X : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (Y : Link4D Nf → F.lieAlg)
    (hXY : ∀ e, (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 = (Y e).1)
    (hY0 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Y e = 0)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4) (hξ : ξ α = false) :
    frobNorm (Y (blockSite4D (Nf := Nf) x ξ, α)).1 ≤ 3 * blockRoot F hNf U X x := by
  unfold blockRoot
  refine intra_le_three_cbh hNf (fun e ↦ frobNorm (Y e).1)
    (fun p ↦ frobNorm (covPlaqCurl F U X p))
    (fun e he ↦ by
      show frobNorm (Y e).1 = 0
      rw [hY0 e he]
      exact frobNorm_zero) (fun y μ ν h ↦ ?_) x (Real.sqrt_nonneg _)
    (fun q hq ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum
        (f := fun q ↦ frobNorm (covPlaqCurl F U X q) ^ 2) (fun q _ ↦ sq_nonneg _) hq)) hξ
  show frobNorm (Y (shiftSite4D y ν, μ)).1 ≤
    frobNorm (Y (y, μ)).1 + frobNorm (Y (shiftSite4D y μ, ν)).1 + frobNorm (Y (y, ν)).1 +
      frobNorm (covPlaqCurl F U X (y, ⟨(μ, ν), h⟩))
  have hC := covPlaqCurl_eq_adMat F U X Y hXY y μ ν h
  have e3 : adMat F (U (y, ν) * U (shiftSite4D y ν, μ)) (Y (shiftSite4D y ν, μ)).1 =
      adMat F (U (y, μ)) (Y (y, μ)).1 +
        adMat F (U (y, μ) * U (shiftSite4D y μ, ν)) (Y (shiftSite4D y μ, ν)).1 -
        adMat F (U (y, ν)) (Y (y, ν)).1 - covPlaqCurl F U X (y, ⟨(μ, ν), h⟩) := by
    rw [hC]
    abel
  have t0 := frobNorm_adMat F (U (y, ν) * U (shiftSite4D y ν, μ)) (Y (shiftSite4D y ν, μ)).1
  rw [e3] at t0
  have t1 := frobNorm_sub_le (adMat F (U (y, μ)) (Y (y, μ)).1 +
    adMat F (U (y, μ) * U (shiftSite4D y μ, ν)) (Y (shiftSite4D y μ, ν)).1 -
    adMat F (U (y, ν)) (Y (y, ν)).1) (covPlaqCurl F U X (y, ⟨(μ, ν), h⟩))
  have t2 := frobNorm_sub_le (adMat F (U (y, μ)) (Y (y, μ)).1 +
    adMat F (U (y, μ) * U (shiftSite4D y μ, ν)) (Y (shiftSite4D y μ, ν)).1)
    (adMat F (U (y, ν)) (Y (y, ν)).1)
  have t3 := frobNorm_add_le (adMat F (U (y, μ)) (Y (y, μ)).1)
    (adMat F (U (y, μ) * U (shiftSite4D y μ, ν)) (Y (shiftSite4D y μ, ν)).1)
  rw [frobNorm_adMat] at t2
  rw [frobNorm_adMat, frobNorm_adMat] at t3
  linarith

/-- **The links that leave a block.** For a background whose links inside the blocks are within
    `δ` of one, `52 * δ ≤ 1`, the fluctuation on a link that leaves the block `x` along `μ` is
    bounded by twice the mean over the stapled paths of `(x, μ)`, plus the roots of the block
    and of the next block along `μ`. -/
private lemma exit_le_cbh {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (X : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (Y : Link4D Nf → F.lieAlg)
    (hXY : ∀ e, (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 = (Y e).1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ52 : 52 * δ ≤ 1)
    (hI : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      frobNorm (Y (blockSite4D (Nf := Nf) x ξ, α)).1 ≤ 3 * blockRoot F hNf U X x)
    (hU : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      linkDev F (U (blockSite4D (Nf := Nf) x ξ, α)) ≤ δ)
    (x : Site4D Nc) (μ : Fin 4) {η₀ : Fin 4 → Bool} (hη₀ : η₀ μ = false) :
    frobNorm (exitZ F U Y x μ η₀) ≤
      2 * frobNorm (covStapledMeanCurl F U Y (x, μ)).1 + 94 * blockRoot F hNf U X x +
        72 * blockRoot F hNf U X (shiftSite4D x μ) := by
  have hRnn : ∀ x : Site4D Nc, 0 ≤ blockRoot F hNf U X x := fun x ↦ Real.sqrt_nonneg _
  have hR_nn := hRnn x
  have hR'_nn := hRnn (shiftSite4D x μ)
  -- the largest of the eight links that leave the block along `μ`
  obtain ⟨m, hm_nn, hm_le, ηm, hηm, hm_eq⟩ : ∃ m : ℝ, 0 ≤ m ∧
      (∀ η : Fin 4 → Bool, η μ = false → frobNorm (exitZ F U Y x μ η) ≤ m) ∧
      ∃ ηm : Fin 4 → Bool, ηm μ = false ∧ frobNorm (exitZ F U Y x μ ηm) = m := by
    have hne : (faceOffsets4D μ).Nonempty := ⟨fun _ ↦ false, by
      rw [faceOffsets4D, Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨ηm, hηm_mem, hmax⟩ := Finset.exists_max_image (faceOffsets4D μ)
      (fun η ↦ frobNorm (exitZ F U Y x μ η)) hne
    refine ⟨frobNorm (exitZ F U Y x μ ηm), frobNorm_nonneg _, fun η hη ↦ ?_, ηm, ?_, rfl⟩
    · exact hmax η (by rw [faceOffsets4D, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hη⟩)
    · rw [faceOffsets4D, Finset.mem_filter] at hηm_mem; exact hηm_mem.2
  have hK_nn : 0 ≤ 4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
      2 * δ * m := by
    have := mul_nonneg hδ hm_nn
    linarith
  -- two offsets that differ in one bit
  have hflip : ∀ (η' : Fin 4 → Bool) (ν : Fin 4), μ ≠ ν → η' μ = false → η' ν = false →
      frobNorm (exitZ F U Y x μ η' - exitZ F U Y x μ (Function.update η' ν true)) ≤
        4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
          2 * δ * m := fun η' ν hμν hη'μ hη'ν ↦ by
    have h1 := exit_flip_cbh F hNf U X Y hXY x hμν hη'μ hη'ν
    have hs_block : shiftSite4D (blockSite4D (Nf := Nf) x η') μ =
        blockSite4D (Nf := Nf) x (Function.update η' μ true) :=
      shiftSite4D_blockSite4D_of_false_cbh x hη'μ
    have hbit : Function.update η' μ true ν = false := by
      rw [Function.update_of_ne hμν.symm]; exact hη'ν
    have hn1 : frobNorm (Y (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν)).1 ≤
        3 * blockRoot F hNf U X x := by
      rw [hs_block]; exact hI x _ ν hbit
    have hn2 : frobNorm
        (Y (shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η') μ) μ, ν)).1 ≤
        3 * blockRoot F hNf U X (shiftSite4D x μ) := by
      rw [shift2_blockSite4D_cbh hNf x μ η']; exact hI (shiftSite4D x μ) η' ν hη'ν
    have hd : linkDev F (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν)) ≤ δ := by
      rw [hs_block]; exact hU x _ ν hbit
    have hη_up : Function.update η' ν true μ = false := by
      rw [Function.update_of_ne hμν]; exact hη'μ
    have hZm := hm_le (Function.update η' ν true) hη_up
    have h2 := frobNorm_adMat_sub_self_le F
      (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν))
      (exitZ F U Y x μ (Function.update η' ν true))
    have h3 := mul_le_mul hd hZm (frobNorm_nonneg _) hδ
    have htri : exitZ F U Y x μ η' - exitZ F U Y x μ (Function.update η' ν true) =
        (exitZ F U Y x μ η' - adMat F (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν))
          (exitZ F U Y x μ (Function.update η' ν true))) +
        (adMat F (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν))
          (exitZ F U Y x μ (Function.update η' ν true)) -
          exitZ F U Y x μ (Function.update η' ν true)) := by abel
    rw [htri]
    have h4 := frobNorm_add_le
      (exitZ F U Y x μ η' - adMat F (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν))
        (exitZ F U Y x μ (Function.update η' ν true)))
      (adMat F (U (shiftSite4D (blockSite4D (Nf := Nf) x η') μ, ν))
        (exitZ F U Y x μ (Function.update η' ν true)) -
        exitZ F U Y x μ (Function.update η' ν true))
    linarith
  -- clearing one bit of an offset
  have hclear : ∀ (η : Fin 4 → Bool) (k : Fin 4), η μ = false →
      frobNorm (exitZ F U Y x μ (Function.update η k false) - exitZ F U Y x μ η) ≤
        4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
          2 * δ * m := fun η k hη ↦ by
    by_cases hk : η k = true
    · have hkμ : μ ≠ k := fun h ↦ by
        rw [← h, hη] at hk; exact Bool.false_ne_true hk
      have hη'μ : Function.update η k false μ = false := by
        rw [Function.update_of_ne hkμ]; exact hη
      have hη'k : Function.update η k false k = false := by simp
      have hback : Function.update (Function.update η k false) k true = η := by
        rw [Function.update_idem]
        funext ρ
        by_cases h : ρ = k
        · subst h; simp [hk]
        · simp [h]
      have h := hflip (Function.update η k false) k hkμ hη'μ hη'k
      rwa [hback] at h
    · have hk_f : η k = false := Bool.eq_false_iff.mpr hk
      have hsame : Function.update η k false = η := by
        funext ρ
        by_cases h : ρ = k
        · subst h; simp [hk_f]
        · simp [h]
      rw [hsame, sub_self, frobNorm_zero]
      exact hK_nn
  -- every offset against the offset of the corner
  have hcorner : ∀ η : Fin 4 → Bool, η μ = false →
      frobNorm (exitZ F U Y x μ η - exitZ F U Y x μ (fun _ ↦ false)) ≤
        4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
          2 * δ * m) := fun η hη ↦ by
    have hup : ∀ (ζ : Fin 4 → Bool) (k : Fin 4), ζ μ = false →
        Function.update ζ k false μ = false := fun ζ k hζ ↦ by
      by_cases h : μ = k
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hζ
    have h1 := hup η 0 hη
    have h2 := hup _ 1 h1
    have h3 := hup _ 2 h2
    have c0 := hclear η 0 hη
    have c1 := hclear _ 1 h1
    have c2 := hclear _ 2 h2
    have c3 := hclear _ 3 h3
    have hend : Function.update (Function.update (Function.update (Function.update η 0 false)
        1 false) 2 false) 3 false = fun _ ↦ false := by
      funext ρ
      fin_cases ρ <;> simp
    rw [hend] at c3
    exact frobNorm_sub_le_four _ _ _ _ _ c0 c1 c2 c3
  -- each stapled path against the offset of the corner
  have hpath : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      frobNorm ((covStapledPathCurl F U Y (x, μ) η σ).1 - exitZ F U Y x μ (fun _ ↦ false)) ≤
        15 * blockRoot F hNf U X x + 12 * blockRoot F hNf U X (shiftSite4D x μ) +
          10 * δ * m +
          4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
            2 * δ * m) := fun η hη_mem σ ↦ by
    have hη : η μ = false := by
      rw [faceOffsets4D, Finset.mem_filter] at hη_mem; exact hη_mem.2
    obtain ⟨W, hW, hWb⟩ := pathCurl_sub_exit_le_cbh F U Y (blockRoot F hNf U X) hRnn hδ hI hU
      x μ hη σ
    have h2 := frobNorm_adMat_sub_self_le F W (exitZ F U Y x μ η)
    have h3 := mul_le_mul hW (hm_le η hη) (frobNorm_nonneg _)
      (by linarith : (0 : ℝ) ≤ 5 * δ)
    have h4 := hcorner η hη
    have htri : (covStapledPathCurl F U Y (x, μ) η σ).1 - exitZ F U Y x μ (fun _ ↦ false) =
        ((covStapledPathCurl F U Y (x, μ) η σ).1 - adMat F W (exitZ F U Y x μ η)) +
          (adMat F W (exitZ F U Y x μ η) - exitZ F U Y x μ η) +
          (exitZ F U Y x μ η - exitZ F U Y x μ (fun _ ↦ false)) := by abel
    rw [htri]
    have t1 := frobNorm_add_le
      (((covStapledPathCurl F U Y (x, μ) η σ).1 - adMat F W (exitZ F U Y x μ η)) +
        (adMat F W (exitZ F U Y x μ η) - exitZ F U Y x μ η))
      (exitZ F U Y x μ η - exitZ F U Y x μ (fun _ ↦ false))
    have t2 := frobNorm_add_le
      ((covStapledPathCurl F U Y (x, μ) η σ).1 - adMat F W (exitZ F U Y x μ η))
      (adMat F W (exitZ F U Y x μ η) - exitZ F U Y x μ η)
    linarith
  -- the mean over the 192 paths against the offset of the corner
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hmean : frobNorm ((covStapledMeanCurl F U Y (x, μ)).1 -
      exitZ F U Y x μ (fun _ ↦ false)) ≤
      15 * blockRoot F hNf U X x + 12 * blockRoot F hNf U X (shiftSite4D x μ) +
        10 * δ * m +
        4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
          2 * δ * m) := by
    have hcoe : (covStapledMeanCurl F U Y (x, μ)).1 = (1 / 192 : ℝ) •
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (covStapledPathCurl F U Y (x, μ) η σ).1 := by
      unfold covStapledMeanCurl
      simp only [Submodule.coe_smul, Submodule.coe_sum]
    have hsum_const : (1 / 192 : ℝ) •
        (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
          exitZ F U Y x μ (fun _ ↦ false)) = exitZ F U Y x μ (fun _ ↦ false) := by
      simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D μ,
        ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_smul, smul_smul]
      norm_num
    have hdiff : (covStapledMeanCurl F U Y (x, μ)).1 - exitZ F U Y x μ (fun _ ↦ false) =
        (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ((covStapledPathCurl F U Y (x, μ) η σ).1 - exitZ F U Y x μ (fun _ ↦ false)) := by
      have hrhs : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            ((covStapledPathCurl F U Y (x, μ) η σ).1 - exitZ F U Y x μ (fun _ ↦ false))) =
          (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            (covStapledPathCurl F U Y (x, μ) η σ).1) -
            (∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
              exitZ F U Y x μ (fun _ ↦ false)) := by
        simp only [Finset.sum_sub_distrib]
      rw [hrhs, smul_sub, hsum_const, hcoe]
    rw [hdiff, frobNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
    have hsum_le : frobNorm (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        ((covStapledPathCurl F U Y (x, μ) η σ).1 - exitZ F U Y x μ (fun _ ↦ false))) ≤
        192 * (15 * blockRoot F hNf U X x + 12 * blockRoot F hNf U X (shiftSite4D x μ) +
          10 * δ * m +
          4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
            2 * δ * m)) := by
      calc frobNorm (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            ((covStapledPathCurl F U Y (x, μ) η σ).1 - exitZ F U Y x μ (fun _ ↦ false)))
          ≤ ∑ η ∈ faceOffsets4D μ, frobNorm (∑ σ : Equiv.Perm (Fin 4),
              ((covStapledPathCurl F U Y (x, μ) η σ).1 -
                exitZ F U Y x μ (fun _ ↦ false))) := frobNorm_sum_le _ _
        _ ≤ ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              frobNorm ((covStapledPathCurl F U Y (x, μ) η σ).1 -
                exitZ F U Y x μ (fun _ ↦ false)) :=
            Finset.sum_le_sum fun η _ ↦ frobNorm_sum_le _ _
        _ ≤ ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4),
              (15 * blockRoot F hNf U X x + 12 * blockRoot F hNf U X (shiftSite4D x μ) +
                10 * δ * m +
                4 * (4 * blockRoot F hNf U X x +
                  3 * blockRoot F hNf U X (shiftSite4D x μ) + 2 * δ * m)) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpath η hη σ
        _ = 192 * (15 * blockRoot F hNf U X x + 12 * blockRoot F hNf U X (shiftSite4D x μ) +
              10 * δ * m +
              4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
                2 * δ * m)) := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D μ,
              nsmul_eq_mul]
            ring
    linarith
  -- the offset of the corner, then the largest link
  have hZ0 : frobNorm (exitZ F U Y x μ (fun _ ↦ false)) ≤
      frobNorm (covStapledMeanCurl F U Y (x, μ)).1 +
        (15 * blockRoot F hNf U X x + 12 * blockRoot F hNf U X (shiftSite4D x μ) +
          10 * δ * m +
          4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
            2 * δ * m)) := by
    have t := frobNorm_sub_le (covStapledMeanCurl F U Y (x, μ)).1
      ((covStapledMeanCurl F U Y (x, μ)).1 - exitZ F U Y x μ (fun _ ↦ false))
    have e : (covStapledMeanCurl F U Y (x, μ)).1 -
        ((covStapledMeanCurl F U Y (x, μ)).1 - exitZ F U Y x μ (fun _ ↦ false)) =
        exitZ F U Y x μ (fun _ ↦ false) := by abel
    rw [e] at t
    linarith
  have hmm : m ≤ frobNorm (exitZ F U Y x μ (fun _ ↦ false)) +
      4 * (4 * blockRoot F hNf U X x + 3 * blockRoot F hNf U X (shiftSite4D x μ) +
        2 * δ * m) := by
    have t := frobNorm_add_le (exitZ F U Y x μ (fun _ ↦ false))
      (exitZ F U Y x μ ηm - exitZ F U Y x μ (fun _ ↦ false))
    have e : exitZ F U Y x μ (fun _ ↦ false) +
        (exitZ F U Y x μ ηm - exitZ F U Y x μ (fun _ ↦ false)) = exitZ F U Y x μ ηm := by abel
    rw [e, hm_eq] at t
    have := hcorner ηm hηm
    linarith
  have h26 : 26 * δ * m ≤ m / 2 := by
    have := mul_le_mul_of_nonneg_right hδ52 hm_nn
    linarith
  have hm_final : m ≤ 2 * frobNorm (covStapledMeanCurl F U Y (x, μ)).1 +
      94 * blockRoot F hNf U X x + 72 * blockRoot F hNf U X (shiftSite4D x μ) := by
    linarith
  exact (hm_le η₀ hη₀).trans hm_final

/-! ### The covariant coercivity on the non-tree links -/

/-- **The covariant tree-gauge coercivity.** For a background `U` on the fine torus with
    `frobNorm (ρ (U e) - 1) ≤ δ` on every link `e` inside a block, `52 * δ ≤ 1`, and a
    fluctuation field `Y` that vanishes on the tree links,
    `∑_e ‖Y e‖² ≤ 192 * ∑_ℓ ‖covStapledMeanCurl ℓ‖² + 2691840 * ∑_p ‖covPlaqCurl p‖²`.
    The links that leave a block carry no hypothesis. -/
theorem covariant_nonTree_plaq_stapled_sum_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (X : Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (Y : Link4D Nf → F.lieAlg)
    (hXY : ∀ e, (chartToLie (faithfulRange F) (isClosed_faithfulRange F) (X e)).1 = (Y e).1)
    (hY0 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), Y e = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ52 : 52 * δ ≤ 1)
    (hU : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      frobNorm (F.rep.ρ (U (blockSite4D (Nf := Nf) x ξ, α)) - 1) ≤ δ) :
    (∑ e : Link4D Nf, frobNorm (Y e).1 ^ 2) ≤
      192 * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U Y ℓ).1 ^ 2) +
        2691840 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X p) ^ 2) := by
  have hI := intra_le_cov_cbh F hNf U X Y hXY hY0
  have hRnn : ∀ x : Site4D Nc, 0 ≤ blockRoot F hNf U X x := fun x ↦ Real.sqrt_nonneg _
  have hRsq : ∀ x : Site4D Nc, blockRoot F hNf U X x ^ 2 =
      ∑ q ∈ blockPlaqFinset hNf x, frobNorm (covPlaqCurl F U X q) ^ 2 := fun x ↦
    Real.sq_sqrt (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
  -- every link of the block `x`
  have hlink : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (μ : Fin 4),
      frobNorm (Y (blockSite4D (Nf := Nf) x ξ, μ)).1 ^ 2 ≤
        12 * frobNorm (covStapledMeanCurl F U Y (x, μ)).1 ^ 2 +
          26508 * blockRoot F hNf U X x ^ 2 +
          15552 * blockRoot F hNf U X (shiftSite4D x μ) ^ 2 := fun x ξ μ ↦ by
    have hR := hRnn x
    have hR' := hRnn (shiftSite4D x μ)
    have hM := frobNorm_nonneg (covStapledMeanCurl F U Y (x, μ)).1
    have h0 := frobNorm_nonneg (Y (blockSite4D (Nf := Nf) x ξ, μ)).1
    by_cases hξμ : ξ μ = false
    · have h := hI x ξ μ hξμ
      have hsq := pow_le_pow_left₀ h0 h 2
      nlinarith [sq_nonneg (frobNorm (covStapledMeanCurl F U Y (x, μ)).1),
        sq_nonneg (blockRoot F hNf U X x), sq_nonneg (blockRoot F hNf U X (shiftSite4D x μ))]
    · have hξμ_t : ξ μ = true := Bool.eq_true_of_not_eq_false hξμ
      have hη : Function.update ξ μ false μ = false := by simp
      have hη_up : Function.update (Function.update ξ μ false) μ true = ξ := by
        rw [Function.update_idem]
        funext ρ
        by_cases h : ρ = μ
        · subst h; simp [hξμ_t]
        · simp [h]
      have hsite : shiftSite4D (blockSite4D (Nf := Nf) x (Function.update ξ μ false)) μ =
          blockSite4D (Nf := Nf) x ξ := by
        rw [shiftSite4D_blockSite4D_of_false_cbh x hη, hη_up]
      have hexit := exit_le_cbh F hNf U X Y hXY hδ hδ52 hI hU x μ hη
      have hZ : frobNorm (exitZ F U Y x μ (Function.update ξ μ false)) =
          frobNorm (Y (blockSite4D (Nf := Nf) x ξ, μ)).1 := by
        unfold exitZ
        rw [frobNorm_adMat, hsite]
      rw [hZ] at hexit
      have hsq := pow_le_pow_left₀ h0 hexit 2
      nlinarith [sq_nonneg (2 * frobNorm (covStapledMeanCurl F U Y (x, μ)).1 -
          94 * blockRoot F hNf U X x),
        sq_nonneg (2 * frobNorm (covStapledMeanCurl F U Y (x, μ)).1 -
          72 * blockRoot F hNf U X (shiftSite4D x μ)),
        sq_nonneg (94 * blockRoot F hNf U X x -
          72 * blockRoot F hNf U X (shiftSite4D x μ))]
  -- the partition of the links of the fine torus into the blocks
  let linkEquiv : (Site4D Nc × (Fin 4 → Bool) × Fin 4) ≃ Link4D Nf :=
    { toFun := fun q ↦ (blockSite4D (Nf := Nf) q.1 q.2.1, q.2.2)
      invFun := fun e ↦
        (((blockSiteEquiv hNf).symm e.1).1, ((blockSiteEquiv hNf).symm e.1).2, e.2)
      left_inv := fun q ↦ by
        rcases q with ⟨x, ξ, μ⟩
        have h : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
        simp [← h]
      right_inv := fun e ↦ by
        rcases e with ⟨y, μ⟩
        have h := (blockSiteEquiv hNf).right_inv y
        exact Prod.ext h rfl }
  have hlink_sum : (∑ e : Link4D Nf, frobNorm (Y e).1 ^ 2) =
      ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Y (blockSite4D (Nf := Nf) x ξ, μ)).1 ^ 2 := by
    rw [← Equiv.sum_comp linkEquiv (fun e : Link4D Nf ↦ frobNorm (Y e).1 ^ 2)]
    simp only [Fintype.sum_prod_type]
    rfl
  have hplaq_part : (∑ x : Site4D Nc, blockRoot F hNf U X x ^ 2) =
      ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X p) ^ 2 := by
    simp only [hRsq]
    unfold blockPlaqFinset
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : Plaquette4D Nf ↦ ((blockSiteEquiv hNf).symm p.1).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ frobNorm (covPlaqCurl F U X p) ^ 2)
  have hshift_sum : ∀ μ : Fin 4,
      (∑ x : Site4D Nc, blockRoot F hNf U X (shiftSite4D x μ) ^ 2) =
        ∑ x : Site4D Nc, blockRoot F hNf U X x ^ 2 := fun μ ↦ by
    simp only [shiftSite4D_eq_add_single_cbh]
    exact Equiv.sum_comp (Equiv.addRight (Pi.single μ 1))
      (fun x : Site4D Nc ↦ blockRoot F hNf U X x ^ 2)
  have hS' : (∑ x : Site4D Nc, ∑ μ : Fin 4, blockRoot F hNf U X (shiftSite4D x μ) ^ 2) =
      4 * ∑ x : Site4D Nc, blockRoot F hNf U X x ^ 2 := by
    rw [Finset.sum_comm]
    simp only [hshift_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hcoarse_link : (∑ x : Site4D Nc, ∑ μ : Fin 4,
      frobNorm (covStapledMeanCurl F U Y (x, μ)).1 ^ 2) =
      ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U Y ℓ).1 ^ 2 :=
    (Fintype.sum_prod_type
      (fun ℓ : Link4D Nc ↦ frobNorm (covStapledMeanCurl F U Y ℓ).1 ^ 2)).symm
  have hcard_bool4 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [hlink_sum]
  calc (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ μ : Fin 4,
        frobNorm (Y (blockSite4D (Nf := Nf) x ξ, μ)).1 ^ 2)
      ≤ ∑ x : Site4D Nc, ∑ _ξ : Fin 4 → Bool, ∑ μ : Fin 4,
          (12 * frobNorm (covStapledMeanCurl F U Y (x, μ)).1 ^ 2 +
            26508 * blockRoot F hNf U X x ^ 2 +
            15552 * blockRoot F hNf U X (shiftSite4D x μ) ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun μ _ ↦
          hlink x ξ μ
    _ = ∑ x : Site4D Nc,
          (192 * (∑ μ : Fin 4, frobNorm (covStapledMeanCurl F U Y (x, μ)).1 ^ 2) +
            1696512 * blockRoot F hNf U X x ^ 2 +
            248832 * (∑ μ : Fin 4, blockRoot F hNf U X (shiftSite4D x μ) ^ 2)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          hcard_bool4, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = 192 * (∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U Y ℓ).1 ^ 2) +
          2691840 * (∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U X p) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, hcoarse_link, hS', hplaq_part]
        ring

/-- **The block Hessian at a background whose links inside the blocks are near one.** For
    `β > 0`, `a > 0` and a background `U` with `frobNorm (ρ (U e) - 1) ≤ δ` on every link `e`
    inside a block, `52 * δ ≤ 1`:
    `(min (β / 2691840) (a / 192) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_U x`. -/
theorem curvedQuadHessMat_coercive_of_intraBlock_near_one
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) {β a δ : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ52 : 52 * δ ≤ 1)
    (hU : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      frobNorm (F.rep.ρ (U (blockSite4D (Nf := Nf) x ξ, α)) - 1) ≤ δ)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    (min (β / 2691840) (a / 192) + F.c_R / 12) * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf U β a).mulVec x) := by
  obtain ⟨ξ, hξsum, hq⟩ := curvedQuadHessMat_quadForm_exists F hNf U hβ.le ha.le x
  have hXY : ∀ e : Link4D Nf, (chartToLie (faithfulRange F) (isClosed_faithfulRange F)
      (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e)).1 =
      (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1 := fun e ↦ by
    unfold treeZeroLieEmbed extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he]
      rfl
    · rw [dite_eq_right he, dite_eq_right he, map_zero]
      rfl
  have hY0 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf),
      treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e = 0 := fun e he ↦ by
    unfold treeZeroLieEmbed
    exact extendTreeZero_mem_tree _ he
  have hcov := covariant_nonTree_plaq_stapled_sum_le F hNf U
    (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)))
    (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) hXY hY0 hδ hδ52 hU
  have hsumY : (∑ e : Link4D Nf,
      frobNorm (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1 ^ 2) =
      ∑ k, x k ^ 2 := by
    have h1 : ∀ e : Link4D Nf,
        frobNorm (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1 =
          ‖extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w)) e‖ := fun e ↦ by
      rw [← hXY e, frobNorm_chartToLie]
    simp only [h1]
    rw [sum_norm_sq_extendTreeZero, ← hξsum]
    exact Equiv.sum_comp (nonTreeCellEquiv hNf).symm (fun i ↦ ‖ξ i‖ ^ 2)
  rw [hsumY] at hcov
  rw [hq, hξsum]
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (β / 2691840) (a / 192) := ⟨_, rfl⟩
  rw [← hκdef]
  have hκ1 : κ ≤ β / 2691840 := hκdef ▸ min_le_left _ _
  have hκ2 : κ ≤ a / 192 := hκdef ▸ min_le_right _ _
  have hκ0 : 0 ≤ κ := hκdef ▸ le_min (by positivity) (by positivity)
  have hP : 0 ≤ ∑ p : Plaquette4D Nf, frobNorm (covPlaqCurl F U
      (extendTreeZero (fun w ↦ ξ ((nonTreeCellEquiv hNf).symm w))) p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hQ : 0 ≤ ∑ ℓ : Link4D Nc, frobNorm (covStapledMeanCurl F U
      (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) ℓ).1 ^ 2 :=
    Finset.sum_nonneg fun ℓ _ ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hcov hκ0
  have h2 : 192 * κ ≤ a := by linarith
  have h3 : 2691840 * κ ≤ β := by linarith
  have h4 := mul_le_mul_of_nonneg_right h2 hQ
  have h5 := mul_le_mul_of_nonneg_right h3 hP
  linarith

/-! ### The smooth background of a coarse field -/

private lemma blockSiteEquiv_symm_blockSite_cbh {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (ξ : Fin 4 → Bool) :
    (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x ξ) = (x, ξ) := by
  have h : (blockSiteEquiv hNf) (x, ξ) = blockSite4D (Nf := Nf) x ξ := rfl
  rw [← h, Equiv.symm_apply_apply]

/-- On a link inside a block the smooth quarter-angle field of a coarse field is the exponential
    of its shift. -/
private lemma covSmoothQuarterConfig_intra_cbh {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {α : Fin 4} (hξ : ξ α = false) :
    covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α) =
      (faithfulHomeomorph F).symm (expEucl (faithfulRange F) (isClosed_faithfulRange F)
        (smoothQuarterLinShift (coarseCurvVec F V) x ξ α)) := by
  have hbg : extendTreeOne (coarseBlockBg hNf V) (blockSite4D (Nf := Nf) x ξ, α) = 1 := by
    unfold extendTreeOne coarseBlockBg
    simp [blockSiteEquiv_symm_blockSite_cbh, hξ]
  unfold covSmoothQuarterConfig
  simp only [blockSiteEquiv_symm_blockSite_cbh, hbg, _root_.mul_one]

private lemma linkDev_exp_le_cbh {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {v : EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))}
    (hv : ‖v‖ ≤ 1 / 10) :
    linkDev F ((faithfulHomeomorph F).symm
      (expEucl (faithfulRange F) (isClosed_faithfulRange F) v)) ≤ 3 / 2 * ‖v‖ := by
  unfold linkDev
  have hrep : F.rep.ρ ((faithfulHomeomorph F).symm
      (expEucl (faithfulRange F) (isClosed_faithfulRange F) v)) =
      ((expEucl (faithfulRange F) (isClosed_faithfulRange F) v).1 :
        Matrix (Fin d) (Fin d) ℂ) := by
    have happ := (faithfulHomeomorph F).apply_symm_apply
      (expEucl (faithfulRange F) (isClosed_faithfulRange F) v)
    exact congrArg (fun u : faithfulRange F ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) happ
  rw [hrep]
  exact expEucl_sub_one_le (faithfulRange F) (isClosed_faithfulRange F) hv

private lemma linkDev_condStepHol_le_cbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ} (U : Link4D Nf → G) (y : Site4D Nf)
    (ν : Fin 4) (b : Bool) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (h : linkDev F (U (y, ν)) ≤ δ₀) :
    linkDev F (condStepHol U y ν b) ≤ δ₀ := by
  unfold condStepHol
  cases b
  · simpa [linkDev_one] using hδ₀
  · simpa using h

private lemma linkDev_fwdTransPath_le_cbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} (U₀ : Link4D Nf → G) {δ₀ : ℝ}
    (hδ₀ : 0 ≤ δ₀)
    (h0 : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      linkDev F (U₀ (blockSite4D (Nf := Nf) x ξ, α)) ≤ δ₀)
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linkDev F (fwdTransPath U₀ (dblSite4D (Nf := Nf) x) η σ) ≤ 4 * δ₀ := by
  obtain ⟨ξ0, ξ1, ξ2, ξ3, hy0, hy1, hy2, hy3, hb0, hb1, hb2, hb3⟩ :=
    fwd_sites_cbh (Nf := Nf) x η σ
  have e0 := linkDev_condStepHol_le_cbh F U₀ (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) hδ₀
    (by rw [hy0]; exact h0 x ξ0 (σ 0) hb0)
  have e1 := linkDev_condStepHol_le_cbh F U₀
    (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) hδ₀
    (by rw [hy1]; exact h0 x ξ1 (σ 1) hb1)
  have e2 := linkDev_condStepHol_le_cbh F U₀
    (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
    (σ 2) (η (σ 2)) hδ₀ (by rw [hy2]; exact h0 x ξ2 (σ 2) hb2)
  have e3 := linkDev_condStepHol_le_cbh F U₀
    (condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
      (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) hδ₀
    (by rw [hy3]; exact h0 x ξ3 (σ 3) hb3)
  have m1 := linkDev_mul_le F
    (condStepHol U₀ (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) *
      condStepHol U₀ (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) *
      condStepHol U₀
        (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
    (condStepHol U₀
      (condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
        (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3)))
  have m2 := linkDev_mul_le F
    (condStepHol U₀ (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) *
      condStepHol U₀ (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
    (condStepHol U₀
      (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
      (σ 2) (η (σ 2)))
  have m3 := linkDev_mul_le F (condStepHol U₀ (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
    (condStepHol U₀ (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
  change linkDev F
    (condStepHol U₀ (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) *
      condStepHol U₀ (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) *
      condStepHol U₀
        (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)) *
      condStepHol U₀
        (condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1))) (σ 2) (η (σ 2))) (σ 3) (η (σ 3))) ≤ 4 * δ₀
  linarith

/-- The tree-fixed smooth background of a coarse field is near one on every link inside a
    block: within `27 / 2` times a bound of its shifts. -/
private lemma linkDev_smoothBackground_intra_cbh {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) {s : ℝ}
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4) (hξ : ξ α = false) :
    linkDev F (extendTreeOne (covSmoothQuarterNonTree F hNf V)
      (blockSite4D (Nf := Nf) x ξ, α)) ≤ 27 / 2 * s := by
  have h0 : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      linkDev F (covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α)) ≤
        3 / 2 * s := fun x ξ α hξ ↦ by
    rw [covSmoothQuarterConfig_intra_cbh F hNf V x hξ]
    have hv := hs x ξ α
    exact (linkDev_exp_le_cbh F (hv.trans hs10)).trans (by linarith)
  have hδ₀ : (0 : ℝ) ≤ 3 / 2 * s := by linarith
  have hg : ∀ ζ : Fin 4 → Bool,
      linkDev F (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) x ζ)) ≤ 4 * (3 / 2 * s) := fun ζ ↦ by
    unfold intraBlockTreeGauge
    simp only [blockSiteEquiv_symm_blockSite_cbh]
    exact linkDev_fwdTransPath_le_cbh F (covSmoothQuarterConfig F hNf V) hδ₀ h0 x ζ 1
  unfold extendTreeOne
  by_cases he : (blockSite4D (Nf := Nf) x ξ, α) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [dite_eq_left he]
    change linkDev F
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V) (blockSite4D (Nf := Nf) x ξ) *
        covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α) *
        (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
          (shiftSite4D (blockSite4D (Nf := Nf) x ξ) α))⁻¹) ≤ 27 / 2 * s
    rw [shiftSite4D_blockSite4D_of_false_cbh x hξ]
    have m1 := linkDev_mul_le F
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V) (blockSite4D (Nf := Nf) x ξ) *
        covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α))
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) x (Function.update ξ α true)))⁻¹
    have m2 := linkDev_mul_le F
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V) (blockSite4D (Nf := Nf) x ξ))
      (covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α))
    rw [linkDev_inv] at m1
    have g1 := hg ξ
    have g2 := hg (Function.update ξ α true)
    have g3 := h0 x ξ α hξ
    linarith
  · rw [dite_eq_right he, linkDev_one]
    linarith

/-- **The block Hessian at the smooth background of a coarse field with small shifts.** For
    `β > 0`, `a > 0` and a coarse field `V` whose quarter-angle shifts are bounded by `s` with
    `702 * s ≤ 1`: `(min (β / 2691840) (a / 192) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_V x`, with `H_V`
    the matrix `curvedQuadHessMat` at the tree-fixed smooth background of `V`. -/
theorem curvedQuadHessMat_smoothBackground_coercive
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) {β a s : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hs_nn : 0 ≤ s) (hs702 : 702 * s ≤ 1)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    (min (β / 2691840) (a / 192) + F.c_R / 12) * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf
        (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a).mulVec x) :=
  curvedQuadHessMat_coercive_of_intraBlock_near_one F hNf _ hβ ha
    (by linarith : (0 : ℝ) ≤ 27 / 2 * s) (by linarith)
    (fun y ξ α hξ ↦
      linkDev_smoothBackground_intra_cbh F hNf V hs_nn (by linarith) hs y ξ α hξ) x

/-- **The block Hessian at the smooth background of a coarse field with small Wilson deficit.**
    For `β > 0`, `a > 0` and a coarse field `V` all of whose plaquettes have Wilson deficit at
    most `δ_V`, with `2 * sqrt (2 * δ_V)` inside the chart radius and
    `1053 * sqrt (2 * δ_V) ≤ 1`:
    `(min (β / 2691840) (a / 192) + F.c_R / 12) * ∑ x_k² ≤ xᵀ H_V x`. -/
theorem curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β a δ_V : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_cov : 1053 * Real.sqrt (2 * δ_V) ≤ 1)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (x : Fin (Fintype.card (Site4D Nc × CellNonTreeIdx) *
      lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)) → ℝ) :
    (min (β / 2691840) (a / 192) + F.c_R / 12) * (∑ k, x k ^ 2) ≤
      dotProduct x ((curvedQuadHessMat F hNf
        (extendTreeOne (covSmoothQuarterNonTree F hNf V)) β a).mulVec x) := by
  have hshift := (smoothQuarterFineConfig_norm_and_treeGauge_inv G F hNf V).1
  have hsq_nn : 0 ≤ Real.sqrt (2 * δ_V) := Real.sqrt_nonneg _
  exact curvedQuadHessMat_smoothBackground_coercive F hNf V hβ ha
    (by linarith : (0 : ℝ) ≤ 3 / 2 * Real.sqrt (2 * δ_V)) (by linarith)
    (fun y η μ ↦ hshift y hδ_nn hrad (fun p_c _ ↦ hV p_c) η μ) x

/-- **The determinant-ratio sandwich at a coarse field with small Wilson deficit.** The statement
    of `CGDE2c` of root 1321 with its two coercivity hypotheses proved: FROM the hypotheses of
    `CGDE2c` other than the two coercivity hypotheses, and `1053 * sqrt (2 * δ_V) ≤ 1`, the bound
    of `CGDE2c` holds with the constant `c = min (β / 2691840) (a / 192) + F.c_R / 12`. -/
theorem covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_smallDeficit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a δ_V r_f r_J C_J θ : ℝ}
    (hβ : 0 < β) (ha : 1 ≤ a) (hδ_nn : 0 ≤ δ_V)
    (hrad : 2 * Real.sqrt (2 * δ_V) < faithfulChartExtRadius F)
    (hδ_10 : 12 * Real.sqrt (2 * δ_V) ≤ 1 / 10)
    (hδ_cov : 1053 * Real.sqrt (2 * δ_V) ≤ 1)
    (hrf_pos : 0 < r_f) (hrf_32 : 32 * r_f ≤ 1)
    (hrf_chart : r_f ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hrf_J : r_f ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F) (isClosed_faithfulRange F),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {V : Link4D Nc → G}
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (hcov_const : ∀ (z : Site4D Nc) (α p q : Fin 4), covCurvGrad F V z α p q = 0)
    (hsmall_tot : 200 * r_f ^ 2 +
      (48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3) +
      a * (100 * r_f ^ 2) ^ 2 ≤ 1 / 2)
    (htail_lt :
      (1 - θ) ^ (-((Fintype.card (Site4D Nc × CellNonTreeIdx) *
        lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F) : ℕ) : ℝ) / 2) *
        Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2) < 1) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let m := lieDimSubgroup H hCl
    let I := Site4D Nc × CellNonTreeIdx
    let N_tot := Fintype.card I * m
    let V₀ : Link4D Nc → G := fun _ ↦ 1
    let U_V := extendTreeOne (covSmoothQuarterNonTree F hNf V)
    let U_1 := extendTreeOne (covSmoothQuarterNonTree F hNf V₀)
    let H_V := curvedQuadHessMat F hNf U_V β a
    let H_1 := curvedQuadHessMat F hNf U_1 β a
    let S_W : ℝ := ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c))
    let L_free : ℝ := Real.log (freeLinkPartition G F (a / 2) / freeLinkPartition G F a)
    let r_rem : ℝ := 48 * δ_V + 30 * r_f * (12 * Real.sqrt (2 * δ_V)) + 12000 * r_f ^ 3
    let ε_link : ℝ := 200 * r_f ^ 2 + r_rem + a * (100 * r_f ^ 2) ^ 2
    let E_link : ℝ := 2 * ε_link * L_free +
      a * (r_rem / 2 + 10 * r_f * r_rem + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_wilson : ℝ := β * (192000 * (Fintype.card (Plaquette4D Nc) : ℝ) * δ_V ^ (3 / 2 : ℝ) +
      2450 * δ_V * (Fintype.card (Link4D Nf) : ℝ) * r_f +
      240 * (3 * Real.sqrt (2 * δ_V) + r_f) * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2)
    let E_tot_V : ℝ := E_wilson + (Fintype.card (Link4D Nc) : ℝ) * E_link +
      C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let r_rem1 : ℝ := 12000 * r_f ^ 3
    let ε_link1 : ℝ := 200 * r_f ^ 2 + r_rem1 + a * (100 * r_f ^ 2) ^ 2
    let E_link1 : ℝ := 2 * ε_link1 * L_free +
      a * (r_rem1 / 2 + 10 * r_f * r_rem1 + 1000 * r_f ^ 3 + 16000 * r_f ^ 4)
    let E_tot_1 : ℝ := β * (240 * r_f * (Fintype.card (Link4D Nf) : ℝ) * r_f ^ 2) +
      (Fintype.card (Link4D Nc) : ℝ) * E_link1 + C_J * (Fintype.card I : ℝ) * r_f ^ 4
    let δ_tail : ℝ :=
      (1 - θ) ^ (-(N_tot : ℝ) / 2) *
        Real.exp (-(θ * (min (β / 2691840) (a / 192) + F.c_R / 12) / 2) * r_f ^ 2)
    let S_cov_of : (Link4D Nc → G) → Set (NonTreeLink4D Nc Nf → G) := fun V' ↦
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V' w)⁻¹ * W w) ∈ expBall H hCl r_f }
    let I_block : (Link4D Nc → G) → ℝ := fun V' ↦
      ∫ W in S_cov_of V',
        stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V' *
          Real.exp (-β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)
    0 < H_V.det ∧ 0 < H_1.det ∧ 0 < I_block V ∧ 0 < I_block V₀ ∧
    |-Real.log (I_block V / I_block V₀) -
        (β * S_W + (1 / 2 : ℝ) * (Real.log H_V.det - Real.log H_1.det))| ≤
      E_tot_V + E_tot_1 - Real.log (1 - δ_tail) := by
  have ha_pos : 0 < a := by linarith
  have hcR := F.hc_R_pos
  have hc_pos : 0 < min (β / 2691840) (a / 192) + F.c_R / 12 :=
    add_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hc_le : min (β / 2691840) (a / 192) + F.c_R / 12 ≤
      min (β / 46208) (a / 32) + F.c_R / 12 := by
    have h1 : β / 2691840 ≤ β / 46208 := by linarith
    have h2 : a / 192 ≤ a / 32 := by linarith
    have h3 := min_le_min h1 h2
    linarith
  exact covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive G F hNf hβ ha
    hδ_nn hrad hδ_10 hrf_pos hrf_32 hrf_chart hrf_J hrJ_10 hCJ hlog_J hθ0 hθ1 hc_pos hV
    hcov_const hsmall_tot htail_lt
    (fun x ↦ curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit G F hNf hβ ha_pos
      hδ_nn hrad hδ_cov hV x)
    (fun x ↦ hco_one_of_le F hNf hβ ha_pos hc_le x)

/-! ### The rigidity of the tree gauge: smooth plaquettes and small stapled deficits put a field
in the chart set of its coarse field -/

private lemma frobNorm_mul_rho {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (M * F.rep.ρ g) = frobNorm M := by
  have h : F.rep.ρ g = (F.rep.ρ g⁻¹)ᴴ := by rw [← rho_inv_eq, inv_inv]
  rw [h, frobNorm_mul_rho_conj]

private lemma frobNorm_rho_inv_mul_sub_one {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (p v : G) :
    frobNorm (F.rep.ρ (p⁻¹ * v) - 1) = frobNorm (F.rep.ρ v - F.rep.ρ p) := by
  have hc : F.rep.ρ p⁻¹ * F.rep.ρ p = 1 := by
    rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]
  have e : F.rep.ρ (p⁻¹ * v) - 1 = F.rep.ρ p⁻¹ * (F.rep.ρ v - F.rep.ρ p) := by
    rw [Matrix.mul_sub, hc, F.rep.ρ_mul]
  rw [e, frobNorm_rho_mul]

/-- A field that is one on the tree links and whose plaquette holonomies are within `ε` of one
    is within `3 * ε` of one on every link inside a block. -/
private lemma linkDev_intra_le_of_plaq_cbh {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G)
    (hU1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U e = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpl : ∀ p : Plaquette4D Nf, linkDev F (plaquetteHolonomy4D U p) ≤ ε)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4) (hξ : ξ α = false) :
    linkDev F (U (blockSite4D (Nf := Nf) x ξ, α)) ≤ 3 * ε := by
  refine intra_le_three_cbh hNf (fun e ↦ linkDev F (U e))
    (fun p ↦ linkDev F (plaquetteHolonomy4D U p))
    (fun e he ↦ by
      rw [hU1 e he]
      exact linkDev_one F) (fun y μ ν h ↦ ?_) x hε (fun q _ ↦ hpl q) hξ
  have hsolve : U (shiftSite4D y ν, μ) =
      (U (y, ν))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(μ, ν), h⟩))⁻¹ * U (y, μ) *
        U (shiftSite4D y μ, ν) := by
    unfold plaquetteHolonomy4D
    dsimp only
    group
  have m1 := linkDev_mul_le F
    ((U (y, ν))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(μ, ν), h⟩))⁻¹ * U (y, μ))
    (U (shiftSite4D y μ, ν))
  have m2 := linkDev_mul_le F
    ((U (y, ν))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(μ, ν), h⟩))⁻¹) (U (y, μ))
  have m3 := linkDev_mul_le F (U (y, ν))⁻¹ (plaquetteHolonomy4D U (y, ⟨(μ, ν), h⟩))⁻¹
  rw [linkDev_inv, linkDev_inv] at m3
  have hgoal : linkDev F (U (shiftSite4D y ν, μ)) =
      linkDev F ((U (y, ν))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(μ, ν), h⟩))⁻¹ * U (y, μ) *
        U (shiftSite4D y μ, ν)) := congrArg (linkDev F) hsolve
  linarith

/-- A field that is one on the tree links has trivial forward transport along the tree order. -/
private lemma fwdTransPath_one_of_tree_cbh {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (U : Link4D Nf → G)
    (hU1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U e = 1)
    (z : Site4D Nc) (η : Fin 4 → Bool) :
    fwdTransPath U (dblSite4D (Nf := Nf) z) η 1 = 1 := by
  have hstep : ∀ (ξ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      (∀ ρ : Fin 4, ν ≤ ρ → ξ ρ = false) →
      condStepHol U (blockSite4D (Nf := Nf) z ξ) ν b = 1 := fun ξ ν b hξ ↦ by
    unfold condStepHol
    cases b
    · rfl
    · exact hU1 _ (mem_treeLinkFinset_of_tail_false z hξ)
  have e0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) :=
    (blockSite4D_zeroParity z).symm
  have t1 : ∀ ρ : Fin 4, (1 : Fin 4) ≤ ρ →
      Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false) ρ = false := fun ρ hρ ↦ by
    have h0 : ρ ≠ 0 := by
      rintro rfl
      exact absurd hρ (by decide)
    rw [Function.update_of_ne h0]
  have t2 : ∀ ρ : Fin 4, (2 : Fin 4) ≤ ρ →
      Function.update (Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false)) 1
        (η 1 || Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false) 1) ρ = false :=
    fun ρ hρ ↦ by
      have h1 : ρ ≠ 1 := by
        rintro rfl
        exact absurd hρ (by decide)
      rw [Function.update_of_ne h1]
      exact t1 ρ (le_trans (by decide) hρ)
  have t3 : ∀ ρ : Fin 4, (3 : Fin 4) ≤ ρ →
      Function.update (Function.update (Function.update (fun _ : Fin 4 ↦ false) 0
        (η 0 || false)) 1
        (η 1 || Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false) 1)) 2
        (η 2 || Function.update (Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false)) 1
          (η 1 || Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false) 1) 2) ρ = false :=
    fun ρ hρ ↦ by
      have h2 : ρ ≠ 2 := by
        rintro rfl
        exact absurd hρ (by decide)
      rw [Function.update_of_ne h2]
      exact t2 ρ (le_trans (by decide) hρ)
  unfold fwdTransPath
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [e0,
    condStepSite_blockSite4D_of_false_cbh z (ξ := fun _ ↦ false) (ν := 0) (η 0) (fun _ ↦ rfl),
    condStepSite_blockSite4D_of_false_cbh z
      (ξ := Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false)) (ν := 1) (η 1)
      (fun _ ↦ t1 1 le_rfl),
    condStepSite_blockSite4D_of_false_cbh z
      (ξ := Function.update (Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false)) 1
        (η 1 || Function.update (fun _ : Fin 4 ↦ false) 0 (η 0 || false) 1)) (ν := 2) (η 2)
      (fun _ ↦ t2 2 le_rfl),
    hstep (fun _ ↦ false) 0 (η 0) (fun _ _ ↦ rfl),
    hstep _ 1 (η 1) t1, hstep _ 2 (η 2) t2, hstep _ 3 (η 3) t3]
  simp

/-- For a field that is one on the tree links, the stapled path of the tree order at the offset
    `η` is the product of the two links along the coarse link at that offset. -/
private lemma stapledPath_one_eq_cbh {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (U : Link4D Nf → G)
    (hU1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U e = 1)
    (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) :
    stapledPathHolonomy U (x, μ) η 1 =
      U (blockSite4D (Nf := Nf) x η, μ) *
        U (shiftSite4D (blockSite4D (Nf := Nf) x η) μ, μ) := by
  unfold stapledPathHolonomy
  dsimp only
  rw [fwdTransPath_one_of_tree_cbh U hU1 x η,
    fwdTransPath_one_of_tree_cbh U hU1 (shiftSite4D x μ) η]
  unfold longTwoStep
  simp

/-- The deficit of the stapled action of a coarse link bounds the distance of every stapled
    path of that link from the coarse link variable. -/
private lemma stapledPath_sub_sq_le_of_deficit_cbh {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (ℓ : Link4D Nc) (v : G) {a : ℝ} (ha : 0 < a) {η : Fin 4 → Bool}
    (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    frobNorm (F.rep.ρ (stapledPathHolonomy U ℓ η σ) - F.rep.ρ v) ^ 2 ≤
      384 / a * (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U ℓ v) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hterm : ∀ (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)),
      (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v) =
        (1 / 2 : ℝ) *
          frobNorm (F.rep.ρ (stapledPathHolonomy U ℓ η' σ') - F.rep.ρ v) ^ 2 :=
    fun η' σ' ↦ by
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v)
      rw [hs1] at hid
      have hn : frobNorm (F.rep.ρ ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v) - 1) =
          frobNorm (F.rep.ρ (stapledPathHolonomy U ℓ η' σ') - F.rep.ρ v) := by
        rw [frobNorm_rho_inv_mul_sub_one, frobNorm_sub_rev]
      rw [hid, hn]
  have hnn : ∀ (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)),
      0 ≤ (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v) := fun η' σ' ↦ by
    rw [hterm]
    positivity
  have hsingle : (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) ≤
      ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v)) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun η' ↦ ∑ σ' : Equiv.Perm (Fin 4),
        ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v)))
      (fun η' _ ↦ Finset.sum_nonneg fun σ' _ ↦ hnn η' σ') hη)
    exact Finset.single_le_sum
      (f := fun σ' ↦ (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ')⁻¹ * v))
      (fun σ' _ ↦ hnn η σ') (Finset.mem_univ σ)
  have hdsum : (∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v))) =
      192 * (d : ℝ) - ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, card_faceOffsets4D, nsmul_eq_mul]
    norm_num [Nat.factorial]
    ring
  have hact : a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U ℓ v =
      a / 192 * ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v)) := by
    rw [hdsum, stapledLinkAct_def]
    ring
  rw [hact]
  have h2 := hterm η σ
  have hmul : 384 / a * (a / 192 * ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v))) =
      2 * ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
        ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy U ℓ η' σ')⁻¹ * v)) := by
    field_simp
    ring
  rw [hmul]
  linarith

/-- The distance of `p * v * q` from `v` in the carrier is at most the sum of the distances of
    `p` and `q` from one. -/
private lemma frobNorm_rho_mul_mul_sub_le_cbh {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (p v q : G) :
    frobNorm (F.rep.ρ (p * v * q) - F.rep.ρ v) ≤ linkDev F p + linkDev F q := by
  unfold linkDev
  have hsplit : F.rep.ρ (p * v * q) - F.rep.ρ v =
      (F.rep.ρ p - 1) * (F.rep.ρ v * F.rep.ρ q) + F.rep.ρ v * (F.rep.ρ q - 1) := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (frobNorm_add_le _ _).trans ?_
  have h1 : frobNorm ((F.rep.ρ p - 1) * (F.rep.ρ v * F.rep.ρ q)) = frobNorm (F.rep.ρ p - 1) := by
    rw [← F.rep.ρ_mul, frobNorm_mul_rho]
  rw [h1, frobNorm_rho_mul]

/-- The tree-fixed smooth background of a coarse field, on a link that leaves a block, is within
    `27 / 2` times a bound of the shifts of the coarse link variable. -/
private lemma smoothBackground_exit_sub_le_cbh {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) {s : ℝ}
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4) (hξ : ξ α = true) :
    frobNorm (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V)
      (blockSite4D (Nf := Nf) x ξ, α)) - F.rep.ρ (V (x, α))) ≤ 27 / 2 * s := by
  have h0 : ∀ (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4), ξ α = false →
      linkDev F (covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α)) ≤
        3 / 2 * s := fun x ξ α hξ ↦ by
    rw [covSmoothQuarterConfig_intra_cbh F hNf V x hξ]
    have hv := hs x ξ α
    exact (linkDev_exp_le_cbh F (hv.trans hs10)).trans (by linarith)
  have hδ₀ : (0 : ℝ) ≤ 3 / 2 * s := by linarith
  have hg : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
      linkDev F (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) z ζ)) ≤ 4 * (3 / 2 * s) := fun z ζ ↦ by
    unfold intraBlockTreeGauge
    simp only [blockSiteEquiv_symm_blockSite_cbh]
    exact linkDev_fwdTransPath_le_cbh F (covSmoothQuarterConfig F hNf V) hδ₀ h0 z ζ 1
  have he : (blockSite4D (Nf := Nf) x ξ, α) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) :=
    not_mem_treeLinkFinset_of_exit hNf x hξ
  -- the base of the link is one step along `α` from the site with the bit of `α` cleared
  have hη : Function.update ξ α false α = false := by simp
  have hη_up : Function.update (Function.update ξ α false) α true = ξ := by
    rw [Function.update_idem]
    funext ρ
    by_cases h : ρ = α
    · subst h; simp [hξ]
    · simp [h]
  have hbase : shiftSite4D (blockSite4D (Nf := Nf) x (Function.update ξ α false)) α =
      blockSite4D (Nf := Nf) x ξ := by
    rw [shiftSite4D_blockSite4D_of_false_cbh x hη, hη_up]
  have hnext : shiftSite4D (blockSite4D (Nf := Nf) x ξ) α =
      blockSite4D (Nf := Nf) (shiftSite4D x α) (Function.update ξ α false) := by
    rw [← hbase]
    exact shift2_blockSite4D_cbh hNf x α (Function.update ξ α false)
  -- the smooth field on the link: the exponential of its shift times the coarse link variable
  have hU0 : covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α) =
      (faithfulHomeomorph F).symm (expEucl (faithfulRange F) (isClosed_faithfulRange F)
        (smoothQuarterLinShift (coarseCurvVec F V) x ξ α)) * V (x, α) := by
    have hbg : extendTreeOne (coarseBlockBg hNf V) (blockSite4D (Nf := Nf) x ξ, α) =
        V (x, α) := by
      unfold extendTreeOne coarseBlockBg
      rw [dite_eq_left he]
      simp [blockSiteEquiv_symm_blockSite_cbh, hξ]
    unfold covSmoothQuarterConfig
    simp only [blockSiteEquiv_symm_blockSite_cbh, hbg]
  unfold extendTreeOne
  rw [dite_eq_left he]
  change frobNorm (F.rep.ρ
    (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V) (blockSite4D (Nf := Nf) x ξ) *
      covSmoothQuarterConfig F hNf V (blockSite4D (Nf := Nf) x ξ, α) *
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (shiftSite4D (blockSite4D (Nf := Nf) x ξ) α))⁻¹) - F.rep.ρ (V (x, α))) ≤ 27 / 2 * s
  rw [hU0, hnext]
  have hassoc : intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) x ξ) *
      ((faithfulHomeomorph F).symm (expEucl (faithfulRange F) (isClosed_faithfulRange F)
        (smoothQuarterLinShift (coarseCurvVec F V) x ξ α)) * V (x, α)) *
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) (shiftSite4D x α) (Function.update ξ α false)))⁻¹ =
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
          (blockSite4D (Nf := Nf) x ξ) *
        (faithfulHomeomorph F).symm (expEucl (faithfulRange F) (isClosed_faithfulRange F)
          (smoothQuarterLinShift (coarseCurvVec F V) x ξ α))) * V (x, α) *
      (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V)
        (blockSite4D (Nf := Nf) (shiftSite4D x α) (Function.update ξ α false)))⁻¹ := by
    group
  rw [hassoc]
  refine (frobNorm_rho_mul_mul_sub_le_cbh F _ _ _).trans ?_
  have m1 := linkDev_mul_le F
    (intraBlockTreeGauge hNf (covSmoothQuarterConfig F hNf V) (blockSite4D (Nf := Nf) x ξ))
    ((faithfulHomeomorph F).symm (expEucl (faithfulRange F) (isClosed_faithfulRange F)
      (smoothQuarterLinShift (coarseCurvVec F V) x ξ α)))
  have m2 := linkDev_exp_le_cbh F ((hs x ξ α).trans hs10)
  have g1 := hg x ξ
  have g2 := hg (shiftSite4D x α) (Function.update ξ α false)
  rw [linkDev_inv]
  have hv := hs x ξ α
  linarith

/-- **The rigidity of the tree gauge.** Let `V` be a coarse field whose quarter-angle shifts are
    bounded by `s ≤ 1 / 10`, and `W` a field on the non-tree links of the fine torus whose
    plaquette holonomies are within `ε` of one and whose stapled deficits at the coarse links of
    `V` are at most `a * τ ^ 2`. Then on every non-tree link `W` is within
    `20 * τ + 3 * ε + 27 / 2 * s` of the tree-fixed smooth background of `V`. -/
theorem nonTree_sub_smoothBackground_le_of_plaq_and_stapled
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (W : NonTreeLink4D Nc Nf → G) {a ε τ s : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hpl : ∀ p : Plaquette4D Nf,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1) ≤ ε)
    (hst : ∀ ℓ : Link4D Nc,
      a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) ≤ a * τ ^ 2)
    (w : NonTreeLink4D Nc Nf) :
    frobNorm (F.rep.ρ (W w) - F.rep.ρ (covSmoothQuarterNonTree F hNf V w)) ≤
      20 * τ + 3 * ε + 27 / 2 * s := by
  have hU1 : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), extendTreeOne W e = 1 :=
    fun e he ↦ by
      unfold extendTreeOne
      rw [dite_eq_right (not_not.mpr he)]
  have hWe : extendTreeOne W w.1 = W w := by
    unfold extendTreeOne
    rw [dite_eq_left w.2]
  have hCe : extendTreeOne (covSmoothQuarterNonTree F hNf V) w.1 =
      covSmoothQuarterNonTree F hNf V w := by
    unfold extendTreeOne
    rw [dite_eq_left w.2]
  rw [← hWe, ← hCe]
  obtain ⟨⟨x, ξ⟩, hy⟩ : ∃ q : Site4D Nc × (Fin 4 → Bool),
      blockSite4D (Nf := Nf) q.1 q.2 = w.1.1 :=
    ⟨(blockSiteEquiv hNf).symm w.1.1, (blockSiteEquiv hNf).apply_symm_apply w.1.1⟩
  have hw1 : w.1 = (blockSite4D (Nf := Nf) x ξ, w.1.2) := Prod.ext hy.symm rfl
  rw [hw1]
  have hintra := linkDev_intra_le_of_plaq_cbh F hNf (extendTreeOne W) hU1 hε hpl x
  by_cases hξ : ξ w.1.2 = false
  · -- a link inside the block
    have h1 := hintra ξ w.1.2 hξ
    have h2 := linkDev_smoothBackground_intra_cbh F hNf V hs_nn hs10 hs x ξ w.1.2 hξ
    have hsplit : F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) -
        F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V)
          (blockSite4D (Nf := Nf) x ξ, w.1.2)) =
        (F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) - 1) -
        (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V)
          (blockSite4D (Nf := Nf) x ξ, w.1.2)) - 1) := by abel
    rw [hsplit]
    refine (frobNorm_sub_le _ _).trans ?_
    have h1' : frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) - 1) ≤
        3 * ε := h1
    have h2' : frobNorm (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V)
        (blockSite4D (Nf := Nf) x ξ, w.1.2)) - 1) ≤ 27 / 2 * s := h2
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hτ
    linarith
  · -- a link that leaves the block
    have hξ_t : ξ w.1.2 = true := Bool.eq_true_of_not_eq_false hξ
    have hη : Function.update ξ w.1.2 false w.1.2 = false := by simp
    have hη_up : Function.update (Function.update ξ w.1.2 false) w.1.2 true = ξ := by
      rw [Function.update_idem]
      funext ρ
      by_cases h : ρ = w.1.2
      · subst h; simp [hξ_t]
      · simp [h]
    have hbase : shiftSite4D (blockSite4D (Nf := Nf) x (Function.update ξ w.1.2 false)) w.1.2 =
        blockSite4D (Nf := Nf) x ξ := by
      rw [shiftSite4D_blockSite4D_of_false_cbh x hη, hη_up]
    have hη_mem : Function.update ξ w.1.2 false ∈ faceOffsets4D w.1.2 := by
      rw [faceOffsets4D, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hη⟩
    -- the stapled path of the tree order at the offset of the link
    have hpath := stapledPath_one_eq_cbh (extendTreeOne W) hU1 x w.1.2
      (Function.update ξ w.1.2 false)
    rw [hbase] at hpath
    have hdef := stapledPath_sub_sq_le_of_deficit_cbh F (extendTreeOne W) (x, w.1.2)
      (V (x, w.1.2)) ha hη_mem 1
    have hst' := hst (x, w.1.2)
    have hsq : frobNorm (F.rep.ρ (stapledPathHolonomy (extendTreeOne W) (x, w.1.2)
        (Function.update ξ w.1.2 false) 1) - F.rep.ρ (V (x, w.1.2))) ^ 2 ≤ (20 * τ) ^ 2 := by
      have h384 : 384 / a * (a * τ ^ 2) = 384 * τ ^ 2 := by
        field_simp
      have hmono := mul_le_mul_of_nonneg_left hst' (by positivity : (0 : ℝ) ≤ 384 / a)
      rw [h384] at hmono
      nlinarith [sq_nonneg τ]
    have hpath_le : frobNorm (F.rep.ρ (stapledPathHolonomy (extendTreeOne W) (x, w.1.2)
        (Function.update ξ w.1.2 false) 1) - F.rep.ρ (V (x, w.1.2))) ≤ 20 * τ :=
      abs_le_of_sq_le_sq' hsq (by positivity) |>.2
    -- the link is the inverse of an inside link times the path
    have hb0 := hintra (Function.update ξ w.1.2 false) w.1.2 hη
    have hlink : F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) -
        F.rep.ρ (V (x, w.1.2)) =
        F.rep.ρ (extendTreeOne W
          (blockSite4D (Nf := Nf) x (Function.update ξ w.1.2 false), w.1.2))⁻¹ *
          (F.rep.ρ (stapledPathHolonomy (extendTreeOne W) (x, w.1.2)
            (Function.update ξ w.1.2 false) 1) - F.rep.ρ (V (x, w.1.2))) +
        (F.rep.ρ (extendTreeOne W
          (blockSite4D (Nf := Nf) x (Function.update ξ w.1.2 false), w.1.2))⁻¹ - 1) *
          F.rep.ρ (V (x, w.1.2)) := by
      rw [hpath, F.rep.ρ_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
        ← Matrix.mul_assoc, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]
      abel
    have hW_le : frobNorm (F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) -
        F.rep.ρ (V (x, w.1.2))) ≤ 20 * τ + 3 * ε := by
      rw [hlink]
      refine (frobNorm_add_le _ _).trans ?_
      rw [frobNorm_rho_mul]
      have hr : frobNorm ((F.rep.ρ (extendTreeOne W
          (blockSite4D (Nf := Nf) x (Function.update ξ w.1.2 false), w.1.2))⁻¹ - 1) *
          F.rep.ρ (V (x, w.1.2))) =
          linkDev F (extendTreeOne W
            (blockSite4D (Nf := Nf) x (Function.update ξ w.1.2 false), w.1.2))⁻¹ := by
        unfold linkDev
        rw [frobNorm_mul_rho]
      rw [hr, linkDev_inv]
      linarith
    have hC_le := smoothBackground_exit_sub_le_cbh F hNf V hs_nn hs10 hs x ξ w.1.2 hξ_t
    have hsplit : F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) -
        F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V)
          (blockSite4D (Nf := Nf) x ξ, w.1.2)) =
        (F.rep.ρ (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, w.1.2)) -
          F.rep.ρ (V (x, w.1.2))) -
        (F.rep.ρ (extendTreeOne (covSmoothQuarterNonTree F hNf V)
          (blockSite4D (Nf := Nf) x ξ, w.1.2)) - F.rep.ρ (V (x, w.1.2))) := by abel
    rw [hsplit]
    refine (frobNorm_sub_le _ _).trans ?_
    linarith

/-- **The chart set holds every field with smooth plaquettes and small stapled deficits.** With
    the hypotheses of the rigidity statement and `20 * τ + 3 * ε + 27 / 2 * s < r_f / 2`, the
    field `W` is in the chart set of radius `r_f` around the tree-fixed smooth background of
    `V`: the set over which the block integral of the determinant-ratio sandwich is taken.
    Hence a field outside that set has a plaquette farther than `ε` from one or a coarse link
    with stapled deficit above `a * τ ^ 2`. -/
theorem mem_chartSet_of_plaq_and_stapled
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (W : NonTreeLink4D Nc Nf → G) {a ε τ s r_f : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrf_pos : 0 < r_f) (hrf_le : r_f ≤ faithfulChartExtRadius F)
    (hsmall : 20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f)
    (hpl : ∀ p : Plaquette4D Nf,
      frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1) ≤ ε)
    (hst : ∀ ℓ : Link4D Nc,
      a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) ≤ a * τ ^ 2)
    (w : NonTreeLink4D Nc Nf) :
    faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
      expBall (faithfulRange F) (isClosed_faithfulRange F) r_f := by
  have hnear := nonTree_sub_smoothBackground_le_of_plaq_and_stapled F hNf V W ha hε hτ hs_nn
    hs10 hs hpl hst w
  have hfn : frobNorm (F.rep.ρ ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) - 1) <
      1 / 2 * r_f := by
    rw [frobNorm_rho_inv_mul_sub_one]
    linarith
  by_contra hout
  have hfloor := (faithfulChartExtRadius_spec F).2.2 hrf_pos hrf_le _ hout
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
    ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w)
  rw [hs1] at hid
  have hsq : frobNorm (F.rep.ρ ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) - 1) ^ 2 <
      (1 / 2 * r_f) ^ 2 := by
    have hnn := frobNorm_nonneg (F.rep.ρ ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) - 1)
    nlinarith
  nlinarith

/-! ### The integrand of the block integral outside the chart set -/

private lemma wilsonPlaq_bounds_cbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    -(d : ℝ) ≤ F.wilsonPlaq g ∧ F.wilsonPlaq g ≤ (d : ℝ) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [hs1] at hid
  have h1sq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    simp
  have hle : frobNorm (F.rep.ρ g - 1) ≤ 2 * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h := frobNorm_sub_le (F.rep.ρ g) 1
    have hg : frobNorm (F.rep.ρ g) = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h' := frobNorm_rho_mul F g 1
      rwa [Matrix.mul_one] at h'
    linarith
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 ≤ 4 * (d : ℝ) := by
    have h0 := frobNorm_nonneg (F.rep.ρ g - 1)
    have h2 := pow_le_pow_left₀ h0 hle 2
    nlinarith
  have hnn := sq_nonneg (frobNorm (F.rep.ρ g - 1))
  constructor <;> linarith

private lemma stapledLinkAct_bounds_cbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v : G) {a : ℝ} (ha : 0 ≤ a) :
    -(a * (d : ℝ)) ≤ stapledLinkAct F.wilsonPlaq a U ℓ v ∧
      stapledLinkAct F.wilsonPlaq a U ℓ v ≤ a * (d : ℝ) := by
  rw [stapledLinkAct_def]
  have hcard : (∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (d : ℝ)) =
      192 * (d : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_faceOffsets4D, nsmul_eq_mul]
    norm_num [Nat.factorial]
    ring
  have hup : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) ≤ 192 * (d : ℝ) := by
    rw [← hcard]
    exact Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
      (wilsonPlaq_bounds_cbh F _).2
  have hlo : -(192 * (d : ℝ)) ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := by
    rw [← hcard, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun σ _ ↦ (wilsonPlaq_bounds_cbh F _).1
  have h192 : (0 : ℝ) ≤ a / 192 := by positivity
  have hmlo := mul_le_mul_of_nonneg_left hlo h192
  have hmup := mul_le_mul_of_nonneg_left hup h192
  constructor <;> linarith

private lemma stapledLinkNorm_ge_cbh (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → G) (ℓ : Link4D Nc) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-(a * (d : ℝ))) ≤ stapledLinkNorm G F.wilsonPlaq a U ℓ := by
  unfold stapledLinkNorm
  have hw : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have heq : (fun v : G ↦ stapledLinkAct F.wilsonPlaq a U ℓ v) =
      fun v : G ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
    funext fun v ↦ stapledLinkAct_def _ _ _ _ _
  have h2 : Continuous fun v : G ↦ (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2,
      ∑ σ : Equiv.Perm (Fin 4), F.wilsonPlaq ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) :=
    continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hw.comp (continuous_const.mul continuous_id))
  have hact : Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a U ℓ v :=
    Eq.mpr (congrArg Continuous heq) h2
  have hc : Continuous fun v : G ↦ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) :=
    Real.continuous_exp.comp hact
  have hint : Integrable (fun v : G ↦ Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v))
      (probHaar G) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (μ := probHaar G)
    (integrable_const (Real.exp (-(a * (d : ℝ))))) hint
    (fun v ↦ Real.exp_le_exp.mpr (stapledLinkAct_bounds_cbh F U ℓ v ha).1)
  simpa using hmono

private lemma stapledLinkKer_le_cbh (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) {a : ℝ} (ha : 0 ≤ a) :
    stapledLinkKer G F.wilsonPlaq a U ℓ v ≤
      Real.exp (2 * a * (d : ℝ) -
        (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a U ℓ v)) := by
  unfold stapledLinkKer
  have hZ := stapledLinkNorm_ge_cbh G F U ℓ ha
  have hZpos : 0 < Real.exp (-(a * (d : ℝ))) := Real.exp_pos _
  have h1 : Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) /
      stapledLinkNorm G F.wilsonPlaq a U ℓ ≤
      Real.exp (stapledLinkAct F.wilsonPlaq a U ℓ v) / Real.exp (-(a * (d : ℝ))) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hZpos hZ
  refine h1.trans (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1
  ring

/-- **The integrand of the block integral outside the chart set.** Let `V` be a coarse field
    whose quarter-angle shifts are bounded by `s ≤ 1 / 10`, and `20 * τ + 3 * ε + 27 / 2 * s <
    r_f / 2`. For every field `W` on the non-tree links that is not in the chart set of radius
    `r_f` around the tree-fixed smooth background of `V`, the integrand of the block integral,
    the stapled block kernel times the Wilson weight, is at most
    `exp (2 * a * d * |L_c|) * exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2)))`: outside the chart set
    a plaquette is farther than `ε` from one or a coarse link has stapled deficit above
    `a * τ ^ 2`. -/
theorem blockIntegrand_le_of_not_mem_chartSet
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (W : NonTreeLink4D Nc Nf → G) {a β ε τ s r_f : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrf_pos : 0 < r_f) (hrf_le : r_f ≤ faithfulChartExtRadius F)
    (hsmall : 20 * τ + 3 * ε + 27 / 2 * s < 1 / 2 * r_f)
    (hout : ¬ ∀ w : NonTreeLink4D Nc Nf,
      faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
        expBall (faithfulRange F) (isClosed_faithfulRange F) r_f) :
    stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p))) ≤
      Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ)) *
        Real.exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2))) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hw : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  -- a rough plaquette or a large stapled deficit
  have hdich : (∃ p : Plaquette4D Nf,
      ε < frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1)) ∨
      (∃ ℓ : Link4D Nc, a * τ ^ 2 <
        a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ)) := by
    by_contra hno
    push Not at hno
    exact hout (mem_chartSet_of_plaq_and_stapled F hNf V W ha hε hτ hs_nn hs10 hs hrf_pos
      hrf_le hsmall hno.1 hno.2)
  have hD_nn : ∀ ℓ : Link4D Nc,
      0 ≤ a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) := fun ℓ ↦ by
    have h := (stapledLinkAct_bounds_cbh F (extendTreeOne W) ℓ (V ℓ) ha.le).2
    linarith
  have hδ_eq : ∀ p : Plaquette4D Nf,
      (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) =
        (1 / 2 : ℝ) *
          frobNorm (F.rep.ρ (plaquetteHolonomy4D (extendTreeOne W) p) - 1) ^ 2 := fun p ↦ by
    have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
      (plaquetteHolonomy4D (extendTreeOne W) p)
    rw [hs1] at hid
    exact hid
  have hδ_nn : ∀ p : Plaquette4D Nf,
      0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) := fun p ↦ by
    rw [hδ_eq]
    positivity
  have hgap : min (β * ε ^ 2 / 2) (a * τ ^ 2) ≤
      (∑ ℓ : Link4D Nc,
        (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ))) +
      β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)) := by
    have hDsum_nn : 0 ≤ ∑ ℓ : Link4D Nc,
        (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ)) :=
      Finset.sum_nonneg fun ℓ _ ↦ hD_nn ℓ
    have hδsum_nn : 0 ≤ ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)) :=
      Finset.sum_nonneg fun p _ ↦ hδ_nn p
    rcases hdich with ⟨p, hp⟩ | ⟨ℓ, hℓ⟩
    · have hsqp := pow_le_pow_left₀ hε hp.le 2
      have h1 : ε ^ 2 / 2 ≤
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) := by
        rw [hδ_eq]
        linarith
      have h2 : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p) ≤
          ∑ q : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) q)) :=
        Finset.single_le_sum
          (f := fun q ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) q))
          (fun q _ ↦ hδ_nn q) (Finset.mem_univ p)
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hβ
      have h5 := min_le_left (β * ε ^ 2 / 2) (a * τ ^ 2)
      linarith
    · have h2 : a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ) ≤
          ∑ q : Link4D Nc,
            (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) q (V q)) :=
        Finset.single_le_sum
          (f := fun q ↦ a * (d : ℝ) -
            stapledLinkAct F.wilsonPlaq a (extendTreeOne W) q (V q))
          (fun q _ ↦ hD_nn q) (Finset.mem_univ ℓ)
      have h3 := mul_nonneg hβ hδsum_nn
      have h5 := min_le_right (β * ε ^ 2 / 2) (a * τ ^ 2)
      linarith
  -- the block kernel
  have hK : stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V ≤
      Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ) -
        ∑ ℓ : Link4D Nc,
          (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ))) := by
    unfold stapledBlockKer
    have hprod : (∏ ℓ : Link4D Nc, stapledLinkKer G F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ)) ≤
        ∏ ℓ : Link4D Nc, Real.exp (2 * a * (d : ℝ) -
          (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ))) :=
      Finset.prod_le_prod₀
        (fun ℓ _ ↦ (stapledLinkKer_pos G hw a (extendTreeOne W) ℓ (V ℓ)).le)
        (fun ℓ _ ↦ stapledLinkKer_le_cbh G F (extendTreeOne W) ℓ (V ℓ) ha.le)
    refine hprod.trans (le_of_eq ?_)
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc stapledBlockKer G F.wilsonPlaq a (extendTreeOne W) V *
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
      ≤ Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ) -
          ∑ ℓ : Link4D Nc,
            (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ))) *
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p))) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ)) *
        Real.exp (-((∑ ℓ : Link4D Nc,
            (a * (d : ℝ) - stapledLinkAct F.wilsonPlaq a (extendTreeOne W) ℓ (V ℓ))) +
          β * ∑ p : Plaquette4D Nf,
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (2 * a * (d : ℝ) * (Fintype.card (Link4D Nc) : ℝ)) *
        Real.exp (-(min (β * ε ^ 2 / 2) (a * τ ^ 2))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le

/-! ### The chart set of the smooth background between two chart sets of the block background -/

private lemma continuous_extendTreeOne_cbh {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma wilsonPlaq_conj_cbh {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]

private lemma frobNorm_rho_sub_one_le_of_mem_expBall_cbh {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {r : ℝ}
    (hr10 : r ≤ 1 / 10) {g : G}
    (hg : faithfulOnto F g ∈ expBall (faithfulRange F) (isClosed_faithfulRange F) r) :
    frobNorm (F.rep.ρ g - 1) ≤ 3 / 2 * r := by
  rw [← expEucl_image_ball (faithfulRange F) (isClosed_faithfulRange F) r] at hg
  obtain ⟨x, hx, hxg⟩ := hg
  have hxn : ‖x‖ < r := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx
  have hval : (F.rep.ρ g : Matrix (Fin d) (Fin d) ℂ) =
      ((expEucl (faithfulRange F) (isClosed_faithfulRange F) x).1 :
        Matrix (Fin d) (Fin d) ℂ) :=
    (congrArg (fun u : faithfulRange F ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) hxg).symm
  rw [hval]
  have h := expEucl_sub_one_le (faithfulRange F) (isClosed_faithfulRange F) (x := x)
    (by linarith)
  have hn := norm_nonneg x
  linarith

private lemma mem_expBall_of_frobNorm_lt_half_cbh {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d) {r : ℝ} (hr : 0 < r)
    (hr_le : r ≤ faithfulChartExtRadius F) {g : G}
    (hg : frobNorm (F.rep.ρ g - 1) < 1 / 2 * r) :
    faithfulOnto F g ∈ expBall (faithfulRange F) (isClosed_faithfulRange F) r := by
  by_contra hout
  have hfloor := (faithfulChartExtRadius_spec F).2.2 hr hr_le _ hout
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [hs1] at hid
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 < (1 / 2 * r) ^ 2 := by
    have hnn := frobNorm_nonneg (F.rep.ρ g - 1)
    nlinarith
  nlinarith

private lemma coarseBlockBg_apply_cbh {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (α : Fin 4)
    (hw : (blockSite4D (Nf := Nf) x ξ, α) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    coarseBlockBg hNf V ⟨(blockSite4D (Nf := Nf) x ξ, α), hw⟩ =
      if ξ α then V (x, α) else 1 := by
  unfold coarseBlockBg
  simp [blockSiteEquiv_symm_blockSite_cbh]

/-- **The smooth background against the block background.** For a coarse field `V` whose
    quarter-angle shifts are bounded by `s ≤ 1 / 10`, the tree-fixed smooth background of `V` is
    within `27 / 2 * s` of the block background of `V` on every non-tree link: of one on the
    links inside a block, of the coarse link variable on the links that leave a block. -/
theorem frobNorm_smoothBackground_sub_coarseBlockBg_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    {s : ℝ} (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (w : NonTreeLink4D Nc Nf) :
    frobNorm (F.rep.ρ (covSmoothQuarterNonTree F hNf V w) -
      F.rep.ρ (coarseBlockBg hNf V w)) ≤ 27 / 2 * s := by
  obtain ⟨⟨y, α⟩, hw⟩ := w
  obtain ⟨⟨x, ξ⟩, hy⟩ : ∃ q : Site4D Nc × (Fin 4 → Bool),
      blockSite4D (Nf := Nf) q.1 q.2 = y :=
    ⟨(blockSiteEquiv hNf).symm y, (blockSiteEquiv hNf).apply_symm_apply y⟩
  subst hy
  have hCe : extendTreeOne (covSmoothQuarterNonTree F hNf V)
      (blockSite4D (Nf := Nf) x ξ, α) =
      covSmoothQuarterNonTree F hNf V ⟨(blockSite4D (Nf := Nf) x ξ, α), hw⟩ := by
    unfold extendTreeOne
    rw [dite_eq_left hw]
  rw [← hCe, coarseBlockBg_apply_cbh hNf V x ξ α hw]
  by_cases hξ : ξ α = false
  · simp only [hξ, Bool.false_eq_true, ↓reduceIte, F.rep.ρ_one]
    exact linkDev_smoothBackground_intra_cbh F hNf V hs_nn hs10 hs x ξ α hξ
  · have hξ_t : ξ α = true := Bool.eq_true_of_not_eq_false hξ
    simp only [hξ_t, ↓reduceIte]
    exact smoothBackground_exit_sub_le_cbh F hNf V hs_nn hs10 hs x ξ α hξ_t

/-- **The chart set of the smooth background inside the chart set of the block background.**
    For a coarse field `V` whose quarter-angle shifts are bounded by `s ≤ 1 / 10`, and radii with
    `3 * r₁ + 27 * s < r_w ≤ faithfulChartExtRadius F`: a field `W` on the non-tree links that
    lies in the chart set of radius `r₁` around the tree-fixed smooth background of `V` lies in
    the chart set `nonTreeChartRegion F hNf r_w V` of radius `r_w` around the block background
    of `V`. -/
theorem mem_nonTreeChartRegion_of_mem_chartSet
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (W : NonTreeLink4D Nc Nf → G) {s r₁ r_w : ℝ} (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (hsmall : 3 * r₁ + 27 * s < r_w)
    (hW : ∀ w : NonTreeLink4D Nc Nf,
      faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
        expBall (faithfulRange F) (isClosed_faithfulRange F) r₁) :
    W ∈ nonTreeChartRegion F hNf r_w V := by
  change ∀ w : NonTreeLink4D Nc Nf,
    faithfulOnto F ((coarseBlockBg hNf V w)⁻¹ * W w) ∈
      expBall (faithfulRange F) (isClosed_faithfulRange F) r_w
  intro w
  have hext10 : faithfulChartExtRadius F ≤ 1 / 10 :=
    (faithfulChartExtRadius_spec F).2.1.trans
      (haarChartRadius_le_tenth (faithfulRange F) (isClosed_faithfulRange F))
  have hr₁10 : r₁ ≤ 1 / 10 := by linarith
  apply mem_expBall_of_frobNorm_lt_half_cbh F hrw_pos hrw_le
  rw [frobNorm_rho_inv_mul_sub_one]
  have h1 := frobNorm_rho_sub_one_le_of_mem_expBall_cbh F hr₁10 (hW w)
  rw [frobNorm_rho_inv_mul_sub_one] at h1
  have h2 := frobNorm_smoothBackground_sub_coarseBlockBg_le F hNf V hs_nn hs10 hs w
  have hsplit : F.rep.ρ (W w) - F.rep.ρ (coarseBlockBg hNf V w) =
      (F.rep.ρ (W w) - F.rep.ρ (covSmoothQuarterNonTree F hNf V w)) +
      (F.rep.ρ (covSmoothQuarterNonTree F hNf V w) - F.rep.ρ (coarseBlockBg hNf V w)) := by
    abel
  rw [hsplit]
  have h3 := frobNorm_add_le (F.rep.ρ (W w) - F.rep.ρ (covSmoothQuarterNonTree F hNf V w))
    (F.rep.ρ (covSmoothQuarterNonTree F hNf V w) - F.rep.ρ (coarseBlockBg hNf V w))
  linarith

/-- **The chart set of the block background inside the chart set of the smooth background.**
    For a coarse field `V` whose quarter-angle shifts are bounded by `s ≤ 1 / 10`, and radii with
    `3 * r_w + 27 * s < r₂ ≤ faithfulChartExtRadius F`: a field `W` in the chart set
    `nonTreeChartRegion F hNf r_w V` of radius `r_w` around the block background of `V` lies in
    the chart set of radius `r₂` around the tree-fixed smooth background of `V`. -/
theorem mem_chartSet_of_mem_nonTreeChartRegion
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (W : NonTreeLink4D Nc Nf → G) {s r_w r₂ : ℝ} (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hr₂_pos : 0 < r₂) (hr₂_le : r₂ ≤ faithfulChartExtRadius F)
    (hsmall : 3 * r_w + 27 * s < r₂)
    (hW : W ∈ nonTreeChartRegion F hNf r_w V) (w : NonTreeLink4D Nc Nf) :
    faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
      expBall (faithfulRange F) (isClosed_faithfulRange F) r₂ := by
  have hWw : faithfulOnto F ((coarseBlockBg hNf V w)⁻¹ * W w) ∈
      expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := hW w
  have hext10 : faithfulChartExtRadius F ≤ 1 / 10 :=
    (faithfulChartExtRadius_spec F).2.1.trans
      (haarChartRadius_le_tenth (faithfulRange F) (isClosed_faithfulRange F))
  have hrw10 : r_w ≤ 1 / 10 := by linarith
  apply mem_expBall_of_frobNorm_lt_half_cbh F hr₂_pos hr₂_le
  rw [frobNorm_rho_inv_mul_sub_one]
  have h1 := frobNorm_rho_sub_one_le_of_mem_expBall_cbh F hrw10 hWw
  rw [frobNorm_rho_inv_mul_sub_one] at h1
  have h2 := frobNorm_smoothBackground_sub_coarseBlockBg_le F hNf V hs_nn hs10 hs w
  have hsplit : F.rep.ρ (W w) - F.rep.ρ (covSmoothQuarterNonTree F hNf V w) =
      (F.rep.ρ (W w) - F.rep.ρ (coarseBlockBg hNf V w)) -
      (F.rep.ρ (covSmoothQuarterNonTree F hNf V w) - F.rep.ρ (coarseBlockBg hNf V w)) := by
    abel
  rw [hsplit]
  have h3 := frobNorm_sub_le (F.rep.ρ (W w) - F.rep.ρ (coarseBlockBg hNf V w))
    (F.rep.ρ (covSmoothQuarterNonTree F hNf V w) - F.rep.ρ (coarseBlockBg hNf V w))
  linarith

/-- **The complement of the chart set of the smooth background under the block integrand.** For
    a coarse field `V` whose quarter-angle shifts are bounded by `s ≤ 1 / 10`, radii with
    `3 * r_w + 27 * s < r₂ ≤ faithfulChartExtRadius F`, and a continuous fine weight `W_f ≥ 0`:
    the integral of the block integrand over the complement of the chart set of radius `r₂`
    around the tree-fixed smooth background of `V` is at most the tail
    `stepStapledNonChartTail G F hNf a W_f r_w V` of root 1314, the integral over the complement
    of the chart set of radius `r_w` around the block background. -/
theorem setIntegral_compl_chartSet_le_stepStapledNonChartTail
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    {W_f : (Link4D Nf → G) → ℝ} (hWf_cont : Continuous W_f) (hWf_nn : ∀ U, 0 ≤ W_f U)
    (V : Link4D Nc → G) {s r_w r₂ : ℝ} (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hr₂_pos : 0 < r₂) (hr₂_le : r₂ ≤ faithfulChartExtRadius F)
    (hsmall : 3 * r_w + 27 * s < r₂) :
    ∫ W in { W : NonTreeLink4D Nc Nf → G | ∀ w : NonTreeLink4D Nc Nf,
          faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
            expBall (faithfulRange F) (isClosed_faithfulRange F) r₂ }ᶜ,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a (extendTreeOne W) V *
          W_f (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf) ≤
      stepStapledNonChartTail G F hNf a W_f r_w V := by
  have hsF := F.continuous_wilsonPlaq
  have hΦ_cont : Continuous fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a (extendTreeOne W) V *
        W_f (extendTreeOne W) :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hsF a).comp
      (continuous_extendTreeOne_cbh.prodMk continuous_const)).mul
      (hWf_cont.comp continuous_extendTreeOne_cbh)
  have hΦ_int : Integrable (fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a (extendTreeOne W) V *
        W_f (extendTreeOne W)) (nonTreeHaar4D G Nc Nf) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : nonTreeChartRegion F hNf r_w V ⊆
      { W : NonTreeLink4D Nc Nf → G | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r₂ } := fun W hW w ↦
    mem_chartSet_of_mem_nonTreeChartRegion F hNf V W hs_nn hs10 hs hr₂_pos hr₂_le hsmall hW w
  have hcsub := Set.compl_subset_compl.mpr hsub
  unfold stepStapledNonChartTail
  exact MeasureTheory.setIntegral_mono_set hΦ_int.integrableOn
    (Filter.Eventually.of_forall fun W ↦
      mul_nonneg (stapledBlockKer_pos G hsF a (extendTreeOne W) V).le (hWf_nn _))
    hcsub.eventuallyLE

/-- **The chart part of the step between two block integrals of the smooth background, and the
    weight of the step against the block integral and the tail.** For a coarse field `V` whose
    quarter-angle shifts are bounded by `s ≤ 1 / 10`, radii with
    `3 * r₁ + 27 * s < r_w ≤ faithfulChartExtRadius F` and
    `3 * r_w + 27 * s < r₂ ≤ faithfulChartExtRadius F`, and a continuous gauge-invariant fine
    weight `W_f ≥ 0`, with `I r` the integral of the block integrand over the chart set of
    radius `r` around the tree-fixed smooth background of `V`:
    `I r₁ ≤ stepStapledChartPart G F hNf a W_f r_w V ≤ I r₂`,
    `I r₁ ≤ stepStapledWeight G F.wilsonPlaq a W_f V`, and
    `stepStapledWeight G F.wilsonPlaq a W_f V ≤ I r₂ + stepStapledNonChartTail G F hNf a W_f r_w V`. -/
theorem stepStapledChartPart_between_chartSet_integrals
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    {W_f : (Link4D Nf → G) → ℝ} (hWf_cont : Continuous W_f) (hWf_nn : ∀ U, 0 ≤ W_f U)
    (hWf_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W_f (gaugeTransform4D g U) = W_f U)
    (V : Link4D Nc → G) {s r₁ r_w r₂ : ℝ} (hs_nn : 0 ≤ s) (hs10 : s ≤ 1 / 10)
    (hs : ∀ (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4),
      ‖smoothQuarterLinShift (coarseCurvVec F V) x η μ‖ ≤ s)
    (hrw_pos : 0 < r_w) (hrw_le : r_w ≤ faithfulChartExtRadius F)
    (h₁ : 3 * r₁ + 27 * s < r_w)
    (hr₂_le : r₂ ≤ faithfulChartExtRadius F) (h₂ : 3 * r_w + 27 * s < r₂) :
    let chartSet : ℝ → Set (NonTreeLink4D Nc Nf → G) := fun r ↦
      { W | ∀ w : NonTreeLink4D Nc Nf,
        faithfulOnto F ((covSmoothQuarterNonTree F hNf V w)⁻¹ * W w) ∈
          expBall (faithfulRange F) (isClosed_faithfulRange F) r }
    let Φ : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a (extendTreeOne W) V *
        W_f (extendTreeOne W)
    (∫ W in chartSet r₁, Φ W ∂(nonTreeHaar4D G Nc Nf)) ≤
        stepStapledChartPart G F hNf a W_f r_w V ∧
      stepStapledChartPart G F hNf a W_f r_w V ≤
        (∫ W in chartSet r₂, Φ W ∂(nonTreeHaar4D G Nc Nf)) ∧
      (∫ W in chartSet r₁, Φ W ∂(nonTreeHaar4D G Nc Nf)) ≤
        UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
          F.wilsonPlaq a W_f V ∧
      UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
          F.wilsonPlaq a W_f V ≤
        (∫ W in chartSet r₂, Φ W ∂(nonTreeHaar4D G Nc Nf)) +
          stepStapledNonChartTail G F hNf a W_f r_w V := by
  intro chartSet Φ
  have hsF := F.continuous_wilsonPlaq
  have hrw_chart : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F) :=
    hrw_le.trans (faithfulChartExtRadius_spec F).2.1
  have hΨ_cont : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a U V * W_f U :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hsF a).comp
      (continuous_id.prodMk continuous_const)).mul hWf_cont
  have hΦ_cont : Continuous Φ := hΨ_cont.comp continuous_extendTreeOne_cbh
  have hΦ_int : Integrable Φ (nonTreeHaar4D G Nc Nf) :=
    hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΦ_nn : ∀ W, 0 ≤ Φ W := fun W ↦
    mul_nonneg (stapledBlockKer_pos G hsF a (extendTreeOne W) V).le (hWf_nn _)
  -- the weight of the step in the tree gauge
  have hfub : UVMultiscalePolymerDescent4D.stepStapledWeight G (Nf := Nf) (Nc := Nc)
      F.wilsonPlaq a W_f V = ∫ W, Φ W ∂(nonTreeHaar4D G Nc Nf) := by
    unfold UVMultiscalePolymerDescent4D.stepStapledWeight
    exact integral_linkHaar4D_eq_nonTree_integral G hNf hΨ_cont (fun g hgc U ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hsF (wilsonPlaq_conj_cbh F) a hgc U V,
        hWf_gi g U])
  -- the chart set of the block background is open
  have hS_open : IsOpen (nonTreeChartRegion F hNf r_w V) := by
    have heq : nonTreeChartRegion F hNf r_w V = ⋂ w : NonTreeLink4D Nc Nf,
        (fun W : NonTreeLink4D Nc Nf → G ↦
          faithfulOnto F ((coarseBlockBg hNf V w)⁻¹ * W w)) ⁻¹'
          expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
      ext W
      simp [nonTreeChartRegion]
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrw_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul (continuous_apply w)))
  have hadd := MeasureTheory.integral_add_compl hS_open.measurableSet hΦ_int
  have hsplit := stepStapledWeight_eq_nonTreeChart_add_tail G F hNf a hWf_cont hWf_gi hrw_pos
    hrw_chart V
  have htail : stepStapledNonChartTail G F hNf a W_f r_w V =
      ∫ W in (nonTreeChartRegion F hNf r_w V)ᶜ, Φ W ∂(nonTreeHaar4D G Nc Nf) := rfl
  have hchart : stepStapledChartPart G F hNf a W_f r_w V =
      ∫ W in nonTreeChartRegion F hNf r_w V, Φ W ∂(nonTreeHaar4D G Nc Nf) := by
    linarith
  have htail_nn : 0 ≤ stepStapledNonChartTail G F hNf a W_f r_w V := by
    rw [htail]
    exact MeasureTheory.integral_nonneg fun W ↦ hΦ_nn W
  have hsub₁ : chartSet r₁ ⊆ nonTreeChartRegion F hNf r_w V := fun W hW ↦
    mem_nonTreeChartRegion_of_mem_chartSet F hNf V W hs_nn hs10 hs hrw_pos hrw_le h₁ hW
  have hr₂_pos : 0 < r₂ := by linarith
  have hsub₂ : nonTreeChartRegion F hNf r_w V ⊆ chartSet r₂ := fun W hW w ↦
    mem_chartSet_of_mem_nonTreeChartRegion F hNf V W hs_nn hs10 hs hr₂_pos hr₂_le h₂ hW w
  have hlo : (∫ W in chartSet r₁, Φ W ∂(nonTreeHaar4D G Nc Nf)) ≤
      stepStapledChartPart G F hNf a W_f r_w V := by
    rw [hchart]
    exact MeasureTheory.setIntegral_mono_set hΦ_int.integrableOn
      (Filter.Eventually.of_forall fun W ↦ hΦ_nn W) hsub₁.eventuallyLE
  have hhi : stepStapledChartPart G F hNf a W_f r_w V ≤
      (∫ W in chartSet r₂, Φ W ∂(nonTreeHaar4D G Nc Nf)) := by
    rw [hchart]
    exact MeasureTheory.setIntegral_mono_set hΦ_int.integrableOn
      (Filter.Eventually.of_forall fun W ↦ hΦ_nn W) hsub₂.eventuallyLE
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [hsplit]
    linarith
  · rw [hsplit]
    linarith

end

end Aperanton.CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D
