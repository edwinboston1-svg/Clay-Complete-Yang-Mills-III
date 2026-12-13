/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.DressedBlockedTheory4D
import Aperanton.ColdClassHotWilsonGuard4D

/-!
# Non-formula Schur extraction, Mobius activities, and two-sided `SchurUVTargetBall`
(`Aperanton.BlockedWeightSchurExtraction4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 29,
rows `BWS1` to `BWS5`. Sections 27 and 27.5 recorded why scalar coupling formulas (`blockTheory`)
cannot satisfy a box-uniform remainder ceiling: at order `β` the `stapledBlockKer` pushforward
induces the tree-level Schur complement of the fine quadratic action under the `192`-path stapled
wire kernel, which has bounded exponential decay across all coarse separations rather than Wilson's
single-plaquette form, while a free-remainder ball with no classical-action ceiling or an unbounded
large-field ratio fails `ColdClassHotWilsonGuard4D`.

## What this file holds

* **`BWS1` (Exact matrix Schur complement & `k`-step plaquette sandwich):** Defines the
  `4|Nc| × 49|Nc|` stapled-average matrix `stapledAvgMat Nc` (row `ℓ¹` sum `≤ 10`, cell range `≤ 1`)
  and closed-form Schur matrix `schurCoarseMat Nc a`; proves exact square completion around
  `schurSaddle Nc a B`, multi-dimensional Gaussian integral pushforward plus two-sided `SmallCube`
  truncated Gaussian ratio bounds (`Nc`-uniform `ℓ^∞` saddle bound), Combes–Thomas off-diagonal
  decay at rate `nonTreeCTRate a`, the symbolic checkerboard deficit
  `quadFormMat (schurCoarseMat (boxFull4D L_c) aBlockUV) (checkerboardMode4D L_c) ≤ (2 / 3) *`
  `coarsePlaqQuad (boxFull4D L_c) (checkerboardMode4D L_c)` (`0 < coarsePlaqQuad`), and the
  `k`-step general-`Q_f` Schur operator recursion `schurStepMat` / `iterSchurMat` preserving
  linearized gauge invariance and a two-sided coarse plaquette sandwich.
* **`BWS2` (Intrinsic compact-group classical variational action `S_cl_step` / `S_cl_iter`):**
  Defines `S_cl_step s a₀ S_prev V := sInf { S_prev U + a₀ * stapledWireDeficit s U V | U }` and its
  `k`-step iterate `S_cl_iter`; proves attainment on compact `Link4D Nf → G`, continuity,
  nonnegativity, vacuum vanishing, non-abelian `gaugeTransform4D` invariance (`= 0` on pure gauges),
  lattice-shift invariance, `pullbackConfig4D` doubling subadditivity (`≤ 2 * S_cl_half`),
  `k`-uniform wire ceiling `≤ 64 * s 1 * |Site4D Nc|`, `k`-uniform single-link `Measure.OscBound`
  `≤ 16 * s 1` under `0 ≤ a_seq j ≤ aBlockUV`, and non-abelian `treeEmbedCoarseConfig` wire
  vanishing + `4 * wilsonDeficit4D` bound.
* **`BWS3` (Exact Mobius cluster extraction & Gaussian-Schur Banach/wrap bounds):** Defines exact
  inclusion-exclusion cluster activities `mobiusClusterActivity W Γ V` and `pinnedMobiusActivity`,
  proving `∑ Γ, mobiusClusterActivity W Γ V = Real.log (W V / W 1)` (`0` free remainder), support
  locality, minimal-support vanishing, shift covariance (`SPLR4` routing into `localPatchAction4D` +
  `pinnedLongPolymerAction4D` + `extractedWrapRemainder`), general-`(κ, r₀)` `polymerBanachNorm κ`
  reblocking contraction `exp(-r₀ * κ)`, and `Nc`-uniform `polymerBanachNorm (nonTreeCTRate a / 2)`
  + exponential `L_wrap` wrap bounds on `gaussianSchurGroupWeight`.
* **`BWS4` (`linkHaar4D` Markov Fubini conservation, cell Mayer partition, coarse cutoff):**
  Proves `∫ V, stepLargeFieldWeight G s a w V ∂linkHaar4D = ∫_{(smallFieldSet4D s Nf)ᶜ} w`,
  the exact coarse-cell Mayer inclusion-exclusion partition `cellPolymerBlockWeight` with cell
  `wilsonProb4D` Peierls bound, and the continuous `[0, 1]` `coarseSmallFieldCutoff` additive split.
* **`BWS5` (`SchurDressedUVTheory` & two-sided `SchurUVTargetBall` hot-Wilson guard):** Defines
  `SchurDressedUVTheory`, `InSchurDressedUVTube`, and `SchurUVTargetBall` (`0` `ColdAt`/`defect`
  tokens in its definition DAG); proves the exact `dressedSwapDefect4D` bridge (`BWS5d`), uniform
  `theoryDefect` ceiling across `SchurUVTargetBall`, target bare-Wilson membership for
  `betaUVFloor G L ≤ β ≤ β_target` (`BWS5e`), and hot bare-Wilson exclusion above a finite coupling
  threshold via `SimpleLieMatrixReduction4D.general_exp_swapDefect_ge` (`BWS5f`, `BWS5g`).

## What this file does not prove

* **No nonlinear curved-group UV step into `InSchurDressedUVTube`:** `BWS1` and the Gaussian half of
  `BWS3` act on flat Euclidean/abelian quadratic forms (`Link4D Nc → ℝ` / `Multiplicative ℝ`),
  `BWS2` bounds the classical variational minimum `S_cl_iter` without bounding non-Gaussian compact
  group cumulants around that saddle, and `BWS4` bounds single-step Fubini/Mayer weights without
  iterating polymer-dressed `stepSmallFieldWeight` pushforwards across `m` dyadic steps on `G`.
  Nothing in this file proves that `blockAlong` of bare Wilson along `twoLoopBetaSchedule` lands in
  `SchurUVTargetBall G L β_target M₀`.
* **Conditional hypotheses in `BWS1`, `BWS3`, `BWS4`, and `BWS5`:**
  `schurStepMat_mulVec_linGrad_eq_zero` and `schurStepMat_plaquette_sandwich` take
  `(hQf, hQ_lo, hQ_hi, hQ_grad)` on `Q_f`; `extractedDecomposition_exact` takes
  `(hN, hLw, hW1, hW_shift)` (nonzero vacuum weight and shift invariance for `SPLR4` routing);
  `coarseCutoff_additive_decomposition` takes pointwise identities on `{coarseMaxDeficit ≤ r_cut}`;
  and `schurDressedTube_defect_eq_and_ball_le` (`BWS5d`) takes `InSchurDressedUVTube G L β_target T`
  (including explicit bounds `hΦ_bd`, `hΦ_osc`, `hRw_h_bd`, `hRw_f_bd`, `hElf_h_bd`, `hElf_f_bd`) as
  hypotheses rather than proving them for an iterated block weight.
* **Quantitative coercivity-floor and `β ~ O(1)` crossover gaps to `DressedDobrushinColdBase4D`:**
  1. Evaluating `IntraBlockHessianDecay4D`'s conservative proved coercivity floor `c_lo = 1 / 46208`
     at `aBlockUV = 8` gives `nonTreeCTRate 8 ≈ 4.35 × 10^{-13}` per lattice unit; with
     `κ = nonTreeCTRate 8 / 2 ≈ 2.175 × 10^{-13}`, dyadic contraction `Real.log 2 ≤ r₀ * κ` requires
     range `r₀ ≈ 3.18 × 10^{12}`, whose 4D volume factor `(2 * r₀ + 1) ^ 4 ≈ 1.6 × 10^{51}` makes
     any quantitative Dobrushin row condition in `DressedDobrushinColdBase4D` vacuous without an
     upgraded intra-block Combes–Thomas rate (upgraded to `sharpNonTreeCTRate aBlockUV ≥ 1 / 300` on
     `[1 / 364, 224]` in `SharpNonTreeCombesThomas4D`; `toronCellMode = 1 < 3` at `aBlockUV = 8`
     refutes naive `[3, 11]` transfer to `49 |Nc|` modes).
  2. Independently, `InSchurDressedUVTube` operates in the weak-coupling UV regime
     `betaUVFloor G L ≤ T.β_orth ≤ β_target` (`betaUVFloor ≥ 4`), where the uniform `theoryDefect`
     ceiling on `SchurUVTargetBall` is `O(β_target * M₀^4) ≫ 1 / 80`, whereas
     `DressedDobrushinColdBase4D` requires `β_eff < 1 / (72 * d)` (and single-link Bakry–Émery
     curvature on `SU(2)` in `HopfLiouvilleBianchi4D` flips sign above `β < 1 / 30`, while unblocked
     `z = 2` heat-bath dynamics slows down as `Θ(4^{-m})`). Thus `BWS1`–`BWS5` and
     `DressedDobrushinColdBase4D` do not meet by themselves without a genuine crossover mechanism
     through `β ~ O(1)` (or a blocked coarse spectral/heat-bath gap at fixed `β_UV` and `M₀`).
* **`(UNB)` and the 4D continuum Yang–Mills mass gap are not proved here.**
-/

set_option autoImplicit false

namespace Aperanton.BlockedWeightSchurExtraction4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SmallFieldBrascampLiebFibre4D (pullbackConfig4D coverSite4D sheetSiteEquiv
  coverSite4D_sheetSiteEquiv coverSite4D_shiftSite4D coverSite4D_wilsonAction4D_eq_two_mul)
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.ColdClassHotWilsonGuard4D

export Aperanton.SmallFieldBrascampLiebFibre4D (pullbackConfig4D)

private lemma shiftSite4D_eq_add_single_bws {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

local instance instNeZeroTwoMulBWS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxHalf4DBWS (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L_c μ) :=
  Aperanton.LatticeGaugeModel4D.instNeZeroBoxHalf4D L_c

local instance instNeZeroBoxFull4DBWS (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) :=
  Aperanton.LatticeGaugeModel4D.instNeZeroBoxFull4D L_c

/-! ## Section 1 (`BWS1`): Exact Matrix Schur Complement & Multi-Step Sandwich -/

/-- Coarse discrete gradient `(linGrad N χ) (x, μ) = χ (shiftSite4D x μ) - χ x`. -/
def linGrad (N : Fin 4 → ℕ) (χ : Site4D N → ℝ) (ℓ : Link4D N) : ℝ :=
  χ (shiftSite4D ℓ.1 ℓ.2) - χ ℓ.1

/-- Linearized plaquette curl quadratic form `∑_{p : Plaquette4D N} (linPlaqCurl B p) ^ 2`. -/
def coarsePlaqQuad (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (B : Link4D N → ℝ) : ℝ :=
  ∑ p : Plaquette4D N, (linPlaqCurl B p) ^ 2

/-- `4|Nc| × 49|Nc|` linear operator matrix mapping non-tree intra-block fluctuations `φ` to their
    `192`-path stapled coarse-bond averages `cellStapledAvg φ`. -/
def stapledAvgMat (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    Matrix (Link4D Nc) (Site4D Nc × CellNonTreeIdx) ℝ :=
  Matrix.of fun ℓ i ↦ cellStapledCoeff Nc ℓ.1 ℓ.2 i

/-- Joint fine-free intra-block quadratic action combining the `96 |Nc|` fine plaquette curls with
    the `a`-weighted `192`-path stapled wire constraint against coarse field `B`. -/
def jointIntraBlockQuad (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (B : Link4D Nc → ℝ) : ℝ :=
  (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) +
    a * (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2)

/-- Unique tree-gauge intra-block saddle minimizing `jointIntraBlockQuad Nc a · B`. -/
def schurSaddle (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) (B : Link4D Nc → ℝ) :
    Site4D Nc × CellNonTreeIdx → ℝ :=
  a • (nonTreeHessMat Nc a)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)

/-- Exact closed-form `4|Nc| × 4|Nc|` coarse Schur-complement quadratic form matrix of the
    `stapledBlockKer` pushforward at sharpness `a`. -/
def schurCoarseMat (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    Matrix (Link4D Nc) (Link4D Nc) ℝ :=
  a • (1 : Matrix (Link4D Nc) (Link4D Nc) ℝ) -
    a ^ 2 • (stapledAvgMat Nc * (nonTreeHessMat Nc a)⁻¹ * (stapledAvgMat Nc)ᵀ)

private lemma cellVal_linear_bws {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal φ x ξ ρ = ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellVal (Pi.single i 1) x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (x, ⟨(ξ, ρ), h⟩)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [h]

private lemma cellFwdTrans_linear_bws {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans φ x η σ =
      ∑ i : Site4D Nc × CellNonTreeIdx, φ i * cellFwdTrans (Pi.single i 1) x η σ := by
  have hb : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
      (bif b then cellVal φ x ζ ν else 0) =
        ∑ i : Site4D Nc × CellNonTreeIdx,
          φ i * (bif b then cellVal (Pi.single i 1) x ζ ν else 0) := by
    intro b ζ ν
    cases b <;> simp [cellVal_linear_bws φ x ζ ν]
  unfold cellFwdTrans
  rw [hb, hb, hb, hb]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- `(stapledAvgMat Nc).mulVec φ` equals `cellStapledAvg φ`. -/
theorem stapledAvgMat_mulVec {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (stapledAvgMat Nc).mulVec φ = cellStapledAvg φ := by
  funext ⟨x, μ⟩
  change (∑ i : Site4D Nc × CellNonTreeIdx, cellStapledCoeff Nc x μ i * φ i) =
    cellStapledAvg φ (x, μ)
  unfold cellStapledCoeff cellStapledAvg
  have hp : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      cellStapledPath φ (x, μ) η σ =
        ∑ i : Site4D Nc × CellNonTreeIdx,
          cellStapledPath (Pi.single i 1) (x, μ) η σ * φ i := by
    intro η _ σ
    unfold cellStapledPath
    rw [cellFwdTrans_linear_bws φ x η σ,
      cellFwdTrans_linear_bws φ (shiftSite4D x μ) η σ,
      cellVal_linear_bws φ x η μ,
      cellVal_linear_bws φ x (Function.update η μ true) μ]
    simp only [mul_comm (φ _), add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hp η hη σ]
  have hswap : (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      ∑ i : Site4D Nc × CellNonTreeIdx, cellStapledPath (Pi.single i 1) (x, μ) η σ * φ i) =
      ∑ i : Site4D Nc × CellNonTreeIdx,
        (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          cellStapledPath (Pi.single i 1) (x, μ) η σ) * φ i := by
    calc (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          ∑ i : Site4D Nc × CellNonTreeIdx, cellStapledPath (Pi.single i 1) (x, μ) η σ * φ i)
        = ∑ η ∈ faceOffsets4D μ, ∑ i : Site4D Nc × CellNonTreeIdx,
            ∑ σ : Equiv.Perm (Fin 4), cellStapledPath (Pi.single i 1) (x, μ) η σ * φ i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Site4D Nc × CellNonTreeIdx, ∑ η ∈ faceOffsets4D μ,
            ∑ σ : Equiv.Perm (Fin 4), cellStapledPath (Pi.single i 1) (x, μ) η σ * φ i :=
          Finset.sum_comm
      _ = ∑ i : Site4D Nc × CellNonTreeIdx,
            (∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              cellStapledPath (Pi.single i 1) (x, μ) η σ) * φ i := by
          simp only [Finset.sum_mul]
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_abs_cellVal_single_le_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z : Site4D Nc) (ζ : Fin 4 → Bool) (ρ : Fin 4) :
    (∑ i : Site4D Nc × CellNonTreeIdx, |cellVal (Pi.single i 1) z ζ ρ|) ≤ 1 := by
  unfold cellVal
  by_cases h : isCellTreeLink (ζ, ρ) = false
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (z, ⟨(ζ, ρ), h⟩)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [h]

private lemma cellVal_single_eq_zero_of_site_ne {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {i : Site4D Nc × CellNonTreeIdx} {z : Site4D Nc} (hz : i.1 ≠ z)
    (ζ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (Pi.single i 1) z ζ ρ = 0 := by
  unfold cellVal
  by_cases h : isCellTreeLink (ζ, ρ) = false
  · simp only [h, ↓reduceDIte]
    have hne : (z, (⟨(ζ, ρ), h⟩ : CellNonTreeIdx)) ≠ i := fun heq ↦ hz (congrArg Prod.fst heq).symm
    exact Pi.single_eq_of_ne hne 1
  · simp [h]

/-- Row `ℓ¹` sum `≤ 10` and nearest-cell support (`i.1 = ℓ.1` or `i.1 = shiftSite4D ℓ.1 ℓ.2`) of
    `stapledAvgMat Nc`. -/
theorem stapledAvgMat_row_sum_and_support {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (ℓ : Link4D Nc) :
    (∑ i : Site4D Nc × CellNonTreeIdx, |stapledAvgMat Nc ℓ i|) ≤ 10 ∧
    ∀ i : Site4D Nc × CellNonTreeIdx,
      i.1 ≠ ℓ.1 → i.1 ≠ shiftSite4D ℓ.1 ℓ.2 → stapledAvgMat Nc ℓ i = 0 := by
  refine ⟨?_, fun i h1 h2 ↦ ?_⟩
  · have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (∑ i : Site4D Nc × CellNonTreeIdx, |cellStapledPath (Pi.single i 1) ℓ η σ|) ≤ 10 := by
      intro η _ σ
      have hcond : ∀ (z : Site4D Nc) (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
          (∑ i : Site4D Nc × CellNonTreeIdx,
            |(bif b then cellVal (Pi.single i 1) z ζ ν else 0)|) ≤ 1 := by
        intro z b ζ ν
        cases b
        · simp
        · simpa using sum_abs_cellVal_single_le_one z ζ ν
      have hfwd : ∀ z : Site4D Nc,
          (∑ i : Site4D Nc × CellNonTreeIdx, |cellFwdTrans (Pi.single i 1) z η σ|) ≤ 4 := by
        intro z
        have hpt : ∀ i : Site4D Nc × CellNonTreeIdx,
            |cellFwdTrans (Pi.single i 1) z η σ| ≤
              |(bif η (σ 0) then cellVal (Pi.single i 1) z (fun _ ↦ false) (σ 0) else 0)| +
              |(bif η (σ 1) then cellVal (Pi.single i 1) z (fwdMask1 η σ) (σ 1) else 0)| +
              |(bif η (σ 2) then cellVal (Pi.single i 1) z (fwdMask2 η σ) (σ 2) else 0)| +
              |(bif η (σ 3) then cellVal (Pi.single i 1) z (fwdMask3 η σ) (σ 3) else 0)| := by
          intro i
          unfold cellFwdTrans
          have h1 := abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) z (fun _ ↦ false) (σ 0) else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) z (fwdMask1 η σ) (σ 1) else 0) +
              (bif η (σ 2) then cellVal (Pi.single i 1) z (fwdMask2 η σ) (σ 2) else 0))
            (bif η (σ 3) then cellVal (Pi.single i 1) z (fwdMask3 η σ) (σ 3) else 0)
          have h2 := abs_add_le
            ((bif η (σ 0) then cellVal (Pi.single i 1) z (fun _ ↦ false) (σ 0) else 0) +
              (bif η (σ 1) then cellVal (Pi.single i 1) z (fwdMask1 η σ) (σ 1) else 0))
            (bif η (σ 2) then cellVal (Pi.single i 1) z (fwdMask2 η σ) (σ 2) else 0)
          have h3 := abs_add_le
            (bif η (σ 0) then cellVal (Pi.single i 1) z (fun _ ↦ false) (σ 0) else 0)
            (bif η (σ 1) then cellVal (Pi.single i 1) z (fwdMask1 η σ) (σ 1) else 0)
          linarith
        calc (∑ i, |cellFwdTrans (Pi.single i 1) z η σ|)
            ≤ ∑ i, (|(bif η (σ 0) then cellVal (Pi.single i 1) z (fun _ ↦ false) (σ 0) else 0)| +
                |(bif η (σ 1) then cellVal (Pi.single i 1) z (fwdMask1 η σ) (σ 1) else 0)| +
                |(bif η (σ 2) then cellVal (Pi.single i 1) z (fwdMask2 η σ) (σ 2) else 0)| +
                |(bif η (σ 3) then cellVal (Pi.single i 1) z (fwdMask3 η σ) (σ 3) else 0)|) :=
              Finset.sum_le_sum fun i _ ↦ hpt i
          _ ≤ 4 := by
              simp only [Finset.sum_add_distrib]
              linarith [hcond z (η (σ 0)) (fun _ ↦ false) (σ 0),
                hcond z (η (σ 1)) (fwdMask1 η σ) (σ 1),
                hcond z (η (σ 2)) (fwdMask2 η σ) (σ 2),
                hcond z (η (σ 3)) (fwdMask3 η σ) (σ 3)]
      have hpt_sp : ∀ i : Site4D Nc × CellNonTreeIdx,
          |cellStapledPath (Pi.single i 1) ℓ η σ| ≤
            |cellFwdTrans (Pi.single i 1) ℓ.1 η σ| +
            |cellVal (Pi.single i 1) ℓ.1 η ℓ.2| +
            |cellVal (Pi.single i 1) ℓ.1 (Function.update η ℓ.2 true) ℓ.2| +
            |cellFwdTrans (Pi.single i 1) (shiftSite4D ℓ.1 ℓ.2) η σ| := by
        intro i
        unfold cellStapledPath
        have ha := abs_sub
          (cellFwdTrans (Pi.single i 1) ℓ.1 η σ +
            (cellVal (Pi.single i 1) ℓ.1 η ℓ.2 +
              cellVal (Pi.single i 1) ℓ.1 (Function.update η ℓ.2 true) ℓ.2))
          (cellFwdTrans (Pi.single i 1) (shiftSite4D ℓ.1 ℓ.2) η σ)
        have hb := abs_add_le (cellFwdTrans (Pi.single i 1) ℓ.1 η σ)
          (cellVal (Pi.single i 1) ℓ.1 η ℓ.2 +
            cellVal (Pi.single i 1) ℓ.1 (Function.update η ℓ.2 true) ℓ.2)
        have hc := abs_add_le (cellVal (Pi.single i 1) ℓ.1 η ℓ.2)
          (cellVal (Pi.single i 1) ℓ.1 (Function.update η ℓ.2 true) ℓ.2)
        linarith
      calc (∑ i, |cellStapledPath (Pi.single i 1) ℓ η σ|)
          ≤ ∑ i, (|cellFwdTrans (Pi.single i 1) ℓ.1 η σ| +
              |cellVal (Pi.single i 1) ℓ.1 η ℓ.2| +
              |cellVal (Pi.single i 1) ℓ.1 (Function.update η ℓ.2 true) ℓ.2| +
              |cellFwdTrans (Pi.single i 1) (shiftSite4D ℓ.1 ℓ.2) η σ|) :=
            Finset.sum_le_sum fun i _ ↦ hpt_sp i
        _ ≤ 10 := by
            simp only [Finset.sum_add_distrib]
            linarith [hfwd ℓ.1, hfwd (shiftSite4D ℓ.1 ℓ.2),
              sum_abs_cellVal_single_le_one ℓ.1 η ℓ.2,
              sum_abs_cellVal_single_le_one ℓ.1 (Function.update η ℓ.2 true) ℓ.2]
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hpt_avg : ∀ i : Site4D Nc × CellNonTreeIdx,
        |stapledAvgMat Nc ℓ i| ≤
          (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            |cellStapledPath (Pi.single i 1) ℓ η σ| := by
      intro i
      change |(1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        cellStapledPath (Pi.single i 1) ℓ η σ| ≤ _
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun η _ ↦ Finset.abs_sum_le_sum_abs _ _)
    calc (∑ i, |stapledAvgMat Nc ℓ i|)
        ≤ ∑ i, (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            |cellStapledPath (Pi.single i 1) ℓ η σ| :=
          Finset.sum_le_sum fun i _ ↦ hpt_avg i
      _ = (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ∑ i, |cellStapledPath (Pi.single i 1) ℓ η σ| := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_comm
      _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpath η hη σ
      _ = 10 := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          norm_num
  · change cellStapledAvg (Pi.single i 1) ℓ = 0
    unfold cellStapledAvg
    have hzero_fwd : ∀ (z : Site4D Nc) (hz : i.1 ≠ z) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        cellFwdTrans (Pi.single i 1) z η σ = 0 := by
      intro z hz η σ
      unfold cellFwdTrans
      have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4),
          (bif b then cellVal (Pi.single i 1) z ζ ν else 0) = 0 := by
        intro b ζ ν
        cases b <;> simp [cellVal_single_eq_zero_of_site_ne hz]
      rw [hc, hc, hc, hc]; ring
    have hzero_p : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        cellStapledPath (Pi.single i 1) ℓ η σ = 0 := by
      intro η _ σ
      unfold cellStapledPath
      rw [hzero_fwd ℓ.1 h1, hzero_fwd (shiftSite4D ℓ.1 ℓ.2) h2,
        cellVal_single_eq_zero_of_site_ne h1, cellVal_single_eq_zero_of_site_ne h1]
      ring
    rw [Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun σ _ ↦ hzero_p η hη σ, mul_zero]

private lemma stapledAvgMat_col_sum_le_80 {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (i : Site4D Nc × CellNonTreeIdx) :
    (∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ i|) ≤ 80 := by
  have hentry_le : ∀ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ i| ≤ 10 := fun ℓ ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
      (stapledAvgMat_row_sum_and_support ℓ).1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hμ : ∀ μ : Fin 4, (∑ x : Site4D Nc, |stapledAvgMat Nc (x, μ) i|) ≤ 20 := by
    intro μ
    let S : Finset (Site4D Nc) := {i.1, i.1 - Pi.single μ 1}
    have hvan : ∀ x : Site4D Nc, x ∉ S → |stapledAvgMat Nc (x, μ) i| = 0 := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have h1 : i.1 ≠ x := Ne.symm hx.1
      have h2 : i.1 ≠ shiftSite4D x μ := by
        intro heq
        apply hx.2
        rw [heq, shiftSite4D_eq_add_single_bws]
        abel
      rw [(stapledAvgMat_row_sum_and_support (x, μ)).2 i h1 h2, abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hvan x hx]
    calc (∑ x ∈ S, |stapledAvgMat Nc (x, μ) i|)
        ≤ ∑ _x ∈ S, (10 : ℝ) := Finset.sum_le_sum fun x _ ↦ hentry_le (x, μ)
      _ = (S.card : ℝ) * 10 := by simp [nsmul_eq_mul]
      _ ≤ 2 * 10 := by
          have hc : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          have hcr : (S.card : ℝ) ≤ 2 := by exact_mod_cast hc
          linarith
      _ = 20 := by norm_num
  calc (∑ μ : Fin 4, ∑ x : Site4D Nc, |stapledAvgMat Nc (x, μ) i|)
      ≤ ∑ _μ : Fin 4, (20 : ℝ) := Finset.sum_le_sum fun μ _ ↦ hμ μ
    _ = 80 := by simp; norm_num

private lemma quadFormMat_eq_dot_mulVec_bws {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat Q v = dotProduct v (Q.mulVec v) := by
  unfold quadFormMat
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isHermitian_inv_real {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) :
    H⁻¹.IsHermitian := by
  change (H⁻¹)ᴴ = H⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
  have ht : Hᵀ = H := by
    have h := hH.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [ht]

/-- **BWS1a (`jointIntraBlockQuad_complete_square_and_min`):**
    Exact square completion of `jointIntraBlockQuad Nc a φ B` around `schurSaddle Nc a B`,
    proving symmetry, nonnegativity, `≤ a ‖B‖₂²` upper bound, and unique global minimization
    attaining `quadFormMat (schurCoarseMat Nc a) B`. -/
theorem jointIntraBlockQuad_complete_square_and_min
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a) :
    (schurCoarseMat Nc a).IsHermitian ∧
    (∀ (φ : Site4D Nc × CellNonTreeIdx → ℝ) (B : Link4D Nc → ℝ),
      jointIntraBlockQuad Nc a φ B =
        quadFormMat (nonTreeHessMat Nc a) (φ - schurSaddle Nc a B) +
          quadFormMat (schurCoarseMat Nc a) B) ∧
    (∀ B : Link4D Nc → ℝ,
      0 ≤ quadFormMat (schurCoarseMat Nc a) B ∧
      quadFormMat (schurCoarseMat Nc a) B ≤ a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2) ∧
    (∀ (φ : Site4D Nc × CellNonTreeIdx → ℝ) (B : Link4D Nc → ℝ),
      quadFormMat (schurCoarseMat Nc a) B ≤ jointIntraBlockQuad Nc a φ B ∧
      (jointIntraBlockQuad Nc a φ B = quadFormMat (schurCoarseMat Nc a) B ↔
        φ = schurSaddle Nc a B)) := by
  set H := nonTreeHessMat Nc a
  set C := stapledAvgMat Nc
  have hHh : H.IsHermitian := nonTreeHessMat_isHermitian Nc a
  have hHt : Hᵀ = H := by
    have h := hHh.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hH_unit : IsUnit H.det := by
    simpa [one_smul] using (nonTreeHessMat_inv_exp_decay (Nc := Nc) ha one_pos).1
  have hHinv_h : H⁻¹.IsHermitian := isHermitian_inv_real hHh
  have hHinv_t : (H⁻¹)ᵀ = H⁻¹ := by
    have h := hHinv_h.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hSc_symm : (schurCoarseMat Nc a).IsHermitian := by
    change (schurCoarseMat Nc a)ᴴ = schurCoarseMat Nc a
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold schurCoarseMat
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hHinv_t, Matrix.mul_assoc]
  have hsq : ∀ (φ : Site4D Nc × CellNonTreeIdx → ℝ) (B : Link4D Nc → ℝ),
      jointIntraBlockQuad Nc a φ B =
        quadFormMat H (φ - schurSaddle Nc a B) + quadFormMat (schurCoarseMat Nc a) B := by
    intro φ B
    set α := a • Cᵀ.mulVec B
    set φ₀ := schurSaddle Nc a B
    have hφ₀_eq : φ₀ = H⁻¹.mulVec α := by
      unfold φ₀ schurSaddle α
      rw [Matrix.mulVec_smul]
    have hHφ₀ : H.mulVec φ₀ = α := by
      rw [hφ₀_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_unit, Matrix.one_mulVec]
    have hsym_dot : dotProduct φ₀ (H.mulVec φ) = dotProduct α φ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHt, hHφ₀]
    have hq_sub : quadFormMat H (φ - φ₀) =
        quadFormMat H φ - 2 * dotProduct α φ + dotProduct α φ₀ := by
      rw [quadFormMat_eq_dot_mulVec_bws H (φ - φ₀), Matrix.mulVec_sub, dotProduct_sub,
        sub_dotProduct, sub_dotProduct, hHφ₀, hsym_dot, dotProduct_comm φ α,
        dotProduct_comm φ₀ α, quadFormMat_eq_dot_mulVec_bws H φ]
      ring
    have hα_φ : dotProduct α φ = a * ∑ ℓ : Link4D Nc, B ℓ * cellStapledAvg φ ℓ := by
      unfold α
      rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        stapledAvgMat_mulVec]
      rfl
    have hα_φ₀ : dotProduct α φ₀ =
        a ^ 2 * dotProduct B ((C * H⁻¹ * Cᵀ).mulVec B) := by
      have hinner : dotProduct (Cᵀ.mulVec B) (H⁻¹.mulVec (Cᵀ.mulVec B)) =
          dotProduct B ((C * H⁻¹ * Cᵀ).mulVec B) := by
        calc dotProduct (Cᵀ.mulVec B) (H⁻¹.mulVec (Cᵀ.mulVec B))
            = dotProduct (B ᵥ* C) (H⁻¹.mulVec (Cᵀ.mulVec B)) := by
              rw [Matrix.mulVec_transpose C B]
          _ = dotProduct B (C.mulVec (H⁻¹.mulVec (Cᵀ.mulVec B))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = dotProduct B ((C * H⁻¹ * Cᵀ).mulVec B) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      unfold α φ₀ schurSaddle
      change (a • Cᵀ.mulVec B) ⬝ᵥ (a • H⁻¹.mulVec (Cᵀ.mulVec B)) =
        a ^ 2 * dotProduct B ((C * H⁻¹ * Cᵀ).mulVec B)
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hinner]
      ring
    have hq_sc : quadFormMat (schurCoarseMat Nc a) B =
        a * (∑ ℓ : Link4D Nc, (B ℓ) ^ 2) - a ^ 2 * dotProduct B ((C * H⁻¹ * Cᵀ).mulVec B) := by
      rw [quadFormMat_eq_dot_mulVec_bws]
      unfold schurCoarseMat
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      congr 1
      congr 1
      unfold dotProduct
      exact Finset.sum_congr rfl fun ℓ _ ↦ (sq (B ℓ)).symm
    have hj_exp : jointIntraBlockQuad Nc a φ B =
        quadFormMat H φ - 2 * (a * ∑ ℓ : Link4D Nc, B ℓ * cellStapledAvg φ ℓ) +
          a * (∑ ℓ : Link4D Nc, (B ℓ) ^ 2) := by
      unfold jointIntraBlockQuad
      rw [quadFormMat_nonTreeHessMat_eq a φ]
      have hsum_prod : (∑ x : Site4D Nc, ∑ μ : Fin 4, (cellStapledAvg φ (x, μ)) ^ 2) =
          ∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2 :=
        (Fintype.sum_prod_type fun ℓ : Link4D Nc ↦ (cellStapledAvg φ ℓ) ^ 2).symm
      rw [hsum_prod]
      have hbin : (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2) =
          (∑ ℓ : Link4D Nc, (B ℓ) ^ 2) - 2 * (∑ ℓ : Link4D Nc, B ℓ * cellStapledAvg φ ℓ) +
            (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2) := by
        have hp : ∀ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2 =
            (B ℓ) ^ 2 - 2 * (B ℓ * cellStapledAvg φ ℓ) + (cellStapledAvg φ ℓ) ^ 2 :=
          fun _ ↦ by ring
        simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hbin]
      ring
    rw [hj_exp, hq_sub, hα_φ, hα_φ₀, hq_sc]
    ring
  have hH_nn : ∀ ψ : Site4D Nc × CellNonTreeIdx → ℝ, 0 ≤ quadFormMat H ψ := fun ψ ↦ by
    have h1 := (nonTreeHessMat_spectral_bounds (Nc := Nc) ha ψ).1
    have h2 : 0 ≤ nonTreeCoercivityConst a * ∑ i, (ψ i) ^ 2 :=
      mul_nonneg (nonTreeCoercivityConst_pos ha).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hB_bds : ∀ B : Link4D Nc → ℝ,
      0 ≤ quadFormMat (schurCoarseMat Nc a) B ∧
      quadFormMat (schurCoarseMat Nc a) B ≤ a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
    intro B
    refine ⟨?_, ?_⟩
    · have h0 := hsq (schurSaddle Nc a B) B
      have hq0 : quadFormMat H (schurSaddle Nc a B - schurSaddle Nc a B) = 0 := by
        rw [sub_self]; unfold quadFormMat; simp
      have hj_nn : 0 ≤ jointIntraBlockQuad Nc a (schurSaddle Nc a B) B := by
        unfold jointIntraBlockQuad
        exact add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith
    · have h0 := hsq 0 B
      have hj0 : jointIntraBlockQuad Nc a 0 B = a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
        unfold jointIntraBlockQuad cellPlaqCurl cellStapledAvg cellStapledPath cellFwdTrans cellVal
        simp
      linarith [hH_nn (0 - schurSaddle Nc a B)]
  refine ⟨hSc_symm, hsq, hB_bds, fun φ B ↦ ⟨?_, ?_⟩⟩
  · linarith [hsq φ B, hH_nn (φ - schurSaddle Nc a B)]
  · constructor
    · intro heq
      have hq0 : quadFormMat H (φ - schurSaddle Nc a B) = 0 := by linarith [hsq φ B]
      have hco := (nonTreeHessMat_spectral_bounds (Nc := Nc) ha (φ - schurSaddle Nc a B)).1
      have hc_pos := nonTreeCoercivityConst_pos ha
      have hsum0 : (∑ i : Site4D Nc × CellNonTreeIdx, ((φ - schurSaddle Nc a B) i) ^ 2) = 0 :=
        le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      funext i
      have hi0 : ((φ - schurSaddle Nc a B) i) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum0.le)
          (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    · rintro rfl
      rw [hsq, sub_self]
      unfold quadFormMat
      simp

private lemma sum_zmod_exp_torusTimeDist_le {n : ℕ} [NeZero n] (u : ZMod n) {c : ℝ} (hc : 0 < c) :
    (∑ z : ZMod n, Real.exp (-c * (torusTimeDist n u.val z.val : ℝ))) ≤
      2 / (1 - Real.exp (-c)) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let dFun : ZMod n → Fin n := fun z ↦
    ⟨torusTimeDist n u.val z.val, by
      have hu := ZMod.val_lt u; have hz := ZMod.val_lt z
      unfold torusTimeDist Nat.dist; omega⟩
  have hfib : ∀ k : Fin n,
      (Finset.univ.filter fun z : ZMod n ↦ dFun z = k).card ≤ 2 := by
    intro k
    let pair : Finset (ZMod n) := {u + (k.val : ZMod n), u - (k.val : ZMod n)}
    have hsub : (Finset.univ.filter fun z : ZMod n ↦ dFun z = k) ⊆ pair := by
      intro z hz
      have hdk : torusTimeDist n u.val z.val = k.val := congrArg Fin.val (Finset.mem_filter.mp hz).2
      have hu_lt := ZMod.val_lt u
      have hz_lt := ZMod.val_lt z
      unfold torusTimeDist Nat.dist at hdk
      simp only [pair, Finset.mem_insert, Finset.mem_singleton]
      by_cases hle : ((u.val - z.val) + (z.val - u.val)) ≤ n - ((u.val - z.val) + (z.val - u.val))
      · have hdist : (u.val - z.val) + (z.val - u.val) = k.val := by omega
        by_cases huz : u.val ≤ z.val
        · left
          have hv : z.val = u.val + k.val := by omega
          have hc' := congrArg (fun m : ℕ ↦ (m : ZMod n)) hv
          simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hc'
        · right
          have hv : u.val = z.val + k.val := by omega
          have hc' := congrArg (fun m : ℕ ↦ (m : ZMod n)) hv
          simp only [Nat.cast_add, ZMod.natCast_zmod_val] at hc'
          linear_combination -hc'
      · have hdist : n - ((u.val - z.val) + (z.val - u.val)) = k.val := by omega
        by_cases huz : u.val ≤ z.val
        · right
          have hv : z.val + k.val = u.val + n := by omega
          have hc' := congrArg (fun m : ℕ ↦ (m : ZMod n)) hv
          simp only [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero] at hc'
          linear_combination hc'
        · left
          have hv : u.val + k.val = z.val + n := by omega
          have hc' := congrArg (fun m : ℕ ↦ (m : ZMod n)) hv
          simp only [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero] at hc'
          linear_combination -hc'
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  rw [← Finset.sum_fiberwise Finset.univ dFun
    (fun z : ZMod n ↦ Real.exp (-c * (torusTimeDist n u.val z.val : ℝ)))]
  have hterm : ∀ k : Fin n,
      (∑ z ∈ Finset.univ.filter (fun z ↦ dFun z = k),
        Real.exp (-c * (torusTimeDist n u.val z.val : ℝ))) ≤ 2 * (Real.exp (-c)) ^ k.val := by
    intro k
    have hconst : ∀ z ∈ Finset.univ.filter (fun z ↦ dFun z = k),
        Real.exp (-c * (torusTimeDist n u.val z.val : ℝ)) = (Real.exp (-c)) ^ k.val := by
      intro z hz
      have hdk : torusTimeDist n u.val z.val = k.val := congrArg Fin.val (Finset.mem_filter.mp hz).2
      rw [hdk, ← Real.exp_nat_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcr : ((Finset.univ.filter fun z ↦ dFun z = k).card : ℝ) ≤ 2 := by exact_mod_cast hfib k
    exact mul_le_mul_of_nonneg_right hcr (pow_nonneg (Real.exp_pos _).le _)
  have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun m : ℕ ↦ (Real.exp (-c)) ^ m) ((1 - Real.exp (-c))⁻¹) :=
    hasSum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt
  have hfin_le : (∑ k : Fin n, (Real.exp (-c)) ^ k.val) ≤ (1 - Real.exp (-c))⁻¹ := by
    have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
    rw [← Finset.sum_image (f := fun m : ℕ ↦ (Real.exp (-c)) ^ m) (fun _ _ _ _ h ↦ hinj h)]
    exact sum_le_hasSum _ (fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _) hgeom
  calc (∑ k : Fin n, ∑ z ∈ Finset.univ.filter (fun z ↦ dFun z = k),
        Real.exp (-c * (torusTimeDist n u.val z.val : ℝ)))
      ≤ ∑ k : Fin n, 2 * (Real.exp (-c)) ^ k.val := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ∑ k : Fin n, (Real.exp (-c)) ^ k.val := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 - Real.exp (-c))⁻¹ := mul_le_mul_of_nonneg_left hfin_le (by norm_num)
    _ = 2 / (1 - Real.exp (-c)) := div_eq_mul_inv _ _

private def site4DTupleEquiv (Nc : Fin 4 → ℕ) :
    Site4D Nc ≃ ZMod (Nc 0) × ZMod (Nc 1) × ZMod (Nc 2) × ZMod (Nc 3) where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun q μ :=
    match μ with
    | 0 => q.1
    | 1 => q.2.1
    | 2 => q.2.2.1
    | 3 => q.2.2.2
  left_inv x := by funext μ; fin_cases μ <;> rfl
  right_inv q := by rcases q with ⟨q0, q1, q2, q3⟩; rfl

/-- `Nc`-uniform exponential sum bound on `Site4D Nc` under `torusPairDist4D`. -/
theorem sum_site4D_exp_torusPairDist4D_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x₀ : Site4D Nc) {γ : ℝ} (hγ : 0 < γ) :
    (∑ y : Site4D Nc, Real.exp (-γ * (torusPairDist4D x₀ y : ℝ))) ≤
      (2 / (1 - Real.exp (-(γ / 4)))) ^ 4 := by
  let f : (μ : Fin 4) → ZMod (Nc μ) → ℝ :=
    fun μ z ↦ Real.exp (-(γ / 4) * (torusTimeDist (Nc μ) (x₀ μ).val z.val : ℝ))
  have hpt : ∀ y : Site4D Nc,
      Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)) ≤
        f 0 (y 0) * f 1 (y 1) * f 2 (y 2) * f 3 (y 3) := by
    intro y
    have hprod : f 0 (y 0) * f 1 (y 1) * f 2 (y 2) * f 3 (y 3) =
        Real.exp (-(γ / 4) * ((torusTimeDist (Nc 0) (x₀ 0).val (y 0).val : ℝ) +
          (torusTimeDist (Nc 1) (x₀ 1).val (y 1).val : ℝ) +
          (torusTimeDist (Nc 2) (x₀ 2).val (y 2).val : ℝ) +
          (torusTimeDist (Nc 3) (x₀ 3).val (y 3).val : ℝ))) := by
      dsimp only [f]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hprod]
    refine Real.exp_le_exp.mpr ?_
    have hμ_le : ∀ μ : Fin 4,
        (torusTimeDist (Nc μ) (x₀ μ).val (y μ).val : ℝ) ≤ (torusPairDist4D x₀ y : ℝ) :=
      fun μ ↦ Nat.cast_le.mpr
        (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (x₀ ρ).val (y ρ).val)
          (Finset.mem_univ μ))
    have h0 := hμ_le 0; have h1 := hμ_le 1; have h2 := hμ_le 2; have h3 := hμ_le 3
    nlinarith
  have hfact : (∑ y : Site4D Nc, f 0 (y 0) * f 1 (y 1) * f 2 (y 2) * f 3 (y 3)) =
      (∑ z0, f 0 z0) * (∑ z1, f 1 z1) * (∑ z2, f 2 z2) * (∑ z3, f 3 z3) := by
    rw [← Equiv.sum_comp (site4DTupleEquiv Nc).symm
      (fun y : Site4D Nc ↦ f 0 (y 0) * f 1 (y 1) * f 2 (y 2) * f 3 (y 3))]
    have htuple : ∀ q : ZMod (Nc 0) × ZMod (Nc 1) × ZMod (Nc 2) × ZMod (Nc 3),
        (let y := (site4DTupleEquiv Nc).symm q;
          f 0 (y 0) * f 1 (y 1) * f 2 (y 2) * f 3 (y 3)) =
          f 0 q.1 * (f 1 q.2.1 * (f 2 q.2.2.1 * f 3 q.2.2.2)) :=
      fun _ ↦ by dsimp [site4DTupleEquiv]; ring
    simp_rw [htuple]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  set B := 2 / (1 - Real.exp (-(γ / 4)))
  have hγ4 : 0 < γ / 4 := by linarith
  have hs0 : ∑ z0, f 0 z0 ≤ B := sum_zmod_exp_torusTimeDist_le (x₀ 0) hγ4
  have hs1 : ∑ z1, f 1 z1 ≤ B := sum_zmod_exp_torusTimeDist_le (x₀ 1) hγ4
  have hs2 : ∑ z2, f 2 z2 ≤ B := sum_zmod_exp_torusTimeDist_le (x₀ 2) hγ4
  have hs3 : ∑ z3, f 3 z3 ≤ B := sum_zmod_exp_torusTimeDist_le (x₀ 3) hγ4
  have hnn : ∀ μ : Fin 4, 0 ≤ ∑ z, f μ z :=
    fun μ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hB_nn : 0 ≤ B := (hnn 0).trans hs0
  have hm01 : (∑ z0, f 0 z0) * (∑ z1, f 1 z1) ≤ B * B :=
    mul_le_mul hs0 hs1 (hnn 1) hB_nn
  have hm23 : (∑ z2, f 2 z2) * (∑ z3, f 3 z3) ≤ B * B :=
    mul_le_mul hs2 hs3 (hnn 3) hB_nn
  calc (∑ y : Site4D Nc, Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)))
      ≤ ∑ y : Site4D Nc, f 0 (y 0) * f 1 (y 1) * f 2 (y 2) * f 3 (y 3) :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = ((∑ z0, f 0 z0) * (∑ z1, f 1 z1)) * ((∑ z2, f 2 z2) * (∑ z3, f 3 z3)) := by
        rw [hfact]; ring
    _ ≤ (B * B) * (B * B) :=
        mul_le_mul hm01 hm23 (mul_nonneg (hnn 2) (hnn 3)) (mul_nonneg hB_nn hB_nn)
    _ = B ^ 4 := by ring

private lemma cellInfDist_eq_torusPairDist_bws {Nc : Fin 4 → ℕ}
    (i j : Site4D Nc × CellNonTreeIdx) :
    cellInfDist Nc i j = (torusPairDist4D i.1 j.1 : ℝ) := by
  unfold cellInfDist torusPairDist4D cyclicCoordDist torusTimeDist
  rfl

/-- Explicit `Nc`-independent `ℓ^∞` operator amplification bound on `schurSaddle Nc a`. -/
def schurSaddleSupConst (a : ℝ) : ℝ :=
  (7840 * a / nonTreeCoercivityConst a) *
    (2 / (1 - Real.exp (-(nonTreeCTRate a / 4)))) ^ 4

/-- `Nc`-uniform `ℓ^∞` saddle bound: `|B ℓ| ≤ r_c` implies
    `|schurSaddle Nc a B i| ≤ schurSaddleSupConst a * r_c`. -/
theorem schurSaddle_sup_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a r_c : ℝ}
    (ha : 0 < a) (hrc : 0 ≤ r_c) {B : Link4D Nc → ℝ} (hB : ∀ ℓ : Link4D Nc, |B ℓ| ≤ r_c)
    (i : Site4D Nc × CellNonTreeIdx) :
    |schurSaddle Nc a B i| ≤ schurSaddleSupConst a * r_c := by
  have hcol : ∀ j : Site4D Nc × CellNonTreeIdx,
      |((stapledAvgMat Nc)ᵀ.mulVec B) j| ≤ 80 * r_c := by
    intro j
    change |∑ ℓ : Link4D Nc, stapledAvgMat Nc ℓ j * B ℓ| ≤ 80 * r_c
    calc |∑ ℓ : Link4D Nc, stapledAvgMat Nc ℓ j * B ℓ|
        ≤ ∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| * |B ℓ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| * r_c :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hB ℓ) (abs_nonneg _)
      _ = (∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j|) * r_c := (Finset.sum_mul _ _ _).symm
      _ ≤ 80 * r_c := mul_le_mul_of_nonneg_right (stapledAvgMat_col_sum_le_80 j) hrc
  have hinv : ∀ j : Site4D Nc × CellNonTreeIdx,
      |(nonTreeHessMat Nc a)⁻¹ i j| ≤
        (2 / nonTreeCoercivityConst a) *
          Real.exp (-nonTreeCTRate a * (torusPairDist4D i.1 j.1 : ℝ)) := by
    intro j
    have h1 := (nonTreeHessMat_inv_exp_decay (Nc := Nc) ha one_pos).2 i j
    rw [cellInfDist_eq_torusPairDist_bws] at h1
    simpa [one_smul, one_mul] using h1
  have hrow_inv : (∑ j : Site4D Nc × CellNonTreeIdx, |(nonTreeHessMat Nc a)⁻¹ i j|) ≤
      (98 / nonTreeCoercivityConst a) *
        (2 / (1 - Real.exp (-(nonTreeCTRate a / 4)))) ^ 4 := by
    calc (∑ j : Site4D Nc × CellNonTreeIdx, |(nonTreeHessMat Nc a)⁻¹ i j|)
        ≤ ∑ j : Site4D Nc × CellNonTreeIdx,
            (2 / nonTreeCoercivityConst a) *
              Real.exp (-nonTreeCTRate a * (torusPairDist4D i.1 j.1 : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hinv j
      _ = (2 / nonTreeCoercivityConst a) *
            ∑ y : Site4D Nc, ∑ _c : CellNonTreeIdx,
              Real.exp (-nonTreeCTRate a * (torusPairDist4D i.1 y : ℝ)) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
      _ = (98 / nonTreeCoercivityConst a) *
            ∑ y : Site4D Nc, Real.exp (-nonTreeCTRate a * (torusPairDist4D i.1 y : ℝ)) := by
          have hc49 : Fintype.card CellNonTreeIdx = 49 := card_cellNonTreeIdx.1
          simp only [Finset.sum_const, Finset.card_univ, hc49, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (98 / nonTreeCoercivityConst a) *
            (2 / (1 - Real.exp (-(nonTreeCTRate a / 4)))) ^ 4 := by
          have hc_pos := nonTreeCoercivityConst_pos ha
          exact mul_le_mul_of_nonneg_left
            (sum_site4D_exp_torusPairDist4D_le i.1 (nonTreeCTRate_pos ha))
            (by positivity)
  unfold schurSaddle
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  have hmv : |((nonTreeHessMat Nc a)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)) i| ≤
      (∑ j : Site4D Nc × CellNonTreeIdx, |(nonTreeHessMat Nc a)⁻¹ i j|) * (80 * r_c) := by
    change |∑ j, (nonTreeHessMat Nc a)⁻¹ i j * ((stapledAvgMat Nc)ᵀ.mulVec B) j| ≤ _
    calc |∑ j, (nonTreeHessMat Nc a)⁻¹ i j * ((stapledAvgMat Nc)ᵀ.mulVec B) j|
        ≤ ∑ j, |(nonTreeHessMat Nc a)⁻¹ i j| * |((stapledAvgMat Nc)ᵀ.mulVec B) j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ j, |(nonTreeHessMat Nc a)⁻¹ i j| * (80 * r_c) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
      _ = (∑ j, |(nonTreeHessMat Nc a)⁻¹ i j|) * (80 * r_c) := (Finset.sum_mul _ _ _).symm
  calc a * |((nonTreeHessMat Nc a)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)) i|
      ≤ a * ((∑ j, |(nonTreeHessMat Nc a)⁻¹ i j|) * (80 * r_c)) :=
        mul_le_mul_of_nonneg_left hmv ha.le
    _ ≤ a * (((98 / nonTreeCoercivityConst a) *
          (2 / (1 - Real.exp (-(nonTreeCTRate a / 4)))) ^ 4) * (80 * r_c)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrow_inv (by positivity)) ha.le
    _ = schurSaddleSupConst a * r_c := by
        unfold schurSaddleSupConst; ring

/-- **BWS1b (`schurCoarseMat_gaussian_integral_pushforward`):**
    Exact multi-dimensional Gaussian pushforward of `exp(-(β/2) jointIntraBlockQuad Nc a φ B)`
    yielding `multidimGaussZ (β • nonTreeHessMat Nc a)` times
    `exp(-(β/2) quadFormMat (schurCoarseMat Nc a) B)`,
    paired with two-sided `SmallCube` truncated Gaussian ratio bounds. -/
theorem schurCoarseMat_gaussian_integral_pushforward
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (B : Link4D Nc → ℝ) :
    0 < multidimGaussZ (β • nonTreeHessMat Nc a) ∧
    (∫ φ : Site4D Nc × CellNonTreeIdx → ℝ,
        Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) =
      multidimGaussZ (β • nonTreeHessMat Nc a) *
        Real.exp (-(β / 2) * quadFormMat (schurCoarseMat Nc a) B) ∧
    (∀ {r_c r_shift r_f : ℝ}, 0 ≤ r_c → 0 < r_shift →
      (∀ ℓ : Link4D Nc, |B ℓ| ≤ r_c) →
      schurSaddleSupConst a * r_c + r_shift ≤ r_f →
      (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (β * nonTreeCoercivityConst a) * r_shift ^ 2)) *
        (multidimGaussZ (β • nonTreeHessMat Nc a) *
          Real.exp (-(β / 2) * quadFormMat (schurCoarseMat Nc a) B)) ≤
        (∫ φ in SmallCube (Site4D Nc × CellNonTreeIdx) r_f,
          Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) ∧
      (∫ φ in SmallCube (Site4D Nc × CellNonTreeIdx) r_f,
          Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) ≤
        multidimGaussZ (β • nonTreeHessMat Nc a) *
          Real.exp (-(β / 2) * quadFormMat (schurCoarseMat Nc a) B)) := by
  set Q := β • nonTreeHessMat Nc a
  have hc_pos : 0 < β * nonTreeCoercivityConst a := mul_pos hβ (nonTreeCoercivityConst_pos ha)
  have hQh : Q.IsHermitian := by
    change (β • nonTreeHessMat Nc a)ᴴ = β • nonTreeHessMat Nc a
    rw [Matrix.conjTranspose_smul, (nonTreeHessMat_isHermitian Nc a).eq, star_trivial]
  have hq_smul : ∀ ψ : Site4D Nc × CellNonTreeIdx → ℝ,
      quadFormMat Q ψ = β * quadFormMat (nonTreeHessMat Nc a) ψ := by
    intro ψ
    unfold quadFormMat Q
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcoerc : ∀ ψ : Site4D Nc × CellNonTreeIdx → ℝ,
      (β * nonTreeCoercivityConst a) * (∑ i, (ψ i) ^ 2) ≤ quadFormMat Q ψ := by
    intro ψ
    rw [hq_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha ψ).1 hβ.le
  obtain ⟨hdet_pos, hint_Q, hZ_det⟩ := gaussian_multidim_integral_eq_det Q hQh hc_pos hcoerc
  have hZ_pos : 0 < multidimGaussZ Q := by
    rw [hZ_det]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdet_pos)
  obtain ⟨_, hsq, _, _⟩ := jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha
  set φ₀ := schurSaddle Nc a B
  set E_sc := Real.exp (-(β / 2) * quadFormMat (schurCoarseMat Nc a) B)
  have hpt : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B) =
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (φ - φ₀)) * E_sc := by
    intro φ
    rw [hsq φ B, mul_add, Real.exp_add]
    congr 1; congr 1
    rw [hq_smul]
    ring
  have hfull : (∫ φ : Site4D Nc × CellNonTreeIdx → ℝ,
        Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) =
      multidimGaussZ Q * E_sc := by
    simp_rw [hpt, integral_mul_const]
    congr 1
    exact MeasureTheory.integral_sub_right_eq_self
      (fun ψ : Site4D Nc × CellNonTreeIdx → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q ψ)) φ₀
  refine ⟨hZ_pos, hfull, fun {r_c r_shift r_f} hrc hr_sh hB hr_f ↦ ?_⟩
  have hint_full : Integrable (fun φ : Site4D Nc × CellNonTreeIdx → ℝ ↦
      Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) := by
    simp_rw [hpt]
    exact (hint_Q.comp_sub_right φ₀).mul_const E_sc
  have hub : (∫ φ in SmallCube (Site4D Nc × CellNonTreeIdx) r_f,
      Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) ≤ multidimGaussZ Q * E_sc := by
    rw [← hfull]
    exact setIntegral_le_integral hint_full (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  refine ⟨?_, hub⟩
  obtain ⟨hrat_lo, _⟩ := gaussian_multidim_smallCube_ratio_ge Q hQh hc_pos hr_sh hcoerc
  have hsub_cube : (fun ψ ↦ ψ + φ₀) '' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift ⊆
      SmallCube (Site4D Nc × CellNonTreeIdx) r_f := by
    rintro _ ⟨ψ, hψ, rfl⟩ i
    have hsad := schurSaddle_sup_le ha hrc hB i
    have hψi : |ψ i| ≤ r_shift := hψ i
    calc |(ψ + φ₀) i| = |ψ i + φ₀ i| := rfl
      _ ≤ |ψ i| + |φ₀ i| := abs_add_le _ _
      _ ≤ r_f := by linarith
  have hpre : (fun ψ ↦ ψ + φ₀) '' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift =
      (fun φ ↦ φ - φ₀) ⁻¹' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift := by
    ext φ; simp [← sub_eq_add_neg]
  have hmc : MeasurableSet (SmallCube (Site4D Nc × CellNonTreeIdx) r_shift) := by
    have hc_eq : SmallCube (Site4D Nc × CellNonTreeIdx) r_shift =
        ⋂ i : Site4D Nc × CellNonTreeIdx, {v | |v i| ≤ r_shift} := by
      ext v; simp [SmallCube]
    rw [hc_eq]
    exact MeasurableSet.iInter fun i ↦
      isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
        |>.measurableSet
  have hmeas_pre : MeasurableSet
      ((fun φ ↦ φ - φ₀) ⁻¹' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift) :=
    hmc.preimage (continuous_id.sub continuous_const).measurable
  have hsh_eq : (∫ φ in (fun ψ ↦ ψ + φ₀) '' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift,
      Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) =
      (∫ ψ in SmallCube (Site4D Nc × CellNonTreeIdx) r_shift,
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q ψ)) * E_sc := by
    rw [hpre, ← integral_indicator hmeas_pre]
    have hind : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
        ((fun φ' ↦ φ' - φ₀) ⁻¹' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift).indicator
          (fun φ' ↦ Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ' B)) φ =
        (SmallCube (Site4D Nc × CellNonTreeIdx) r_shift).indicator
          (fun ψ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q ψ)) (φ - φ₀) * E_sc := by
      intro φ
      have hmem_pre :
          φ ∈ (fun φ' ↦ φ' - φ₀) ⁻¹' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift ↔
            φ - φ₀ ∈ SmallCube (Site4D Nc × CellNonTreeIdx) r_shift := Iff.rfl
      by_cases hmem : φ - φ₀ ∈ SmallCube (Site4D Nc × CellNonTreeIdx) r_shift
      · rw [Set.indicator_of_mem (hmem_pre.mpr hmem), Set.indicator_of_mem hmem, hpt φ]
      · rw [Set.indicator_of_notMem (mt hmem_pre.mp hmem), Set.indicator_of_notMem hmem, zero_mul]
    simp_rw [hind, integral_mul_const]
    congr 1
    rw [MeasureTheory.integral_sub_right_eq_self
      (fun ψ ↦ (SmallCube (Site4D Nc × CellNonTreeIdx) r_shift).indicator
        (fun ψ' ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q ψ')) ψ) φ₀]
    exact integral_indicator hmc
  have hmono : (∫ φ in (fun ψ ↦ ψ + φ₀) '' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift,
      Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B)) ≤
      ∫ φ in SmallCube (Site4D Nc × CellNonTreeIdx) r_f,
        Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B) :=
    setIntegral_mono_set hint_full.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hsub_cube.eventuallyLE
  have hcard_prod : (2 * (Fintype.card (Site4D Nc × CellNonTreeIdx) : ℝ)) =
      98 * (Fintype.card (Site4D Nc) : ℝ) := by
    rw [Fintype.card_prod, card_cellNonTreeIdx.1, Nat.cast_mul]
    norm_num; ring
  rw [hcard_prod] at hrat_lo
  calc (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (β * nonTreeCoercivityConst a) * r_shift ^ 2)) *
        (multidimGaussZ Q * E_sc)
      = ((1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (β * nonTreeCoercivityConst a) * r_shift ^ 2)) *
          multidimGaussZ Q) * E_sc := by ring
    _ ≤ (∫ ψ in SmallCube (Site4D Nc × CellNonTreeIdx) r_shift,
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q ψ)) * E_sc :=
        mul_le_mul_of_nonneg_right hrat_lo (Real.exp_pos _).le
    _ = ∫ φ in (fun ψ ↦ ψ + φ₀) '' SmallCube (Site4D Nc × CellNonTreeIdx) r_shift,
          Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B) := hsh_eq.symm
    _ ≤ ∫ φ in SmallCube (Site4D Nc × CellNonTreeIdx) r_f,
          Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ B) := hmono

private lemma torusPairDist4D_shift_le_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) (μ : Fin 4) :
    torusPairDist4D x (shiftSite4D x μ) ≤ 1 := by
  unfold torusPairDist4D
  refine Finset.sup_le fun ρ _ ↦ ?_
  by_cases hρ : ρ = μ
  · subst hρ
    simp only [shiftSite4D, Function.update_self]
    have hn : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
    have hx_lt : (x ρ).val < Nc ρ := ZMod.val_lt (x ρ)
    rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
    · have hv0 : (x ρ).val = 0 := by omega
      have hv1 : (x ρ + 1).val = 0 := by have := ZMod.val_lt (x ρ + 1); omega
      rw [hv0, hv1]; unfold torusTimeDist Nat.dist; omega
    · have : Fact (1 < Nc ρ) := ⟨by omega⟩
      by_cases hlast : (x ρ).val + 1 = Nc ρ
      · have hval : (x ρ + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one, hlast, Nat.mod_self]
        rw [hval]; unfold torusTimeDist Nat.dist; omega
      · have hval : (x ρ + 1).val = (x ρ).val + 1 := by
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
        rw [hval]; unfold torusTimeDist Nat.dist; omega
  · simp only [shiftSite4D, Function.update_of_ne hρ]
    unfold torusTimeDist
    rw [Nat.dist_self]
    omega

private lemma entry_sub_smul_one_mul3 {I J : Type*} [Fintype J] [DecidableEq I]
    (a : ℝ) (C : Matrix I J ℝ) (M : Matrix J J ℝ) {ℓ₁ ℓ₂ : I} (hne : ℓ₁ ≠ ℓ₂) :
    (a • (1 : Matrix I I ℝ) - a ^ 2 • (C * M * Cᵀ)) ℓ₁ ℓ₂ =
      -(a ^ 2 * ∑ i : J, ∑ j : J, C ℓ₁ i * M i j * C ℓ₂ j) := by
  have h1_zero : (1 : Matrix I I ℝ) ℓ₁ ℓ₂ = 0 := Matrix.one_apply_ne hne
  simp only [Matrix.sub_apply, Matrix.smul_apply, h1_zero, smul_eq_mul, mul_zero, zero_sub,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  congr 2
  rw [Finset.sum_comm]

/-- **BWS1c (`schurCoarseMat_offDiag_exp_decay`):**
    `Nc`-independent Combes-Thomas exponential off-diagonal decay of `schurCoarseMat Nc a` across
    all distinct coarse links `ℓ₁ ≠ ℓ₂` (`0 < a`). -/
theorem schurCoarseMat_offDiag_exp_decay
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a)
    {ℓ₁ ℓ₂ : Link4D Nc} (hne : ℓ₁ ≠ ℓ₂) :
    |schurCoarseMat Nc a ℓ₁ ℓ₂| ≤
      (200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
        Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ)) := by
  have hne_c : Nonempty CellNonTreeIdx :=
    Fintype.card_pos_iff.mp (by rw [card_cellNonTreeIdx.1]; norm_num)
  let c₀ : CellNonTreeIdx := Classical.choice hne_c
  obtain ⟨hd_self, hd_symm, hd_tri⟩ := cellInfDist_pseudometric (Nc := Nc)
  have hγ_pos := nonTreeCTRate_pos ha
  have hc_pos := nonTreeCoercivityConst_pos ha
  have hentry : schurCoarseMat Nc a ℓ₁ ℓ₂ =
      -(a ^ 2 * ∑ i : Site4D Nc × CellNonTreeIdx, ∑ j : Site4D Nc × CellNonTreeIdx,
        stapledAvgMat Nc ℓ₁ i * (nonTreeHessMat Nc a)⁻¹ i j * stapledAvgMat Nc ℓ₂ j) :=
    entry_sub_smul_one_mul3 a (stapledAvgMat Nc) (nonTreeHessMat Nc a)⁻¹ hne
  rw [hentry, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg a)]
  have hterm : ∀ (i j : Site4D Nc × CellNonTreeIdx),
      |stapledAvgMat Nc ℓ₁ i * (nonTreeHessMat Nc a)⁻¹ i j * stapledAvgMat Nc ℓ₂ j| ≤
        |stapledAvgMat Nc ℓ₁ i| * |stapledAvgMat Nc ℓ₂ j| *
          ((2 / nonTreeCoercivityConst a) * Real.exp (2 * nonTreeCTRate a) *
            Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ))) := by
    intro i j
    by_cases hi0 : stapledAvgMat Nc ℓ₁ i = 0
    · simp [hi0]
    · by_cases hj0 : stapledAvgMat Nc ℓ₂ j = 0
      · simp [hj0]
      · have hi_supp : i.1 = ℓ₁.1 ∨ i.1 = shiftSite4D ℓ₁.1 ℓ₁.2 := by
          by_contra hnot
          push Not at hnot
          exact hi0 ((stapledAvgMat_row_sum_and_support ℓ₁).2 i hnot.1 hnot.2)
        have hj_supp : j.1 = ℓ₂.1 ∨ j.1 = shiftSite4D ℓ₂.1 ℓ₂.2 := by
          by_contra hnot
          push Not at hnot
          exact hj0 ((stapledAvgMat_row_sum_and_support ℓ₂).2 j hnot.1 hnot.2)
        have hdi : cellInfDist Nc (ℓ₁.1, c₀) i ≤ 1 := by
          rw [cellInfDist_eq_torusPairDist_bws]
          rcases hi_supp with h | h
          · rw [h, ← cellInfDist_eq_torusPairDist_bws (ℓ₁.1, c₀) (ℓ₁.1, c₀)]
            exact (hd_self (ℓ₁.1, c₀)).le.trans zero_le_one
          · rw [h]; exact_mod_cast torusPairDist4D_shift_le_one ℓ₁.1 ℓ₁.2
        have hdj : cellInfDist Nc j (ℓ₂.1, c₀) ≤ 1 := by
          rw [hd_symm, cellInfDist_eq_torusPairDist_bws]
          rcases hj_supp with h | h
          · rw [h, ← cellInfDist_eq_torusPairDist_bws (ℓ₂.1, c₀) (ℓ₂.1, c₀)]
            exact (hd_self (ℓ₂.1, c₀)).le.trans zero_le_one
          · rw [h]; exact_mod_cast torusPairDist4D_shift_le_one ℓ₂.1 ℓ₂.2
        have hdist_tri : (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ) ≤ cellInfDist Nc i j + 2 := by
          have ht1 := hd_tri (ℓ₁.1, c₀) i (ℓ₂.1, c₀)
          have ht2 := hd_tri i j (ℓ₂.1, c₀)
          have heq := cellInfDist_eq_torusPairDist_bws (Nc := Nc) (ℓ₁.1, c₀) (ℓ₂.1, c₀)
          linarith
        have hexp_le : Real.exp (-nonTreeCTRate a * cellInfDist Nc i j) ≤
            Real.exp (2 * nonTreeCTRate a) *
              Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hinv_ij : |(nonTreeHessMat Nc a)⁻¹ i j| ≤
            (2 / nonTreeCoercivityConst a) * Real.exp (-nonTreeCTRate a * cellInfDist Nc i j) := by
          simpa [one_smul, one_mul] using
            (nonTreeHessMat_inv_exp_decay (Nc := Nc) ha one_pos).2 i j
        rw [abs_mul, abs_mul]
        calc |stapledAvgMat Nc ℓ₁ i| * |(nonTreeHessMat Nc a)⁻¹ i j| * |stapledAvgMat Nc ℓ₂ j|
            = |stapledAvgMat Nc ℓ₁ i| * |stapledAvgMat Nc ℓ₂ j| * |(nonTreeHessMat Nc a)⁻¹ i j| :=
              by ring
          _ ≤ |stapledAvgMat Nc ℓ₁ i| * |stapledAvgMat Nc ℓ₂ j| *
                ((2 / nonTreeCoercivityConst a) *
                  Real.exp (-nonTreeCTRate a * cellInfDist Nc i j)) :=
              mul_le_mul_of_nonneg_left hinv_ij (by positivity)
          _ ≤ |stapledAvgMat Nc ℓ₁ i| * |stapledAvgMat Nc ℓ₂ j| *
                ((2 / nonTreeCoercivityConst a) * Real.exp (2 * nonTreeCTRate a) *
                  Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  set K := (2 / nonTreeCoercivityConst a) * Real.exp (2 * nonTreeCTRate a) *
    Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ))
  have hsum_ij : |∑ i, ∑ j, stapledAvgMat Nc ℓ₁ i * (nonTreeHessMat Nc a)⁻¹ i j *
      stapledAvgMat Nc ℓ₂ j| ≤ 100 * K := by
    calc |∑ i, ∑ j, stapledAvgMat Nc ℓ₁ i * (nonTreeHessMat Nc a)⁻¹ i j * stapledAvgMat Nc ℓ₂ j|
        ≤ ∑ i, ∑ j, |stapledAvgMat Nc ℓ₁ i * (nonTreeHessMat Nc a)⁻¹ i j * stapledAvgMat Nc ℓ₂ j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |stapledAvgMat Nc ℓ₁ i| * |stapledAvgMat Nc ℓ₂ j| * K :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (∑ i, |stapledAvgMat Nc ℓ₁ i|) * (∑ j, |stapledAvgMat Nc ℓ₂ j|) * K := by
          simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ 10 * 10 * K := by
          have hr1 := (stapledAvgMat_row_sum_and_support ℓ₁).1
          have hr2 := (stapledAvgMat_row_sum_and_support ℓ₂).1
          have hprod : (∑ i, |stapledAvgMat Nc ℓ₁ i|) * (∑ j, |stapledAvgMat Nc ℓ₂ j|) ≤
              10 * 10 :=
            mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_right hprod (by dsimp [K]; positivity)
      _ = 100 * K := by ring
  calc a ^ 2 * |∑ i, ∑ j, stapledAvgMat Nc ℓ₁ i * (nonTreeHessMat Nc a)⁻¹ i j *
          stapledAvgMat Nc ℓ₂ j|
      ≤ a ^ 2 * (100 * K) := mul_le_mul_of_nonneg_left hsum_ij (sq_nonneg a)
    _ = (200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
          Real.exp (-nonTreeCTRate a * (torusPairDist4D ℓ₁.1 ℓ₂.1 : ℝ)) := by
        dsimp [K]; ring

/-- Checkerboard lattice-scale coarse test mode on `boxFull4D L_c` (`2 * L_c` in all four axes):
    `±1` along axis `0` alternating with spatial parity `(x 1 + x 2 + x 3) % 2`. -/
def checkerboardMode4D (L_c : ℕ) [NeZero L_c] (ℓ : Link4D (boxFull4D L_c)) : ℝ :=
  if ℓ.2 = 0 then
    if ((ℓ.1 1).val + (ℓ.1 2).val + (ℓ.1 3).val) % 2 = 0 then 1 else -1
  else 0

private lemma zmod_two_mul_val_add_one {L_c : ℕ} [NeZero L_c] (u : ZMod (2 * L_c)) :
    (u + 1).val = u.val + 1 ∨ (u.val + 1 = 2 * L_c ∧ (u + 1).val = 0) := by
  have hL : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  have hu : u.val < 2 * L_c := ZMod.val_lt u
  have : Fact (1 < 2 * L_c) := ⟨by omega⟩
  by_cases hlast : u.val + 1 = 2 * L_c
  · right
    exact ⟨hlast, by rw [ZMod.val_add, ZMod.val_one, hlast, Nat.mod_self]⟩
  · left
    rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

/-- **BWS1d (`checkerboardMode4D_schur_le_two_thirds_plaq`):**
    Symbolic proof across all `{L_c : ℕ} [NeZero L_c]` that `checkerboardMode4D L_c` excites
    `coarsePlaqQuad = 192 * L_c ^ 4 > 0` while `quadFormMat (schurCoarseMat _ aBlockUV)`
    is at most `(2 / 3) * coarsePlaqQuad` (strictly `< coarsePlaqQuad` for every `0 < a < 12`),
    exhibiting the `O(β)` lattice-scale Schur deficit of Section 27.5. -/
theorem checkerboardMode4D_schur_le_two_thirds_plaq (L_c : ℕ) [NeZero L_c] :
    0 < coarsePlaqQuad (boxFull4D L_c) (checkerboardMode4D L_c) ∧
    quadFormMat (schurCoarseMat (boxFull4D L_c) aBlockUV) (checkerboardMode4D L_c) ≤
      (2 / 3 : ℝ) * coarsePlaqQuad (boxFull4D L_c) (checkerboardMode4D L_c) ∧
    ∀ a : ℝ, 0 < a → a < 12 →
      quadFormMat (schurCoarseMat (boxFull4D L_c) a) (checkerboardMode4D L_c) <
        coarsePlaqQuad (boxFull4D L_c) (checkerboardMode4D L_c) := by
  set N := boxFull4D L_c
  set B := checkerboardMode4D L_c
  have hsite_pos : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_sq : (∑ ℓ : Link4D N, (B ℓ) ^ 2) = (Fintype.card (Site4D N) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : Site4D N, (∑ μ : Fin 4, (B (x, μ)) ^ 2) = 1 := by
      intro x
      rw [Fin.sum_univ_four]
      have h0 : (B (x, 0)) ^ 2 = 1 := by
        unfold B checkerboardMode4D
        simp only [↓reduceIte]
        split_ifs <;> norm_num
      have h1 : B (x, 1) = 0 := by unfold B checkerboardMode4D; simp
      have h2 : B (x, 2) = 0 := by unfold B checkerboardMode4D; simp
      have h3 : B (x, 3) = 0 := by unfold B checkerboardMode4D; simp
      rw [h0, h1, h2, h3]; norm_num
    simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hflip : ∀ (x : Site4D N) (ν : Fin 4), ν ≠ 0 → B (shiftSite4D x ν, 0) = -B (x, 0) := by
    intro x ν hν
    unfold B checkerboardMode4D
    simp only [↓reduceIte]
    have hpar : (((shiftSite4D x ν 1).val + (shiftSite4D x ν 2).val +
        (shiftSite4D x ν 3).val) % 2 = 0) ↔
        ¬ (((x 1).val + (x 2).val + (x 3).val) % 2 = 0) := by
      fin_cases ν
      · exact absurd rfl hν
      · change ((shiftSite4D x 1 1).val + (shiftSite4D x 1 2).val +
            (shiftSite4D x 1 3).val) % 2 = 0 ↔ _
        have hs1 : shiftSite4D x 1 1 = x 1 + 1 := by simp [shiftSite4D]
        have hs2 : shiftSite4D x 1 2 = x 2 := by simp [shiftSite4D]
        have hs3 : shiftSite4D x 1 3 = x 3 := by simp [shiftSite4D]
        rw [hs1, hs2, hs3]
        let u1 : ZMod (2 * L_c) := x 1
        change ((u1 + 1).val + (x 2).val + (x 3).val) % 2 = 0 ↔
          ¬ (u1.val + (x 2).val + (x 3).val) % 2 = 0
        rcases zmod_two_mul_val_add_one u1 with hv | ⟨hlast, hv⟩ <;> (rw [hv]; omega)
      · change ((shiftSite4D x 2 1).val + (shiftSite4D x 2 2).val +
            (shiftSite4D x 2 3).val) % 2 = 0 ↔ _
        have hs1 : shiftSite4D x 2 1 = x 1 := by simp [shiftSite4D]
        have hs2 : shiftSite4D x 2 2 = x 2 + 1 := by simp [shiftSite4D]
        have hs3 : shiftSite4D x 2 3 = x 3 := by simp [shiftSite4D]
        rw [hs1, hs2, hs3]
        let u2 : ZMod (2 * L_c) := x 2
        change ((x 1).val + (u2 + 1).val + (x 3).val) % 2 = 0 ↔
          ¬ ((x 1).val + u2.val + (x 3).val) % 2 = 0
        rcases zmod_two_mul_val_add_one u2 with hv | ⟨hlast, hv⟩ <;> (rw [hv]; omega)
      · change ((shiftSite4D x 3 1).val + (shiftSite4D x 3 2).val +
            (shiftSite4D x 3 3).val) % 2 = 0 ↔ _
        have hs1 : shiftSite4D x 3 1 = x 1 := by simp [shiftSite4D]
        have hs2 : shiftSite4D x 3 2 = x 2 := by simp [shiftSite4D]
        have hs3 : shiftSite4D x 3 3 = x 3 + 1 := by simp [shiftSite4D]
        rw [hs1, hs2, hs3]
        let u3 : ZMod (2 * L_c) := x 3
        change ((x 1).val + (x 2).val + (u3 + 1).val) % 2 = 0 ↔
          ¬ ((x 1).val + (x 2).val + u3.val) % 2 = 0
        rcases zmod_two_mul_val_add_one u3 with hv | ⟨hlast, hv⟩ <;> (rw [hv]; omega)
    by_cases hp : ((x 1).val + (x 2).val + (x 3).val) % 2 = 0
    · have hnp : ¬ (((shiftSite4D x ν 1).val + (shiftSite4D x ν 2).val +
          (shiftSite4D x ν 3).val) % 2 = 0) := by rwa [hpar, not_not]
      simp [hp, hnp]
    · have hp' : ((shiftSite4D x ν 1).val + (shiftSite4D x ν 2).val +
          (shiftSite4D x ν 3).val) % 2 = 0 := hpar.mpr hp
      simp [hp, hp']
  have hplaq : coarsePlaqQuad N B = 12 * (Fintype.card (Site4D N) : ℝ) := by
    unfold coarsePlaqQuad
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : Site4D N,
        (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (linPlaqCurl B (x, pq)) ^ 2) = 12 := by
      intro x
      have hB0_sq : (B (x, 0)) ^ 2 = 1 := by
        unfold B checkerboardMode4D; simp only [↓reduceIte]; split_ifs <;> norm_num
      have hB_ne0 : ∀ (y : Site4D N) (ρ : Fin 4), ρ ≠ 0 → B (y, ρ) = 0 := by
        intro y ρ hρ; unfold B checkerboardMode4D; simp [hρ]
      have hp0 : ∀ (ν : Fin 4) (h0ν : (0 : Fin 4) < ν),
          (linPlaqCurl B (x, ⟨(0, ν), h0ν⟩)) ^ 2 = 4 := by
        intro ν h0ν
        have hν0 : ν ≠ 0 := ne_of_gt h0ν
        unfold linPlaqCurl
        dsimp only
        rw [hB_ne0 _ ν hν0, hB_ne0 _ ν hν0, hflip x ν hν0]
        linear_combination 4 * hB0_sq
      have hp_other : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          pq.1.1 ≠ 0 → (linPlaqCurl B (x, pq)) ^ 2 = 0 := by
        intro pq hp1
        have hp2 : pq.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) pq.2)
        unfold linPlaqCurl
        dsimp only
        rw [hB_ne0 _ _ hp1, hB_ne0 _ _ hp2, hB_ne0 _ _ hp1, hB_ne0 _ _ hp2]
        norm_num
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ pq.1.1 = 0)]
      have hother0 : (∑ pq ∈ Finset.univ.filter
          (fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ ¬ pq.1.1 = 0),
          (linPlaqCurl B (x, pq)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun pq hpq ↦ hp_other pq (Finset.mem_filter.mp hpq).2
      have h0_val : ∀ pq ∈ Finset.univ.filter
          (fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ pq.1.1 = 0),
          (linPlaqCurl B (x, pq)) ^ 2 = 4 := by
        intro ⟨⟨μ, ν⟩, hlt⟩ hpq
        have hμ0 : μ = 0 := (Finset.mem_filter.mp hpq).2
        subst hμ0
        exact hp0 ν hlt
      have hcard3 : (Finset.univ.filter
          (fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ pq.1.1 = 0)).card = 3 := by decide
      rw [hother0, add_zero, Finset.sum_congr rfl h0_val, Finset.sum_const, hcard3, nsmul_eq_mul]
      norm_num
    simp_rw [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hplaq_pos : 0 < coarsePlaqQuad N B := by rw [hplaq]; positivity
  have ha8 : (aBlockUV : ℝ) = 8 := rfl
  have hle_a : ∀ {a : ℝ}, 0 < a → quadFormMat (schurCoarseMat N a) B ≤
      a * (Fintype.card (Site4D N) : ℝ) := by
    intro a ha
    rw [← hB_sq]
    exact ((jointIntraBlockQuad_complete_square_and_min (Nc := N) ha).2.2.1 B).2
  refine ⟨hplaq_pos, ?_, fun a ha ha12 ↦ ?_⟩
  · have h8 := hle_a (by rw [ha8]; norm_num : (0 : ℝ) < aBlockUV)
    rw [ha8] at h8 ⊢
    change quadFormMat (schurCoarseMat N 8) B ≤ (2 / 3 : ℝ) * coarsePlaqQuad N B
    linarith [hplaq]
  · have ha_bd := hle_a ha
    nlinarith [hplaq]

/-! ### Multi-Step General-`Q_f` Schur Recursion `schurStepMat` & `iterSchurMat` -/

/-- `64|Nc| × 49|Nc|` linear tree-gauge embedding matrix mapping `φ` to
    `extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)` on `Link4D Nf`. -/
def nonTreeEmbedMat {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Matrix (Link4D Nf) (Site4D Nc × CellNonTreeIdx) ℝ :=
  Matrix.of fun e i ↦ extendTreeZero ((Pi.single i (1 : ℝ)) ∘ (nonTreeCellEquiv hNf).symm) e

private lemma nonTreeEmbedMat_mulVec {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (nonTreeEmbedMat hNf).mulVec φ = extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) := by
  funext e
  change (∑ i : Site4D Nc × CellNonTreeIdx,
    extendTreeZero ((Pi.single i (1 : ℝ)) ∘ (nonTreeCellEquiv hNf).symm) e * φ i) =
    extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) e
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · let i₀ := (nonTreeCellEquiv hNf).symm ⟨e, he⟩
    have hpt : ∀ i : Site4D Nc × CellNonTreeIdx,
        extendTreeZero ((Pi.single (M := fun _ ↦ ℝ) i 1) ∘ (nonTreeCellEquiv hNf).symm) e =
          Pi.single (M := fun _ ↦ ℝ) i 1 i₀ := by
      intro i; unfold extendTreeZero; simp [he, i₀]
    have hrhs : extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) e = φ i₀ := by
      unfold extendTreeZero; simp [he, i₀]
    simp_rw [hpt, hrhs]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne (Ne.symm hj), zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · have hpt : ∀ i : Site4D Nc × CellNonTreeIdx,
        extendTreeZero ((Pi.single (M := fun _ ↦ ℝ) i 1) ∘ (nonTreeCellEquiv hNf).symm) e = 0 := by
      intro _; unfold extendTreeZero; simp [he]
    have hrhs : extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) e = 0 := by
      unfold extendTreeZero; simp [he]
    simp_rw [hpt, hrhs, zero_mul, Finset.sum_const_zero]

/-- General-`Q_f` intra-block Hessian `Eᵀ Q_f E + a C_stapᵀ C_stap` on
    `Site4D Nc × CellNonTreeIdx`. -/
def schurStepHessMat {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) (Q_f : Matrix (Link4D Nf) (Link4D Nf) ℝ) :
    Matrix (Site4D Nc × CellNonTreeIdx) (Site4D Nc × CellNonTreeIdx) ℝ :=
  (nonTreeEmbedMat hNf)ᵀ * Q_f * nonTreeEmbedMat hNf +
    a • ((stapledAvgMat Nc)ᵀ * stapledAvgMat Nc)

/-- General-`Q_f` coarse Schur-complement step matrix
    `a • 1 - a ^ 2 • (C_stap * (schurStepHessMat hNf a Q_f)⁻¹ * C_stapᵀ)`. -/
def schurStepMat {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) (Q_f : Matrix (Link4D Nf) (Link4D Nf) ℝ) :
    Matrix (Link4D Nc) (Link4D Nc) ℝ :=
  a • (1 : Matrix (Link4D Nc) (Link4D Nc) ℝ) -
    a ^ 2 • (stapledAvgMat Nc * (schurStepHessMat hNf a Q_f)⁻¹ * (stapledAvgMat Nc)ᵀ)

/-- Dyadic grid sequence `dyadicGrid Nc k = 2 ^ k • Nc` (`dyadicGrid Nc 0 = Nc`). -/
def dyadicGrid (Nc : Fin 4 → ℕ) : ℕ → (Fin 4 → ℕ)
  | 0 => Nc
  | k + 1 => fun μ ↦ 2 * dyadicGrid Nc k μ

local instance instNeZeroDyadicGrid (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicGrid Nc k μ)
  | 0, μ => by change NeZero (Nc μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicGrid Nc k μ) := instNeZeroDyadicGrid Nc k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicGrid Nc k μ))⟩

/-- `k`-step iterated tree-level Schur matrix starting from fine quadratic matrix `Q_top` on
    `dyadicGrid Nc k` and stepping down along sharpnesses `a_seq : Fin k → ℝ`. -/
def iterSchurMat {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    (k : ℕ) → (Fin k → ℝ) →
      Matrix (Link4D (dyadicGrid Nc k)) (Link4D (dyadicGrid Nc k)) ℝ →
      Matrix (Link4D Nc) (Link4D Nc) ℝ
  | 0, _, Q_top => Q_top
  | k + 1, a_seq, Q_top =>
    let Q_next := schurStepMat (Nc := dyadicGrid Nc k) (Nf := dyadicGrid Nc (k + 1))
      (fun _ ↦ rfl) (a_seq (Fin.last k)) Q_top
    iterSchurMat k (fun j ↦ a_seq j.castSucc) Q_next

/-- Cell-exit coarse-to-non-tree embedding (`B (x, ρ)` on exit bonds `ξ ρ = true`, `0` inside). -/
def cellExitEmbed {Nc : Fin 4 → ℕ} (B : Link4D Nc → ℝ) :
    Site4D Nc × CellNonTreeIdx → ℝ :=
  fun i ↦ if i.2.1.1 i.2.1.2 = true then B (i.1, i.2.1.2) else 0

private lemma cellVal_cellExitEmbed {Nc : Fin 4 → ℕ} (B : Link4D Nc → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (cellExitEmbed B) x ξ ρ = if ξ ρ = true then B (x, ρ) else 0 := by
  unfold cellVal cellExitEmbed
  by_cases hξ : ξ ρ = true
  · have hnt : isCellTreeLink (ξ, ρ) = false := by
      unfold isCellTreeLink
      rw [decide_eq_false_iff_not]
      intro hall
      have hf := hall ρ le_rfl
      exact Bool.false_ne_true (hf.symm.trans hξ)
    simp [hnt, hξ]
  · by_cases hnt : isCellTreeLink (ξ, ρ) = false
    · simp [hnt, hξ]
    · simp [hnt, hξ]

private lemma cellStapledAvg_cellExitEmbed {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (B : Link4D Nc → ℝ) :
    cellStapledAvg (cellExitEmbed B) = B := by
  funext ⟨x, μ⟩
  have hfwd0 : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      cellFwdTrans (cellExitEmbed B) z η σ = 0 := by
    intro z η σ
    have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hf1 : fwdMask1 η σ (σ 1) = false := by simp [fwdMask1, hne10]
    have hf2 : fwdMask2 η σ (σ 2) = false := by simp [fwdMask2, fwdMask1, hne21, hne20]
    have hf3 : fwdMask3 η σ (σ 3) = false := by
      simp [fwdMask3, fwdMask2, fwdMask1, hne32, hne31, hne30]
    unfold cellFwdTrans
    have hc : ∀ (b : Bool) (ζ : Fin 4 → Bool) (ν : Fin 4), ζ ν = false →
        (bif b then cellVal (cellExitEmbed B) z ζ ν else 0) = 0 := by
      intro b ζ ν hζ
      cases b <;> simp [cellVal_cellExitEmbed, hζ]
    rw [hc _ _ _ rfl, hc _ _ _ hf1, hc _ _ _ hf2, hc _ _ _ hf3]
    ring
  have hpath : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
      cellStapledPath (cellExitEmbed B) (x, μ) η σ = B (x, μ) := by
    intro η hη σ
    have hηf : η μ = false := (Finset.mem_filter.mp hη).2
    unfold cellStapledPath
    rw [hfwd0, hfwd0, cellVal_cellExitEmbed, cellVal_cellExitEmbed]
    simp [hηf]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold cellStapledAvg
  rw [Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ hpath η hη σ]
  simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D μ, nsmul_eq_mul]
  ring

private lemma card_bool4_two_true {μ ν : Fin 4} (h : μ ≠ ν) :
    (Finset.univ.filter fun ξ : Fin 4 → Bool ↦ ξ μ = true ∧ ξ ν = true).card = 4 := by
  revert μ ν
  decide

private lemma cellPlaqCurl_cellExitEmbed_sum {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (B : Link4D Nc → ℝ) :
    (∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl (cellExitEmbed B) x ξ pq.1.1 pq.1.2) ^ 2) =
      4 * coarsePlaqQuad Nc B := by
  unfold coarsePlaqQuad
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  set μ := pq.1.1
  set ν := pq.1.2
  have hμν : μ ≠ ν := ne_of_lt pq.2
  have hcurl : ∀ ξ : Fin 4 → Bool,
      cellPlaqCurl (cellExitEmbed B) x ξ μ ν =
        if ξ μ = true ∧ ξ ν = true then linPlaqCurl B (x, pq) else 0 := by
    intro ξ
    unfold cellPlaqCurl
    rw [cellVal_cellExitEmbed, cellVal_cellExitEmbed, cellVal_cellExitEmbed, cellVal_cellExitEmbed]
    have hlin : linPlaqCurl B (x, pq) =
        B (x, μ) + B (shiftSite4D x μ, ν) - B (shiftSite4D x ν, μ) - B (x, ν) := rfl
    rw [hlin]
    by_cases hμ : ξ μ = true <;> by_cases hν : ξ ν = true
    · have hs1 : shiftCellSite x ξ μ = shiftSite4D x μ := by simp [shiftCellSite, hμ]
      have hp1 : shiftCellParity ξ μ ν = true := by simp [shiftCellParity, hμν.symm, hν]
      have hs2 : shiftCellSite x ξ ν = shiftSite4D x ν := by simp [shiftCellSite, hν]
      have hp2 : shiftCellParity ξ ν μ = true := by simp [shiftCellParity, hμν, hμ]
      simp [hs1, hp1, hs2, hp2, hμ, hν]
    · have hνf : ξ ν = false := Bool.eq_false_iff.mpr hν
      have hp1 : shiftCellParity ξ μ ν = false := by simp [shiftCellParity, hμν.symm, hνf]
      have hs2 : shiftCellSite x ξ ν = x := by simp [shiftCellSite, hνf]
      have hp2 : shiftCellParity ξ ν μ = true := by simp [shiftCellParity, hμν, hμ]
      simp [hp1, hs2, hp2, hμ, hνf]
    · have hμf : ξ μ = false := Bool.eq_false_iff.mpr hμ
      have hs1 : shiftCellSite x ξ μ = x := by simp [shiftCellSite, hμf]
      have hp1 : shiftCellParity ξ μ ν = true := by simp [shiftCellParity, hμν.symm, hν]
      have hp2 : shiftCellParity ξ ν μ = false := by simp [shiftCellParity, hμν, hμf]
      simp [hs1, hp1, hp2, hμf, hν]
    · have hμf : ξ μ = false := Bool.eq_false_iff.mpr hμ
      have hνf : ξ ν = false := Bool.eq_false_iff.mpr hν
      have hp1 : shiftCellParity ξ μ ν = false := by simp [shiftCellParity, hμν.symm, hνf]
      have hp2 : shiftCellParity ξ ν μ = false := by simp [shiftCellParity, hμν, hμf]
      simp [hp1, hp2, hμf, hνf]
  have hsq_xi : ∀ ξ : Fin 4 → Bool,
      (cellPlaqCurl (cellExitEmbed B) x ξ μ ν) ^ 2 =
        if ξ μ = true ∧ ξ ν = true then (linPlaqCurl B (x, pq)) ^ 2 else 0 := by
    intro ξ; rw [hcurl ξ]; split_ifs
    · rfl
    · ring
  simp_rw [hsq_xi]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_bool4_two_true hμν]
  push_cast; ring

private lemma symm_psd_mulVec_eq_zero_of_quad_eq_zero {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian)
    (hnn : ∀ v : I → ℝ, 0 ≤ quadFormMat M v) {v₀ : I → ℝ}
    (hv₀ : quadFormMat M v₀ = 0) :
    M.mulVec v₀ = 0 := by
  have hMt : Mᵀ = M := by
    have h := hM.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  set w := M.mulVec v₀ with hw_def
  have hpoly : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct w w + t ^ 2 * quadFormMat M w := by
    intro t
    have h := hnn (v₀ + t • w)
    have hexp : quadFormMat M (v₀ + t • w) =
        quadFormMat M v₀ + 2 * t * dotProduct w w + t ^ 2 * quadFormMat M w := by
      rw [quadFormMat_eq_dot_mulVec_bws M (v₀ + t • w)]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hd1 : dotProduct v₀ (M.mulVec v₀) = quadFormMat M v₀ :=
        (quadFormMat_eq_dot_mulVec_bws M v₀).symm
      have hd2 : dotProduct w (M.mulVec w) = quadFormMat M w :=
        (quadFormMat_eq_dot_mulVec_bws M w).symm
      have hw1 : dotProduct w (M.mulVec v₀) = dotProduct w w := by rw [← hw_def]
      have hw2 : dotProduct v₀ (M.mulVec w) = dotProduct w w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMt, ← hw_def, dotProduct_comm]
      rw [hd1, hd2, hw1, hw2]
      ring
    rw [hexp, hv₀, zero_add] at h
    exact h
  have hww0 : dotProduct w w = 0 := by
    by_contra hne
    have hpos : 0 < dotProduct w w := by
      have hsum_nn : 0 ≤ dotProduct w w :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
      exact lt_of_le_of_ne hsum_nn (Ne.symm hne)
    let Qw := quadFormMat M w
    let t₀ : ℝ := -dotProduct w w / (Qw + 1)
    have hden_pos : 0 < Qw + 1 := by linarith [hnn w]
    have ht₀ := hpoly t₀
    have hval : 2 * t₀ * dotProduct w w + t₀ ^ 2 * Qw =
        -(dotProduct w w) ^ 2 * (Qw + 2) / (Qw + 1) ^ 2 := by
      dsimp [t₀]
      field_simp [hden_pos.ne']
      ring
    rw [hval] at ht₀
    have hneg : -(dotProduct w w) ^ 2 * (Qw + 2) / (Qw + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [hnn w, sq_pos_of_pos hpos]) (sq_pos_of_pos hden_pos)
    linarith
  funext i
  have hsum : (∑ j : I, (w j) ^ 2) = 0 := by
    simpa [dotProduct, sq] using hww0
  have hi0 : (w i) ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum.le)
      (sq_nonneg _)
  exact sq_eq_zero_iff.mp hi0

private lemma quadFormMat_Fine_extendTreeZero_eq {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    coarsePlaqQuad Nf (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) =
      ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
  have h1 := quadFormMat_nonTreeHessMat_eq_fine hNf 0 (φ ∘ (nonTreeCellEquiv hNf).symm)
  have hcomp : (φ ∘ (nonTreeCellEquiv hNf).symm) ∘ nonTreeCellEquiv hNf = φ := by
    funext i; simp
  rw [hcomp, zero_mul, add_zero] at h1
  have h2 := quadFormMat_nonTreeHessMat_eq (Nc := Nc) 0 φ
  rw [zero_mul, add_zero] at h2
  have hnorm : (∑ p : Plaquette4D Nf,
      ‖linPlaqCurl (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) p‖ ^ 2) =
      coarsePlaqQuad Nf (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) := by
    unfold coarsePlaqQuad
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  linarith

private lemma schurStepHessMat_complete_square {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a c_lo : ℝ} (ha : 0 < a) (hclo : 0 < c_lo)
    {Q_f : Matrix (Link4D Nf) (Link4D Nf) ℝ} (hQf : Q_f.IsHermitian)
    (hQ_lo : ∀ A : Link4D Nf → ℝ, c_lo * coarsePlaqQuad Nf A ≤ quadFormMat Q_f A) :
    let H_s := schurStepHessMat hNf a Q_f
    H_s.IsHermitian ∧ IsUnit H_s.det ∧ (schurStepMat hNf a Q_f).IsHermitian ∧
    (∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      min c_lo 1 * nonTreeCoercivityConst a * (∑ i, (φ i) ^ 2) ≤ quadFormMat H_s φ) ∧
    (∀ (φ : Site4D Nc × CellNonTreeIdx → ℝ) (B : Link4D Nc → ℝ),
      let φ₀ := a • H_s⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)
      quadFormMat Q_f ((nonTreeEmbedMat hNf).mulVec φ) +
          a * (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2) =
        quadFormMat H_s (φ - φ₀) + quadFormMat (schurStepMat hNf a Q_f) B) ∧
    (∀ B : Link4D Nc → ℝ, 0 ≤ quadFormMat (schurStepMat hNf a Q_f) B) := by
  intro H_s
  set E := nonTreeEmbedMat hNf
  set C := stapledAvgMat Nc
  have hQft : Q_fᵀ = Q_f := by
    have h := hQf.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hHs_symm : H_s.IsHermitian := by
    change H_sᴴ = H_s
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold H_s schurStepHessMat
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQft, Matrix.mul_assoc, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hHst : H_sᵀ = H_s := by
    have h := hHs_symm.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hHs_quad : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      quadFormMat H_s φ =
        quadFormMat Q_f (E.mulVec φ) + a * ∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2 := by
    intro φ
    rw [quadFormMat_eq_dot_mulVec_bws H_s φ]
    unfold H_s schurStepHessMat
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← quadFormMat_eq_dot_mulVec_bws Q_f (E.mulVec φ),
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, stapledAvgMat_mulVec]
    congr 1; congr 1
    unfold dotProduct
    exact Finset.sum_congr rfl fun ℓ _ ↦ (sq _).symm
  have hHs_coerc : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      min c_lo 1 * nonTreeCoercivityConst a * (∑ i, (φ i) ^ 2) ≤ quadFormMat H_s φ := by
    intro φ
    rw [hHs_quad φ, nonTreeEmbedMat_mulVec]
    have hlo_f := hQ_lo (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
    rw [quadFormMat_Fine_extendTreeZero_eq hNf φ] at hlo_f
    have hnt := (nonTreeHessMat_spectral_bounds (Nc := Nc) ha φ).1
    rw [quadFormMat_nonTreeHessMat_eq a φ] at hnt
    have hsum_prod : (∑ x : Site4D Nc, ∑ μ : Fin 4, (cellStapledAvg φ (x, μ)) ^ 2) =
        ∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2 :=
      (Fintype.sum_prod_type fun ℓ : Link4D Nc ↦ (cellStapledAvg φ ℓ) ^ 2).symm
    rw [hsum_prod] at hnt
    set P := ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2
    set S := ∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm1 : min c_lo 1 ≤ c_lo := min_le_left _ _
    have hm2 : min c_lo 1 ≤ 1 := min_le_right _ _
    have hm_pos : 0 < min c_lo 1 := lt_min hclo one_pos
    have hp1 : min c_lo 1 * P ≤ c_lo * P := mul_le_mul_of_nonneg_right hm1 hP_nn
    have hp2 : min c_lo 1 * (a * S) ≤ 1 * (a * S) :=
      mul_le_mul_of_nonneg_right hm2 (mul_nonneg ha.le hS_nn)
    calc min c_lo 1 * nonTreeCoercivityConst a * (∑ i, (φ i) ^ 2)
        = min c_lo 1 * (nonTreeCoercivityConst a * (∑ i, (φ i) ^ 2)) := by ring
      _ ≤ min c_lo 1 * (P + a * S) := mul_le_mul_of_nonneg_left hnt hm_pos.le
      _ ≤ c_lo * P + a * S := by linarith
      _ ≤ quadFormMat Q_f (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) + a * S := by linarith
  have hdet_pos : 0 < H_s.det :=
    (gaussian_multidim_integral_eq_det H_s hHs_symm
      (mul_pos (lt_min hclo one_pos) (nonTreeCoercivityConst_pos ha)) hHs_coerc).1
  have hHs_unit : IsUnit H_s.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hHsinv_t : (H_s⁻¹)ᵀ = H_s⁻¹ := by
    have h := (isHermitian_inv_real hHs_symm).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hSm_symm : (schurStepMat hNf a Q_f).IsHermitian := by
    change (schurStepMat hNf a Q_f)ᴴ = schurStepMat hNf a Q_f
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold schurStepMat
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hHsinv_t, Matrix.mul_assoc]
  have hsq : ∀ (φ : Site4D Nc × CellNonTreeIdx → ℝ) (B : Link4D Nc → ℝ),
      let φ₀ := a • H_s⁻¹.mulVec (Cᵀ.mulVec B)
      quadFormMat Q_f (E.mulVec φ) + a * (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2) =
        quadFormMat H_s (φ - φ₀) + quadFormMat (schurStepMat hNf a Q_f) B := by
    intro φ B φ₀
    set α := a • Cᵀ.mulVec B
    have hφ₀_eq : φ₀ = H_s⁻¹.mulVec α := by dsimp [φ₀, α]; rw [Matrix.mulVec_smul]
    have hHφ₀ : H_s.mulVec φ₀ = α := by
      rw [hφ₀_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_s hHs_unit, Matrix.one_mulVec]
    have hsym_dot : dotProduct φ₀ (H_s.mulVec φ) = dotProduct α φ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHst, hHφ₀]
    have hq_sub : quadFormMat H_s (φ - φ₀) =
        quadFormMat H_s φ - 2 * dotProduct α φ + dotProduct α φ₀ := by
      rw [quadFormMat_eq_dot_mulVec_bws H_s (φ - φ₀), Matrix.mulVec_sub, dotProduct_sub,
        sub_dotProduct, sub_dotProduct, hHφ₀, hsym_dot, dotProduct_comm φ α,
        dotProduct_comm φ₀ α, quadFormMat_eq_dot_mulVec_bws H_s φ]
      ring
    have hα_φ : dotProduct α φ = a * ∑ ℓ : Link4D Nc, B ℓ * cellStapledAvg φ ℓ := by
      dsimp [α]
      rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        stapledAvgMat_mulVec]
      rfl
    have hα_φ₀ : dotProduct α φ₀ = a ^ 2 * dotProduct B ((C * H_s⁻¹ * Cᵀ).mulVec B) := by
      have hinner : dotProduct (Cᵀ.mulVec B) (H_s⁻¹.mulVec (Cᵀ.mulVec B)) =
          dotProduct B ((C * H_s⁻¹ * Cᵀ).mulVec B) := by
        calc dotProduct (Cᵀ.mulVec B) (H_s⁻¹.mulVec (Cᵀ.mulVec B))
            = dotProduct (B ᵥ* C) (H_s⁻¹.mulVec (Cᵀ.mulVec B)) := by
              rw [Matrix.mulVec_transpose C B]
          _ = dotProduct B (C.mulVec (H_s⁻¹.mulVec (Cᵀ.mulVec B))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = dotProduct B ((C * H_s⁻¹ * Cᵀ).mulVec B) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      dsimp [α, φ₀]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hinner]
      ring
    have hq_sc : quadFormMat (schurStepMat hNf a Q_f) B =
        a * (∑ ℓ : Link4D Nc, (B ℓ) ^ 2) - a ^ 2 * dotProduct B ((C * H_s⁻¹ * Cᵀ).mulVec B) := by
      rw [quadFormMat_eq_dot_mulVec_bws]
      unfold schurStepMat
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      congr 1; congr 1; unfold dotProduct
      exact Finset.sum_congr rfl fun ℓ _ ↦ (sq (B ℓ)).symm
    have hbin : (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2) =
        (∑ ℓ : Link4D Nc, (B ℓ) ^ 2) - 2 * (∑ ℓ : Link4D Nc, B ℓ * cellStapledAvg φ ℓ) +
          (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ) ^ 2) := by
      have hp : ∀ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ ℓ) ^ 2 =
          (B ℓ) ^ 2 - 2 * (B ℓ * cellStapledAvg φ ℓ) + (cellStapledAvg φ ℓ) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hbin, hq_sub, hHs_quad φ, hα_φ, hα_φ₀, hq_sc]
    ring
  have hSm_nn : ∀ B : Link4D Nc → ℝ, 0 ≤ quadFormMat (schurStepMat hNf a Q_f) B := by
    intro B
    let φ₀ := a • H_s⁻¹.mulVec (Cᵀ.mulVec B)
    have h0 := hsq φ₀ B
    dsimp only at h0
    have hq0 : quadFormMat H_s (φ₀ - φ₀) = 0 := by rw [sub_self]; unfold quadFormMat; simp
    have hQ_nn : 0 ≤ quadFormMat Q_f (E.mulVec φ₀) :=
      (mul_nonneg hclo.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hQ_lo _)
    have hw_nn : 0 ≤ a * ∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ₀ ℓ) ^ 2 :=
      mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  exact ⟨hHs_symm, hHs_unit, hSm_symm, hHs_coerc, hsq, hSm_nn⟩

/-- **BWS1e (`schurStepMat_mulVec_linGrad_eq_zero`):**
    One step of `schurStepMat` preserves linearized gauge invariance: if `Q_f` annihilates fine
    discrete gradients `linGrad Nf χ_f`, then `schurStepMat hNf a Q_f` annihilates every coarse
    discrete gradient `linGrad Nc χ`. -/
theorem schurStepMat_mulVec_linGrad_eq_zero {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a c_lo : ℝ} (ha : 0 < a) (hclo : 0 < c_lo)
    {Q_f : Matrix (Link4D Nf) (Link4D Nf) ℝ} (hQf : Q_f.IsHermitian)
    (hQ_lo : ∀ A : Link4D Nf → ℝ, c_lo * coarsePlaqQuad Nf A ≤ quadFormMat Q_f A)
    (hQ_grad : ∀ χ_f : Site4D Nf → ℝ, Q_f.mulVec (linGrad Nf χ_f) = 0)
    (χ : Site4D Nc → ℝ) :
    (schurStepMat hNf a Q_f).mulVec (linGrad Nc χ) = 0 := by
  obtain ⟨_, _, hSm_symm, hHs_coerc, hsq, hSm_nn⟩ :=
    schurStepHessMat_complete_square hNf ha hclo hQf hQ_lo
  let B := linGrad Nc χ
  let φ_χ := cellExitEmbed B
  let χ_f : Site4D Nf → ℝ := fun y ↦ χ (coarseOfFineSite hNf y)
  have hE_eq : (nonTreeEmbedMat hNf).mulVec φ_χ = linGrad Nf χ_f := by
    rw [nonTreeEmbedMat_mulVec]
    funext ⟨y, ρ⟩
    obtain ⟨⟨x, ξ⟩, rfl⟩ := (blockSiteEquiv hNf).surjective y
    change extendTreeZero (φ_χ ∘ (nonTreeCellEquiv hNf).symm) (blockSite4D (Nf := Nf) x ξ, ρ) =
      χ_f (shiftSite4D (blockSite4D (Nf := Nf) x ξ) ρ) - χ_f (blockSite4D (Nf := Nf) x ξ)
    have hext : extendTreeZero (φ_χ ∘ (nonTreeCellEquiv hNf).symm)
        (blockSite4D (Nf := Nf) x ξ, ρ) = cellVal φ_χ x ξ ρ := by
      unfold cellVal
      by_cases h : isCellTreeLink (ξ, ρ) = false
      · have hnot : (blockSite4D (Nf := Nf) x ξ, ρ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
          intro hm
          have ht := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mp hm
          exact Bool.false_ne_true (h.symm.trans ht)
        rw [dite_eq_left h]; unfold extendTreeZero; rw [dite_eq_left hnot]
        change φ_χ ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, ⟨(ξ, ρ), h⟩))) = _
        rw [Equiv.symm_apply_apply]
      · have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
        have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mpr ht
        rw [dite_eq_right h, extendTreeZero_mem_tree _ hmem]
    rw [hext, cellVal_cellExitEmbed]
    have hsh_cell : shiftSite4D (blockSite4D (Nf := Nf) x ξ) ρ =
        blockSite4D (Nf := Nf) (shiftCellSite x ξ ρ) (shiftCellParity ξ ρ) := by
      funext τ
      by_cases hτ : τ = ρ
      · subst hτ
        cases hξ : ξ τ
        · simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, blockSite4D, dblSite4D,
            fineOffset, boolStep]
        · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
              blockSite4D (Nf := Nf) y η τ =
                ((2 * (y τ).val + boolStep (η τ) : ℕ) : ZMod (Nf τ)) := by
            intro y η
            simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
          simp only [shiftCellSite, shiftCellParity, hξ, Bool.cond_true, Bool.not_true,
            shiftSite4D, Function.update_self]
          rw [hL, hL]
          simp only [Function.update_self, hξ, boolStep, Bool.cond_true, Bool.cond_false]
          let s : ℕ := (x τ).val + 1
          have hval_add : (x τ + 1).val = s % Nc τ := by
            rcases eq_or_ne (Nc τ) 1 with h1 | hne1
            · have hx10 : (x τ + 1).val = 0 := by have := ZMod.val_lt (x τ + 1); omega
              rw [hx10, h1, Nat.mod_one]
            · have : Fact (1 < Nc τ) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne (Nc τ)); omega⟩
              rw [ZMod.val_add, ZMod.val_one]
          rw [hval_add]
          have hdiv : s % Nc τ + Nc τ * (s / Nc τ) = s := Nat.mod_add_div s (Nc τ)
          have hmul : 2 * (s % Nc τ) + Nf τ * (s / Nc τ) = 2 * (x τ).val + 2 := by
            rw [hNf τ]; dsimp [s] at hdiv ⊢; linarith
          have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf τ))) hmul
          push_cast at hcast ⊢
          rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
          linear_combination -hcast
      · cases hξ : ξ ρ <;>
          simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, hτ, blockSite4D, dblSite4D,
            fineOffset]
    have hc_blk : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
        χ_f (blockSite4D (Nf := Nf) z ζ) = χ z := by
      intro z ζ
      dsimp [χ_f]; unfold coarseOfFineSite
      change χ ((blockSiteEquiv hNf).symm (blockSiteEquiv hNf (z, ζ))).1 = χ z
      rw [Equiv.symm_apply_apply]
    rw [hsh_cell, hc_blk, hc_blk]
    cases hξ : ξ ρ <;> simp [shiftCellSite, hξ, B, linGrad]
  have hQ0 : quadFormMat Q_f ((nonTreeEmbedMat hNf).mulVec φ_χ) = 0 := by
    rw [hE_eq, quadFormMat_eq_dot_mulVec_bws, hQ_grad χ_f, dotProduct_zero]
  have hw0 : (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ_χ ℓ) ^ 2) = 0 := by
    rw [cellStapledAvg_cellExitEmbed B]
    simp
  have htot := hsq φ_χ B
  dsimp only at htot
  rw [hQ0, hw0, mul_zero, add_zero] at htot
  have hHs_nn : 0 ≤ quadFormMat (schurStepHessMat hNf a Q_f)
      (φ_χ - a • (schurStepHessMat hNf a Q_f)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)) :=
    (mul_nonneg (mul_pos (lt_min hclo one_pos) (nonTreeCoercivityConst_pos ha)).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hHs_coerc _)
  have hSm0 : quadFormMat (schurStepMat hNf a Q_f) B = 0 :=
    le_antisymm (by linarith) (hSm_nn B)
  exact symm_psd_mulVec_eq_zero_of_quad_eq_zero hSm_symm hSm_nn hSm0

private lemma coarsePlaqQuad_le_24_link_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (D : Link4D N → ℝ) :
    coarsePlaqQuad N D ≤ 24 * ∑ ℓ : Link4D N, (D ℓ) ^ 2 := by
  unfold coarsePlaqQuad
  have hp_le : ∀ p : Plaquette4D N,
      (linPlaqCurl D p) ^ 2 ≤
        4 * ((D (p.1, p.2.1.1)) ^ 2 + (D (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
          (D (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 + (D (p.1, p.2.1.2)) ^ 2) := by
    intro p; unfold linPlaqCurl; dsimp only
    nlinarith [sq_nonneg (D (p.1, p.2.1.1) - D (shiftSite4D p.1 p.2.1.1, p.2.1.2)),
      sq_nonneg (D (p.1, p.2.1.1) + D (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
      sq_nonneg (D (p.1, p.2.1.1) + D (p.1, p.2.1.2)),
      sq_nonneg (D (shiftSite4D p.1 p.2.1.1, p.2.1.2) + D (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
      sq_nonneg (D (shiftSite4D p.1 p.2.1.1, p.2.1.2) + D (p.1, p.2.1.2)),
      sq_nonneg (D (shiftSite4D p.1 p.2.1.2, p.2.1.1) - D (p.1, p.2.1.2))]
  have hshift_sum : ∀ (ν μ : Fin 4),
      (∑ x : Site4D N, (D (shiftSite4D x ν, μ)) ^ 2) = ∑ x : Site4D N, (D (x, μ)) ^ 2 := by
    intro ν μ
    have hsh : ∀ x : Site4D N, shiftSite4D x ν = x + Pi.single ν 1 :=
      fun x ↦ shiftSite4D_eq_add_single_bws x ν
    simp_rw [hsh]
    exact Equiv.sum_comp (Equiv.addRight (Pi.single ν 1)) fun y : Site4D N ↦ (D (y, μ)) ^ 2
  calc (∑ p : Plaquette4D N, (linPlaqCurl D p) ^ 2)
      ≤ ∑ p : Plaquette4D N,
          4 * ((D (p.1, p.2.1.1)) ^ 2 + (D (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
            (D (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 + (D (p.1, p.2.1.2)) ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hp_le p
    _ = 4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ((∑ x : Site4D N, (D (x, pq.1.1)) ^ 2) +
           (∑ x : Site4D N, (D (shiftSite4D x pq.1.1, pq.1.2)) ^ 2) +
           (∑ x : Site4D N, (D (shiftSite4D x pq.1.2, pq.1.1)) ^ 2) +
           (∑ x : Site4D N, (D (x, pq.1.2)) ^ 2)) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        simp only [Finset.sum_add_distrib]
    _ = 4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (2 * (∑ x : Site4D N, (D (x, pq.1.1)) ^ 2) +
           2 * (∑ x : Site4D N, (D (x, pq.1.2)) ^ 2)) := by
        congr 1; refine Finset.sum_congr rfl fun pq _ ↦ ?_
        rw [hshift_sum, hshift_sum]; ring
    _ = 24 * ∑ ℓ : Link4D N, (D ℓ) ^ 2 := by
        let S : Fin 4 → ℝ := fun μ ↦ ∑ x : Site4D N, (D (x, μ)) ^ 2
        have hlink : (∑ ℓ : Link4D N, (D ℓ) ^ 2) = S 0 + S 1 + S 2 + S 3 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_four]
        have hpq_sum : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (2 * S pq.1.1 + 2 * S pq.1.2)) = 6 * (S 0 + S 1 + S 2 + S 3) := by
          have huniv : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) =
              {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
               ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
          rw [huniv]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          dsimp only
          ring
        change 4 * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (2 * S pq.1.1 + 2 * S pq.1.2)) = 24 * ∑ ℓ : Link4D N, (D ℓ) ^ 2
        rw [hpq_sum, hlink]; ring

private def cellCornerLong {Nc : Fin 4 → ℕ} (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (ℓ : Link4D Nc) : ℝ :=
  cellVal φ ℓ.1 (fun _ ↦ false) ℓ.2 +
    cellVal φ ℓ.1 (Function.update (fun _ ↦ false) ℓ.2 true) ℓ.2

private lemma coarsePlaqQuad_cellCornerLong_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    coarsePlaqQuad Nc (cellCornerLong φ) ≤
      4 * ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
  unfold coarsePlaqQuad
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun pq _ ↦ ?_
  let μ := pq.1.1
  let ν := pq.1.2
  have hμν : μ ≠ ν := ne_of_lt pq.2
  let z00 : Fin 4 → Bool := fun _ ↦ false
  let z10 : Fin 4 → Bool := Function.update z00 μ true
  let z01 : Fin 4 → Bool := Function.update z00 ν true
  let z11 : Fin 4 → Bool := Function.update z10 ν true
  have hz_eq : Function.update z01 μ true = z11 := by
    funext ρ
    by_cases h1 : ρ = μ
    · subst h1
      dsimp only [z11, z10]
      rw [Function.update_self, Function.update_of_ne hμν, Function.update_self]
    · by_cases h2 : ρ = ν
      · subst h2; simp [z11, z01, h1]
      · simp [z11, z10, z01, z00, h1, h2]
  have hid : linPlaqCurl (cellCornerLong φ) (x, pq) =
      cellPlaqCurl φ x z00 μ ν + cellPlaqCurl φ x z10 μ ν +
        cellPlaqCurl φ x z01 μ ν + cellPlaqCurl φ x z11 μ ν := by
    unfold linPlaqCurl cellCornerLong cellPlaqCurl
    dsimp only [μ, ν]
    have hs1 : shiftCellSite x z00 μ = x ∧ shiftCellParity z00 μ = z10 :=
      ⟨rfl, rfl⟩
    have hs2 : shiftCellSite x z00 ν = x ∧ shiftCellParity z00 ν = z01 :=
      ⟨rfl, rfl⟩
    have hs3 : shiftCellSite x z10 μ = shiftSite4D x μ ∧ shiftCellParity z10 μ = z00 := by
      refine ⟨by simp [shiftCellSite, z10], ?_⟩
      funext ρ; by_cases h : ρ = μ <;> simp [shiftCellParity, z10, z00, h]
    have hs4 : shiftCellSite x z10 ν = x ∧ shiftCellParity z10 ν = z11 := by
      refine ⟨by simp [shiftCellSite, z10, z00, hμν.symm], ?_⟩
      simp [shiftCellParity, z11, z10, z00, hμν.symm]
    have hs5 : shiftCellSite x z01 μ = x ∧ shiftCellParity z01 μ = z11 := by
      refine ⟨by simp [shiftCellSite, z01, z00, hμν], ?_⟩
      rw [← hz_eq]; simp [shiftCellParity, z01, z00, hμν]
    have hs6 : shiftCellSite x z01 ν = shiftSite4D x ν ∧ shiftCellParity z01 ν = z00 := by
      refine ⟨by simp [shiftCellSite, z01], ?_⟩
      funext ρ; by_cases h : ρ = ν <;> simp [shiftCellParity, z01, z00, h]
    have hs7 : shiftCellSite x z11 μ = shiftSite4D x μ ∧ shiftCellParity z11 μ = z01 := by
      refine ⟨by
        have hz11μ : z11 μ = true := by
          dsimp only [z11, z10]
          rw [Function.update_of_ne hμν, Function.update_self]
        simp [shiftCellSite, hz11μ], ?_⟩
      funext ρ
      by_cases h1 : ρ = μ
      · subst h1
        have hz11μ : z11 μ = true := by
          dsimp only [z11, z10]
          rw [Function.update_of_ne hμν, Function.update_self]
        simp [shiftCellParity, z01, z00, hμν, hz11μ]
      · by_cases h2 : ρ = ν
        · subst h2; simp [shiftCellParity, z11, z01, h1]
        · simp [shiftCellParity, z11, z10, z01, z00, h1, h2]
    have hs8 : shiftCellSite x z11 ν = shiftSite4D x ν ∧ shiftCellParity z11 ν = z10 := by
      refine ⟨by simp [shiftCellSite, z11], ?_⟩
      funext ρ
      by_cases h : ρ = ν
      · subst h; simp [shiftCellParity, z11, z10, z00, hμν.symm]
      · simp [shiftCellParity, z11, z10, h]
    rw [hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2, hs4.1, hs4.2,
      hs5.1, hs5.2, hs6.1, hs6.2, hs7.1, hs7.2, hs8.1, hs8.2]
    change (cellVal φ x z00 μ + cellVal φ x z10 μ) +
      (cellVal φ (shiftSite4D x μ) z00 ν + cellVal φ (shiftSite4D x μ) z01 ν) -
      (cellVal φ (shiftSite4D x ν) z00 μ + cellVal φ (shiftSite4D x ν) z10 μ) -
      (cellVal φ x z00 ν + cellVal φ x z01 ν) = _
    ring
  have h4sq : (linPlaqCurl (cellCornerLong φ) (x, pq)) ^ 2 ≤
      4 * ((cellPlaqCurl φ x z00 μ ν) ^ 2 + (cellPlaqCurl φ x z10 μ ν) ^ 2 +
        (cellPlaqCurl φ x z01 μ ν) ^ 2 + (cellPlaqCurl φ x z11 μ ν) ^ 2) := by
    rw [hid]
    set a0 := cellPlaqCurl φ x z00 μ ν
    set a1 := cellPlaqCurl φ x z10 μ ν
    set a2 := cellPlaqCurl φ x z01 μ ν
    set a3 := cellPlaqCurl φ x z11 μ ν
    nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
  have hsub_sum : (cellPlaqCurl φ x z00 μ ν) ^ 2 + (cellPlaqCurl φ x z10 μ ν) ^ 2 +
      (cellPlaqCurl φ x z01 μ ν) ^ 2 + (cellPlaqCurl φ x z11 μ ν) ^ 2 ≤
      ∑ ξ : Fin 4 → Bool, (cellPlaqCurl φ x ξ μ ν) ^ 2 := by
    have h10_00 : z10 ≠ z00 := fun h ↦
      Bool.false_ne_true (by simpa [z10, z00] using (congrFun h μ).symm)
    have h01_00 : z01 ≠ z00 := fun h ↦
      Bool.false_ne_true (by simpa [z01, z00] using (congrFun h ν).symm)
    have h01_10 : z01 ≠ z10 := fun h ↦
      Bool.false_ne_true (by simpa [z01, z10, z00, hμν] using congrFun h μ)
    have h11_00 : z11 ≠ z00 := fun h ↦
      Bool.false_ne_true (by simpa [z11, z00] using (congrFun h ν).symm)
    have h11_10 : z11 ≠ z10 := fun h ↦
      Bool.false_ne_true (by simpa [z11, z10, z00, hμν.symm] using (congrFun h ν).symm)
    have h11_01 : z11 ≠ z01 := fun h ↦
      Bool.false_ne_true (by simpa [z11, z10, z01, z00, hμν] using (congrFun h μ).symm)
    have heq4 : (cellPlaqCurl φ x z00 μ ν) ^ 2 + (cellPlaqCurl φ x z10 μ ν) ^ 2 +
        (cellPlaqCurl φ x z01 μ ν) ^ 2 + (cellPlaqCurl φ x z11 μ ν) ^ 2 =
        ∑ ξ ∈ ({z00, z10, z01, z11} : Finset (Fin 4 → Bool)), (cellPlaqCurl φ x ξ μ ν) ^ 2 := by
      rw [Finset.sum_insert (by simp [h10_00.symm, h01_00.symm, h11_00.symm]),
        Finset.sum_insert (by simp [h01_10.symm, h11_10.symm]),
        Finset.sum_insert (by simp [h11_01.symm]),
        Finset.sum_singleton]
      ring
    rw [heq4]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact h4sq.trans (mul_le_mul_of_nonneg_left hsub_sum (by norm_num))

private lemma pair_sq_le_sum_orientedPlanes (g : Fin 4 → Fin 4 → ℝ)
    (hanti : ∀ a b : Fin 4, g a b = -g b a) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (g μ ν) ^ 2 ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (g pq.1.1 pq.1.2) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let pq₀ : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(μ, ν), hlt⟩
    exact Finset.single_le_sum
      (f := fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ (g pq.1.1 pq.1.2) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ pq₀)
  · let pq₀ : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(ν, μ), hgt⟩
    have hsq : (g μ ν) ^ 2 = (g ν μ) ^ 2 := by rw [hanti μ ν, neg_sq]
    rw [hsq]
    exact Finset.single_le_sum
      (f := fun pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦ (g pq.1.1 pq.1.2) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ pq₀)

private lemma neg_two_add_sq_le_two_mul_bws (u v : ℝ) :
    (-(u + v)) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

private lemma cellRibbonStep_sq_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (x : Site4D Nc) {ζ : Fin 4 → Bool} {μ ν : Fin 4}
    (b : Bool) (hζμ : ζ μ = false) (hb_ne : b = true → ν ≠ μ) (hb_ζ : b = true → ζ ν = false) :
    (((bif b then cellVal φ x ζ ν else 0) +
        (cellVal φ x (Function.update ζ ν (b || ζ ν)) μ +
          cellVal φ x (Function.update (Function.update ζ ν (b || ζ ν)) μ true) μ) -
        (bif b then cellVal φ (shiftSite4D x μ) ζ ν else 0)) -
      (cellVal φ x ζ μ + cellVal φ x (Function.update ζ μ true) μ)) ^ 2 ≤
    4 * ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
  cases b
  · have hupd : Function.update ζ ν (false || ζ ν) = ζ := by
      funext ρ; by_cases h : ρ = ν <;> simp [h]
    simp only [Bool.cond_false, zero_add, sub_zero, hupd, sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hνμ : ν ≠ μ := hb_ne rfl
    have hζν : ζ ν = false := hb_ζ rfl
    simp only [Bool.cond_true, Bool.true_or]
    let ζ_μ := Function.update ζ μ true
    let ζ_ν := Function.update ζ ν true
    let ζ_νμ := Function.update ζ_ν μ true
    have hcomm_u : Function.update ζ_μ ν true = ζ_νμ := by
      funext ρ
      by_cases h1 : ρ = ν
      · subst h1
        dsimp only [ζ_μ, ζ_ν, ζ_νμ]
        rw [Function.update_self, Function.update_of_ne hνμ, Function.update_self]
      · by_cases h2 : ρ = μ
        · subst h2; simp [ζ_μ, ζ_ν, ζ_νμ, h1]
        · simp [ζ_μ, ζ_ν, ζ_νμ, h1, h2]
    have hanti_curl : ∀ (ξ : Fin 4 → Bool) (a b : Fin 4),
        cellPlaqCurl φ x ξ a b = -cellPlaqCurl φ x ξ b a := by
      intro ξ a b
      unfold cellPlaqCurl
      abel
    have hcurl1_sq := pair_sq_le_sum_orientedPlanes (cellPlaqCurl φ x ζ)
      (hanti_curl ζ) hνμ.symm
    have hcurl2_sq := pair_sq_le_sum_orientedPlanes (cellPlaqCurl φ x ζ_μ)
      (hanti_curl ζ_μ) hνμ.symm
    have hstep_eq : ((cellVal φ x ζ ν + (cellVal φ x ζ_ν μ + cellVal φ x ζ_νμ μ) -
          cellVal φ (shiftSite4D x μ) ζ ν) -
        (cellVal φ x ζ μ + cellVal φ x ζ_μ μ)) =
        -(cellPlaqCurl φ x ζ μ ν + cellPlaqCurl φ x ζ_μ μ ν) := by
      have hs1 : shiftCellSite x ζ μ = x ∧ shiftCellParity ζ μ = ζ_μ := by
        refine ⟨by simp [shiftCellSite, hζμ], ?_⟩
        funext ρ; by_cases h : ρ = μ <;> simp [shiftCellParity, ζ_μ, h, hζμ]
      have hs2 : shiftCellSite x ζ ν = x ∧ shiftCellParity ζ ν = ζ_ν := by
        refine ⟨by simp [shiftCellSite, hζν], ?_⟩
        funext ρ; by_cases h : ρ = ν <;> simp [shiftCellParity, ζ_ν, h, hζν]
      have hs3 : shiftCellSite x ζ_μ μ = shiftSite4D x μ ∧ shiftCellParity ζ_μ μ = ζ := by
        refine ⟨by simp [shiftCellSite, ζ_μ], ?_⟩
        funext ρ; by_cases h : ρ = μ <;> simp [shiftCellParity, ζ_μ, h, hζμ]
      have hs4 : shiftCellSite x ζ_μ ν = x ∧ shiftCellParity ζ_μ ν = ζ_νμ := by
        refine ⟨by simp [shiftCellSite, ζ_μ, hνμ, hζν], ?_⟩
        rw [← hcomm_u]; funext ρ; by_cases h : ρ = ν <;> simp [shiftCellParity, ζ_μ, h, hνμ, hζν]
      unfold cellPlaqCurl
      rw [hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2, hs4.1, hs4.2]
      abel
    change ((cellVal φ x ζ ν + (cellVal φ x ζ_ν μ + cellVal φ x ζ_νμ μ) -
          cellVal φ (shiftSite4D x μ) ζ ν) -
        (cellVal φ x ζ μ + cellVal φ x ζ_μ μ)) ^ 2 ≤ _
    rw [hstep_eq]
    have hsum_le1 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ζ pq.1.1 pq.1.2) ^ 2) ≤
        ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 :=
      Finset.single_le_sum
        (f := fun ξ : Fin 4 → Bool ↦ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ζ)
    have hsum_le2 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ζ_μ pq.1.1 pq.1.2) ^ 2) ≤
        ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 :=
      Finset.single_le_sum
        (f := fun ξ : Fin 4 → Bool ↦ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ζ_μ)
    have h2 := neg_two_add_sq_le_two_mul_bws (cellPlaqCurl φ x ζ μ ν) (cellPlaqCurl φ x ζ_μ μ ν)
    linarith [h2, hcurl1_sq, hcurl2_sq, hsum_le1, hsum_le2]

private lemma four_add_sq_le_bws (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma sum_stapledAvg_sub_cornerLong_sq_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    (∑ ℓ : Link4D Nc, (cellStapledAvg φ ℓ - cellCornerLong φ ℓ) ^ 2) ≤
      256 * ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
  have hpath_sq : ∀ (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool),
      η ∈ faceOffsets4D μ → ∀ σ : Equiv.Perm (Fin 4),
      (cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ)) ^ 2 ≤
        64 * ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
    intro x μ η hη σ
    have hημ : η μ = false := (Finset.mem_filter.mp hη).2
    have hb_ne : ∀ k : Fin 4, η (σ k) = true → σ k ≠ μ :=
      fun k hk heq ↦ Bool.false_ne_true (hημ.symm.trans (heq ▸ hk))
    let ζ0 : Fin 4 → Bool := fun _ ↦ false
    let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
    let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
    let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
    have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hζ1μ : ζ1 μ = false := by
      by_cases h : μ = σ 0
      · subst h; simp [ζ1, ζ0, hημ]
      · simp [ζ1, ζ0, h]
    have hζ2μ : ζ2 μ = false := by
      by_cases h : μ = σ 1
      · subst h; simp [ζ2, hημ, hζ1μ]
      · simp [ζ2, h, hζ1μ]
    have hζ3μ : ζ3 μ = false := by
      by_cases h : μ = σ 2
      · subst h; simp [ζ3, hημ, hζ2μ]
      · simp [ζ3, h, hζ2μ]
    have hm1 : ζ1 = fwdMask1 η σ := by funext ρ; simp [ζ1, ζ0, fwdMask1]
    have hm2 : ζ2 = fwdMask2 η σ := by
      dsimp only [ζ2]; rw [hm1]; funext ρ; by_cases h : ρ = σ 1
      · subst h; simp [fwdMask2, fwdMask1, hne10]
      · simp [fwdMask2, h]
    have hm3 : ζ3 = fwdMask3 η σ := by
      dsimp only [ζ3]; rw [hm2]; funext ρ; by_cases h : ρ = σ 2
      · subst h; simp [fwdMask3, fwdMask2, fwdMask1, hne21, hne20]
      · simp [fwdMask3, h]
    have hm4 : Function.update ζ3 (σ 3) (η (σ 3) || ζ3 (σ 3)) = η := by
      rw [hm3]
      funext ρ
      have hsurj : ρ = σ 0 ∨ ρ = σ 1 ∨ ρ = σ 2 ∨ ρ = σ 3 := by
        obtain ⟨k, rfl⟩ := σ.surjective ρ
        fin_cases k <;> simp
      rcases hsurj with rfl | rfl | rfl | rfl
      · simp [fwdMask3, fwdMask2, fwdMask1, hne10.symm, hne20.symm, hne30.symm]
      · simp [fwdMask3, fwdMask2, hne21.symm, hne31.symm]
      · simp [fwdMask3, hne32.symm]
      · simp [fwdMask3, fwdMask2, fwdMask1, hne32, hne31, hne30]
    have hd0 := cellRibbonStep_sq_le φ x (ζ := ζ0) (μ := μ) (ν := σ 0) (η (σ 0))
      rfl (hb_ne 0) (fun _ ↦ rfl)
    have hd1 := cellRibbonStep_sq_le φ x (ζ := ζ1) (μ := μ) (ν := σ 1) (η (σ 1))
      hζ1μ (hb_ne 1) (fun _ ↦ by simp [ζ1, ζ0, hne10])
    have hd2 := cellRibbonStep_sq_le φ x (ζ := ζ2) (μ := μ) (ν := σ 2) (η (σ 2))
      hζ2μ (hb_ne 2) (fun _ ↦ by simp [ζ2, ζ1, ζ0, hne21, hne20])
    have hd3 := cellRibbonStep_sq_le φ x (ζ := ζ3) (μ := μ) (ν := σ 3) (η (σ 3))
      hζ3μ (hb_ne 3) (fun _ ↦ by simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30])
    let s0 := ((bif η (σ 0) then cellVal φ x ζ0 (σ 0) else 0) +
      (cellVal φ x ζ1 μ + cellVal φ x (Function.update ζ1 μ true) μ) -
      (bif η (σ 0) then cellVal φ (shiftSite4D x μ) ζ0 (σ 0) else 0)) -
      (cellVal φ x ζ0 μ + cellVal φ x (Function.update ζ0 μ true) μ)
    let s1 := ((bif η (σ 1) then cellVal φ x ζ1 (σ 1) else 0) +
      (cellVal φ x ζ2 μ + cellVal φ x (Function.update ζ2 μ true) μ) -
      (bif η (σ 1) then cellVal φ (shiftSite4D x μ) ζ1 (σ 1) else 0)) -
      (cellVal φ x ζ1 μ + cellVal φ x (Function.update ζ1 μ true) μ)
    let s2 := ((bif η (σ 2) then cellVal φ x ζ2 (σ 2) else 0) +
      (cellVal φ x ζ3 μ + cellVal φ x (Function.update ζ3 μ true) μ) -
      (bif η (σ 2) then cellVal φ (shiftSite4D x μ) ζ2 (σ 2) else 0)) -
      (cellVal φ x ζ2 μ + cellVal φ x (Function.update ζ2 μ true) μ)
    let s3 := ((bif η (σ 3) then cellVal φ x ζ3 (σ 3) else 0) +
      (cellVal φ x (Function.update ζ3 (σ 3) (η (σ 3) || ζ3 (σ 3))) μ +
        cellVal φ x (Function.update (Function.update ζ3 (σ 3) (η (σ 3) || ζ3 (σ 3))) μ true) μ) -
      (bif η (σ 3) then cellVal φ (shiftSite4D x μ) ζ3 (σ 3) else 0)) -
      (cellVal φ x ζ3 μ + cellVal φ x (Function.update ζ3 μ true) μ)
    have htel : cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ) = s0 + s1 + s2 + s3 := by
      dsimp only [s0, s1, s2, s3]
      rw [hm4]
      unfold cellStapledPath cellFwdTrans cellCornerLong
      dsimp only
      have hζ0 : (fun _ : Fin 4 ↦ false) = ζ0 := rfl
      rw [← hm1, ← hm2, ← hm3, hζ0]
      abel
    rw [htel]
    have h4 := four_add_sq_le_bws s0 s1 s2 s3
    linarith [hd0, hd1, hd2, hd3, h4]
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hlink : ∀ ℓ : Link4D Nc,
      (cellStapledAvg φ ℓ - cellCornerLong φ ℓ) ^ 2 ≤
        64 * ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ ℓ.1 ξ pq.1.1 pq.1.2) ^ 2 := by
    rintro ⟨x, μ⟩
    set C_x := 64 * ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2
    have hC_nn : 0 ≤ C_x := mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiff : cellStapledAvg φ (x, μ) - cellCornerLong φ (x, μ) =
        (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ)) := by
      unfold cellStapledAvg
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
        card_faceOffsets4D μ, nsmul_eq_mul]
      ring
    rw [hdiff]
    have habs_p : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
        |cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ)| ≤ Real.sqrt C_x := by
      intro η hη σ
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hpath_sq x μ η hη σ)
    have habs_avg : |(1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        (cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ))| ≤ Real.sqrt C_x := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 192)]
      calc (1 / 192 : ℝ) * |∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              (cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ))|
          ≤ (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
              |cellStapledPath φ (x, μ) η σ - cellCornerLong φ (x, μ)| := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), Real.sqrt C_x := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ habs_p η hη σ
        _ = Real.sqrt C_x := by
            simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D μ,
              nsmul_eq_mul]
            ring
    have hsq_le := sq_le_sq.mpr (habs_avg.trans (le_abs_self _))
    rwa [Real.sq_sqrt hC_nn] at hsq_le
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc (∑ μ : Fin 4, (cellStapledAvg φ (x, μ) - cellCornerLong φ (x, μ)) ^ 2)
      ≤ ∑ _μ : Fin 4, (64 * ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) :=
        Finset.sum_le_sum fun μ _ ↦ hlink (x, μ)
    _ = 256 * ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Positive lower sandwich ratio `min (c_lo / 24592) (a / 48)` for one `schurStepMat` step. -/
def schurStepLoConst (c_lo a : ℝ) : ℝ :=
  min (c_lo / 24592) (a / 48)

/-- **BWS1f (`schurStepMat_plaquette_sandwich`):**
    Two-sided coarse plaquette quadratic-form sandwich for `schurStepMat hNf a Q_f`: whenever `Q_f`
    satisfies `c_lo * coarsePlaqQuad Nf A ≤ quadFormMat Q_f A ≤ C_hi * coarsePlaqQuad Nf A`,
    `schurStepMat hNf a Q_f` is symmetric and satisfies
    `schurStepLoConst c_lo a * coarsePlaqQuad Nc B ≤ quadFormMat (schurStepMat hNf a Q_f) B ≤`
    `4 * C_hi * coarsePlaqQuad Nc B` (`0 < schurStepLoConst c_lo a`). -/
theorem schurStepMat_plaquette_sandwich {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a c_lo C_hi : ℝ}
    (ha : 0 < a) (hclo : 0 < c_lo)
    {Q_f : Matrix (Link4D Nf) (Link4D Nf) ℝ} (hQf : Q_f.IsHermitian)
    (hQ_lo : ∀ A : Link4D Nf → ℝ, c_lo * coarsePlaqQuad Nf A ≤ quadFormMat Q_f A)
    (hQ_hi : ∀ A : Link4D Nf → ℝ, quadFormMat Q_f A ≤ C_hi * coarsePlaqQuad Nf A) :
    0 < schurStepLoConst c_lo a ∧
    (schurStepMat hNf a Q_f).IsHermitian ∧
    ∀ B : Link4D Nc → ℝ,
      schurStepLoConst c_lo a * coarsePlaqQuad Nc B ≤
        quadFormMat (schurStepMat hNf a Q_f) B ∧
      quadFormMat (schurStepMat hNf a Q_f) B ≤ 4 * C_hi * coarsePlaqQuad Nc B := by
  obtain ⟨_, _, hSm_symm, hHs_coerc, hsq, _⟩ :=
    schurStepHessMat_complete_square hNf ha hclo hQf hQ_lo
  have hlo_pos : 0 < schurStepLoConst c_lo a := by
    unfold schurStepLoConst; exact lt_min (by positivity) (by positivity)
  refine ⟨hlo_pos, hSm_symm, fun B ↦ ⟨?_, ?_⟩⟩
  · let φ₀ := a • (schurStepHessMat hNf a Q_f)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)
    have h0 := hsq φ₀ B
    dsimp only at h0
    have hq0 : quadFormMat (schurStepHessMat hNf a Q_f) (φ₀ - φ₀) = 0 := by
      rw [sub_self]; unfold quadFormMat; simp
    have hfine_lo := hQ_lo ((nonTreeEmbedMat hNf).mulVec φ₀)
    rw [nonTreeEmbedMat_mulVec, quadFormMat_Fine_extendTreeZero_eq hNf φ₀] at hfine_lo
    set P := ∑ x : Site4D Nc, ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (cellPlaqCurl φ₀ x ξ pq.1.1 pq.1.2) ^ 2
    set W := ∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ₀ ℓ) ^ 2
    have h2split : ∀ (U₁ U₂ : Link4D Nc → ℝ),
        coarsePlaqQuad Nc (fun ℓ ↦ U₁ ℓ + U₂ ℓ) ≤
          2 * coarsePlaqQuad Nc U₁ + 2 * coarsePlaqQuad Nc U₂ := by
      intro U₁ U₂
      unfold coarsePlaqQuad
      have hp : ∀ p : Plaquette4D Nc,
          (linPlaqCurl (fun ℓ ↦ U₁ ℓ + U₂ ℓ) p) ^ 2 ≤
            2 * (linPlaqCurl U₁ p) ^ 2 + 2 * (linPlaqCurl U₂ p) ^ 2 := by
        intro p
        have hlin : linPlaqCurl (fun ℓ ↦ U₁ ℓ + U₂ ℓ) p =
            linPlaqCurl U₁ p + linPlaqCurl U₂ p := by
          unfold linPlaqCurl; dsimp only; ring
        rw [hlin]
        nlinarith [sq_nonneg (linPlaqCurl U₁ p - linPlaqCurl U₂ p)]
      calc (∑ p : Plaquette4D Nc, (linPlaqCurl (fun ℓ ↦ U₁ ℓ + U₂ ℓ) p) ^ 2)
          ≤ ∑ p : Plaquette4D Nc, (2 * (linPlaqCurl U₁ p) ^ 2 + 2 * (linPlaqCurl U₂ p) ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ hp p
        _ = 2 * (∑ p, (linPlaqCurl U₁ p) ^ 2) + 2 * (∑ p, (linPlaqCurl U₂ p) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hB_eq : B = fun ℓ ↦ (B ℓ - cellStapledAvg φ₀ ℓ) + cellStapledAvg φ₀ ℓ :=
      funext fun ℓ ↦ by ring
    have havg_eq : cellStapledAvg φ₀ =
        fun ℓ ↦ (cellStapledAvg φ₀ ℓ - cellCornerLong φ₀ ℓ) + cellCornerLong φ₀ ℓ :=
      funext fun ℓ ↦ by ring
    have hc1 : coarsePlaqQuad Nc (fun ℓ ↦ B ℓ - cellStapledAvg φ₀ ℓ) ≤ 24 * W :=
      coarsePlaqQuad_le_24_link_sq _
    have hc2 : coarsePlaqQuad Nc (fun ℓ ↦ cellStapledAvg φ₀ ℓ - cellCornerLong φ₀ ℓ) ≤
        24 * (256 * P) :=
      (coarsePlaqQuad_le_24_link_sq _).trans
        (mul_le_mul_of_nonneg_left (sum_stapledAvg_sub_cornerLong_sq_le φ₀) (by norm_num))
    have hc3 : coarsePlaqQuad Nc (cellCornerLong φ₀) ≤ 4 * P :=
      coarsePlaqQuad_cellCornerLong_le φ₀
    have hc_avg : coarsePlaqQuad Nc (cellStapledAvg φ₀) ≤ 12296 * P := by
      have hsp := h2split (fun ℓ ↦ cellStapledAvg φ₀ ℓ - cellCornerLong φ₀ ℓ) (cellCornerLong φ₀)
      rw [← havg_eq] at hsp
      linarith
    have hc_B : coarsePlaqQuad Nc B ≤ 48 * W + 24592 * P := by
      have hsp := h2split (fun ℓ ↦ B ℓ - cellStapledAvg φ₀ ℓ) (cellStapledAvg φ₀)
      rw [← hB_eq] at hsp
      linarith
    have hm1 : schurStepLoConst c_lo a ≤ c_lo / 24592 := min_le_left _ _
    have hm2 : schurStepLoConst c_lo a ≤ a / 48 := min_le_right _ _
    have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc schurStepLoConst c_lo a * coarsePlaqQuad Nc B
        ≤ schurStepLoConst c_lo a * (48 * W + 24592 * P) :=
          mul_le_mul_of_nonneg_left hc_B hlo_pos.le
      _ ≤ a * W + c_lo * P := by nlinarith
      _ ≤ quadFormMat Q_f ((nonTreeEmbedMat hNf).mulVec φ₀) + a * W := by
          rw [nonTreeEmbedMat_mulVec]; linarith
      _ = quadFormMat (schurStepMat hNf a Q_f) B := by linarith [h0, hq0]
  · let φ_e := cellExitEmbed B
    have h_e := hsq φ_e B
    dsimp only at h_e
    have hw0 : (∑ ℓ : Link4D Nc, (B ℓ - cellStapledAvg φ_e ℓ) ^ 2) = 0 := by
      rw [cellStapledAvg_cellExitEmbed B]; simp
    have hHs_nn : 0 ≤ quadFormMat (schurStepHessMat hNf a Q_f)
        (φ_e - a • (schurStepHessMat hNf a Q_f)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)) :=
      (mul_nonneg (mul_pos (lt_min hclo one_pos) (nonTreeCoercivityConst_pos ha)).le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hHs_coerc _)
    have hfine_hi := hQ_hi ((nonTreeEmbedMat hNf).mulVec φ_e)
    have heq4 : C_hi * (4 * coarsePlaqQuad Nc B) = 4 * C_hi * coarsePlaqQuad Nc B := by ring
    rw [nonTreeEmbedMat_mulVec, quadFormMat_Fine_extendTreeZero_eq hNf φ_e,
      cellPlaqCurl_cellExitEmbed_sum B, heq4] at hfine_hi
    rw [nonTreeEmbedMat_mulVec, hw0, mul_zero, add_zero] at h_e
    linarith

private lemma shiftSite4D_eq_add_single_bws2 {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-! ## Section 2 (`BWS2`): Intrinsic Compact-Group Classical Variational Action `S_cl_step` -/

/-- Nonnegative single-plaquette Wilson deficit `∑_{p : Plaquette4D N} (s 1 - s (U_p))`. -/
def wilsonDeficit4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))

/-- `192`-path stapled wire deficit `∑_ℓ (1 / 192) ∑_{η, σ} (s 1 - s (Γ_{η,σ}(U; ℓ)⁻¹ * V ℓ))`
    induced directly by `stapledBlockKer`. -/
def stapledWireDeficit {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∑ ℓ : Link4D Nc, (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    (s 1 - s ((stapledPathHolonomy U ℓ η σ)⁻¹ * V ℓ))

/-- Step-`0` bare Wilson classical deficit action `S_cl_zero = wilsonDeficit4D`. -/
def S_cl_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  wilsonDeficit4D s U

/-- One-step nonlinear compact-group variational action
    `sInf { S_prev U + a₀ * stapledWireDeficit s U V | U : Link4D Nf → G }`. -/
def S_cl_step {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {G : Type*} [Group G]
    (s : G → ℝ) (a₀ : ℝ) (S_prev : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  sInf (Set.range fun U : Link4D Nf → G ↦ S_prev U + a₀ * stapledWireDeficit s U V)

/-- `k`-step iterated compact-group variational background action from `dyadicGrid Nc k` down to
    `Nc` under dimensionless sharpnesses `a_seq : Fin k → ℝ`. -/
def S_cl_iter {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {G : Type*} [Group G]
    (s : G → ℝ) : (k : ℕ) → (Fin k → ℝ) → (Link4D Nc → G) → ℝ
  | 0, _, V => S_cl_zero s V
  | k + 1, a_seq, V =>
    let S_above : (Link4D (dyadicGrid Nc 1) → G) → ℝ :=
      S_cl_iter (Nc := dyadicGrid Nc 1) s k (fun j ↦ a_seq j.succ)
    S_cl_step (Nf := dyadicGrid Nc 1) (Nc := Nc) s (a_seq 0) S_above V

/-- Lattice link-configuration shift `(shiftLinkConfig v V) e = V (e.1 + v, e.2)`. -/
def shiftLinkConfig {N : Fin 4 → ℕ} {G : Type*} (v : Site4D N) (V : Link4D N → G) :
    Link4D N → G :=
  fun e ↦ V (e.1 + v, e.2)

private lemma continuous_plaqHol4D_bws2 {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (p : Plaquette4D N) :
    Continuous fun U : Link4D N → G ↦ plaquetteHolonomy4D U p := by
  let x := p.1; let μ := p.2.1.1; let ν := p.2.1.2
  exact (((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
    (continuous_apply (shiftSite4D x ν, μ)).inv).mul (continuous_apply (x, ν)).inv

private lemma continuous_stapledWireDeficit_uncurry
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) :
    Continuous (fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦
      stapledWireDeficit s p.1 p.2) := by
  have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous (fun U : Link4D Nf → G ↦ condStepHol U y ν b) := by
    intro y ν b; cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hfwd : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U : Link4D Nf → G ↦ fwdTransPath U z η σ) := by
    intro z η σ
    unfold fwdTransPath
    exact (((hcond _ _ _).mul (hcond _ _ _)).mul (hcond _ _ _)).mul (hcond _ _ _)
  have hhol : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ) := by
    intro ℓ η σ
    unfold stapledPathHolonomy longTwoStep
    exact ((hfwd _ η σ).mul ((continuous_apply _).mul (continuous_apply _))).mul (hfwd _ η σ).inv
  unfold stapledWireDeficit
  refine continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)
  exact continuous_const.sub
    (hs.comp (((hhol ℓ η σ).comp continuous_fst).inv.mul
      ((continuous_apply ℓ).comp continuous_snd)))

private lemma continuous_stapledWireDeficit_left
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (V : Link4D Nc → G) :
    Continuous (fun U : Link4D Nf → G ↦ stapledWireDeficit s U V) := by
  have hcond : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      Continuous (fun U : Link4D Nf → G ↦ condStepHol U y ν b) := by
    intro y ν b; cases b
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hfwd : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U : Link4D Nf → G ↦ fwdTransPath U z η σ) := by
    intro z η σ; unfold fwdTransPath
    exact (((hcond _ _ _).mul (hcond _ _ _)).mul (hcond _ _ _)).mul (hcond _ _ _)
  have hhol : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ) := by
    intro ℓ η σ; unfold stapledPathHolonomy longTwoStep
    exact ((hfwd _ η σ).mul ((continuous_apply _).mul (continuous_apply _))).mul (hfwd _ η σ).inv
  unfold stapledWireDeficit
  refine continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)
  exact continuous_const.sub (hs.comp ((hhol ℓ η σ).inv.mul continuous_const))

private lemma stapledWireDeficit_one_left {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] (s : G → ℝ) (V : Link4D Nc → G) :
    stapledWireDeficit (Nf := Nf) s (fun _ ↦ 1) V =
      ∑ ℓ : Link4D Nc, (s 1 - s (V ℓ)) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold stapledWireDeficit
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hhol1 : ∀ η σ, stapledPathHolonomy (fun _ : Link4D Nf ↦ (1 : G)) ℓ η σ = 1 := by
    intro η σ
    unfold stapledPathHolonomy fwdTransPath longTwoStep condStepHol
    cases η (σ 0) <;> cases η (σ 1) <;> cases η (σ 2) <;> cases η (σ 3) <;> simp
  simp_rw [hhol1, inv_one, one_mul, Finset.sum_const, Finset.card_univ, hcard_perm,
    card_faceOffsets4D ℓ.2, nsmul_eq_mul]
  ring

private lemma stapledWireDeficit_gaugeTransform {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (g : Site4D Nf → G) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledWireDeficit s (gaugeTransform4D g U) (gaugeTransform4D (coarseGaugeOf g) V) =
      stapledWireDeficit s U V := by
  unfold stapledWireDeficit
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [stapledPathHolonomy_gaugeTransform hNf g U ℓ η σ]
  unfold gaugeTransform4D
  set a₁ := coarseGaugeOf g ℓ.1
  set b₁ := coarseGaugeOf g (shiftSite4D ℓ.1 ℓ.2)
  set Γ := stapledPathHolonomy U ℓ η σ
  have hgrp : (a₁ * Γ * b₁⁻¹)⁻¹ * (a₁ * V ℓ * b₁⁻¹) = b₁ * (Γ⁻¹ * V ℓ) * b₁⁻¹ := by group
  rw [hgrp, hs_conj]

private lemma shiftLinkConfig_eq_shiftConfig {N : Fin 4 → ℕ} {G : Type*} [MeasurableSpace G]
    (v : Site4D N) (V : Link4D N → G) :
    shiftLinkConfig v V = Aperanton.Peristrophe.shiftConfig (-v) V := by
  funext ⟨x, μ⟩
  have hx : x = (x + v) + (-v) := by abel
  conv_rhs => rw [hx, Aperanton.Peristrophe.shiftConfig_apply]
  rfl

private lemma dblSite4D_neg {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) :
    dblSite4D (Nf := Nf) (-v) = -dblSite4D (Nf := Nf) v := by
  funext μ
  change ((2 * (-v μ).val : ℕ) : ZMod (Nf μ)) = -((2 * (v μ).val : ℕ) : ZMod (Nf μ))
  by_cases hv0 : v μ = 0
  · rw [hv0, neg_zero]
    have h0 : (0 : ZMod (Nc μ)).val = 0 := ZMod.val_zero
    rw [h0]; simp
  · have hn : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
    have hpos : 0 < (v μ).val :=
      Nat.pos_of_ne_zero fun h ↦ hv0 ((ZMod.val_eq_zero (v μ)).mp h)
    have hlt_v : (v μ).val < Nc μ := ZMod.val_lt (v μ)
    have hval_neg : (-v μ).val = Nc μ - (v μ).val := by
      rw [ZMod.neg_val' (v μ), Nat.mod_eq_of_lt (by omega)]
    have hmul : 2 * ((-v μ).val) + 2 * (v μ).val = Nf μ := by
      rw [hNf μ]; omega
    have hc := congrArg (fun m : ℕ ↦ (m : ZMod (Nf μ))) hmul
    simp only [Nat.cast_add, ZMod.natCast_self] at hc
    exact eq_neg_of_add_eq_zero_left hc

private lemma stapledWireDeficit_shiftLinkConfig {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [Group G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (v : Site4D Nc) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledWireDeficit s (shiftLinkConfig (dblSite4D (Nf := Nf) v) U) (shiftLinkConfig v V) =
      stapledWireDeficit s U V := by
  have hdbl_add : ∀ y : Site4D Nc,
      dblSite4D (Nf := Nf) (y + v) = dblSite4D (Nf := Nf) y + dblSite4D (Nf := Nf) v := by
    intro y; funext ρ
    have hn : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
    unfold dblSite4D
    simp only [Pi.add_apply]
    rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
    · have hy0 : (y ρ).val = 0 := by have := ZMod.val_lt (y ρ); omega
      have hv0 : (v ρ).val = 0 := by have := ZMod.val_lt (v ρ); omega
      have hyv0 : (y ρ + v ρ).val = 0 := by have := ZMod.val_lt (y ρ + v ρ); omega
      rw [hy0, hv0, hyv0]; simp
    · have : Fact (1 < Nc ρ) := ⟨by omega⟩
      rw [ZMod.val_add]
      let m := (y ρ).val + (v ρ).val
      have hdiv : m % Nc ρ + Nc ρ * (m / Nc ρ) = m := Nat.mod_add_div m (Nc ρ)
      have hmul : 2 * (m % Nc ρ) + Nf ρ * (m / Nc ρ) = 2 * (y ρ).val + 2 * (v ρ).val := by
        rw [hNf ρ]; dsimp [m] at hdiv ⊢; linarith
      have hc := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
      push_cast at hc ⊢
      rw [ZMod.natCast_self, zero_mul, add_zero] at hc
      exact hc
  let w_f := dblSite4D (Nf := Nf) v
  have hcond_sh : ∀ (z : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepSite (z + w_f) ν b = condStepSite z ν b + w_f ∧
      condStepHol U (z + w_f) ν b = condStepHol (shiftLinkConfig w_f U) z ν b := by
    intro z ν b
    cases b
    · simp [condStepSite, condStepHol]
    · simp only [condStepSite, condStepHol, Bool.cond_true]
      have hsh : shiftSite4D (z + w_f) ν = shiftSite4D z ν + w_f := by
        funext ρ; by_cases h : ρ = ν
        · subst h; unfold shiftSite4D; simp only [Pi.add_apply, Function.update_self]
          exact add_right_comm _ _ _
        · simp [shiftSite4D, h]
      exact ⟨hsh, rfl⟩
  have hfwd_sh : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath U (z + w_f) η σ = fwdTransPath (shiftLinkConfig w_f U) z η σ := by
    intro z η σ
    unfold fwdTransPath; dsimp only
    obtain ⟨hs0, hh0⟩ := hcond_sh z (σ 0) (η (σ 0))
    obtain ⟨hs1, hh1⟩ := hcond_sh (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
    obtain ⟨hs2, hh2⟩ := hcond_sh
      (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))
    obtain ⟨_, hh3⟩ := hcond_sh
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2))) (σ 3) (η (σ 3))
    rw [hh0, hs0, hh1, hs1, hh2, hs2, hh3]
  have hhol_sh : ∀ (x : Site4D Nc) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy (shiftLinkConfig w_f U) (x, μ) η σ =
        stapledPathHolonomy U (x + v, μ) η σ := by
    intro x μ η σ
    have hblk : blockSite4D (Nf := Nf) (x + v) η = blockSite4D (Nf := Nf) x η + w_f := by
      unfold blockSite4D; rw [hdbl_add x]; dsimp [w_f]; abel
    have hsh_c : shiftSite4D (x + v) μ = shiftSite4D x μ + v := by
      funext ρ; by_cases h : ρ = μ
      · subst h; unfold shiftSite4D; simp only [Pi.add_apply, Function.update_self]
        exact add_right_comm _ _ _
      · simp [shiftSite4D, h]
    have hsh_f : shiftSite4D (blockSite4D (Nf := Nf) x η + w_f) μ =
        shiftSite4D (blockSite4D (Nf := Nf) x η) μ + w_f := by
      funext ρ; by_cases h : ρ = μ
      · subst h; unfold shiftSite4D; simp only [Pi.add_apply, Function.update_self]
        exact add_right_comm _ _ _
      · simp [shiftSite4D, h]
    unfold stapledPathHolonomy longTwoStep
    dsimp only
    rw [hsh_c, hdbl_add x, hdbl_add (shiftSite4D x μ), hblk, hsh_f,
      ← hfwd_sh (dblSite4D x) η σ, ← hfwd_sh (dblSite4D (shiftSite4D x μ)) η σ]
    rfl
  unfold stapledWireDeficit
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Equiv.sum_comp (Equiv.addRight v)
      (fun y : Site4D Nc ↦ ∑ μ : Fin 4, (1 / 192 : ℝ) *
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (s 1 - s ((stapledPathHolonomy U (y, μ) η σ)⁻¹ * V (y, μ))))]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hhol_sh x μ η σ]; rfl

private lemma continuous_sInf_compact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [TopologicalSpace Y] {F : X × Y → ℝ} (hF : Continuous F) :
    Continuous (fun y : Y ↦ sInf (Set.range fun x : X ↦ F (x, y))) := by
  let g : Y → ℝ := fun y ↦ sInf (Set.range fun x : X ↦ F (x, y))
  have hatt : ∀ y : Y, ∃ x₀ : X, IsLeast (Set.range fun x : X ↦ F (x, y)) (F (x₀, y)) ∧
      g y = F (x₀, y) := by
    intro y
    have hfy : Continuous (fun x : X ↦ F (x, y)) := hF.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfy.continuousOn
    have hleast : IsLeast (Set.range fun x : X ↦ F (x, y)) (F (x₀, y)) :=
      ⟨⟨x₀, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hmin (Set.mem_univ x)⟩
    exact ⟨x₀, hleast, hleast.csInf_eq⟩
  rw [continuous_iff_continuousAt]
  intro y₀
  change Tendsto g (𝓝 y₀) (𝓝 (g y₀))
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hopen : IsOpen {p : X × Y | b < F p} := isOpen_lt continuous_const hF
    have hmem_all : ∀ x : X, (x, y₀) ∈ {p : X × Y | b < F p} := by
      intro x
      obtain ⟨_, hleast, heq⟩ := hatt y₀
      exact hb.trans_le (heq ▸ hleast.2 ⟨x, rfl⟩)
    have hnhds_pair : ∀ x : X, ∃ (A : Set X) (B : Set Y),
        IsOpen A ∧ x ∈ A ∧ B ∈ 𝓝 y₀ ∧ A ×ˢ B ⊆ {p : X × Y | b < F p} := by
      intro x
      obtain ⟨A, hA_nhds, B, hB_nhds, hsub⟩ :=
        mem_nhds_prod_iff.mp (hopen.mem_nhds (hmem_all x))
      obtain ⟨A₀, hA₀_sub, hA₀_open, hxA₀⟩ := mem_nhds_iff.mp hA_nhds
      exact ⟨A₀, B, hA₀_open, hxA₀, hB_nhds,
        (Set.prod_mono hA₀_sub Set.Subset.rfl).trans hsub⟩
    choose A B hA_open hxA hB_nhds hAB_sub using hnhds_pair
    obtain ⟨t, _, hcov⟩ := isCompact_univ.elim_nhds_subcover A
      fun x _ ↦ (hA_open x).mem_nhds (hxA x)
    have hB_inter : (⋂ x ∈ t, B x) ∈ 𝓝 y₀ := (biInter_finset_mem t).mpr fun x _ ↦ hB_nhds x
    filter_upwards [hB_inter] with y hy
    obtain ⟨x_y, _, heq_y⟩ := hatt y
    obtain ⟨x_i, hxi_t, hxy_in⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x_y))
    have hy_in : y ∈ B x_i := Set.mem_iInter₂.mp hy x_i hxi_t
    rw [heq_y]
    exact hAB_sub x_i ⟨hxy_in, hy_in⟩
  · obtain ⟨x₀, _, heq₀⟩ := hatt y₀
    have hfy : Continuous (fun y : Y ↦ F (x₀, y)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    have hb₀ : y₀ ∈ {y : Y | F (x₀, y) < b} := by
      change F (x₀, y₀) < b
      linarith
    have hlt_nhds : {y : Y | F (x₀, y) < b} ∈ 𝓝 y₀ :=
      (isOpen_lt hfy continuous_const).mem_nhds hb₀
    filter_upwards [hlt_nhds] with y hy
    obtain ⟨_, hleast_y, heq_y⟩ := hatt y
    exact (heq_y ▸ hleast_y.2 ⟨x₀, rfl⟩).trans_lt hy

/-- **BWS2a (`S_cl_step_attained_cont_gauge_shift_and_bounds`):**
    Complete structural theorem for one-step variational background action `S_cl_step`:
    attainment on compact `Link4D Nf → G`, continuity, nonnegativity, vacuum vanishing,
    exact non-abelian `gaugeTransform4D` invariance, shift invariance, `U = 1` wire ceiling,
    and `k`-independent single-link `Measure.OscBound` `≤ 2 * a₀ * s 1`. -/
theorem S_cl_step_attained_cont_gauge_shift_and_bounds
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs_max : ∀ u : G, s u ≤ s 1) (hs_min : ∀ u : G, -s 1 ≤ s u)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {S_prev : (Link4D Nf → G) → ℝ} (hSp_cont : Continuous S_prev)
    (hSp_nn : ∀ U, 0 ≤ S_prev U) (hSp_vac : S_prev (fun _ ↦ 1) = 0)
    (hSp_gauge : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      S_prev (gaugeTransform4D g U) = S_prev U)
    (hSp_shift : ∀ (w : Site4D Nf) (U : Link4D Nf → G),
      S_prev (shiftLinkConfig w U) = S_prev U) :
    (∀ V : Link4D Nc → G, ∃ U₀ : Link4D Nf → G,
      S_cl_step s a₀ S_prev V = S_prev U₀ + a₀ * stapledWireDeficit s U₀ V) ∧
    Continuous (S_cl_step (Nc := Nc) s a₀ S_prev) ∧
    (∀ V : Link4D Nc → G, 0 ≤ S_cl_step s a₀ S_prev V) ∧
    S_cl_step (Nc := Nc) s a₀ S_prev (fun _ ↦ 1) = 0 ∧
    (∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev (gaugeTransform4D g_c V) = S_cl_step s a₀ S_prev V) ∧
    (∀ (v : Site4D Nc) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev (shiftLinkConfig v V) = S_cl_step s a₀ S_prev V) ∧
    (∀ V : Link4D Nc → G,
      S_cl_step s a₀ S_prev V ≤ a₀ * ∑ ℓ : Link4D Nc, (s 1 - s (V ℓ))) ∧
    Aperanton.Measure.OscBound (S_cl_step (Nc := Nc) s a₀ S_prev) (fun _ ↦ 2 * a₀ * s 1) := by
  let F : (Link4D Nf → G) × (Link4D Nc → G) → ℝ :=
    fun p ↦ S_prev p.1 + a₀ * stapledWireDeficit s p.1 p.2
  have hF_cont : Continuous F :=
    (hSp_cont.comp continuous_fst).add
      (continuous_const.mul (continuous_stapledWireDeficit_uncurry hs))
  have hwire_nn : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G), 0 ≤ stapledWireDeficit s U V :=
    fun U V ↦ Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sub_nonneg.mpr (hs_max _))
  have hatt : ∀ V : Link4D Nc → G, ∃ U₀ : Link4D Nf → G,
      IsLeast (Set.range fun U ↦ F (U, V)) (F (U₀, V)) ∧
      S_cl_step s a₀ S_prev V = F (U₀, V) := by
    intro V
    have hfV : Continuous (fun U : Link4D Nf → G ↦ F (U, V)) :=
      hSp_cont.add (continuous_const.mul (continuous_stapledWireDeficit_left hs V))
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfV.continuousOn
    have hleast : IsLeast (Set.range fun U ↦ F (U, V)) (F (U₀, V)) :=
      ⟨⟨U₀, rfl⟩, by rintro _ ⟨U, rfl⟩; exact hmin (Set.mem_univ U)⟩
    exact ⟨U₀, hleast, hleast.csInf_eq⟩
  have hle_pt : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev V ≤ F (U, V) := by
    intro U V
    obtain ⟨U₀, hleast, heq⟩ := hatt V
    rw [heq]; exact hleast.2 ⟨U, rfl⟩
  have hnn : ∀ V : Link4D Nc → G, 0 ≤ S_cl_step s a₀ S_prev V := by
    intro V
    obtain ⟨U₀, _, heq⟩ := hatt V
    rw [heq]
    exact add_nonneg (hSp_nn U₀) (mul_nonneg ha₀ (hwire_nn U₀ V))
  have hvac : S_cl_step (Nc := Nc) s a₀ S_prev (fun _ ↦ 1) = 0 := by
    refine le_antisymm ?_ (hnn _)
    have h1 := hle_pt (fun _ ↦ 1) (fun _ ↦ 1)
    dsimp [F] at h1
    rw [hSp_vac, stapledWireDeficit_one_left] at h1
    simpa using h1
  have hgauge_le : ∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev (gaugeTransform4D g_c V) ≤ S_cl_step s a₀ S_prev V := by
    intro g_c V
    obtain ⟨U₀, _, heq⟩ := hatt V
    let g_f : Site4D Nf → G := fineLiftGauge g_c
    have h1 := hle_pt (gaugeTransform4D g_f U₀) (gaugeTransform4D g_c V)
    dsimp [F] at h1
    have hcg : coarseGaugeOf (Nc := Nc) g_f = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
    rw [hSp_gauge g_f U₀, ← hcg, stapledWireDeficit_gaugeTransform hNf hs_conj g_f U₀ V] at h1
    rw [hcg] at h1
    linarith [heq]
  have hgauge : ∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev (gaugeTransform4D g_c V) = S_cl_step s a₀ S_prev V := by
    intro g_c V
    refine le_antisymm (hgauge_le g_c V) ?_
    have hinv : gaugeTransform4D (fun x ↦ (g_c x)⁻¹) (gaugeTransform4D g_c V) = V := by
      funext ℓ; unfold gaugeTransform4D; dsimp only; group
    simpa [hinv] using hgauge_le (fun x ↦ (g_c x)⁻¹) (gaugeTransform4D g_c V)
  have hshift_le : ∀ (v : Site4D Nc) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev (shiftLinkConfig v V) ≤ S_cl_step s a₀ S_prev V := by
    intro v V
    obtain ⟨U₀, _, heq⟩ := hatt V
    have h1 := hle_pt (shiftLinkConfig (dblSite4D (Nf := Nf) v) U₀) (shiftLinkConfig v V)
    dsimp [F] at h1
    rw [hSp_shift _ U₀, stapledWireDeficit_shiftLinkConfig hNf s v U₀ V] at h1
    linarith [heq]
  have hshift : ∀ (v : Site4D Nc) (V : Link4D Nc → G),
      S_cl_step s a₀ S_prev (shiftLinkConfig v V) = S_cl_step s a₀ S_prev V := by
    intro v V
    refine le_antisymm (hshift_le v V) ?_
    have hinv : shiftLinkConfig (-v) (shiftLinkConfig v V) = V := by
      funext ⟨x, μ⟩; change V ((x + -v) + v, μ) = V (x, μ); simp
    simpa [hinv] using hshift_le (-v) (shiftLinkConfig v V)
  have hwire_ceil : ∀ V : Link4D Nc → G,
      S_cl_step s a₀ S_prev V ≤ a₀ * ∑ ℓ : Link4D Nc, (s 1 - s (V ℓ)) := by
    intro V
    have h1 := hle_pt (fun _ ↦ 1) V
    dsimp [F] at h1
    rwa [hSp_vac, zero_add, stapledWireDeficit_one_left] at h1
  have hosc : Aperanton.Measure.OscBound (S_cl_step (Nc := Nc) s a₀ S_prev)
      (fun _ ↦ 2 * a₀ * s 1) := by
    intro ℓ₀ V g₁ g₂
    have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    have hdiff_wire : ∀ (U : Link4D Nf → G) (u₁ u₂ : G),
        stapledWireDeficit s U (Function.update V ℓ₀ u₁) -
          stapledWireDeficit s U (Function.update V ℓ₀ u₂) ≤ 2 * s 1 := by
      intro U u₁ u₂
      unfold stapledWireDeficit
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ℓ₀]
      · simp only [Function.update_self, ← mul_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ η ∈ faceOffsets4D ℓ₀.2, ∀ σ : Equiv.Perm (Fin 4),
            (s 1 - s ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * u₁)) -
              (s 1 - s ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * u₂)) ≤ 2 * s 1 := by
          intro η _ σ
          have h1 := hs_min ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * u₁)
          have h2 := hs_max ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * u₂)
          linarith
        calc (1 / 192 : ℝ) * (∑ η ∈ faceOffsets4D ℓ₀.2, ∑ σ : Equiv.Perm (Fin 4),
              ((s 1 - s ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * u₁)) -
                (s 1 - s ((stapledPathHolonomy U ℓ₀ η σ)⁻¹ * u₂))))
            ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ₀.2, ∑ _σ : Equiv.Perm (Fin 4), (2 * s 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hterm η hη σ
          _ = 2 * s 1 := by
              simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ₀.2,
                nsmul_eq_mul]
              ring
      · intro ℓ _ hne
        simp [Function.update_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_univ ℓ₀) hnot
    have hside : ∀ (u₁ u₂ : G),
        S_cl_step s a₀ S_prev (Function.update V ℓ₀ u₁) -
          S_cl_step s a₀ S_prev (Function.update V ℓ₀ u₂) ≤ 2 * a₀ * s 1 := by
      intro u₁ u₂
      obtain ⟨U₂, _, heq₂⟩ := hatt (Function.update V ℓ₀ u₂)
      have h1 := hle_pt U₂ (Function.update V ℓ₀ u₁)
      have hw := mul_le_mul_of_nonneg_left (hdiff_wire U₂ u₁ u₂) ha₀
      dsimp [F] at h1 heq₂
      linarith
    exact abs_sub_le_iff.mpr ⟨hside g₁ g₂, hside g₂ g₁⟩
  exact ⟨fun V ↦ let ⟨U₀, _, heq⟩ := hatt V; ⟨U₀, heq⟩,
    continuous_sInf_compact hF_cont, hnn, hvac, hgauge, hshift, hwire_ceil, hosc⟩

/-- **BWS2b (`S_cl_step_treeEmbed_plaq_le`):**
    Exact non-abelian `treeEmbedCoarseConfig` identities:
    `stapledWireDeficit s (treeEmbedCoarseConfig hNf V) V = 0` for all `V : Link4D Nc → G`, and
    `wilsonDeficit4D s (treeEmbedCoarseConfig hNf V) = 4 * wilsonDeficit4D s V`,
    giving the gauge-invariant plaquette upper bound `S_cl_step s a₀ (wilsonDeficit4D s) V ≤`
    `4 * wilsonDeficit4D s V`. -/
theorem S_cl_step_treeEmbed_plaq_le {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s)
    {a₀ : ℝ} (V : Link4D Nc → G) :
    stapledWireDeficit s (treeEmbedCoarseConfig hNf V) V = 0 ∧
    wilsonDeficit4D s (treeEmbedCoarseConfig hNf V) = 4 * wilsonDeficit4D s V ∧
    S_cl_step (Nf := Nf) (Nc := Nc) s a₀ (wilsonDeficit4D s) V ≤ 4 * wilsonDeficit4D s V := by
  let U_e := treeEmbedCoarseConfig hNf V
  have hUe_blk : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (ρ : Fin 4),
      U_e (blockSite4D (Nf := Nf) z ζ, ρ) = if ζ ρ = true then V (z, ρ) else 1 := by
    intro z ζ ρ
    dsimp [U_e]; unfold treeEmbedCoarseConfig
    change (if ((blockSiteEquiv hNf).symm (blockSiteEquiv hNf (z, ζ))).2 ρ = true then
      V (((blockSiteEquiv hNf).symm (blockSiteEquiv hNf (z, ζ))).1, ρ) else 1) = _
    rw [Equiv.symm_apply_apply]
  have hsh_cell : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (ρ : Fin 4),
      shiftSite4D (blockSite4D (Nf := Nf) z ζ) ρ =
        blockSite4D (Nf := Nf) (shiftCellSite z ζ ρ) (shiftCellParity ζ ρ) := by
    intro z ζ ρ; funext τ
    by_cases hτ : τ = ρ
    · subst hτ
      cases hζ : ζ τ
      · simp [shiftCellSite, shiftCellParity, hζ, shiftSite4D, blockSite4D, dblSite4D,
          fineOffset, boolStep]
      · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
            blockSite4D (Nf := Nf) y η τ =
              ((2 * (y τ).val + boolStep (η τ) : ℕ) : ZMod (Nf τ)) := by
          intro y η
          simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
        simp only [shiftCellSite, shiftCellParity, hζ, Bool.cond_true, Bool.not_true,
          shiftSite4D, Function.update_self]
        rw [hL, hL]
        simp only [Function.update_self, hζ, boolStep, Bool.cond_true, Bool.cond_false]
        let m : ℕ := (z τ).val + 1
        have hval_add : (z τ + 1).val = m % Nc τ := by
          rcases eq_or_ne (Nc τ) 1 with h1 | hne1
          · have hz10 : (z τ + 1).val = 0 := by have := ZMod.val_lt (z τ + 1); omega
            rw [hz10, h1, Nat.mod_one]
          · have : Fact (1 < Nc τ) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne (Nc τ)); omega⟩
            rw [ZMod.val_add, ZMod.val_one]
        rw [hval_add]
        have hdiv : m % Nc τ + Nc τ * (m / Nc τ) = m := Nat.mod_add_div m (Nc τ)
        have hmul : 2 * (m % Nc τ) + Nf τ * (m / Nc τ) = 2 * (z τ).val + 2 := by
          rw [hNf τ]; dsimp [m] at hdiv ⊢; linarith
        have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf τ))) hmul
        push_cast at hcast ⊢
        rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
        linear_combination -hcast
    · cases hζ : ζ ρ <;>
        simp [shiftCellSite, shiftCellParity, hζ, shiftSite4D, hτ, blockSite4D, dblSite4D,
          fineOffset]
  have hcond_step : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool) (ν : Fin 4), ζ ν = false →
      ∀ b : Bool,
        condStepSite (blockSite4D (Nf := Nf) z ζ) ν b =
          blockSite4D (Nf := Nf) z (Function.update ζ ν b) ∧
        condStepHol U_e (blockSite4D (Nf := Nf) z ζ) ν b = 1 := by
    intro z ζ ν hζ b
    cases b
    · refine ⟨?_, rfl⟩
      simp only [condStepSite, Bool.cond_false]
      have hu : Function.update ζ ν false = ζ := by
        funext ρ; by_cases h : ρ = ν <;> simp [h, hζ]
      rw [hu]
    · simp only [condStepSite, condStepHol, Bool.cond_true]
      rw [hsh_cell z ζ ν, hUe_blk]
      simp [shiftCellSite, shiftCellParity, hζ]
  have hfwd1 : ∀ (z : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath U_e (dblSite4D (Nf := Nf) z) η σ = 1 := by
    intro z η σ
    have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    have hf1 : fwdMask1 η σ (σ 1) = false := by simp [fwdMask1, hne10]
    have hf2 : fwdMask2 η σ (σ 2) = false := by simp [fwdMask2, fwdMask1, hne21, hne20]
    have hf3 : fwdMask3 η σ (σ 3) = false := by
      simp [fwdMask3, fwdMask2, fwdMask1, hne32, hne31, hne30]
    have hy0 : dblSite4D (Nf := Nf) z = blockSite4D (Nf := Nf) z (fun _ ↦ false) := by
      funext ρ; unfold blockSite4D fineOffset boolStep; simp
    obtain ⟨hs0, hh0⟩ := hcond_step z (fun _ ↦ false) (σ 0) rfl (η (σ 0))
    obtain ⟨hs1, hh1⟩ := hcond_step z (fwdMask1 η σ) (σ 1) hf1 (η (σ 1))
    obtain ⟨hs2, hh2⟩ := hcond_step z (fwdMask2 η σ) (σ 2) hf2 (η (σ 2))
    obtain ⟨_, hh3⟩ := hcond_step z (fwdMask3 η σ) (σ 3) hf3 (η (σ 3))
    unfold fwdTransPath
    dsimp only
    rw [hy0, hs0, hh0]
    change 1 * condStepHol U_e (blockSite4D z (fwdMask1 η σ)) (σ 1) (η (σ 1)) *
      condStepHol U_e (condStepSite (blockSite4D z (fwdMask1 η σ)) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)) *
      condStepHol U_e
        (condStepSite (condStepSite (blockSite4D z (fwdMask1 η σ)) (σ 1) (η (σ 1)))
          (σ 2) (η (σ 2))) (σ 3) (η (σ 3)) = 1
    rw [hs1, hh1]
    change 1 * 1 * condStepHol U_e (blockSite4D z (fwdMask2 η σ)) (σ 2) (η (σ 2)) *
      condStepHol U_e (condStepSite (blockSite4D z (fwdMask2 η σ)) (σ 2) (η (σ 2)))
        (σ 3) (η (σ 3)) = 1
    rw [hs2, hh2]
    change 1 * 1 * 1 * condStepHol U_e (blockSite4D z (fwdMask3 η σ)) (σ 3) (η (σ 3)) = 1
    rw [hh3]
    group
  have hwire0 : stapledWireDeficit s U_e V = 0 := by
    unfold stapledWireDeficit
    refine Finset.sum_eq_zero fun ⟨x, μ⟩ _ ↦ ?_
    have hp0 : ∀ η ∈ faceOffsets4D μ, ∀ σ : Equiv.Perm (Fin 4),
        s 1 - s ((stapledPathHolonomy U_e (x, μ) η σ)⁻¹ * V (x, μ)) = 0 := by
      intro η hη σ
      have hηf : η μ = false := (Finset.mem_filter.mp hη).2
      have hhol : stapledPathHolonomy U_e (x, μ) η σ = V (x, μ) := by
        unfold stapledPathHolonomy longTwoStep
        dsimp only
        rw [hfwd1, hfwd1, hsh_cell x η μ, hUe_blk, hUe_blk]
        simp [shiftCellSite, shiftCellParity, hηf]
      rw [hhol, inv_mul_cancel, sub_self]
    rw [Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun σ _ ↦ hp0 η hη σ, mul_zero]
  have hplaq4 : wilsonDeficit4D s U_e = 4 * wilsonDeficit4D s V := by
    unfold wilsonDeficit4D
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    rw [← Fintype.sum_equiv (blockSiteEquiv hNf)
      (fun xξ : Site4D Nc × (Fin 4 → Bool) ↦
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (s 1 - s (plaquetteHolonomy4D U_e (blockSite4D (Nf := Nf) xξ.1 xξ.2, pq))))
      (fun y : Site4D Nf ↦
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (s 1 - s (plaquetteHolonomy4D U_e (y, pq))))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨⟨μ, ν⟩, hlt⟩ _ ↦ ?_
    have hμν : μ ≠ ν := ne_of_lt hlt
    have hxi : ∀ ξ : Fin 4 → Bool,
        s 1 - s (plaquetteHolonomy4D U_e (blockSite4D (Nf := Nf) x ξ, ⟨(μ, ν), hlt⟩)) =
          if ξ μ = true ∧ ξ ν = true then
            s 1 - s (plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩))
          else 0 := by
      intro ξ
      unfold plaquetteHolonomy4D
      dsimp only
      rw [hsh_cell x ξ μ, hsh_cell x ξ ν, hUe_blk, hUe_blk, hUe_blk, hUe_blk]
      by_cases hμ : ξ μ = true <;> by_cases hν : ξ ν = true
      · have hp_μ : shiftCellParity ξ μ ν = true := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν.symm, hν]
        have hp_ν : shiftCellParity ξ ν μ = true := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν, hμ]
        have hs_μ : shiftCellSite x ξ μ = shiftSite4D x μ := by
          unfold shiftCellSite; rw [hμ]; rfl
        have hs_ν : shiftCellSite x ξ ν = shiftSite4D x ν := by
          unfold shiftCellSite; rw [hν]; rfl
        rw [hμ, hν, hp_μ, hp_ν, hs_μ, hs_ν]
        simp only [and_self, ↓reduceIte]
      · have hνf : ξ ν = false := Bool.eq_false_iff.mpr hν
        have hp_μ : shiftCellParity ξ μ ν = false := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν.symm, hνf]
        have hp_ν : shiftCellParity ξ ν μ = true := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν, hμ]
        have hs_ν : shiftCellSite x ξ ν = x := by unfold shiftCellSite; rw [hνf]; rfl
        rw [hμ, hνf, hp_μ, hp_ν, hs_ν]
        simp only [Bool.false_eq_true, and_false, ↓reduceIte]
        have hg : V (x, μ) * 1 * (V (x, μ))⁻¹ * (1 : G)⁻¹ = 1 := by group
        rw [hg, sub_self]
      · have hμf : ξ μ = false := Bool.eq_false_iff.mpr hμ
        have hp_μ : shiftCellParity ξ μ ν = true := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν.symm, hν]
        have hp_ν : shiftCellParity ξ ν μ = false := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν, hμf]
        have hs_μ : shiftCellSite x ξ μ = x := by unfold shiftCellSite; rw [hμf]; rfl
        rw [hμf, hν, hp_μ, hp_ν, hs_μ]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        have hg : (1 : G) * V (x, ν) * 1⁻¹ * (V (x, ν))⁻¹ = 1 := by group
        rw [hg, sub_self]
      · have hμf : ξ μ = false := Bool.eq_false_iff.mpr hμ
        have hνf : ξ ν = false := Bool.eq_false_iff.mpr hν
        have hp_μ : shiftCellParity ξ μ ν = false := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν.symm, hνf]
        have hp_ν : shiftCellParity ξ ν μ = false := by
          unfold shiftCellParity; rw [Function.update_of_ne hμν, hμf]
        rw [hμf, hνf, hp_μ, hp_ν]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        have hg : (1 : G) * 1 * 1⁻¹ * 1⁻¹ = 1 := by group
        rw [hg, sub_self]
    simp_rw [hxi]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_bool4_two_true hμν]
    push_cast; ring
  refine ⟨hwire0, hplaq4, ?_⟩
  have hfV : Continuous (fun U : Link4D Nf → G ↦
      wilsonDeficit4D s U + a₀ * stapledWireDeficit s U V) := by
    have hwd : Continuous (wilsonDeficit4D (N := Nf) s) := by
      unfold wilsonDeficit4D
      exact continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs.comp (continuous_plaqHol4D_bws2 p))
    exact hwd.add (continuous_const.mul (continuous_stapledWireDeficit_left hs V))
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfV.continuousOn
  have hleast : IsLeast
      (Set.range fun U ↦ wilsonDeficit4D s U + a₀ * stapledWireDeficit s U V)
      (wilsonDeficit4D s U₀ + a₀ * stapledWireDeficit s U₀ V) :=
    ⟨⟨U₀, rfl⟩, by rintro _ ⟨U, rfl⟩; exact hmin (Set.mem_univ U)⟩
  calc S_cl_step s a₀ (wilsonDeficit4D s) V
      = wilsonDeficit4D s U₀ + a₀ * stapledWireDeficit s U₀ V := hleast.csInf_eq
    _ ≤ wilsonDeficit4D s U_e + a₀ * stapledWireDeficit s U_e V := hleast.2 ⟨U_e, rfl⟩
    _ = 4 * wilsonDeficit4D s V := by rw [hwire0, hplaq4]; ring

private lemma coverSite4D_blockSite4D {L_c : ℕ} [NeZero L_c]
    (x : Site4D (boxFull4D L_c)) (η : Fin 4 → Bool) :
    coverSite4D (L_c := 2 * L_c) (blockSite4D (Nf := boxFull4D (2 * L_c)) x η) =
      blockSite4D (Nf := boxHalf4D (2 * L_c)) (coverSite4D x) η := by
  funext μ
  fin_cases μ
  · let x0 : ZMod (2 * L_c) := x 0
    let y0 : ZMod L_c := coverSite4D x 0
    have hc0 : y0.val = x0.val % L_c := by
      have hc : y0 = (x0.val : ZMod L_c) := by
        change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) x0 = (x0.val : ZMod L_c)
        conv_lhs => rw [← ZMod.natCast_zmod_val x0, map_natCast]
      rw [hc, ZMod.val_natCast]
    change ZMod.castHom (dvd_mul_left (2 * L_c) 2) (ZMod (2 * L_c))
        (((2 * x0.val : ℕ) : ZMod (2 * (2 * L_c))) +
          ((boolStep (η 0) : ℕ) : ZMod (2 * (2 * L_c)))) =
      ((2 * y0.val : ℕ) : ZMod (2 * L_c)) +
        ((boolStep (η 0) : ℕ) : ZMod (2 * L_c))
    rw [map_add, map_natCast, map_natCast, hc0]
    congr 1
    let r := x0.val % L_c
    let q := x0.val / L_c
    have hdiv : r + L_c * q = x0.val := Nat.mod_add_div x0.val L_c
    have hmul : 2 * x0.val = 2 * r + (2 * L_c) * q := by
      dsimp [r, q] at hdiv ⊢; linarith
    rw [hmul, Nat.cast_add, Nat.cast_mul (2 * L_c) q, ZMod.natCast_self, zero_mul, add_zero]
  · rfl
  · rfl
  · rfl

private lemma stapledWireDeficit_pullback_eq_two_mul {L_c : ℕ} [NeZero L_c] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D (boxHalf4D (2 * L_c)) → G) (V : Link4D (boxHalf4D L_c) → G) :
    stapledWireDeficit s (pullbackConfig4D U) (pullbackConfig4D V) =
      2 * stapledWireDeficit s U V := by
  have hcond : ∀ (y : Site4D (boxFull4D (2 * L_c))) (ν : Fin 4) (b : Bool),
      coverSite4D (L_c := 2 * L_c) (condStepSite y ν b) =
        condStepSite (coverSite4D (L_c := 2 * L_c) y) ν b ∧
      condStepHol (pullbackConfig4D U) y ν b =
        condStepHol U (coverSite4D (L_c := 2 * L_c) y) ν b := by
    intro y ν b; cases b
    · simp [condStepSite, condStepHol]
    · simp [condStepSite, condStepHol, coverSite4D_shiftSite4D, pullbackConfig4D]
  have hfwd : ∀ (z : Site4D (boxFull4D (2 * L_c))) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      fwdTransPath (pullbackConfig4D U) z η σ =
        fwdTransPath U (coverSite4D (L_c := 2 * L_c) z) η σ := by
    intro z η σ
    unfold fwdTransPath; dsimp only
    obtain ⟨hs0, hh0⟩ := hcond z (σ 0) (η (σ 0))
    obtain ⟨hs1, hh1⟩ := hcond (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))
    obtain ⟨hs2, hh2⟩ := hcond
      (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2))
    obtain ⟨_, hh3⟩ := hcond
      (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2))) (σ 3) (η (σ 3))
    rw [hh0, hh1, hs0, hh2, hs1, hs0, hh3, hs2, hs1, hs0]
  have hdbl : ∀ x : Site4D (boxFull4D L_c),
      coverSite4D (L_c := 2 * L_c) (dblSite4D (Nf := boxFull4D (2 * L_c)) x) =
        dblSite4D (Nf := boxHalf4D (2 * L_c)) (coverSite4D x) := by
    intro x
    have h0 := coverSite4D_blockSite4D x (fun _ ↦ false)
    have hb1 : blockSite4D (Nf := boxFull4D (2 * L_c)) x (fun _ ↦ false) =
        dblSite4D (Nf := boxFull4D (2 * L_c)) x := by
      funext ρ; unfold blockSite4D fineOffset boolStep; simp
    have hb2 : blockSite4D (Nf := boxHalf4D (2 * L_c)) (coverSite4D x) (fun _ ↦ false) =
        dblSite4D (Nf := boxHalf4D (2 * L_c)) (coverSite4D x) := by
      funext ρ; unfold blockSite4D fineOffset boolStep; simp
    rwa [hb1, hb2] at h0
  have hhol : ∀ (ℓ : Link4D (boxFull4D L_c)) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      stapledPathHolonomy (pullbackConfig4D U) ℓ η σ =
        stapledPathHolonomy U (coverSite4D ℓ.1, ℓ.2) η σ := by
    intro ℓ η σ
    unfold stapledPathHolonomy longTwoStep
    dsimp only
    rw [hfwd, hfwd, hdbl ℓ.1, hdbl (shiftSite4D ℓ.1 ℓ.2)]
    simp only [pullbackConfig4D, coverSite4D_shiftSite4D, coverSite4D_blockSite4D]
  unfold stapledWireDeficit
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Fintype.sum_equiv (sheetSiteEquiv L_c)
      (fun by_p : Bool × Site4D (boxHalf4D L_c) ↦
        ∑ μ : Fin 4, (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (s 1 - s ((stapledPathHolonomy (pullbackConfig4D U)
            (sheetSiteEquiv L_c by_p, μ) η σ)⁻¹ *
            pullbackConfig4D V (sheetSiteEquiv L_c by_p, μ))))
      (fun x : Site4D (boxFull4D L_c) ↦
        ∑ μ : Fin 4, (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (s 1 - s ((stapledPathHolonomy (pullbackConfig4D U) (x, μ) η σ)⁻¹ *
            pullbackConfig4D V (x, μ))))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hb_const : ∀ b : Bool,
      (∑ y : Site4D (boxHalf4D L_c), ∑ μ : Fin 4, (1 / 192 : ℝ) *
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (s 1 - s ((stapledPathHolonomy (pullbackConfig4D U)
            (sheetSiteEquiv L_c (b, y), μ) η σ)⁻¹ *
            pullbackConfig4D V (sheetSiteEquiv L_c (b, y), μ)))) =
      ∑ y : Site4D (boxHalf4D L_c), ∑ μ : Fin 4, (1 / 192 : ℝ) *
        ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
          (s 1 - s ((stapledPathHolonomy U (y, μ) η σ)⁻¹ * V (y, μ))) := by
    intro b
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hhol, pullbackConfig4D]
    dsimp only
    rw [coverSite4D_sheetSiteEquiv b y]
  simp_rw [hb_const, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  push_cast; rfl

private lemma dyadicGrid_boxHalf_and_Full (L_c : ℕ) :
    ∀ k : ℕ, dyadicGrid (boxHalf4D L_c) k = boxHalf4D (2 ^ k * L_c) ∧
      dyadicGrid (boxFull4D L_c) k = boxFull4D (2 ^ k * L_c)
  | 0 => by simp [dyadicGrid]
  | k + 1 => by
    obtain ⟨hh, hf⟩ := dyadicGrid_boxHalf_and_Full L_c k
    refine ⟨funext fun μ ↦ ?_, funext fun μ ↦ ?_⟩
    · change 2 * dyadicGrid (boxHalf4D L_c) k μ = boxHalf4D (2 ^ (k + 1) * L_c) μ
      rw [hh]; fin_cases μ <;> (simp [boxHalf4D, pow_succ']; ring)
    · change 2 * dyadicGrid (boxFull4D L_c) k μ = boxFull4D (2 ^ (k + 1) * L_c) μ
      rw [hf]; fin_cases μ <;> (simp [boxFull4D, pow_succ']; ring)

private lemma continuous_S_cl_iter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {s : G → ℝ} (hs : Continuous s) :
    ∀ (k : ℕ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a_seq : Fin k → ℝ),
      Continuous (S_cl_iter (Nc := Nc) s k a_seq)
  | 0, Nc, _, _ => by
      change Continuous (fun V : Link4D Nc → G ↦
        ∑ p : Plaquette4D Nc, (s 1 - s (plaquetteHolonomy4D V p)))
      exact continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs.comp (continuous_plaqHol4D_bws2 p))
  | k + 1, Nc, _, a_seq => by
      have htop := continuous_S_cl_iter hs k (Nc := dyadicGrid Nc 1) (fun j ↦ a_seq j.succ)
      change Continuous (fun V : Link4D Nc → G ↦
        sInf (Set.range fun U : Link4D (dyadicGrid Nc 1) → G ↦
          S_cl_iter (Nc := dyadicGrid Nc 1) s k (fun j ↦ a_seq j.succ) U +
            a_seq 0 * stapledWireDeficit s U V))
      exact continuous_sInf_compact
        ((htop.comp continuous_fst).add
          (continuous_const.mul
            (continuous_stapledWireDeficit_uncurry (Nf := dyadicGrid Nc 1) (Nc := Nc) hs)))

private lemma S_cl_zero_osc_le_sixteen {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {s : G → ℝ}
    (hs1_nn : 0 ≤ s 1) (hs_max : ∀ g : G, s g ≤ s 1) (hs_min : ∀ g : G, -s 1 ≤ s g) :
    Aperanton.Measure.OscBound (S_cl_zero (N := N) s) (fun _ ↦ 16 * s 1) := by
  classical
  intro e U g₁ g₂
  let x₀ := e.1
  let μ₀ := e.2
  let touchSet : Finset (Plaquette4D N) :=
    ((Finset.univ.erase μ₀).attach ×ˢ (Finset.univ : Finset Bool)).image
      fun qb ↦
        let ν := qb.1.1
        let hne : ν ≠ μ₀ := (Finset.mem_erase.mp qb.1.2).1
        let y : Site4D N := if qb.2 then x₀ - Pi.single ν 1 else x₀
        if hlt : μ₀ < ν then (y, ⟨(μ₀, ν), hlt⟩)
        else (y, ⟨(ν, μ₀), lt_of_le_of_ne (not_lt.mp hlt) hne⟩)
  have hcard_le6 : touchSet.card ≤ 6 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_bool,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hout : ∀ p : Plaquette4D N, p ∉ touchSet →
      plaquetteHolonomy4D (Function.update U e g₁) p =
        plaquetteHolonomy4D (Function.update U e g₂) p := by
    rintro ⟨y, ⟨⟨μ, ν⟩, hμν⟩⟩ hp_not
    have hne1 : (y, μ) ≠ e := by
      intro heq
      have hy : y = x₀ := congrArg Prod.fst heq
      have hμ : μ = μ₀ := congrArg Prod.snd heq
      subst hy; subst hμ
      have hν_mem : ν ∈ Finset.univ.erase e.2 :=
        Finset.mem_erase.mpr ⟨(ne_of_lt hμν).symm, Finset.mem_univ ν⟩
      refine hp_not (Finset.mem_image.mpr ⟨(⟨ν, hν_mem⟩, false),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩)
      simp [μ₀, x₀, hμν]
    have hne2 : (shiftSite4D y μ, ν) ≠ e := by
      intro heq
      have hy : shiftSite4D y μ = x₀ := congrArg Prod.fst heq
      have hν : ν = μ₀ := congrArg Prod.snd heq
      subst hν
      have hμ_mem : μ ∈ Finset.univ.erase e.2 :=
        Finset.mem_erase.mpr ⟨ne_of_lt hμν, Finset.mem_univ μ⟩
      have hy_eq : x₀ - Pi.single μ 1 = y := by
        rw [← hy, shiftSite4D_eq_add_single_bws2]; abel
      refine hp_not (Finset.mem_image.mpr ⟨(⟨μ, hμ_mem⟩, true),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩)
      have hnlt : ¬ e.2 < μ := not_lt.mpr hμν.le
      simp [μ₀, hnlt, hy_eq]
    have hne3 : (shiftSite4D y ν, μ) ≠ e := by
      intro heq
      have hy : shiftSite4D y ν = x₀ := congrArg Prod.fst heq
      have hμ : μ = μ₀ := congrArg Prod.snd heq
      subst hμ
      have hν_mem : ν ∈ Finset.univ.erase e.2 :=
        Finset.mem_erase.mpr ⟨(ne_of_lt hμν).symm, Finset.mem_univ ν⟩
      have hy_eq : x₀ - Pi.single ν 1 = y := by
        rw [← hy, shiftSite4D_eq_add_single_bws2]; abel
      refine hp_not (Finset.mem_image.mpr ⟨(⟨ν, hν_mem⟩, true),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩)
      simp [μ₀, hμν, hy_eq]
    have hne4 : (y, ν) ≠ e := by
      intro heq
      have hy : y = x₀ := congrArg Prod.fst heq
      have hν : ν = μ₀ := congrArg Prod.snd heq
      subst hy; subst hν
      have hμ_mem : μ ∈ Finset.univ.erase e.2 :=
        Finset.mem_erase.mpr ⟨ne_of_lt hμν, Finset.mem_univ μ⟩
      refine hp_not (Finset.mem_image.mpr ⟨(⟨μ, hμ_mem⟩, false),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩)
      have hnlt : ¬ e.2 < μ := not_lt.mpr hμν.le
      simp [μ₀, hnlt]
    unfold plaquetteHolonomy4D
    change Function.update U e g₁ (y, μ) * Function.update U e g₁ (shiftSite4D y μ, ν) *
        (Function.update U e g₁ (shiftSite4D y ν, μ))⁻¹ * (Function.update U e g₁ (y, ν))⁻¹ =
      Function.update U e g₂ (y, μ) * Function.update U e g₂ (shiftSite4D y μ, ν) *
        (Function.update U e g₂ (shiftSite4D y ν, μ))⁻¹ * (Function.update U e g₂ (y, ν))⁻¹
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hne3, Function.update_of_ne hne4,
      Function.update_of_ne hne1, Function.update_of_ne hne2,
      Function.update_of_ne hne3, Function.update_of_ne hne4]
  change |wilsonDeficit4D s (Function.update U e g₁) -
    wilsonDeficit4D s (Function.update U e g₂)| ≤ 16 * s 1
  unfold wilsonDeficit4D
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ touchSet) fun p _ hp ↦ by rw [hout p hp, sub_self]]
  calc |∑ p ∈ touchSet, ((s 1 - s (plaquetteHolonomy4D (Function.update U e g₁) p)) -
        (s 1 - s (plaquetteHolonomy4D (Function.update U e g₂) p)))|
      ≤ ∑ p ∈ touchSet, |(s 1 - s (plaquetteHolonomy4D (Function.update U e g₁) p)) -
          (s 1 - s (plaquetteHolonomy4D (Function.update U e g₂) p))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ touchSet, (2 * s 1) := by
        refine Finset.sum_le_sum fun p _ ↦ abs_le.mpr ⟨?_, ?_⟩
        · linarith [hs_max (plaquetteHolonomy4D (Function.update U e g₁) p),
            hs_min (plaquetteHolonomy4D (Function.update U e g₂) p)]
        · linarith [hs_min (plaquetteHolonomy4D (Function.update U e g₁) p),
            hs_max (plaquetteHolonomy4D (Function.update U e g₂) p)]
    _ = (touchSet.card : ℝ) * (2 * s 1) := by simp [nsmul_eq_mul]
    _ ≤ 6 * (2 * s 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le6) (by linarith)
    _ ≤ 16 * s 1 := by linarith

/-- **BWS2c (`S_cl_iter_props`):**
    Full `k`-step induction on `S_cl_iter`: proves continuity, nonnegativity, vacuum vanishing,
    `gaugeTransform4D` invariance (`= 0` on every pure gauge `gaugeTransform4D g_c 1`), shift
    invariance, uniform ceiling `≤ 64 * s 1 * |Site4D Nc|` + `Measure.OscBound ≤ 16 * s 1` under
    `0 ≤ a_seq j ≤ aBlockUV`, and doubled-cover subadditivity
    `S_cl_iter ... (pullbackConfig4D U) ≤ 2 * S_cl_iter ... U` for all `k : ℕ`. -/
theorem S_cl_iter_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs1_nn : 0 ≤ s 1)
    (hs_max : ∀ u : G, s u ≤ s 1) (hs_min : ∀ u : G, -s 1 ≤ s u) :
    (∀ {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (k : ℕ) (a_seq : Fin k → ℝ),
      (∀ j, 0 ≤ a_seq j ∧ a_seq j ≤ aBlockUV) →
      Continuous (S_cl_iter (Nc := Nc) s k a_seq) ∧
      (∀ V, 0 ≤ S_cl_iter (Nc := Nc) s k a_seq V) ∧
      S_cl_iter (Nc := Nc) s k a_seq (fun _ ↦ 1) = 0 ∧
      (∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
        S_cl_iter (Nc := Nc) s k a_seq (gaugeTransform4D g_c V) =
          S_cl_iter (Nc := Nc) s k a_seq V) ∧
      (∀ g_c : Site4D Nc → G,
        S_cl_iter (Nc := Nc) s k a_seq (gaugeTransform4D g_c (fun _ ↦ 1)) = 0) ∧
      (∀ (v : Site4D Nc) (V : Link4D Nc → G),
        S_cl_iter (Nc := Nc) s k a_seq (shiftLinkConfig v V) =
          S_cl_iter (Nc := Nc) s k a_seq V) ∧
      (∀ V : Link4D Nc → G,
        S_cl_iter (Nc := Nc) s k a_seq V ≤
          64 * s 1 * (Fintype.card (Site4D Nc) : ℝ)) ∧
      Aperanton.Measure.OscBound (S_cl_iter (Nc := Nc) s k a_seq) (fun _ ↦ 16 * s 1)) ∧
    (∀ {L_c : ℕ} [NeZero L_c] (k : ℕ) (a_seq : Fin k → ℝ),
      (∀ j, 0 ≤ a_seq j) →
      ∀ U : Link4D (boxHalf4D L_c) → G,
        S_cl_iter (Nc := boxFull4D L_c) s k a_seq (pullbackConfig4D U) ≤
          2 * S_cl_iter (Nc := boxHalf4D L_c) s k a_seq U) := by
  have hmain : ∀ (k : ℕ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a_seq : Fin k → ℝ),
      (∀ j, 0 ≤ a_seq j ∧ a_seq j ≤ aBlockUV) →
      Continuous (S_cl_iter (Nc := Nc) s k a_seq) ∧
      (∀ V, 0 ≤ S_cl_iter (Nc := Nc) s k a_seq V) ∧
      S_cl_iter (Nc := Nc) s k a_seq (fun _ ↦ 1) = 0 ∧
      (∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
        S_cl_iter (Nc := Nc) s k a_seq (gaugeTransform4D g_c V) =
          S_cl_iter (Nc := Nc) s k a_seq V) ∧
      (∀ (v : Site4D Nc) (V : Link4D Nc → G),
        S_cl_iter (Nc := Nc) s k a_seq (shiftLinkConfig v V) =
          S_cl_iter (Nc := Nc) s k a_seq V) ∧
      (∀ V : Link4D Nc → G,
        S_cl_iter (Nc := Nc) s k a_seq V ≤
          64 * s 1 * (Fintype.card (Site4D Nc) : ℝ)) ∧
      Aperanton.Measure.OscBound (S_cl_iter (Nc := Nc) s k a_seq) (fun _ ↦ 16 * s 1) := by
    intro k
    induction k with
    | zero =>
      intro Nc _ a_seq _
      have hcont : Continuous (S_cl_zero (N := Nc) s) := continuous_S_cl_iter hs 0 a_seq
      have hnn : ∀ V : Link4D Nc → G, 0 ≤ S_cl_zero s V := fun V ↦
        Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hs_max _)
      have hvac : S_cl_zero (N := Nc) s (fun _ ↦ 1) = 0 := by
        unfold S_cl_zero wilsonDeficit4D plaquetteHolonomy4D; simp
      have hgauge : ∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
          S_cl_zero s (gaugeTransform4D g_c V) = S_cl_zero s V := by
        intro g_c V; unfold S_cl_zero wilsonDeficit4D
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
      have hshift : ∀ (v : Site4D Nc) (V : Link4D Nc → G),
          S_cl_zero s (shiftLinkConfig v V) = S_cl_zero s V := by
        intro v V
        unfold S_cl_zero wilsonDeficit4D
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
          ← Equiv.sum_comp (Equiv.addRight v)
            (fun y : Site4D Nc ↦ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              (s 1 - s (plaquetteHolonomy4D V (y, pq))))]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
        have hsh_p : plaquetteHolonomy4D (shiftLinkConfig v V) (x, pq) =
            plaquetteHolonomy4D V (x + v, pq) := by
          unfold plaquetteHolonomy4D shiftLinkConfig
          dsimp only
          have hs_comm : ∀ (z : Site4D Nc) (ρ : Fin 4), shiftSite4D z ρ + v =
              shiftSite4D (z + v) ρ := by
            intro z ρ; funext τ; by_cases h : τ = ρ
            · subst h; unfold shiftSite4D; simp only [Pi.add_apply, Function.update_self]
              exact add_right_comm _ _ _
            · simp [shiftSite4D, h]
          rw [hs_comm, hs_comm]
        rw [hsh_p]; rfl
      have hceil : ∀ V : Link4D Nc → G,
          S_cl_zero s V ≤ 64 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by
        intro V
        have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) =
            6 * (Fintype.card (Site4D Nc) : ℝ) := by
          rw [Fintype.card_prod, card_orientedPlanes4D, Nat.cast_mul]; ring
        have hnn_sc : 0 ≤ s 1 * (Fintype.card (Site4D Nc) : ℝ) :=
          mul_nonneg hs1_nn (Nat.cast_nonneg _)
        calc S_cl_zero s V
            ≤ ∑ _p : Plaquette4D Nc, (2 * s 1) :=
              Finset.sum_le_sum fun p _ ↦ by linarith [hs_min (plaquetteHolonomy4D V p)]
          _ = 12 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]; ring
          _ ≤ 64 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by linarith
      exact ⟨hcont, hnn, hvac, hgauge, hshift, hceil,
        S_cl_zero_osc_le_sixteen hs1_nn hs_max hs_min⟩
    | succ k ih =>
      intro Nc _ a_seq ha_seq
      have ha0_nn : 0 ≤ a_seq 0 := (ha_seq 0).1
      have ha0_hi : a_seq 0 ≤ 8 := by simpa [aBlockUV] using (ha_seq 0).2
      obtain ⟨hSp_cont, hSp_nn, hSp_vac, hSp_gauge, hSp_shift, _, _⟩ :=
        ih (Nc := dyadicGrid Nc 1) (fun j ↦ a_seq j.succ) (fun j ↦ ha_seq j.succ)
      obtain ⟨_, hcont, hnn, hvac, hgauge, hshift, hwire_ceil, hosc_a0⟩ :=
        S_cl_step_attained_cont_gauge_shift_and_bounds (Nf := dyadicGrid Nc 1) (Nc := Nc)
          (fun _ ↦ rfl) hs hs_conj hs_max hs_min ha0_nn hSp_cont hSp_nn hSp_vac hSp_gauge hSp_shift
      have hceil : ∀ V : Link4D Nc → G,
          S_cl_iter (Nc := Nc) s (k + 1) a_seq V ≤
            64 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by
        intro V
        have hw := hwire_ceil V
        have hlink_card : (Fintype.card (Link4D Nc) : ℝ) =
            4 * (Fintype.card (Site4D Nc) : ℝ) := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
        have hsum_le : (∑ ℓ : Link4D Nc, (s 1 - s (V ℓ))) ≤
            8 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by
          calc (∑ ℓ : Link4D Nc, (s 1 - s (V ℓ)))
              ≤ ∑ _ℓ : Link4D Nc, (2 * s 1) :=
                Finset.sum_le_sum fun ℓ _ ↦ by linarith [hs_min (V ℓ)]
            _ = 8 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlink_card]; ring
        have hsum_nn : 0 ≤ ∑ ℓ : Link4D Nc, (s 1 - s (V ℓ)) :=
          Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (hs_max (V ℓ))
        change S_cl_step s (a_seq 0) _ V ≤ _
        calc S_cl_step s (a_seq 0) _ V
            ≤ a_seq 0 * ∑ ℓ : Link4D Nc, (s 1 - s (V ℓ)) := hw
          _ ≤ 8 * (8 * s 1 * (Fintype.card (Site4D Nc) : ℝ)) :=
              mul_le_mul ha0_hi hsum_le hsum_nn (by norm_num)
          _ = 64 * s 1 * (Fintype.card (Site4D Nc) : ℝ) := by ring
      have hosc : Aperanton.Measure.OscBound (S_cl_iter (Nc := Nc) s (k + 1) a_seq)
          (fun _ ↦ 16 * s 1) := by
        intro ℓ₀ V g₁ g₂
        exact (hosc_a0 ℓ₀ V g₁ g₂).trans (by nlinarith)
      exact ⟨hcont, hnn, hvac, hgauge, hshift, hceil, hosc⟩
  have hstep_cast : ∀ {k : ℕ} {M Nf₁ Nf₂ : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
      [i1 : ∀ μ, NeZero (Nf₁ μ)] [i2 : ∀ μ, NeZero (Nf₂ μ)]
      (hNf_eq : Nf₁ = Nf₂) (a₀ : ℝ) (b_seq : Fin k → ℝ) (W : Link4D M → G),
      S_cl_step (Nf := Nf₁) (Nc := M) s a₀ (S_cl_iter (Nc := Nf₁) s k b_seq) W =
        S_cl_step (Nf := Nf₂) (Nc := M) s a₀ (S_cl_iter (Nc := Nf₂) s k b_seq) W := by
    intro k M Nf₁ Nf₂ _ i1 i2 hNf_eq a₀ b_seq W
    subst hNf_eq
    have hi : i1 = i2 := Subsingleton.elim _ _
    subst hi; rfl
  have hdouble : ∀ (k : ℕ) {L_c : ℕ} [NeZero L_c] (a_seq : Fin k → ℝ),
      (∀ j, 0 ≤ a_seq j) →
      ∀ U : Link4D (boxHalf4D L_c) → G,
        S_cl_iter (Nc := boxFull4D L_c) s k a_seq (pullbackConfig4D U) ≤
          2 * S_cl_iter (Nc := boxHalf4D L_c) s k a_seq U := by
    intro k
    induction k with
    | zero =>
      intro L_c _ a_seq _ U
      apply le_of_eq
      change wilsonDeficit4D s (pullbackConfig4D U) = 2 * wilsonDeficit4D s U
      have hplaq := (coverSite4D_wilsonAction4D_eq_two_mul s 1 U).1
      unfold wilsonDeficit4D
      simp_rw [hplaq]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Fintype.sum_equiv (sheetSiteEquiv L_c)
          (fun by_p : Bool × Site4D (boxHalf4D L_c) ↦
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              (s 1 - s (plaquetteHolonomy4D U
                (coverSite4D (sheetSiteEquiv L_c by_p), pq))))
          (fun x : Site4D (boxFull4D L_c) ↦
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              (s 1 - s (plaquetteHolonomy4D U (coverSite4D x, pq))))
          (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [coverSite4D_sheetSiteEquiv, Finset.sum_const, Finset.card_univ,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast; rfl
    | succ k ih =>
      intro L_c _ a_seq ha_nn U
      have hgrid_h : dyadicGrid (boxHalf4D L_c) 1 = boxHalf4D (2 * L_c) := by
        simpa using (dyadicGrid_boxHalf_and_Full L_c 1).1
      have hgrid_f : dyadicGrid (boxFull4D L_c) 1 = boxFull4D (2 * L_c) := by
        simpa using (dyadicGrid_boxHalf_and_Full L_c 1).2
      have hdbl_top := ih (L_c := 2 * L_c) (fun j ↦ a_seq j.succ) (fun j ↦ ha_nn j.succ)
      have hch_top : Continuous
          (S_cl_iter (Nc := boxHalf4D (2 * L_c)) s k (fun j ↦ a_seq j.succ)) :=
        continuous_S_cl_iter hs k (Nc := boxHalf4D (2 * L_c)) (fun j ↦ a_seq j.succ)
      have hcf_top : Continuous
          (S_cl_iter (Nc := boxFull4D (2 * L_c)) s k (fun j ↦ a_seq j.succ)) :=
        continuous_S_cl_iter hs k (Nc := boxFull4D (2 * L_c)) (fun j ↦ a_seq j.succ)
      change S_cl_step (Nf := dyadicGrid (boxFull4D L_c) 1) (Nc := boxFull4D L_c) s (a_seq 0)
          (S_cl_iter (Nc := dyadicGrid (boxFull4D L_c) 1) s k (fun j ↦ a_seq j.succ))
          (pullbackConfig4D U) ≤
        2 * S_cl_step (Nf := dyadicGrid (boxHalf4D L_c) 1) (Nc := boxHalf4D L_c) s (a_seq 0)
          (S_cl_iter (Nc := dyadicGrid (boxHalf4D L_c) 1) s k (fun j ↦ a_seq j.succ)) U
      rw [hstep_cast hgrid_f, hstep_cast hgrid_h]
      let F_h : (Link4D (boxHalf4D (2 * L_c)) → G) → ℝ := fun U_f ↦
        S_cl_iter (Nc := boxHalf4D (2 * L_c)) s k (fun j ↦ a_seq j.succ) U_f +
          a_seq 0 * stapledWireDeficit s U_f U
      let F_f : (Link4D (boxFull4D (2 * L_c)) → G) → ℝ := fun W_f ↦
        S_cl_iter (Nc := boxFull4D (2 * L_c)) s k (fun j ↦ a_seq j.succ) W_f +
          a_seq 0 * stapledWireDeficit s W_f (pullbackConfig4D U)
      have hFh_cont : Continuous F_h := hch_top.add (continuous_const.mul
        (continuous_stapledWireDeficit_left hs U))
      have hFf_cont : Continuous F_f := hcf_top.add (continuous_const.mul
        (continuous_stapledWireDeficit_left hs (pullbackConfig4D U)))
      obtain ⟨U_f0, _, hmin_h⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty hFh_cont.continuousOn
      obtain ⟨W_f0, _, hmin_f⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty hFf_cont.continuousOn
      have hleast_h : IsLeast (Set.range F_h) (F_h U_f0) :=
        ⟨⟨U_f0, rfl⟩, by rintro _ ⟨u, rfl⟩; exact hmin_h (Set.mem_univ u)⟩
      have hleast_f : IsLeast (Set.range F_f) (F_f W_f0) :=
        ⟨⟨W_f0, rfl⟩, by rintro _ ⟨w, rfl⟩; exact hmin_f (Set.mem_univ w)⟩
      change sInf (Set.range F_f) ≤ 2 * sInf (Set.range F_h)
      rw [hleast_f.csInf_eq, hleast_h.csInf_eq]
      calc F_f W_f0
          ≤ F_f (pullbackConfig4D U_f0) := hleast_f.2 ⟨pullbackConfig4D U_f0, rfl⟩
        _ = S_cl_iter (Nc := boxFull4D (2 * L_c)) s k (fun j ↦ a_seq j.succ)
              (pullbackConfig4D U_f0) +
              2 * (a_seq 0 * stapledWireDeficit s U_f0 U) := by
            dsimp [F_f]; rw [stapledWireDeficit_pullback_eq_two_mul]; ring
        _ ≤ 2 * F_h U_f0 := by dsimp [F_h]; linarith [hdbl_top U_f0]
  refine ⟨fun {Nc} _ k a_seq ha ↦ ?_, fun {L_c} _ k a_seq ha U ↦ hdouble k a_seq ha U⟩
  obtain ⟨hc, hnn, hvac, hgauge, hshift, hceil, hosc⟩ := hmain k (Nc := Nc) a_seq ha
  exact ⟨hc, hnn, hvac, hgauge, fun g_c ↦ by rw [hgauge, hvac], hshift, hceil, hosc⟩

/-! ## Section 3 (`BWS3`): Non-Formula Mobius Cluster Extraction & `SPLR4` Routing -/

/-- Pins a link configuration `V : Link4D N → G` to sites in `S : Finset (Site4D N)`
    (`1` on links originating outside `S`). -/
def pinLinksToSites {N : Fin 4 → ℕ} {G : Type*} [One G]
    (S : Finset (Site4D N)) (V : Link4D N → G) : Link4D N → G :=
  fun ℓ ↦ if ℓ.1 ∈ S then V ℓ else 1

/-- Exact Mobius inclusion-exclusion cluster activity extracted directly from any positive coarse
    weight `W : (Link4D N → G) → ℝ` (`stepSmallFieldWeight G s a w` in particular). -/
def mobiusClusterActivity {N : Fin 4 → ℕ} {G : Type*} [One G]
    (W : (Link4D N → G) → ℝ) (Γ : Finset (Site4D N)) (V : Link4D N → G) : ℝ :=
  ∑ S ∈ Γ.powerset, (-1 : ℝ) ^ (Γ.card - S.card) *
    Real.log (W (pinLinksToSites S V) / W (fun _ ↦ 1))

/-- Origin-pinned (`0 ∈ γ`), cardinality-weighted (`1 / γ.card`) medium-range (`3 ≤ span < L_wrap`)
    Mobius activity summing with exact multiplicity `1` under `pinnedLongPolymerAction4D`. -/
def pinnedMobiusActivity {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [One G]
    (W : (Link4D N → G) → ℝ) (L_wrap : ℕ)
    (γ : Finset (Site4D N)) (V : Link4D N → G) : ℝ :=
  if (0 : Site4D N) ∈ γ ∧ 3 ≤ torusSpan4D N γ ∧ torusSpan4D N γ < L_wrap then
    (1 / (γ.card : ℝ)) * mobiusClusterActivity W γ V
  else 0

/-- Range-`2` short-cluster patch potential extracted directly from `W` via
    `CanonicalPatchShape4D 2` anchored at `0 : Site4D N`. -/
def extractedPatchPotential {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [One G]
    (W : (Link4D N → G) → ℝ) (p : PatchLinkIdx 2 → G) : ℝ :=
  ∑ s : CanonicalPatchShape4D 2,
    mobiusClusterActivity W (s.carrier.image (offsetSite4D (0 : Site4D N)))
      (extendPatchConfig4D (Nc := N) p)

/-- Torus-wrapping cluster remainder summing `mobiusClusterActivity W Γ V` over all clusters with
    `L_wrap ≤ torusSpan4D N Γ` (`0` free remainder). -/
def extractedWrapRemainder {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [One G]
    (W : (Link4D N → G) → ℝ) (L_wrap : ℕ) (V : Link4D N → G) : ℝ :=
  ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Site4D N) ↦ L_wrap ≤ torusSpan4D N Γ),
    mobiusClusterActivity W Γ V

private lemma alternating_sum_powerset_eq {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ D ∈ U.powerset, (-1 : ℝ) ^ D.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := by simp
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))),
      Finset.sum_image fun u₁ hu₁ u₂ hu₂ h ↦ by
        have ha1 : a ∉ u₁ := fun hm ↦ ha (Finset.mem_powerset.mp hu₁ hm)
        have ha2 : a ∉ u₂ := fun hm ↦ ha (Finset.mem_powerset.mp hu₂ hm)
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congrArg (·.erase a) h]
    have hneg : (∑ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card) =
        -(∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hax : a ∉ x := fun hm ↦ ha (Finset.mem_powerset.mp hx hm)
      rw [Finset.card_insert_of_notMem hax, pow_succ]; ring
    rw [hneg]; ring

private lemma mobius_interval_sum_eq {α : Type*} [DecidableEq α] {S T : Finset α} (hST : S ⊆ T) :
    (∑ Γ ∈ T.powerset.filter (fun Γ ↦ S ⊆ Γ), (-1 : ℝ) ^ (Γ.card - S.card)) =
      if S = T then 1 else 0 := by
  let U := T \ S
  have hbij : (∑ Γ ∈ T.powerset.filter (fun Γ ↦ S ⊆ Γ), (-1 : ℝ) ^ (Γ.card - S.card)) =
      ∑ D ∈ U.powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_nbij' (fun Γ ↦ Γ \ S) (fun D ↦ S ∪ D)
      (fun Γ hΓ ↦ ?_) (fun D hD ↦ ?_) (fun Γ hΓ ↦ ?_) (fun D hD ↦ ?_) (fun Γ hΓ ↦ ?_)
    · obtain ⟨hΓT, _⟩ := Finset.mem_filter.mp hΓ
      exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hΓT) (Finset.Subset.refl S))
    · have hDU : D ⊆ T \ S := Finset.mem_powerset.mp hD
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hST (hDU.trans sdiff_subset)),
         Finset.subset_union_left⟩
    · exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hΓ).2
    · have hdisj : Disjoint S D :=
        Disjoint.mono_right (Finset.mem_powerset.mp hD) disjoint_sdiff_self_right
      exact Finset.union_sdiff_cancel_left hdisj
    · have hs_sub : S ⊆ Γ := (Finset.mem_filter.mp hΓ).2
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs_sub]
  rw [hbij, alternating_sum_powerset_eq]
  have heq : (U = ∅) ↔ (S = T) := by
    dsimp [U]
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hTS ↦ Subset.antisymm hST hTS, fun h ↦ h ▸ Finset.Subset.refl T⟩
  by_cases h : S = T <;> simp [h, heq]

private lemma mobius_upper_sum_eq {α : Type*} [DecidableEq α] {A Γ : Finset α} (hAΓ : A ⊆ Γ) :
    (∑ S ∈ Γ.powerset.filter (fun S ↦ A ⊆ S), (-1 : ℝ) ^ (Γ.card - S.card)) =
      if A = Γ then 1 else 0 := by
  let U := Γ \ A
  have hbij : (∑ S ∈ Γ.powerset.filter (fun S ↦ A ⊆ S), (-1 : ℝ) ^ (Γ.card - S.card)) =
      ∑ D ∈ U.powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_nbij' (fun S ↦ Γ \ S) (fun D ↦ Γ \ D)
      (fun S hS ↦ ?_) (fun D hD ↦ ?_) (fun S hS ↦ ?_) (fun D hD ↦ ?_) (fun S hS ↦ ?_)
    · exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl Γ) (Finset.mem_filter.mp hS).2)
    · have hDU : D ⊆ Γ \ A := Finset.mem_powerset.mp hD
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sdiff_subset, fun a ha ↦ ?_⟩
      exact Finset.mem_sdiff.mpr ⟨hAΓ ha, fun haD ↦ (Finset.mem_sdiff.mp (hDU haD)).2 ha⟩
    · have hSΓ : S ⊆ Γ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      ext x; by_cases hx : x ∈ S
      · simp [hx, hSΓ hx]
      · simp [hx]
    · have hDΓ : D ⊆ Γ := (Finset.mem_powerset.mp hD).trans sdiff_subset
      ext x; by_cases hx : x ∈ D
      · simp [hx, hDΓ hx]
      · simp [hx]
    · have hSΓ : S ⊆ Γ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSΓ]
  rw [hbij, alternating_sum_powerset_eq]
  have heq : (U = ∅) ↔ (A = Γ) := by
    dsimp [U]
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hΓA ↦ Subset.antisymm hAΓ hΓA, fun h ↦ h ▸ Finset.Subset.refl Γ⟩
  by_cases h : A = Γ <;> simp [h, heq]

/-- **BWS3a (`mobiusCluster_sum_eq_log_ratio`):**
    Exact Mobius inversion for every subset `T : Finset (Site4D N)` and full-lattice identity
    `∑ Γ : Finset (Site4D N), mobiusClusterActivity W Γ V = Real.log (W V / W (fun _ ↦ 1))`
    with **zero free remainder**. -/
theorem mobiusCluster_sum_eq_log_ratio {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [One G] (W : (Link4D N → G) → ℝ) (V : Link4D N → G) :
    (∀ T : Finset (Site4D N),
      (∑ Γ ∈ T.powerset, mobiusClusterActivity W Γ V) =
        Real.log (W (pinLinksToSites T V) / W (fun _ ↦ 1))) ∧
    (∑ Γ : Finset (Site4D N), mobiusClusterActivity W Γ V) =
      Real.log (W V / W (fun _ ↦ 1)) := by
  have hsub : ∀ T : Finset (Site4D N),
      (∑ Γ ∈ T.powerset, mobiusClusterActivity W Γ V) =
        Real.log (W (pinLinksToSites T V) / W (fun _ ↦ 1)) := by
    intro T
    unfold mobiusClusterActivity
    have hpad : ∀ Γ ∈ T.powerset,
        (∑ S ∈ Γ.powerset, (-1 : ℝ) ^ (Γ.card - S.card) *
            Real.log (W (pinLinksToSites S V) / W (fun _ ↦ 1))) =
          ∑ S ∈ T.powerset,
            (if S ⊆ Γ then (-1 : ℝ) ^ (Γ.card - S.card) *
              Real.log (W (pinLinksToSites S V) / W (fun _ ↦ 1)) else 0) := by
      intro Γ hΓ
      rw [← Finset.sum_filter]
      congr 1; ext S
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hΓ), h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    have hS : ∀ S ∈ T.powerset,
        (∑ Γ ∈ T.powerset,
          if S ⊆ Γ then (-1 : ℝ) ^ (Γ.card - S.card) *
            Real.log (W (pinLinksToSites S V) / W (fun _ ↦ 1)) else 0) =
        if S = T then Real.log (W (pinLinksToSites T V) / W (fun _ ↦ 1)) else 0 := by
      intro S hS
      rw [← Finset.sum_filter, ← Finset.sum_mul,
        mobius_interval_sum_eq (Finset.mem_powerset.mp hS)]
      split_ifs with hST
      · subst hST; ring
      · ring
    rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq']
    simp only [Finset.mem_powerset_self T, ↓reduceIte]
  refine ⟨hsub, ?_⟩
  have huniv_ps : (Finset.univ : Finset (Site4D N)).powerset = Finset.univ := by
    ext Γ; simp
  have hpin_u : pinLinksToSites (Finset.univ : Finset (Site4D N)) V = V := by
    funext ℓ; simp [pinLinksToSites]
  simpa [huniv_ps, hpin_u] using hsub Finset.univ

/-- **BWS3b (`mobiusCluster_locality_and_shift`):**
    Vacuum vanishing, unexcited-site vanishing, support locality, and translation covariance of
    `mobiusClusterActivity`, plus shift invariance of `stepSmallFieldWeight`. -/
theorem mobiusCluster_locality_and_shift {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [One G] (W : (Link4D N → G) → ℝ) :
    (W (fun _ ↦ 1) ≠ 0 → ∀ V, mobiusClusterActivity W ∅ V = 0) ∧
    (∀ Γ : Finset (Site4D N), W (fun _ ↦ 1) ≠ 0 →
      mobiusClusterActivity W Γ (fun _ ↦ 1) = 0) ∧
    (∀ (Γ : Finset (Site4D N)) {x₀ : Site4D N} (_ : x₀ ∈ Γ) (V : Link4D N → G),
      (∀ μ : Fin 4, V (x₀, μ) = 1) → mobiusClusterActivity W Γ V = 0) ∧
    (∀ (Γ : Finset (Site4D N)) (V₁ V₂ : Link4D N → G),
      (∀ ℓ : Link4D N, ℓ.1 ∈ Γ → V₁ ℓ = V₂ ℓ) →
      mobiusClusterActivity W Γ V₁ = mobiusClusterActivity W Γ V₂) ∧
    ((∀ (v : Site4D N) (V : Link4D N → G), W (shiftLinkConfig v V) = W V) →
      ∀ (v : Site4D N) (Γ : Finset (Site4D N)) (V : Link4D N → G),
        mobiusClusterActivity W (Γ.image (· + v)) V =
          mobiusClusterActivity W Γ (shiftLinkConfig v V)) := by
  have hunex : ∀ (Γ : Finset (Site4D N)) {x₀ : Site4D N} (_ : x₀ ∈ Γ) (V : Link4D N → G),
      (∀ μ : Fin 4, V (x₀, μ) = 1) → mobiusClusterActivity W Γ V = 0 := by
    intro Γ x₀ hx₀ V hV₀
    let Γ₀ := Γ.erase x₀
    have hx_not : x₀ ∉ Γ₀ := Finset.notMem_erase x₀ Γ
    have hΓ_eq : Γ = insert x₀ Γ₀ := (Finset.insert_erase hx₀).symm
    have hcard_Γ : Γ.card = Γ₀.card + 1 := by
      rw [hΓ_eq, Finset.card_insert_of_notMem hx_not]
    unfold mobiusClusterActivity
    conv_lhs => rw [hΓ_eq]
    rw [Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact hx_not (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x₀ u))),
      Finset.sum_image fun u₁ hu₁ u₂ hu₂ h ↦ by
        have ha1 : x₀ ∉ u₁ := fun hm ↦ hx_not (Finset.mem_powerset.mp hu₁ hm)
        have ha2 : x₀ ∉ u₂ := fun hm ↦ hx_not (Finset.mem_powerset.mp hu₂ hm)
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congrArg (·.erase x₀) h]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S₀ hS₀ ↦ ?_
    have hxS₀ : x₀ ∉ S₀ := fun hm ↦ hx_not (Finset.mem_powerset.mp hS₀ hm)
    have hpin : pinLinksToSites (insert x₀ S₀) V = pinLinksToSites S₀ V := by
      funext ⟨y, μ⟩
      unfold pinLinksToSites; dsimp only
      by_cases hy : y = x₀
      · subst hy; simp [hxS₀, hV₀ μ]
      · simp [hy]
    have hc_le : S₀.card ≤ Γ₀.card := Finset.card_le_card (Finset.mem_powerset.mp hS₀)
    have hsub1 : (insert x₀ Γ₀).card - S₀.card = (Γ₀.card - S₀.card) + 1 := by
      rw [Finset.card_insert_of_notMem hx_not]; omega
    have hsub2 : (insert x₀ Γ₀).card - (insert x₀ S₀).card = Γ₀.card - S₀.card := by
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hxS₀]; omega
    rw [hpin, hsub1, hsub2, pow_succ]
    ring
  have hempty : W (fun _ ↦ 1) ≠ 0 → ∀ V, mobiusClusterActivity W ∅ V = 0 := by
    intro hW1 V
    unfold mobiusClusterActivity
    have hp0 : pinLinksToSites (∅ : Finset (Site4D N)) V = (fun _ ↦ 1) := by
      funext ℓ; simp [pinLinksToSites]
    simp [hp0, div_self hW1]
  refine ⟨hempty, fun Γ hW1 ↦ ?_, hunex, fun Γ V₁ V₂ hloc ↦ ?_, fun hW_sh v Γ V ↦ ?_⟩
  · by_cases h0 : Γ = ∅
    · subst h0; exact hempty hW1 _
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      exact hunex Γ hx₀ _ (fun _ ↦ rfl)
  · unfold mobiusClusterActivity
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hpin : pinLinksToSites S V₁ = pinLinksToSites S V₂ := by
      funext ℓ; unfold pinLinksToSites
      split_ifs with hm
      · exact hloc ℓ (Finset.mem_powerset.mp hS hm)
      · rfl
    rw [hpin]
  · unfold mobiusClusterActivity
    have hinj : Function.Injective (fun x : Site4D N ↦ x + v) := add_left_injective v
    have hcard_im : (Γ.image (· + v)).card = Γ.card := Finset.card_image_of_injective Γ hinj
    rw [hcard_im]
    refine (Finset.sum_nbij' (fun S ↦ S.image (· + v)) (fun T ↦ T.image (· - v))
      (fun S hS ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hS)))
      (fun T hT ↦ Finset.mem_powerset.mpr fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hT hy)
        simpa using hz)
      (fun S _ ↦ by
        ext x; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨x + v, ⟨x, hx, rfl⟩, add_sub_cancel_right x v⟩⟩)
      (fun T _ ↦ by
        ext x; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨x - v, ⟨x, hx, rfl⟩, sub_add_cancel x v⟩⟩)
      (fun S _ ↦ ?_)).symm
    rw [Finset.card_image_of_injective S hinj]
    congr 2
    have hpin_sh : pinLinksToSites (S.image (· + v)) V =
        shiftLinkConfig (-v) (pinLinksToSites S (shiftLinkConfig v V)) := by
      funext ⟨x, μ⟩
      unfold pinLinksToSites shiftLinkConfig
      dsimp only
      have hmem : (x ∈ S.image (· + v)) ↔ (x + -v ∈ S) := by
        simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy,
          fun h ↦ ⟨x + -v, h, by abel⟩⟩
      by_cases hx : x + -v ∈ S
      · have hxv : x ∈ S.image (· + v) := hmem.mpr hx
        simp only [hxv, hx, ↓reduceIte]
        congr 1; refine Prod.ext ?_ rfl; abel
      · have hnxv : x ∉ S.image (· + v) := mt hmem.mp hx
        simp only [hnxv, hx, ↓reduceIte]
    rw [hpin_sh, hW_sh (-v)]

/-- Shift invariance of `stepSmallFieldWeight` whenever the fine weight `w` is shift-invariant. -/
theorem stepSmallFieldWeight_shift_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a : ℝ) {w : (Link4D Nf → G) → ℝ}
    (hw_shift : ∀ (z : Site4D Nf) (U : Link4D Nf → G),
      w (Aperanton.Peristrophe.shiftConfig z U) = w U)
    (v : Site4D Nc) (V : Link4D Nc → G) :
    stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w (shiftLinkConfig v V) =
      stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V := by
  rw [shiftLinkConfig_eq_shiftConfig]
  set u := -v
  unfold stepSmallFieldWeight
  have hmp : MeasurePreserving
      (Aperanton.Peristrophe.shiftConfig (G := G) (dblSite4D (Nf := Nf) u))
      (linkHaar4D G Nf) (linkHaar4D G Nf) :=
    Aperanton.Peristrophe.measurePreserving_shiftConfig (G := G) (dblSite4D (Nf := Nf) u)
  conv_lhs =>
    rw [← hmp.map_eq,
      (Aperanton.Peristrophe.shiftConfig (G := G)
        (dblSite4D (Nf := Nf) u)).measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only
  have hsf_iff : Aperanton.Peristrophe.shiftConfig (dblSite4D (Nf := Nf) u) U ∈
      smallFieldSet4D s Nf ↔ U ∈ smallFieldSet4D s Nf := by
    let z := dblSite4D (Nf := Nf) u
    have hp_sh : ∀ (W : Link4D Nf → G) (z' : Site4D Nf) (x : Site4D Nf)
        (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        plaquetteHolonomy4D (Aperanton.Peristrophe.shiftConfig z' W) (x, pq) =
          plaquetteHolonomy4D W (x - z', pq) := by
      intro W z' x pq
      have hx : (x, pq) = ((x - z') + z', pq) := Prod.ext (sub_add_cancel x z').symm rfl
      rw [hx, Aperanton.Peristrophe.plaquetteHolonomy4D_shiftConfig]
    constructor
    · intro h ⟨x, pq⟩
      have h1 := h (x + z, pq)
      rwa [hp_sh U z (x + z) pq, add_sub_cancel_right] at h1
    · intro h ⟨x, pq⟩
      rw [hp_sh U z x pq]
      exact h (x - z, pq)
  by_cases hU : U ∈ smallFieldSet4D s Nf
  · rw [Set.indicator_of_mem (hsf_iff.mpr hU), Set.indicator_of_mem hU,
      stapledBlockKer_shift_covariant G hNf s a u U V, hw_shift]
  · rw [Set.indicator_of_notMem (mt hsf_iff.mp hU), Set.indicator_of_notMem hU]

private lemma torusSpan4D_shift_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (Γ : Finset (Site4D N)) (v : Site4D N) :
    torusSpan4D N (Γ.image (· + v)) = torusSpan4D N Γ := by
  have hp_sh : ∀ x y : Site4D N, torusPairDist4D (x + v) (y + v) = torusPairDist4D x y := by
    intro x y
    unfold torusPairDist4D
    refine Finset.sup_congr rfl fun μ _ ↦ ?_
    -- `torusTimeDist n (x + v).val (y + v).val = torusTimeDist n x.val y.val`:
    have hn : 0 < N μ := Nat.pos_of_ne_zero (NeZero.ne (N μ))
    let n := N μ
    let u₁ := x μ; let u₂ := y μ; let w := v μ
    have hdiff1 : ((u₁ + w) - (u₂ + w)) = u₁ - u₂ := by abel
    have hdiff2 : ((u₂ + w) - (u₁ + w)) = u₂ - u₁ := by abel
    have htd_eq : ∀ a b : ZMod n,
        torusTimeDist n a.val b.val = min (a - b).val (b - a).val := by
      intro a b
      have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
      by_cases hab : a = b
      · subst hab; unfold torusTimeDist; rw [Nat.dist_self, sub_self, ZMod.val_zero]; omega
      · have hba_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
        have hsum_n : (a - b).val + (b - a).val = n := by
          have hneg : b - a = -(a - b) := by abel
          have hpos : 0 < (a - b).val :=
            Nat.pos_of_ne_zero fun h ↦ hba_ne ((ZMod.val_eq_zero (a - b)).mp h)
          have hlt := ZMod.val_lt (a - b)
          rw [hneg, ZMod.neg_val' (a - b), Nat.mod_eq_of_lt (by omega)]
          omega
        by_cases hle : b.val ≤ a.val
        · have hv1 : (a - b).val = a.val - b.val := by
            have heq : ((a.val - b.val : ℕ) : ZMod n) = a - b := by
              rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← heq, ZMod.val_natCast_of_lt (by omega)]
          unfold torusTimeDist Nat.dist; omega
        · have hv2 : (b - a).val = b.val - a.val := by
            have heq : ((b.val - a.val : ℕ) : ZMod n) = b - a := by
              rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← heq, ZMod.val_natCast_of_lt (by omega)]
          unfold torusTimeDist Nat.dist; omega
    change torusTimeDist n (u₁ + w).val (u₂ + w).val = torusTimeDist n u₁.val u₂.val
    rw [htd_eq, htd_eq, hdiff1, hdiff2]
  unfold torusSpan4D
  apply le_antisymm
  · refine Finset.sup_le fun ⟨p1, p2⟩ hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp2
    rw [hp_sh x y]
    exact Finset.le_sup (f := fun q : Site4D N × Site4D N ↦ torusPairDist4D q.1 q.2)
      (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · refine Finset.sup_le fun ⟨x, y⟩ hq ↦ ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    rw [← hp_sh x y]
    exact Finset.le_sup (f := fun p : Site4D N × Site4D N ↦ torusPairDist4D p.1 p.2)
      (b := (x + v, y + v))
      (Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem (fun z ↦ z + v) hq1,
         Finset.mem_image_of_mem (fun z ↦ z + v) hq2⟩)

/-- **BWS3c (`extractedDecomposition_exact`):**
    Exact free-remainder-free `SPLR4` routing of `Real.log (W V / W 1)` for any shift-invariant
    positive weight `W` on `7 ≤ N μ` (`L_wrap ≥ 3`):
    `Real.log (W V / W 1) = localPatchAction4D (extractedPatchPotential W) V +`
    `pinnedLongPolymerAction4D (pinnedMobiusActivity W L_wrap) V +`
    `extractedWrapRemainder W L_wrap V`. -/
theorem extractedDecomposition_exact {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [One G] (hN : ∀ μ : Fin 4, 7 ≤ N μ) {L_wrap : ℕ} (hLw : 3 ≤ L_wrap)
    (W : (Link4D N → G) → ℝ) (hW1 : W (fun _ ↦ 1) ≠ 0)
    (hW_shift : ∀ (v : Site4D N) (V : Link4D N → G), W (shiftLinkConfig v V) = W V)
    (V : Link4D N → G) :
    Real.log (W V / W (fun _ ↦ 1)) =
      localPatchAction4D (extractedPatchPotential W) V +
        pinnedLongPolymerAction4D (pinnedMobiusActivity W L_wrap) V +
        extractedWrapRemainder W L_wrap V := by
  obtain ⟨hempty, _, _, hloc, hcov⟩ := mobiusCluster_locality_and_shift W
  rw [← (mobiusCluster_sum_eq_log_ratio W V).2]
  have hpart : ∀ Γ : Finset (Site4D N),
      mobiusClusterActivity W Γ V =
        (if Γ.Nonempty ∧ torusSpan4D N Γ ≤ 2 then mobiusClusterActivity W Γ V else 0) +
        (if 3 ≤ torusSpan4D N Γ ∧ torusSpan4D N Γ < L_wrap then
          mobiusClusterActivity W Γ V else 0) +
        (if L_wrap ≤ torusSpan4D N Γ then mobiusClusterActivity W Γ V else 0) := by
    intro Γ
    by_cases h0 : Γ = ∅
    · subst h0
      have hsp0 : torusSpan4D N ∅ = 0 := by unfold torusSpan4D; simp
      rw [hempty hW1 V]; simp [hsp0]
    · have hne : Γ.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases h2 : torusSpan4D N Γ ≤ 2
      · have hn3 : ¬ (3 ≤ torusSpan4D N Γ ∧ torusSpan4D N Γ < L_wrap) := by omega
        have hnL : ¬ (L_wrap ≤ torusSpan4D N Γ) := by omega
        simp [hne, h2, hn3, hnL]
      · by_cases hL : torusSpan4D N Γ < L_wrap
        · have h3 : 3 ≤ torusSpan4D N Γ := by omega
          have hnL : ¬ (L_wrap ≤ torusSpan4D N Γ) := by omega
          simp [h2, h3, hL, hnL]
        · have hgeL : L_wrap ≤ torusSpan4D N Γ := by omega
          simp [h2, hL, hgeL]
  conv_lhs => rw [Finset.sum_congr rfl fun Γ _ ↦ hpart Γ]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · -- Short clusters (`span ≤ 2`) = `localPatchAction4D (extractedPatchPotential W) V`:
    have hrN : ∀ μ : Fin 4, 2 < N μ := fun μ ↦ by have := hN μ; omega
    have hshort_sub : (∑ Γ : Finset (Site4D N),
          if Γ.Nonempty ∧ torusSpan4D N Γ ≤ 2 then mobiusClusterActivity W Γ V else 0) =
        ∑ Γ_s : { Γ : Finset (Site4D N) // Γ.Nonempty ∧ torusSpan4D N Γ ≤ 2 },
          mobiusClusterActivity W Γ_s.1 V := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun Γ : Finset (Site4D N) ↦
        Γ.Nonempty ∧ torusSpan4D N Γ ≤ 2)
        (p := fun Γ : Finset (Site4D N) ↦ Γ.Nonempty ∧ torusSpan4D N Γ ≤ 2)
        (fun _ ↦ by simp) (fun Γ ↦ mobiusClusterActivity W Γ V)
    rw [hshort_sub, ← Fintype.sum_equiv (shortPolymerEquivAnchorShape (r₀ := 2) hN).symm
      (fun xs : Site4D N × CanonicalPatchShape4D 2 ↦
        mobiusClusterActivity W (xs.2.carrier.image (offsetSite4D xs.1)) V)
      (fun Γ_s ↦ mobiusClusterActivity W Γ_s.1 V) (fun _ ↦ rfl), Fintype.sum_prod_type]
    unfold localPatchAction4D extractedPatchPotential
    refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have himg_sh : (s.carrier.image (offsetSite4D (0 : Site4D N))).image (· + x₀) =
        s.carrier.image (offsetSite4D x₀) := by
      ext z; simp only [Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, funext fun μ ↦ by simp [offsetSite4D, add_comm]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨offsetSite4D 0 u, ⟨u, hu, rfl⟩,
          funext fun μ ↦ by simp [offsetSite4D, add_comm]⟩
    rw [← himg_sh, hcov hW_shift x₀]
    refine hloc _ _ _ fun ⟨y, μ⟩ hy ↦ ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    have hp_eq := congrFun (patchAt4D_extendPatchConfig4D hrN (patchAt4D 2 V x₀)) (u, μ)
    change shiftLinkConfig x₀ V (offsetSite4D 0 u, μ) =
      patchAt4D 2 (extendPatchConfig4D (patchAt4D 2 V x₀)) 0 (u, μ)
    rw [hp_eq]
    have hoff0 : offsetSite4D (0 : Site4D N) u + x₀ = offsetSite4D x₀ u := by
      funext ρ; simp [offsetSite4D, add_comm]
    change V (offsetSite4D (0 : Site4D N) u + x₀, μ) = V (offsetSite4D x₀ u, μ)
    rw [hoff0]
  · -- Medium clusters (`3 ≤ span < L_wrap`) = `pinnedLongPolymerAction4D`:
    unfold pinnedLongPolymerAction4D pinnedMobiusActivity
    have hcov_pt : ∀ (x : Site4D N) (γ : Finset (Site4D N)),
        (if (0 : Site4D N) ∈ γ ∧ 3 ≤ torusSpan4D N γ ∧ torusSpan4D N γ < L_wrap then
          (1 / (γ.card : ℝ)) * mobiusClusterActivity W γ (fun e ↦ V (e.1 + x, e.2))
        else 0) =
        if (0 : Site4D N) ∈ γ ∧ 3 ≤ torusSpan4D N (γ.image (· + x)) ∧
            torusSpan4D N (γ.image (· + x)) < L_wrap then
          (1 / ((γ.image (· + x)).card : ℝ)) * mobiusClusterActivity W (γ.image (· + x)) V
        else 0 := by
      intro x γ
      change (if (0 : Site4D N) ∈ γ ∧ 3 ≤ torusSpan4D N γ ∧ torusSpan4D N γ < L_wrap then
          (1 / (γ.card : ℝ)) * mobiusClusterActivity W γ (shiftLinkConfig x V)
        else 0) = _
      rw [torusSpan4D_shift_eq γ x,
        Finset.card_image_of_injective γ (add_left_injective x),
        hcov hW_shift x γ V]
    simp_rw [hcov_pt]
    -- Reindex `(x, γ)` via `γ ↦ γ.image (· + x)` (`Equiv` on `Finset (Site4D N)` for each `x`):
    have hsum_x : ∀ x : Site4D N,
        (∑ γ : Finset (Site4D N),
          if (0 : Site4D N) ∈ γ ∧ 3 ≤ torusSpan4D N (γ.image (· + x)) ∧
              torusSpan4D N (γ.image (· + x)) < L_wrap then
            (1 / ((γ.image (· + x)).card : ℝ)) * mobiusClusterActivity W (γ.image (· + x)) V
          else 0) =
        ∑ Γ : Finset (Site4D N),
          if x ∈ Γ ∧ 3 ≤ torusSpan4D N Γ ∧ torusSpan4D N Γ < L_wrap then
            (1 / (Γ.card : ℝ)) * mobiusClusterActivity W Γ V
          else 0 := by
      intro x
      refine Finset.sum_nbij' (fun γ ↦ γ.image (· + x)) (fun Γ ↦ Γ.image (· - x))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun γ _ ↦ by
          ext z; simp only [Finset.mem_image]
          exact ⟨by rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
            fun hz ↦ ⟨z + x, ⟨z, hz, rfl⟩, add_sub_cancel_right z x⟩⟩)
        (fun Γ _ ↦ by
          ext z; simp only [Finset.mem_image]
          exact ⟨by rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
            fun hz ↦ ⟨z - x, ⟨z, hz, rfl⟩, sub_add_cancel z x⟩⟩)
        (fun γ _ ↦ ?_)
      have h0x : ((0 : Site4D N) ∈ γ) ↔ (x ∈ γ.image (· + x)) := by
        simp only [Finset.mem_image]
        refine ⟨fun h0 ↦ ⟨0, h0, zero_add x⟩, ?_⟩
        rintro ⟨z, hz, hzx⟩
        have hz0 : z = 0 := by simpa using congrArg (· - x) hzx
        exact hz0 ▸ hz
      simp only [h0x]
    simp_rw [hsum_x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    by_cases h3L : 3 ≤ torusSpan4D N Γ ∧ torusSpan4D N Γ < L_wrap
    · have hne_card : (Γ.card : ℝ) ≠ 0 := by
        have hne : Γ.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          subst hem
          have hsp0 : torusSpan4D N ∅ = 0 := by unfold torusSpan4D; simp
          omega
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      simp only [h3L.1, h3L.2, and_true, ↓reduceIte, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hne_card]
    · simp only [h3L, and_false, ↓reduceIte, Finset.sum_const_zero]
  · unfold extractedWrapRemainder
    rw [Finset.sum_filter]

/-- **BWS3d (`reblockPolymerActivity_banach_contract_general`):**
    General-`(κ, r₀)` Banach-norm reblocking contraction on `Nf μ = 2 * Nc μ`: for ANY decay rate
    `0 ≤ κ` and patch range `r₀ : ℕ`, `reblockPolymerActivity hNf (r₀ + 1) K_old` contracts
    `polymerBanachNorm κ (torusSpan4D Nc)` by `Real.exp (-(r₀ : ℝ) * κ)` (which is `≤ 1 / 2`
    whenever `Real.log 2 ≤ (r₀ : ℝ) * κ`). -/
theorem reblockPolymerActivity_banach_contract_general
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {κ : ℝ} (hκ : 0 ≤ κ) (r₀ : ℕ)
    (K_old : Finset (Site4D Nf) → ℝ) :
    polymerBanachNorm κ (torusSpan4D Nc) (reblockPolymerActivity hNf (r₀ + 1) K_old) ≤
      Real.exp (-(r₀ : ℝ) * κ) * polymerBanachNorm κ (torusSpan4D Nf) K_old ∧
    (Real.log 2 ≤ (r₀ : ℝ) * κ →
      polymerBanachNorm κ (torusSpan4D Nc) (reblockPolymerActivity hNf (r₀ + 1) K_old) ≤
        (1 / 2 : ℝ) * polymerBanachNorm κ (torusSpan4D Nf) K_old) := by
  let wFine (γ : Finset (Site4D Nf)) : ℝ :=
    Real.exp (-(r₀ : ℝ) * κ) * (|K_old γ| * Real.exp (κ * (torusSpan4D Nf γ : ℝ)))
  have hmain : polymerBanachNorm κ (torusSpan4D Nc)
        (reblockPolymerActivity hNf (r₀ + 1) K_old) ≤
      Real.exp (-(r₀ : ℝ) * κ) * polymerBanachNorm κ (torusSpan4D Nf) K_old := by
    unfold polymerBanachNorm reblockPolymerActivity
    have hterm : ∀ Γ_c : Finset (Site4D Nc),
        |(if r₀ + 1 ≤ torusSpan4D Nc Γ_c then
            ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), K_old γ
          else 0)| * Real.exp (κ * (torusSpan4D Nc Γ_c : ℝ)) ≤
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wFine γ := by
      intro Γ_c
      split_ifs with hr
      · calc |∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), K_old γ| *
              Real.exp (κ * (torusSpan4D Nc Γ_c : ℝ))
            ≤ (∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ|) *
                Real.exp (κ * (torusSpan4D Nc Γ_c : ℝ)) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
          _ = ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c),
                |K_old γ| * Real.exp (κ * (torusSpan4D Nc Γ_c : ℝ)) := Finset.sum_mul _ _ _
          _ ≤ ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wFine γ := by
              refine Finset.sum_le_sum fun γ hγ ↦ ?_
              have hproj : coarsePolymerProj hNf γ = Γ_c := (Finset.mem_filter.mp hγ).2
              have h2 := two_mul_coarseSpan_le_fineSpan_add_one hNf γ
              rw [hproj] at h2
              have hspan_nat : torusSpan4D Nc Γ_c + r₀ ≤ torusSpan4D Nf γ := by omega
              have hspan_r : (torusSpan4D Nc Γ_c : ℝ) + (r₀ : ℝ) ≤ (torusSpan4D Nf γ : ℝ) := by
                exact_mod_cast hspan_nat
              have hexp_le : Real.exp (κ * (torusSpan4D Nc Γ_c : ℝ)) ≤
                  Real.exp (-(r₀ : ℝ) * κ) * Real.exp (κ * (torusSpan4D Nf γ : ℝ)) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by nlinarith)
              calc |K_old γ| * Real.exp (κ * (torusSpan4D Nc Γ_c : ℝ))
                  ≤ |K_old γ| * (Real.exp (-(r₀ : ℝ) * κ) *
                      Real.exp (κ * (torusSpan4D Nf γ : ℝ))) :=
                    mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
                _ = wFine γ := by dsimp [wFine]; ring
      · rw [abs_zero, zero_mul]
        exact Finset.sum_nonneg fun γ _ ↦ by dsimp [wFine]; positivity
    refine (Finset.sum_le_sum fun Γ_c _ ↦ hterm Γ_c).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) wFine
  refine ⟨hmain, fun hlog ↦ hmain.trans ?_⟩
  have hbn_nn : 0 ≤ polymerBanachNorm κ (torusSpan4D Nf) K_old :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hexp_half : Real.exp (-(r₀ : ℝ) * κ) ≤ 1 / 2 := by
    have h1 : Real.exp (-(r₀ : ℝ) * κ) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  exact mul_le_mul_of_nonneg_right hexp_half hbn_nn

/-- Gaussian Schur group weight on `Link4D Nc → Multiplicative ℝ` (`1 = Multiplicative.ofAdd 0`). -/
def gaussianSchurGroupWeight (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a β : ℝ)
    (V : Link4D Nc → Multiplicative ℝ) : ℝ :=
  multidimGaussZ (β • nonTreeHessMat Nc a) *
    Real.exp (-(β / 2) * quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ (V ℓ).toAdd))

/-- Explicit `Nc`-independent Banach-norm constant for `pinnedMobiusActivity` of
    `gaussianSchurGroupWeight` at rate `nonTreeCTRate a / 2`. -/
def gaussianSchurBanachConst (a : ℝ) : ℝ :=
  (1600 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
    (2 / (1 - Real.exp (-(nonTreeCTRate a / 8)))) ^ 4

/-- **BWS3e (`gaussianSchur_pinned_banach_and_wrap_bounds`):**
    Evaluates `mobiusClusterActivity` on `gaussianSchurGroupWeight Nc a β`:
    1. Exact vanishing `mobiusClusterActivity ... Γ V = 0` for all `3 ≤ Γ.card`;
    2. `Nc`-uniform `polymerBanachNorm (nonTreeCTRate a / 2)` bound on `pinnedMobiusActivity`;
    3. Exponential `L_wrap` decay of `extractedWrapRemainder` (`1 ≤ L_wrap`). -/
theorem gaussianSchur_pinned_banach_and_wrap_bounds
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β r_c : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hrc : 0 ≤ r_c)
    {V : Link4D Nc → Multiplicative ℝ}
    (hV : ∀ ℓ : Link4D Nc, |(V ℓ).toAdd| ≤ r_c) :
    let W_g := gaussianSchurGroupWeight Nc a β
    (∀ Γ : Finset (Site4D Nc), 3 ≤ Γ.card → mobiusClusterActivity W_g Γ V = 0) ∧
    (∀ L_wrap : ℕ,
      polymerBanachNorm (nonTreeCTRate a / 2) (torusSpan4D Nc)
          (fun γ ↦ pinnedMobiusActivity W_g L_wrap γ V) ≤
        gaussianSchurBanachConst a * β * r_c ^ 2) ∧
    (∀ {L_wrap : ℕ}, 1 ≤ L_wrap →
      |extractedWrapRemainder W_g L_wrap V| ≤
        2 * gaussianSchurBanachConst a * (Fintype.card (Site4D Nc) : ℝ) * β * r_c ^ 2 *
          Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ))) := by
  intro W_g
  set B : Link4D Nc → ℝ := fun ℓ ↦ (V ℓ).toAdd
  set M := schurCoarseMat Nc a
  have hZ_pos : 0 < multidimGaussZ (β • nonTreeHessMat Nc a) :=
    (schurCoarseMat_gaussian_integral_pushforward (Nc := Nc) ha hβ B).1
  have hM_symm : ∀ ℓ₁ ℓ₂ : Link4D Nc, M ℓ₂ ℓ₁ = M ℓ₁ ℓ₂ := by
    intro ℓ₁ ℓ₂
    have h := (jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha).1.apply ℓ₁ ℓ₂
    rwa [star_trivial] at h
  let pairBlk (x y : Site4D Nc) : ℝ :=
    ∑ μ : Fin 4, ∑ ν : Fin 4, B (x, μ) * M (x, μ) (y, ν) * B (y, ν)
  have hpair_symm : ∀ x y : Site4D Nc, pairBlk y x = pairBlk x y := by
    intro x y; unfold pairBlk
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hM_symm (x, μ) (y, ν)]; ring
  have hlog_pin : ∀ S : Finset (Site4D Nc),
      Real.log (W_g (pinLinksToSites S V) / W_g (fun _ ↦ 1)) =
        ∑ x : Site4D Nc, ∑ y : Site4D Nc,
          if ({x, y} : Finset (Site4D Nc)) ⊆ S then -(β / 2) * pairBlk x y else 0 := by
    intro S
    have hW1 : W_g (fun _ ↦ 1) = multidimGaussZ (β • nonTreeHessMat Nc a) := by
      unfold W_g gaussianSchurGroupWeight
      have hq0 : quadFormMat M (fun _ ↦ ((1 : Multiplicative ℝ)).toAdd) = 0 := by
        unfold quadFormMat; simp
      rw [hq0, mul_zero, Real.exp_zero, mul_one]
    have hratio : W_g (pinLinksToSites S V) / W_g (fun _ ↦ 1) =
        Real.exp (-(β / 2) * quadFormMat M (fun ℓ ↦ if ℓ.1 ∈ S then B ℓ else 0)) := by
      rw [hW1]; unfold W_g gaussianSchurGroupWeight
      rw [mul_div_cancel_left₀ _ hZ_pos.ne']
      have hfn : (fun ℓ : Link4D Nc ↦ (pinLinksToSites S V ℓ).toAdd) =
          (fun ℓ ↦ if ℓ.1 ∈ S then B ℓ else 0) := by
        funext ℓ; unfold pinLinksToSites; split_ifs <;> simp [B]
      rw [hfn]
    rw [hratio, Real.log_exp]
    unfold quadFormMat
    rw [Fintype.sum_prod_type]
    have h1 : (-(β / 2) * ∑ x : Site4D Nc, ∑ μ : Fin 4, ∑ j : Link4D Nc,
          (if x ∈ S then B (x, μ) else 0) * M (x, μ) j * (if j.1 ∈ S then B j else 0)) =
        ∑ x : Site4D Nc, ∑ y : Site4D Nc,
          if x ∈ S ∧ y ∈ S then -(β / 2) * pairBlk x y else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hinner : (∑ μ : Fin 4, ∑ j : Link4D Nc,
            (if x ∈ S then B (x, μ) else 0) * M (x, μ) j * (if j.1 ∈ S then B j else 0)) =
          ∑ y : Site4D Nc, if x ∈ S ∧ y ∈ S then pairBlk x y else 0 := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp [hx, hy, pairBlk]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hsub_iff : (({x, y} : Finset (Site4D Nc)) ⊆ S) ↔ (x ∈ S ∧ y ∈ S) := by
      simp [Finset.insert_subset_iff]
    simp only [hsub_iff]
  have hmob_eval : ∀ Γ : Finset (Site4D Nc),
      mobiusClusterActivity W_g Γ V =
        ∑ x : Site4D Nc, ∑ y : Site4D Nc,
          if ({x, y} : Finset (Site4D Nc)) = Γ then -(β / 2) * pairBlk x y else 0 := by
    intro Γ
    unfold mobiusClusterActivity
    simp_rw [hlog_pin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxyΓ : ({x, y} : Finset (Site4D Nc)) ⊆ Γ
    · have hfilt : (∑ S ∈ Γ.powerset,
          (-1 : ℝ) ^ (Γ.card - S.card) *
            (if ({x, y} : Finset (Site4D Nc)) ⊆ S then -(β / 2) * pairBlk x y else 0)) =
          (∑ S ∈ Γ.powerset.filter (fun S ↦ ({x, y} : Finset (Site4D Nc)) ⊆ S),
            (-1 : ℝ) ^ (Γ.card - S.card)) * (-(β / 2) * pairBlk x y) := by
        conv_rhs => rw [Finset.sum_mul, Finset.sum_filter]
        exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
      rw [hfilt, mobius_upper_sum_eq hxyΓ]
      split_ifs <;> ring
    · have hzero_lhs : (∑ S ∈ Γ.powerset,
          (-1 : ℝ) ^ (Γ.card - S.card) *
            (if ({x, y} : Finset (Site4D Nc)) ⊆ S then -(β / 2) * pairBlk x y else 0)) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hnot : ¬ (({x, y} : Finset (Site4D Nc)) ⊆ S) :=
          fun hsub ↦ hxyΓ (hsub.trans (Finset.mem_powerset.mp hS))
        simp [hnot]
      have hne_Γ : ({x, y} : Finset (Site4D Nc)) ≠ Γ :=
        fun heq ↦ hxyΓ (heq ▸ Finset.Subset.refl _)
      rw [hzero_lhs]
      simp only [hne_Γ, ↓reduceIte]
  have hvan3 : ∀ Γ : Finset (Site4D Nc), 3 ≤ Γ.card → mobiusClusterActivity W_g Γ V = 0 := by
    intro Γ h3
    rw [hmob_eval Γ]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : ({x, y} : Finset (Site4D Nc)) ≠ Γ := by
      intro heq
      have hc2 : ({x, y} : Finset (Site4D Nc)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      rw [heq] at hc2; omega
    simp only [hne, ↓reduceIte]
  have hpair_bd : ∀ {x y : Site4D Nc}, x ≠ y →
      |pairBlk x y| ≤
        (3200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
          r_c ^ 2 * Real.exp (-nonTreeCTRate a * (torusPairDist4D x y : ℝ)) := by
    intro x y hxy
    set K_xy := (200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
      Real.exp (-nonTreeCTRate a * (torusPairDist4D x y : ℝ))
    have hterm : ∀ (μ ν : Fin 4), |B (x, μ) * M (x, μ) (y, ν) * B (y, ν)| ≤ r_c ^ 2 * K_xy := by
      intro μ ν
      have hne_l : ((x, μ) : Link4D Nc) ≠ (y, ν) := fun h ↦ hxy (congrArg Prod.fst h)
      have hdec := schurCoarseMat_offDiag_exp_decay (Nc := Nc) ha hne_l
      rw [abs_mul, abs_mul]
      have hb_prod : |B (x, μ)| * |B (y, ν)| ≤ r_c ^ 2 := by
        rw [sq]; exact mul_le_mul (hV (x, μ)) (hV (y, ν)) (abs_nonneg _) hrc
      calc |B (x, μ)| * |M (x, μ) (y, ν)| * |B (y, ν)|
          = (|B (x, μ)| * |B (y, ν)|) * |M (x, μ) (y, ν)| := by ring
        _ ≤ r_c ^ 2 * K_xy := mul_le_mul hb_prod hdec (abs_nonneg _) (sq_nonneg r_c)
    calc |pairBlk x y|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |B (x, μ) * M (x, μ) (y, ν) * B (y, ν)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (r_c ^ 2 * K_xy) :=
          Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ hterm μ ν
      _ = (3200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
            r_c ^ 2 * Real.exp (-nonTreeCTRate a * (torusPairDist4D x y : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [K_xy]; ring
  have hmob_pair : ∀ {x y : Site4D Nc}, x ≠ y →
      mobiusClusterActivity W_g ({x, y} : Finset (Site4D Nc)) V = -β * pairBlk x y := by
    intro x y hxy
    rw [hmob_eval]
    have hset_iff : ∀ u v : Site4D Nc,
        (({u, v} : Finset (Site4D Nc)) = {x, y}) ↔ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
      intro u v
      constructor
      · intro heq
        have hu : u ∈ ({x, y} : Finset (Site4D Nc)) := heq ▸ Finset.mem_insert_self u {v}
        have hv : v ∈ ({x, y} : Finset (Site4D Nc)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hx_in : x ∈ ({u, v} : Finset (Site4D Nc)) := heq.symm ▸ Finset.mem_insert_self x {y}
        have hy_in : y ∈ ({u, v} : Finset (Site4D Nc)) :=
          heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hx_in hy_in
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · rcases hy_in with rfl | rfl <;> exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases hx_in with h1 | h1 <;> exact absurd h1 hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · ext z; simp [or_comm]
    simp_rw [hset_iff]
    rw [← Fintype.sum_prod_type']
    have h2 : (Finset.univ.filter fun p : Site4D Nc × Site4D Nc ↦
        (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩; simp
    rw [← Finset.sum_filter, h2,
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton, hpair_symm y x]
    ring
  have hself : ∀ z : Site4D Nc, torusPairDist4D z z = 0 := by
    intro z; unfold torusPairDist4D
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ by
      unfold torusTimeDist; rw [Nat.dist_self]; omega)
  have hspan_pair : ∀ x y : Site4D Nc,
      torusSpan4D Nc ({x, y} : Finset (Site4D Nc)) = torusPairDist4D x y := by
    intro x y
    have hsymm : torusPairDist4D y x = torusPairDist4D x y := by
      unfold torusPairDist4D
      refine Finset.sup_congr rfl fun μ _ ↦ ?_
      unfold torusTimeDist; rw [Nat.dist_comm]
    unfold torusSpan4D
    apply le_antisymm
    · refine Finset.sup_le fun ⟨u, v⟩ hp ↦ ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · rw [hself]; exact Nat.zero_le _
      · exact le_rfl
      · rw [hsymm]
      · rw [hself]; exact Nat.zero_le _
    · exact Finset.le_sup (f := fun p : Site4D Nc × Site4D Nc ↦ torusPairDist4D p.1 p.2)
        (b := (x, y))
        (Finset.mem_product.mpr
          ⟨Finset.mem_insert_self x {y}, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
  refine ⟨hvan3, fun L_wrap ↦ ?_, fun {L_wrap} hLw1 ↦ ?_⟩
  · -- `polymerBanachNorm (nonTreeCTRate a / 2)` bound on `pinnedMobiusActivity`:
    unfold polymerBanachNorm
    have hsub_img : ∀ γ : Finset (Site4D Nc),
        pinnedMobiusActivity W_g L_wrap γ V ≠ 0 →
        ∃ y : Site4D Nc, y ≠ 0 ∧ γ = {0, y} := by
      intro γ hne0
      unfold pinnedMobiusActivity at hne0
      split_ifs at hne0 with hcond
      · have hcard_lt3 : γ.card < 3 := by
          by_contra hge3
          exact hne0 (by rw [hvan3 γ (by omega), mul_zero])
        have hcard_ge2 : 2 ≤ γ.card := by
          by_contra hlt2
          have hc1 : γ.card ≤ 1 := by omega
          have hsub0 : γ ⊆ {0} := fun z hz ↦ by
            have hle := Finset.card_le_card
              (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hcond.1))
            by_contra hne_z
            rw [Finset.card_insert_of_notMem (by simp [hne_z]), Finset.card_singleton] at hle
            omega
          have hsp0 : torusSpan4D Nc γ = 0 := by
            rcases Finset.subset_singleton_iff.mp hsub0 with rfl | rfl
            · unfold torusSpan4D; simp
            · simpa [hself] using hspan_pair 0 0
          have := hcond.2.1; omega
        have hc2 : γ.card = 2 := by omega
        have her_card : (γ.erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem hcond.1, hc2]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her_card
        have hy_mem : y ∈ γ.erase 0 := hy_eq ▸ Finset.mem_singleton_self y
        refine ⟨y, (Finset.mem_erase.mp hy_mem).1, ?_⟩
        rw [← Finset.insert_erase hcond.1, hy_eq]
      · exact absurd rfl hne0
    let S_pairs : Finset (Finset (Site4D Nc)) :=
      (Finset.univ.erase (0 : Site4D Nc)).image fun y ↦ ({0, y} : Finset (Site4D Nc))
    have hvan_out : ∀ γ : Finset (Site4D Nc), γ ∉ S_pairs →
        |pinnedMobiusActivity W_g L_wrap γ V| *
          Real.exp (nonTreeCTRate a / 2 * (torusSpan4D Nc γ : ℝ)) = 0 := by
      intro γ hnot
      by_cases hz : pinnedMobiusActivity W_g L_wrap γ V = 0
      · simp [hz]
      · obtain ⟨y, hy0, rfl⟩ := hsub_img γ hz
        exact absurd (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩, rfl⟩)
          hnot
    rw [← Finset.sum_subset (Finset.subset_univ S_pairs) fun γ _ hnot ↦ hvan_out γ hnot]
    have hinj_pair : ∀ y₁ ∈ Finset.univ.erase (0 : Site4D Nc),
        ∀ y₂ ∈ Finset.univ.erase (0 : Site4D Nc),
        ({0, y₁} : Finset (Site4D Nc)) = {0, y₂} → y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ≠ 0 := (Finset.mem_erase.mp hy₁).1
      have hm : y₁ ∈ ({0, y₂} : Finset (Site4D Nc)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left h1
    rw [Finset.sum_image hinj_pair]
    set C_p := (1600 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
      β * r_c ^ 2
    have hy_bd : ∀ y ∈ Finset.univ.erase (0 : Site4D Nc),
        |pinnedMobiusActivity W_g L_wrap {0, y} V| *
          Real.exp (nonTreeCTRate a / 2 * (torusSpan4D Nc {0, y} : ℝ)) ≤
        C_p * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have h0y : (0 : Site4D Nc) ≠ y := hy0.symm
      rw [hspan_pair 0 y]
      unfold pinnedMobiusActivity
      split_ifs with hcond
      · rw [Finset.card_pair h0y, hmob_pair h0y]
        push_cast
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_neg, abs_of_pos hβ]
        have hp := hpair_bd h0y
        have hexp_prod : Real.exp (-nonTreeCTRate a * (torusPairDist4D 0 y : ℝ)) *
            Real.exp (nonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ)) =
            Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 / 2 : ℝ) * (β * |pairBlk 0 y|) *
                Real.exp (nonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ))
            ≤ (1 / 2 : ℝ) * (β * ((3200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) /
                  nonTreeCoercivityConst a) * r_c ^ 2 *
                Real.exp (-nonTreeCTRate a * (torusPairDist4D 0 y : ℝ)))) *
                Real.exp (nonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hβ.le) (by norm_num)
          _ = C_p * (Real.exp (-nonTreeCTRate a * (torusPairDist4D 0 y : ℝ)) *
                Real.exp (nonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ))) := by
              dsimp [C_p]; ring
          _ = C_p * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) := by
              rw [hexp_prod]
      · rw [abs_zero, zero_mul]
        have hc_pos := nonTreeCoercivityConst_pos ha
        dsimp [C_p]; positivity
    have hc_pos := nonTreeCoercivityConst_pos ha
    have hCp_nn : 0 ≤ C_p := by dsimp [C_p]; positivity
    have hsum_er : (∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
          Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ))) ≤
        ∑ y : Site4D Nc, Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hsum_all := sum_site4D_exp_torusPairDist4D_le (Nc := Nc) 0
      (half_pos (nonTreeCTRate_pos ha))
    calc (∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
          |pinnedMobiusActivity W_g L_wrap {0, y} V| *
            Real.exp (nonTreeCTRate a / 2 * (torusSpan4D Nc {0, y} : ℝ)))
        ≤ ∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
            C_p * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) :=
          Finset.sum_le_sum hy_bd
      _ = C_p * ∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
            Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_p * (2 / (1 - Real.exp (-(nonTreeCTRate a / 2 / 4)))) ^ 4 :=
          mul_le_mul_of_nonneg_left (hsum_er.trans hsum_all) hCp_nn
      _ = gaussianSchurBanachConst a * β * r_c ^ 2 := by
          unfold gaussianSchurBanachConst; dsimp [C_p]; ring_nf
  · -- Exponential `L_wrap` decay of `extractedWrapRemainder`:
    unfold extractedWrapRemainder
    -- Bound by summing `(1 / 2)` over ordered pairs `(x, y)` with `L_wrap ≤ torusPairDist4D x y`:
    have hγ_pos := nonTreeCTRate_pos ha
    have hc_pos := nonTreeCoercivityConst_pos ha
    have hsub_wrap : ∀ Γ ∈ Finset.univ.filter
        (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
        mobiusClusterActivity W_g Γ V ≠ 0 →
        ∃ p : Site4D Nc × Site4D Nc, p.1 ≠ p.2 ∧ L_wrap ≤ torusPairDist4D p.1 p.2 ∧
          Γ = {p.1, p.2} := by
      intro Γ hΓ hne0
      have hLw_Γ : L_wrap ≤ torusSpan4D Nc Γ := (Finset.mem_filter.mp hΓ).2
      have hlt3 : Γ.card < 3 := by
        by_contra hge3; exact hne0 (hvan3 Γ (by omega))
      have hge2 : 2 ≤ Γ.card := by
        by_contra hlt2
        have hc1 : Γ.card ≤ 1 := by omega
        have hsp0 : torusSpan4D Nc Γ = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
          · rw [Finset.card_eq_zero.mp h0]; unfold torusSpan4D; simp
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
            simpa [hself] using hspan_pair x x
        omega
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (by omega : Γ.card = 2)
      rw [hspan_pair x y] at hLw_Γ
      exact ⟨(x, y), hxy, hLw_Γ, rfl⟩
    -- Note each unordered `{x, y}` (`x ≠ y`) is hit by `(x, y)` and `(y, x)`:
    let P_wrap : Finset (Site4D Nc × Site4D Nc) :=
      Finset.univ.filter fun p : Site4D Nc × Site4D Nc ↦
        p.1 ≠ p.2 ∧ L_wrap ≤ torusPairDist4D p.1 p.2
    let S_img : Finset (Finset (Site4D Nc)) :=
      P_wrap.image (fun p ↦ ({p.1, p.2} : Finset (Site4D Nc)))
    have hsum_le_pairs :
        |∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
          mobiusClusterActivity W_g Γ V| ≤
        ∑ p ∈ P_wrap, (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := by
      calc |∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
            mobiusClusterActivity W_g Γ V|
          ≤ ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
              |mobiusClusterActivity W_g Γ V| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ Γ ∈ S_img, |mobiusClusterActivity W_g Γ V| := by
            have hpt : ∀ Γ ∈ Finset.univ.filter
                (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
                |mobiusClusterActivity W_g Γ V| =
                  if Γ ∈ S_img then |mobiusClusterActivity W_g Γ V| else 0 := by
              intro Γ hΓ
              by_cases hmem : Γ ∈ S_img
              · simp [hmem]
              · have hz : mobiusClusterActivity W_g Γ V = 0 := by
                  by_contra hne0
                  obtain ⟨p, hp1, hp2, rfl⟩ := hsub_wrap Γ hΓ hne0
                  exact hmem (Finset.mem_image.mpr
                    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1, hp2⟩, rfl⟩)
                simp [hmem, hz]
            rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ h ↦ (Finset.mem_filter.mp h).2)
              (fun _ _ _ ↦ abs_nonneg _)
        _ ≤ ∑ p ∈ P_wrap, (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun p : Site4D Nc × Site4D Nc ↦ ({p.1, p.2} : Finset (Site4D Nc)))
              (fun p hp ↦ Finset.mem_image_of_mem _ hp)
              (fun p ↦ (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|))]
            refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
            obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hΓ
            obtain ⟨hp₀_ne, hp₀_L⟩ := (Finset.mem_filter.mp hp₀).2
            rw [hmob_pair hp₀_ne, abs_mul, abs_neg, abs_of_pos hβ]
            have hp0_rev : (p₀.2, p₀.1) ∈ P_wrap := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_ne.symm, ?_⟩
              have hsym : torusPairDist4D p₀.2 p₀.1 = torusPairDist4D p₀.1 p₀.2 := by
                rw [← hspan_pair, ← hspan_pair]
                congr 1; ext z; simp [or_comm]
              rwa [hsym]
            have h2mem : ({p₀, (p₀.2, p₀.1)} : Finset (Site4D Nc × Site4D Nc)) ⊆
                P_wrap.filter (fun p ↦ ({p.1, p.2} : Finset (Site4D Nc)) = {p₀.1, p₀.2}) := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hp₀, rfl⟩
              · refine Finset.mem_filter.mpr ⟨hp0_rev, ?_⟩
                ext z; simp [or_comm]
            have hne_pair : p₀ ≠ (p₀.2, p₀.1) := fun h ↦ hp₀_ne (congrArg Prod.fst h)
            calc β * |pairBlk p₀.1 p₀.2|
                = (1 / 2 : ℝ) * (β * |pairBlk p₀.1 p₀.2|) +
                    (1 / 2 : ℝ) * (β * |pairBlk p₀.2 p₀.1|) := by
                  rw [hpair_symm p₀.2 p₀.1]; ring
              _ = ∑ p ∈ ({p₀, (p₀.2, p₀.1)} : Finset (Site4D Nc × Site4D Nc)),
                    (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := by
                  rw [Finset.sum_insert (by simp [hne_pair]), Finset.sum_singleton]
              _ ≤ ∑ p ∈ P_wrap.filter (fun p ↦ ({p.1, p.2} : Finset (Site4D Nc)) = {p₀.1, p₀.2}),
                    (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) :=
                  Finset.sum_le_sum_of_subset_of_nonneg h2mem fun _ _ _ ↦ by positivity
    set K_c := (1600 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) / nonTreeCoercivityConst a) *
      β * r_c ^ 2 * Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ))
    have hp_term : ∀ p ∈ P_wrap,
        (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) ≤
          K_c * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) := by
      intro p hp
      obtain ⟨hp_ne, hp_Lw⟩ := (Finset.mem_filter.mp hp).2
      have hLw_r : (L_wrap : ℝ) ≤ (torusPairDist4D p.1 p.2 : ℝ) := by exact_mod_cast hp_Lw
      have hexp_sp : Real.exp (-nonTreeCTRate a * (torusPairDist4D p.1 p.2 : ℝ)) ≤
          Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ)) *
            Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|)
          ≤ (1 / 2 : ℝ) * (β * ((3200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) /
                nonTreeCoercivityConst a) * r_c ^ 2 *
              Real.exp (-nonTreeCTRate a * (torusPairDist4D p.1 p.2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpair_bd hp_ne) hβ.le)
              (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (β * ((3200 * a ^ 2 * Real.exp (2 * nonTreeCTRate a) /
                nonTreeCoercivityConst a) * r_c ^ 2 *
              (Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ)) *
                Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hβ.le) (by norm_num)
            exact mul_le_mul_of_nonneg_left hexp_sp (by positivity)
        _ = K_c * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) := by
            dsimp [K_c]; ring
    calc |∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
          mobiusClusterActivity W_g Γ V|
        ≤ ∑ p ∈ P_wrap, (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := hsum_le_pairs
      _ ≤ ∑ p ∈ P_wrap,
            K_c * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) :=
          Finset.sum_le_sum hp_term
      _ ≤ ∑ p : Site4D Nc × Site4D Nc,
            K_c * Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by dsimp [K_c]; positivity
      _ = K_c * ∑ x : Site4D Nc, ∑ y : Site4D Nc,
            Real.exp (-(nonTreeCTRate a / 2) * (torusPairDist4D x y : ℝ)) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
      _ ≤ K_c * ∑ _x : Site4D Nc,
            (2 / (1 - Real.exp (-(nonTreeCTRate a / 2 / 4)))) ^ 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [K_c]; positivity)
          exact Finset.sum_le_sum fun x _ ↦
            sum_site4D_exp_torusPairDist4D_le x (half_pos hγ_pos)
      _ ≤ 2 * gaussianSchurBanachConst a * (Fintype.card (Site4D Nc) : ℝ) * β * r_c ^ 2 *
            Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hnn_rhs : 0 ≤ gaussianSchurBanachConst a * (Fintype.card (Site4D Nc) : ℝ) * β *
              r_c ^ 2 * Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ)) := by
            unfold gaussianSchurBanachConst
            have hexp_lt : Real.exp (-(nonTreeCTRate a / 8)) < 1 :=
              Real.exp_lt_one_iff.mpr (by linarith)
            have h1sub : 0 < 1 - Real.exp (-(nonTreeCTRate a / 8)) := by linarith
            positivity
          have heq1 : K_c * ((Fintype.card (Site4D Nc) : ℝ) *
                (2 / (1 - Real.exp (-(nonTreeCTRate a / 2 / 4)))) ^ 4) =
              gaussianSchurBanachConst a * (Fintype.card (Site4D Nc) : ℝ) * β * r_c ^ 2 *
                Real.exp (-(nonTreeCTRate a / 2) * (L_wrap : ℝ)) := by
            unfold gaussianSchurBanachConst; dsimp [K_c]; ring_nf
          linarith

/-! ## Section 4 (`BWS4`): `linkHaar4D` Markov Fubini Conservation, Coarse-Cell Mayer Partition,
and Continuous Coarse Small-Field Cutoff -/

private lemma continuous_plaqHol4D_bws4 {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (p : Plaquette4D N) :
    Continuous fun U : Link4D N → G ↦ plaquetteHolonomy4D U p := by
  let x := p.1; let μ := p.2.1.1; let ν := p.2.1.2
  exact (((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
    (continuous_apply (shiftSite4D x ν, μ)).inv).mul (continuous_apply (x, ν)).inv

private lemma integral_indicator_stapledBlockKer_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {S : Set (Link4D Nf → G)} (hS : MeasurableSet S)
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) :
    (∫ V : Link4D Nc → G,
        (∫ U : Link4D Nf → G,
          S.indicator (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w U') U
          ∂(linkHaar4D G Nf))
        ∂(linkHaar4D G Nc)) =
      ∫ U in S, w U ∂(linkHaar4D G Nf) := by
  let f : (Link4D Nf → G) → (Link4D Nc → G) → ℝ :=
    fun U V ↦ S.indicator (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w U') U
  let f₀ : (Link4D Nf → G) × (Link4D Nc → G) → ℝ :=
    Function.uncurry fun U V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U
  have hf₀_cont : Continuous f₀ :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).mul (hw.comp continuous_fst)
  have hf₀_int : Integrable f₀ ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hf₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_eq : Function.uncurry f =
      (S ×ˢ (Set.univ : Set (Link4D Nc → G))).indicator f₀ := by
    funext ⟨U, V⟩
    by_cases hU : U ∈ S <;> simp [f, f₀, hU]
  have hf_int : Integrable (Function.uncurry f) ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hf_eq ▸ hf₀_int.indicator (hS.prod MeasurableSet.univ)
  change (∫ V, (∫ U, f U V ∂(linkHaar4D G Nf)) ∂(linkHaar4D G Nc)) =
    ∫ U in S, w U ∂(linkHaar4D G Nf)
  rw [← MeasureTheory.integral_integral_swap hf_int]
  have hinner : ∀ U : Link4D Nf → G,
      (∫ V, f U V ∂(linkHaar4D G Nc)) = S.indicator w U := fun U ↦ by
    by_cases hU : U ∈ S
    · have hpt : ∀ V : Link4D Nc → G,
          f U V = stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U :=
        fun V ↦ Set.indicator_of_mem hU _
      simp_rw [hpt]
      rw [MeasureTheory.integral_mul_const,
        integral_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a U,
        one_mul, Set.indicator_of_mem hU]
    · have hpt : ∀ V : Link4D Nc → G, f U V = 0 := fun V ↦ Set.indicator_of_notMem hU _
      simp_rw [hpt]
      rw [integral_zero, Set.indicator_of_notMem hU]
  simp_rw [hinner]
  exact MeasureTheory.integral_indicator hS

/-- **BWS4a (`integral_stepSmallLarge_eq`):**
    Exact `linkHaar4D` Markov Fubini conservation for `stepSmallFieldWeight` and
    `stepLargeFieldWeight`: integrating over `V : Link4D Nc → G` recovers the fine restricted
    `linkHaar4D G Nf` integrals over `smallFieldSet4D s Nf` and `(smallFieldSet4D s Nf)ᶜ`. -/
theorem integral_stepSmallLarge_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) :
    (∫ V : Link4D Nc → G, stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V
        ∂(linkHaar4D G Nc)) =
      (∫ U in smallFieldSet4D s Nf, w U ∂(linkHaar4D G Nf)) ∧
    (∫ V : Link4D Nc → G, stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V
        ∂(linkHaar4D G Nc)) =
      (∫ U in (smallFieldSet4D s Nf)ᶜ, w U ∂(linkHaar4D G Nf)) := by
  have hS : MeasurableSet (smallFieldSet4D s Nf) := (isOpen_smallFieldSet4D hs).measurableSet
  exact ⟨integral_indicator_stapledBlockKer_eq G hS hs a hw,
    integral_indicator_stapledBlockKer_eq G hS.compl hs a hw⟩

/-- Coarse-cell small-field event `{U | ∀ p ∈ cellPlaqFinset x, s 1 - s (U_p) < 1}` on cell `x`. -/
def cellSmallFieldSet4D {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (x : Site4D Nc) : Set (Link4D Nf → G) :=
  {U | ∀ p ∈ cellPlaqFinset (Nf := Nf) x, s 1 - s (plaquetteHolonomy4D U p) < 1}

private lemma isOpen_cellSmallFieldSet4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (x : Site4D Nc) :
    IsOpen (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x) := by
  have heq : cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x =
      ⋂ p ∈ cellPlaqFinset (Nf := Nf) x, {U | s 1 - s (plaquetteHolonomy4D U p) < 1} := by
    ext U; simp [cellSmallFieldSet4D]
  rw [heq]
  exact isOpen_biInter_finset fun p _ ↦
    isOpen_lt (continuous_const.sub (hs.comp (continuous_plaqHol4D_bws4 p))) continuous_const

private lemma iInter_cellSmallFieldSet4D_eq {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) :
    (⋂ x : Site4D Nc, cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x) =
      smallFieldSet4D s Nf := by
  ext U
  simp only [Set.mem_iInter]
  dsimp only [cellSmallFieldSet4D, smallFieldSet4D]
  constructor
  · intro hall p
    let q := (blockSiteEquiv hNf).symm p.1
    have hp_mem : p ∈ cellPlaqFinset (Nf := Nf) q.1 := by
      unfold cellPlaqFinset
      refine Finset.mem_image.mpr ⟨(q.2, p.2), Finset.mem_univ _, ?_⟩
      have hb : blockSite4D (Nf := Nf) q.1 q.2 = p.1 :=
        (blockSiteEquiv hNf).apply_symm_apply p.1
      exact Prod.ext hb rfl
    exact hall q.1 p hp_mem
  · intro hU x p _
    exact hU p

/-- Coarse-cell Mayer inclusion-exclusion block weight indexed by the exact set `Γ` of excited
    (`∉ cellSmallFieldSet4D`) coarse cells. -/
def cellPolymerBlockWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (w : (Link4D Nf → G) → ℝ)
    (Γ : Finset (Site4D Nc)) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    ((∏ x ∈ Γᶜ,
        (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ)) U) *
      (∏ x ∈ Γ,
        (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) *
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U)
    ∂(linkHaar4D G Nf)

private def cellMayerEvent {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (Γ : Finset (Site4D Nc)) : Set (Link4D Nf → G) :=
  (⋂ x ∈ Γᶜ, cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x) ∩
    (⋂ x ∈ Γ, (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ)

private lemma measurableSet_cellMayerEvent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (Γ : Finset (Site4D Nc)) :
    MeasurableSet (cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ) :=
  (Finset.measurableSet_biInter _ fun x _ ↦ (isOpen_cellSmallFieldSet4D hs x).measurableSet).inter
    (Finset.measurableSet_biInter _ fun x _ ↦
      (isOpen_cellSmallFieldSet4D hs x).measurableSet.compl)

private lemma mayer_prod_mul_eq_indicator {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (Γ : Finset (Site4D Nc)) (F : (Link4D Nf → G) → ℝ) (U : Link4D Nf → G) :
    ((∏ x ∈ Γᶜ,
        (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ)) U) *
      (∏ x ∈ Γ,
        (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) *
      F U =
      (cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ).indicator F U := by
  by_cases hU : U ∈ cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ
  · have hU1 := hU.1
    have hU2 := hU.2
    rw [Set.mem_iInter₂] at hU1 hU2
    have hp1 : (∏ x ∈ Γᶜ,
        (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ)) U) = 1 :=
      Finset.prod_eq_one fun x hx ↦ Set.indicator_of_mem (hU1 x hx) _
    have hp2 : (∏ x ∈ Γ,
        (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) = 1 :=
      Finset.prod_eq_one fun x hx ↦ Set.indicator_of_mem (hU2 x hx) _
    rw [hp1, hp2, one_mul, one_mul, Set.indicator_of_mem hU]
  · rw [Set.indicator_of_notMem hU]
    by_cases h1 : ∀ x ∈ Γᶜ, U ∈ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x
    · have h2 : ¬ ∀ x ∈ Γ, U ∈ (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ := by
        intro hall2
        exact hU ⟨Set.mem_iInter₂.mpr h1, Set.mem_iInter₂.mpr hall2⟩
      push Not at h2
      obtain ⟨x₀, hx₀, hx₀_not⟩ := h2
      have hp2 : (∏ x ∈ Γ,
          (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) = 0 :=
        Finset.prod_eq_zero hx₀ (Set.indicator_of_notMem hx₀_not _)
      rw [hp2, mul_zero, zero_mul]
    · push Not at h1
      obtain ⟨x₀, hx₀, hx₀_not⟩ := h1
      have hp1 : (∏ x ∈ Γᶜ,
          (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ)) U) = 0 :=
        Finset.prod_eq_zero hx₀ (Set.indicator_of_notMem hx₀_not _)
      rw [hp1, zero_mul, zero_mul]

/-- **BWS4b (`cellPolymerBlockWeight_partition_and_wilsonProb_le`):**
    Exact coarse-cell Mayer inclusion-exclusion partition of the `stapledBlockKer` pushforward
    (`Γ = ∅` equals `stepSmallFieldWeight`, sum over all `Γ` equals the full pushforward,
    nonempty `Γ` sum equals `stepLargeFieldWeight`) together with the `wilsonProb4D` Peierls
    bound `≤ peierlsCellProb` (`≤ cPeierlsUV * exp(-(cLfUV * β))` for `1 ≤ β`) whenever
    `x₀ ∈ Γ`. -/
theorem cellPolymerBlockWeight_partition_and_wilsonProb_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) :
    (∀ {s : G → ℝ} {w : (Link4D Nf → G) → ℝ}, Continuous s → Continuous w →
      ∀ V : Link4D Nc → G,
        cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w ∅ V =
          stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V ∧
        (∑ Γ : Finset (Site4D Nc), cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V) =
          (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U ∂(linkHaar4D G Nf)) ∧
        (∑ Γ ∈ Finset.univ.erase (∅ : Finset (Site4D Nc)),
            cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V) =
          stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V) ∧
    (∀ (β : ℝ) (Γ : Finset (Site4D Nc)) {x₀ : Site4D Nc}, x₀ ∈ Γ →
      let w_β := wilsonBoltzmann4D L.carrier.wilsonPlaq β
      let I_Γ := ∫ V : Link4D Nc → G,
        cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a w_β Γ V
        ∂(linkHaar4D G Nc)
      I_Γ / wilsonPartition4D G L.carrier.wilsonPlaq β Nf ≤
        peierlsCellProb G L Nc Nf β x₀ ∧
      (1 ≤ β →
        I_Γ / wilsonPartition4D G L.carrier.wilsonPlaq β Nf ≤
          cPeierlsUV G L * Real.exp (-(cLfUV * β)))) := by
  classical
  refine ⟨fun {s w} hs hw V ↦ ?_, fun β Γ {x₀} hx₀ ↦ ?_⟩
  · let F : (Link4D Nf → G) → ℝ :=
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U
    have hF_int : Integrable F (linkHaar4D G Nf) :=
      ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul
        hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hempty_ev : cellMayerEvent (Nc := Nc) (Nf := Nf) s ∅ = smallFieldSet4D s Nf := by
      unfold cellMayerEvent
      have hc : (∅ : Finset (Site4D Nc))ᶜ = Finset.univ := Finset.compl_empty
      rw [hc]
      ext U
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      rw [← Set.mem_iInter, iInter_cellSmallFieldSet4D_eq hNf s]
    have h0_eq : cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w ∅ V =
        stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V := by
      unfold cellPolymerBlockWeight stepSmallFieldWeight
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [mayer_prod_mul_eq_indicator s ∅ F U, hempty_ev]
    have hsum_pt : ∀ U : Link4D Nf → G,
        (∑ Γ : Finset (Site4D Nc),
          (cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ).indicator F U) = F U := fun U ↦ by
      let Γ_U : Finset (Site4D Nc) :=
        Finset.univ.filter fun x ↦ U ∉ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x
      have hmem_U : U ∈ cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ_U := by
        refine ⟨Set.mem_iInter₂.mpr fun x hx ↦ ?_, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
        · have hx' : ¬ U ∉ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x := by
            simpa [Γ_U] using hx
          exact not_not.mp hx'
        · exact (Finset.mem_filter.mp hx).2
      rw [Finset.sum_eq_single Γ_U]
      · exact Set.indicator_of_mem hmem_U F
      · intro Γ _ hne
        refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) F
        obtain ⟨h1, h2⟩ := hmem
        rw [Set.mem_iInter₂] at h1 h2
        ext x
        simp only [Γ_U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun hx ↦ h2 x hx
        · intro hx_not
          by_contra hx_nmem
          exact hx_not (h1 x (Finset.mem_compl.mpr hx_nmem))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsum_eq : (∑ Γ : Finset (Site4D Nc),
        cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V) =
        ∫ U, F U ∂(linkHaar4D G Nf) := by
      have hterm_eq : ∀ Γ : Finset (Site4D Nc),
          cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V =
            ∫ U, (cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ).indicator F U
              ∂(linkHaar4D G Nf) := fun Γ ↦ by
        unfold cellPolymerBlockWeight
        exact integral_congr_ae
          (Filter.Eventually.of_forall fun U ↦ mayer_prod_mul_eq_indicator s Γ F U)
      simp_rw [hterm_eq]
      rw [← integral_finsetSum Finset.univ
        (fun Γ _ ↦ hF_int.indicator (measurableSet_cellMayerEvent hs Γ))]
      exact integral_congr_ae (Filter.Eventually.of_forall hsum_pt)
    have hsplit_tot : (∫ U, F U ∂(linkHaar4D G Nf)) =
        stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V +
          stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V := by
      have hS_meas : MeasurableSet (smallFieldSet4D s Nf) :=
        (isOpen_smallFieldSet4D hs).measurableSet
      unfold stepSmallFieldWeight stepLargeFieldWeight
      change (∫ U, F U ∂(linkHaar4D G Nf)) =
        (∫ U, (smallFieldSet4D s Nf).indicator F U ∂(linkHaar4D G Nf)) +
          (∫ U, (smallFieldSet4D s Nf)ᶜ.indicator F U ∂(linkHaar4D G Nf))
      rw [← integral_add (hF_int.indicator hS_meas) (hF_int.indicator hS_meas.compl)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦
        congr_fun (Set.indicator_self_add_compl (smallFieldSet4D s Nf) F).symm U)
    have herase : (∑ Γ ∈ Finset.univ.erase (∅ : Finset (Site4D Nc)),
        cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V) =
        stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun Γ ↦ cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V) (Finset.mem_univ ∅)
      linarith [h0_eq, hsum_eq, hsplit_tot]
    exact ⟨h0_eq, hsum_eq, herase⟩
  · intro w_β I_Γ
    set s := L.carrier.wilsonPlaq
    have hs : Continuous s := L.carrier.continuous_wilsonPlaq
    have hw : Continuous w_β := continuous_wilsonBoltzmann4D G hs β
    have hs1 : s 1 = (L.repDim : ℝ) := charPlaq_one_dim L.carrier.rep
    have hI_eq : I_Γ =
        ∫ U in cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ, w_β U ∂(linkHaar4D G Nf) := by
      have hV_eq : ∀ V : Link4D Nc → G,
          cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w_β Γ V =
            ∫ U, (cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ).indicator
              (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w_β U') U
              ∂(linkHaar4D G Nf) := fun V ↦ by
        unfold cellPolymerBlockWeight
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        dsimp only
        exact mayer_prod_mul_eq_indicator s Γ
          (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w_β U') U
      change (∫ V, cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w_β Γ V
        ∂(linkHaar4D G Nc)) = _
      simp_rw [hV_eq]
      exact integral_indicator_stapledBlockKer_eq G (measurableSet_cellMayerEvent hs Γ) hs a hw
    let E_p : Plaquette4D Nf → Set (Link4D Nf → G) :=
      fun p ↦ {U | (1 : ℝ) ≤ (L.repDim : ℝ) - s (plaquetteHolonomy4D U p)}
    have hEp_meas : ∀ p : Plaquette4D Nf, MeasurableSet (E_p p) := fun p ↦
      (isClosed_le continuous_const
        (continuous_const.sub (hs.comp (continuous_plaqHol4D_bws4 p)))).measurableSet
    have hw_int : Integrable w_β (linkHaar4D G Nf) :=
      hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_le : ∀ U : Link4D Nf → G,
        (cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ).indicator w_β U ≤
          ∑ p ∈ cellPlaqFinset (Nf := Nf) x₀, (E_p p).indicator w_β U := fun U ↦ by
      have hterm_nn : ∀ p ∈ cellPlaqFinset (Nf := Nf) x₀, 0 ≤ (E_p p).indicator w_β U := by
        intro p _
        by_cases hUp : U ∈ E_p p
        · rw [Set.indicator_of_mem hUp]; exact (Real.exp_pos _).le
        · rw [Set.indicator_of_notMem hUp]
      by_cases hU : U ∈ cellMayerEvent (Nc := Nc) (Nf := Nf) s Γ
      · rw [Set.indicator_of_mem hU]
        have hx₀_not : U ∉ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x₀ :=
          Set.mem_iInter₂.mp hU.2 x₀ hx₀
        change ¬ ∀ p ∈ cellPlaqFinset (Nf := Nf) x₀,
          s 1 - s (plaquetteHolonomy4D U p) < 1 at hx₀_not
        push Not at hx₀_not
        obtain ⟨p₀, hp₀, hp₀_ge⟩ := hx₀_not
        have hUp₀ : U ∈ E_p p₀ := by
          change (1 : ℝ) ≤ (L.repDim : ℝ) - s (plaquetteHolonomy4D U p₀)
          rwa [← hs1]
        calc w_β U = (E_p p₀).indicator w_β U := (Set.indicator_of_mem hUp₀ w_β).symm
          _ ≤ ∑ p ∈ cellPlaqFinset (Nf := Nf) x₀, (E_p p).indicator w_β U :=
              Finset.single_le_sum hterm_nn hp₀
      · rw [Set.indicator_of_notMem hU]
        exact Finset.sum_nonneg hterm_nn
    have hI_le_sum : I_Γ ≤
        ∑ p ∈ cellPlaqFinset (Nf := Nf) x₀,
          ∫ U, (E_p p).indicator w_β U ∂(linkHaar4D G Nf) := by
      rw [hI_eq, ← MeasureTheory.integral_indicator (measurableSet_cellMayerEvent hs Γ),
        ← integral_finsetSum (cellPlaqFinset (Nf := Nf) x₀)
          (fun p _ ↦ hw_int.indicator (hEp_meas p))]
      exact integral_mono (hw_int.indicator (measurableSet_cellMayerEvent hs Γ))
        (integrable_finsetSum _ fun p _ ↦ hw_int.indicator (hEp_meas p)) hpt_le
    have hZ_pos : 0 < wilsonPartition4D G s β Nf := by
      unfold wilsonPartition4D
      exact integral_exp_pos
        ((continuous_wilsonBoltzmann4D G hs β).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have hdiv_le : I_Γ / wilsonPartition4D G s β Nf ≤
        peierlsCellProb G L Nc Nf β x₀ := by
      have h1 : I_Γ / wilsonPartition4D G s β Nf ≤
          ∑ p ∈ cellPlaqFinset (Nf := Nf) x₀, wilsonProb4D G s β Nf (E_p p) := by
        calc I_Γ / wilsonPartition4D G s β Nf
            ≤ (∑ p ∈ cellPlaqFinset (Nf := Nf) x₀,
                ∫ U, (E_p p).indicator w_β U ∂(linkHaar4D G Nf)) /
              wilsonPartition4D G s β Nf :=
              div_le_div_of_nonneg_right hI_le_sum hZ_pos.le
          _ = ∑ p ∈ cellPlaqFinset (Nf := Nf) x₀, wilsonProb4D G s β Nf (E_p p) := by
              rw [Finset.sum_div]; rfl
      exact h1.trans (le_max_left _ _)
    refine ⟨hdiv_le, fun hβ1 ↦ hdiv_le.trans ?_⟩
    have hCp_pos : 0 < cPeierlsUV G L :=
      (Classical.choose_spec (block2_largeField_wilsonProb4D_le L one_pos)).1
    have hspec :=
      (Classical.choose_spec (block2_largeField_wilsonProb4D_le L one_pos)).2 hNf hβ1 x₀
    have he : -(cLfUV * β) = -(1 / 2 : ℝ) * β := by unfold cLfUV; ring
    unfold peierlsCellProb
    refine max_le ?_ (mul_pos hCp_pos (Real.exp_pos _)).le
    rwa [he]

/-- Continuous `[0, 1]` coarse small-field cutoff `∏_p max 0 (min 1 (2 - (s 1 - s(V_p)) / δ₀))`
    equal to `1` on `{∀ p, s 1 - s(V_p) ≤ δ₀}` and `0` when `∃ p, 2 * δ₀ ≤ s 1 - s(V_p)`. -/
def coarseSmallFieldCutoff {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {G : Type*} [Group G]
    (s : G → ℝ) (δ₀ : ℝ) (V : Link4D Nc → G) : ℝ :=
  ∏ p : Plaquette4D Nc, max 0 (min 1 (2 - (s 1 - s (plaquetteHolonomy4D V p)) / δ₀))

/-- **BWS4c (`coarseCutoff_additive_decomposition`):**
    Continuous `[0, 1]` coarse small-field cutoff routing coarse large-field configurations
    out of the exponential remainder (`|χ V * R_raw V| ≤ ε_w` **everywhere** on `Link4D Nc → G`
    from a small-field bound on `{∀ p, s 1 - s(V_p) < 2 * δ₀}`) and into the signed additive
    large-field term `E_lf_tot` compatible with `additive_lf_dressedSwapDefect4D_bridge`. -/
theorem coarseCutoff_additive_decomposition
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (z ε_w : ℝ) {base W_sf R_raw E_lf_fine : (Link4D Nc → G) → ℝ}
    (hbase : Continuous base) (hW_sf : Continuous W_sf)
    (hR_raw : Continuous R_raw) (hE_fine : Continuous E_lf_fine)
    (hR_small : ∀ V : Link4D Nc → G,
      (∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) < 2 * δ₀) → |R_raw V| ≤ ε_w)
    (hcore_small : ∀ V : Link4D Nc → G,
      (∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) ≤ δ₀) →
      W_sf V = z * base V * Real.exp (R_raw V)) :
    let χ := coarseSmallFieldCutoff (Nc := Nc) s δ₀
    let R_cut : (Link4D Nc → G) → ℝ := fun V ↦ χ V * R_raw V
    let E_lf_tot : (Link4D Nc → G) → ℝ :=
      fun V ↦ (W_sf V - z * base V * Real.exp (R_cut V)) + E_lf_fine V
    Continuous χ ∧
    (∀ V, 0 ≤ χ V ∧ χ V ≤ 1) ∧
    (∀ V, (∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) ≤ δ₀) → χ V = 1) ∧
    (∀ V, (∃ p : Plaquette4D Nc, 2 * δ₀ ≤ s 1 - s (plaquetteHolonomy4D V p)) → χ V = 0) ∧
    Continuous R_cut ∧ Continuous E_lf_tot ∧
    (∀ V, |R_cut V| ≤ ε_w) ∧
    (∀ V, W_sf V + E_lf_fine V = z * base V * Real.exp (R_cut V) + E_lf_tot V) ∧
    (∀ V, (∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) ≤ δ₀) →
      E_lf_tot V = E_lf_fine V) := by
  intro χ R_cut E_lf_tot
  have hχ_cont : Continuous χ := by
    unfold χ coarseSmallFieldCutoff
    refine continuous_finsetProd Finset.univ fun p _ ↦ ?_
    exact continuous_const.max
      (continuous_const.min
        (continuous_const.sub
          ((continuous_const.sub (hs.comp (continuous_plaqHol4D_bws4 p))).div_const δ₀)))
  have hχ_01 : ∀ V : Link4D Nc → G, 0 ≤ χ V ∧ χ V ≤ 1 := fun V ↦ by
    unfold χ coarseSmallFieldCutoff
    exact ⟨Finset.prod_nonneg fun p _ ↦ le_max_left 0 _,
      Finset.prod_le_one₀ (fun p _ ↦ le_max_left 0 _)
        (fun p _ ↦ max_le zero_le_one (min_le_left 1 _))⟩
  have hχ_one : ∀ V : Link4D Nc → G,
      (∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) ≤ δ₀) → χ V = 1 := by
    intro V hV
    unfold χ coarseSmallFieldCutoff
    refine Finset.prod_eq_one fun p _ ↦ ?_
    have hq : (s 1 - s (plaquetteHolonomy4D V p)) / δ₀ ≤ 1 := (div_le_one hδ₀).mpr (hV p)
    have hmin : min (1 : ℝ) (2 - (s 1 - s (plaquetteHolonomy4D V p)) / δ₀) = 1 :=
      min_eq_left (by linarith)
    rw [hmin]
    exact max_eq_right zero_le_one
  have hχ_zero : ∀ V : Link4D Nc → G,
      (∃ p : Plaquette4D Nc, 2 * δ₀ ≤ s 1 - s (plaquetteHolonomy4D V p)) → χ V = 0 := by
    rintro V ⟨p₀, hp₀⟩
    unfold χ coarseSmallFieldCutoff
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    have hq : 2 ≤ (s 1 - s (plaquetteHolonomy4D V p₀)) / δ₀ := (le_div_iff₀ hδ₀).mpr (by linarith)
    have hmin : min (1 : ℝ) (2 - (s 1 - s (plaquetteHolonomy4D V p₀)) / δ₀) ≤ 0 :=
      (min_le_right 1 _).trans (by linarith)
    exact max_eq_left hmin
  have hRcut_cont : Continuous R_cut := hχ_cont.mul hR_raw
  have hEtot_cont : Continuous E_lf_tot :=
    (hW_sf.sub ((continuous_const.mul hbase).mul (Real.continuous_exp.comp hRcut_cont))).add hE_fine
  have hε_nn : 0 ≤ ε_w := by
    have h1_sm : ∀ p : Plaquette4D Nc,
        s 1 - s (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p) < 2 * δ₀ := fun p ↦ by
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) p = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, sub_self]
      linarith
    exact (abs_nonneg _).trans (hR_small (fun _ ↦ 1) h1_sm)
  have hRcut_bd : ∀ V : Link4D Nc → G, |R_cut V| ≤ ε_w := fun V ↦ by
    by_cases hV : ∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) < 2 * δ₀
    · dsimp only [R_cut]
      rw [abs_mul, abs_of_nonneg (hχ_01 V).1]
      calc χ V * |R_raw V| ≤ 1 * ε_w :=
            mul_le_mul (hχ_01 V).2 (hR_small V hV) (abs_nonneg _) zero_le_one
        _ = ε_w := one_mul ε_w
    · push Not at hV
      dsimp only [R_cut]
      rw [hχ_zero V hV, zero_mul, abs_zero]
      exact hε_nn
  refine ⟨hχ_cont, hχ_01, hχ_one, hχ_zero, hRcut_cont, hEtot_cont, hRcut_bd,
    fun V ↦ by dsimp only [E_lf_tot]; ring, fun V hV ↦ ?_⟩
  dsimp only [E_lf_tot, R_cut]
  rw [hχ_one V hV, one_mul, hcore_small V hV, sub_self, zero_add]

/-! ## Section 5 (`BWS5`): Non-Formula `SchurDressedUVTheory`, `InSchurDressedUVTube`,
`SchurUVTargetBall`, Defect Bridge, and `ColdClassHotWilsonGuard4D`-Compatible Hot Exclusion -/

/-- **BWS5a (`SchurDressedUVTheory`):**
    Non-formula Schur/variational dressed ultraviolet theory at scale `L_cur`, carrying explicit
    box-level nonnegative classical actions `(S_cl_h, S_cl_f)` (`S_cl 1 = 0`), range-`2` short
    patch `Φ_loc`, origin-pinned long polymers `(W_pin_h, W_pin_f)`, wrapping remainders
    `(R_wrap_h, R_wrap_f)`, and signed additive large-field remainders `(E_lf_h, E_lf_f)` with
    zero `ColdAt` or `swapDefect4D` constants in its definition DAG. -/
structure SchurDressedUVTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_cur : ℕ) [NeZero L_cur] where
  sideTheory : GradedBridgeReduction4D.SideTheory G
  β_orth : ℝ
  c_rect : ℝ
  S_cl_h : (Link4D (boxHalf4D L_cur) → G) → ℝ
  S_cl_f : (Link4D (boxFull4D L_cur) → G) → ℝ
  Φ_loc : (PatchLinkIdx 2 → G) → ℝ
  W_pin_h : Finset (Site4D (boxHalf4D L_cur)) → (Link4D (boxHalf4D L_cur) → G) → ℝ
  W_pin_f : Finset (Site4D (boxFull4D L_cur)) → (Link4D (boxFull4D L_cur) → G) → ℝ
  K_poly_h : Finset (Site4D (boxHalf4D L_cur)) → ℝ
  K_poly : Finset (Site4D (boxFull4D L_cur)) → ℝ
  hScl_h_cont : Continuous S_cl_h
  hScl_f_cont : Continuous S_cl_f
  hScl_h_nonneg : ∀ U, 0 ≤ S_cl_h U
  hScl_f_nonneg : ∀ V, 0 ≤ S_cl_f V
  hScl_h_vac : S_cl_h (fun _ ↦ 1) = 0
  hScl_f_vac : S_cl_f (fun _ ↦ 1) = 0
  hΦ_cont : Continuous Φ_loc
  hW_h_cont : ∀ γ, Continuous (W_pin_h γ)
  hW_f_cont : ∀ γ, Continuous (W_pin_f γ)
  hW_h_long : ∀ γ, torusSpan4D (boxHalf4D L_cur) γ < 3 → ∀ U, W_pin_h γ U = 0
  hW_f_long : ∀ γ, torusSpan4D (boxFull4D L_cur) γ < 3 → ∀ V, W_pin_f γ V = 0
  hW_h_pinned : ∀ γ, (0 : Site4D (boxHalf4D L_cur)) ∉ γ → ∀ U, W_pin_h γ U = 0
  hW_f_pinned : ∀ γ, (0 : Site4D (boxFull4D L_cur)) ∉ γ → ∀ V, W_pin_f γ V = 0
  hK_h_nonneg : ∀ γ, 0 ≤ K_poly_h γ
  hK_h_pinned : ∀ γ, (0 : Site4D (boxHalf4D L_cur)) ∉ γ → K_poly_h γ = 0
  hW_h_le_K : ∀ γ U, |W_pin_h γ U| ≤ K_poly_h γ
  hK_nonneg : ∀ γ, 0 ≤ K_poly γ
  hK_pinned : ∀ γ, (0 : Site4D (boxFull4D L_cur)) ∉ γ → K_poly γ = 0
  hW_f_le_K : ∀ γ V, |W_pin_f γ V| ≤ K_poly γ
  s_plaq : G → ℝ
  hs_cont : Continuous s_plaq
  β_bare : ℝ
  hβ_bare : 0 ≤ β_bare
  sharpnesses : List ℝ
  hsharp_pos : ∀ a ∈ sharpnesses, 0 < a
  hpush : sideTheory =
    GradedBridgeReduction4D.blockAlong G hs_cont sharpnesses
      (GradedBridgeReduction4D.wilsonTheory G hs_cont β_bare)
  hside_pos : ∀ (M : ℕ) [NeZero M],
    (∀ U, 0 < (sideTheory M).half U) ∧ (∀ V, 0 < (sideTheory M).full V)
  z_half : ℝ
  hz_half_pos : 0 < z_half
  R_wrap_h : (Link4D (boxHalf4D L_cur) → G) → ℝ
  R_wrap_f : (Link4D (boxFull4D L_cur) → G) → ℝ
  E_lf_h : (Link4D (boxHalf4D L_cur) → G) → ℝ
  E_lf_f : (Link4D (boxFull4D L_cur) → G) → ℝ
  hR_h_cont : Continuous R_wrap_h
  hR_f_cont : Continuous R_wrap_f
  hE_h_cont : Continuous E_lf_h
  hE_f_cont : Continuous E_lf_f
  hdensity_half : ∀ U : Link4D (boxHalf4D L_cur) → G,
    (sideTheory L_cur).half U =
      z_half * dressedBoltzmann4D s_plaq 0 c_rect
        (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
          pinnedLongPolymerAction4D W_pin_h U' + R_wrap_h U') U + E_lf_h U
  hdensity_full : ∀ V : Link4D (boxFull4D L_cur) → G,
    (sideTheory L_cur).full V =
      z_half ^ 2 * dressedBoltzmann4D s_plaq 0 c_rect
        (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
          pinnedLongPolymerAction4D W_pin_f V' + R_wrap_f V') V + E_lf_f V

/-- **BWS5b (`InSchurDressedUVTube`):**
    Quantitative Schur-dressed UV tube domain enforcing `betaUVFloor G L ≤ β_orth ≤ β_target`,
    `DressedUVTube` polymer/rectangle bounds, explicit `S_cl` wire ceilings
    `≤ 64 * |s_plaq 1| * |Site4D|` and single-link `Measure.OscBound ≤ 16 * |s_plaq 1|`,
    wrapping remainder bounds `|R_wrap_h| ≤ 1 / 2560`, `|R_wrap_f| ≤ 1 / 1280`, and signed
    `linkHaar4D` large-field integral bounds `(1 / 5120, 1 / 2560)`. -/
structure InSchurDressedUVTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_target : ℝ)
    {L_cur : ℕ} [NeZero L_cur] (T : SchurDressedUVTheory G L_cur) : Prop where
  hβ_lo : betaUVFloor G L ≤ T.β_orth
  hβ_hi : T.β_orth ≤ β_target
  htube_f : DressedUVTube (torusSpan4D (boxFull4D L_cur))
    (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV T.β_orth T.c_rect T.K_poly
  htube_h : DressedUVTube (torusSpan4D (boxHalf4D L_cur))
    (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV T.β_orth T.c_rect T.K_poly_h
  hΦ_bd : ∀ p : PatchLinkIdx 2 → G,
    |T.Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))
  hΦ_osc : Aperanton.Measure.OscBound T.Φ_loc
    (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)))
  hScl_h_ceil : ∀ U : Link4D (boxHalf4D L_cur) → G,
    T.S_cl_h U ≤ 64 * |T.s_plaq 1| * (Fintype.card (Site4D (boxHalf4D L_cur)) : ℝ)
  hScl_f_ceil : ∀ V : Link4D (boxFull4D L_cur) → G,
    T.S_cl_f V ≤ 64 * |T.s_plaq 1| * (Fintype.card (Site4D (boxFull4D L_cur)) : ℝ)
  hScl_h_osc : Aperanton.Measure.OscBound T.S_cl_h (fun _ ↦ 16 * |T.s_plaq 1|)
  hScl_f_osc : Aperanton.Measure.OscBound T.S_cl_f (fun _ ↦ 16 * |T.s_plaq 1|)
  hRw_h_bd : ∀ U : Link4D (boxHalf4D L_cur) → G, |T.R_wrap_h U| ≤ 1 / 2560
  hRw_f_bd : ∀ V : Link4D (boxFull4D L_cur) → G, |T.R_wrap_f V| ≤ 1 / 1280
  hElf_h_bd : |∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur))| ≤
    (1 / 5120 : ℝ) * (T.z_half * dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D L_cur)
      (fun U' ↦ -T.β_orth * T.S_cl_h U' + localPatchAction4D T.Φ_loc U' +
        pinnedLongPolymerAction4D T.W_pin_h U' + T.R_wrap_h U'))
  hElf_f_bd : |∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur))| ≤
    (1 / 2560 : ℝ) * (T.z_half ^ 2 * dressedPartition4D G T.s_plaq 0 T.c_rect (boxFull4D L_cur)
      (fun V' ↦ -T.β_orth * T.S_cl_f V' + localPatchAction4D T.Φ_loc V' +
        pinnedLongPolymerAction4D T.W_pin_f V' + T.R_wrap_f V'))

/-- **BWS5c (`SchurUVTargetBall`):**
    Set of `GradedBridgeReduction4D.SideTheory G` admitting a `SchurDressedUVTheory G M₀`
    packaging with `s_plaq = L.carrier.wilsonPlaq` inside `InSchurDressedUVTube G L β_target`
    (`0` `ColdAt` / `swapDefect4D` / `theoryDefect` constants in its definition DAG). -/
def SchurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (β_target : ℝ) (M₀ : ℕ) [NeZero M₀] : Set (GradedBridgeReduction4D.SideTheory G) :=
  {S | ∃ T : SchurDressedUVTheory G M₀,
    T.sideTheory = S ∧
    T.s_plaq = L.carrier.wilsonPlaq ∧
    InSchurDressedUVTube G L β_target T}

private lemma continuous_localPatch_bws5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [TopologicalSpace G] {r₀ : ℕ}
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (localPatchAction4D (N := N) Φ) := by
  unfold localPatchAction4D patchAt4D
  exact continuous_finsetSum _ fun x _ ↦
    hΦ.comp (continuous_pi fun p ↦ continuous_apply (offsetSite4D x p.1, p.2))

private lemma continuous_dressedBoltzmann4D_bws5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K : (Link4D N → G) → ℝ} (hK : Continuous K) :
    Continuous (dressedBoltzmann4D s β c_rect K) := by
  have hrect : Continuous (symanzikRectAction4D (N := N) s) := by
    unfold symanzikRectAction4D rect1x2Holonomy4D
    refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
      continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
    let x_μ := shiftSite4D x μ
    let x_2μ := shiftSite4D x_μ μ
    let x_ν := shiftSite4D x ν
    let x_νμ := shiftSite4D x_ν μ
    exact ((((((continuous_apply (x, μ)).mul (continuous_apply (x_μ, μ))).mul
      (continuous_apply (x_2μ, ν))).mul
      (continuous_apply (x_νμ, μ)).inv).mul (continuous_apply (x_ν, μ)).inv).mul
      (continuous_apply (x, ν)).inv)
  unfold dressedBoltzmann4D symanzikPolymerTilt
  exact (continuous_wilsonBoltzmann4D G hs β).mul
    (Real.continuous_exp.comp ((continuous_const.mul hrect).add hK))

private lemma abs_symanzikRectAction4D_le_bws5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {s : G → ℝ} {d : ℝ} (hd : 0 ≤ d) (hs : ∀ g : G, |s g| ≤ d)
    (U : Link4D N → G) :
    |symanzikRectAction4D s U| ≤ 12 * (Fintype.card (Site4D N) : ℝ) * d := by
  unfold symanzikRectAction4D
  calc |∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)|
      ≤ ∑ x : Site4D N, |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Site4D N, ∑ μ : Fin 4, |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| :=
        Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, |s (rect1x2Holonomy4D U x μ ν)| :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun μ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Site4D N, ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ, d :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hs _
    _ = 12 * (Fintype.card (Site4D N) : ℝ) * d := by
        have hμ : ∀ μ : Fin 4, (∑ _ν ∈ Finset.univ.erase μ, d) = 3 * d := fun μ ↦ by
          have hc : (Finset.univ.erase μ).card = 3 := by fin_cases μ <;> decide
          rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
        simp_rw [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have _ : 0 ≤ d := hd
        push_cast; ring

private lemma abs_pinnedLongPolymerAction4D_le_bws5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} {W_pin : Finset (Site4D N) → (Link4D N → G) → ℝ}
    {K_poly : Finset (Site4D N) → ℝ}
    (hK_nn : ∀ γ, 0 ≤ K_poly γ) (hW_le : ∀ γ U, |W_pin γ U| ≤ K_poly γ)
    (U : Link4D N → G) :
    |pinnedLongPolymerAction4D W_pin U| ≤
      (Fintype.card (Site4D N) : ℝ) *
        polymerBanachNorm kappaBanachUV (torusSpan4D N) K_poly := by
  unfold pinnedLongPolymerAction4D
  have hκ_nn : 0 ≤ kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 ≤ Real.log (2 + Real.sqrt 3) := Real.log_nonneg (by linarith)
    linarith
  have hγ_le : ∀ (x : Site4D N),
      |∑ γ : Finset (Site4D N), W_pin γ (fun e ↦ U (e.1 + x, e.2))| ≤
        polymerBanachNorm kappaBanachUV (torusSpan4D N) K_poly := fun x ↦ by
    unfold polymerBanachNorm
    calc |∑ γ : Finset (Site4D N), W_pin γ (fun e ↦ U (e.1 + x, e.2))|
        ≤ ∑ γ : Finset (Site4D N), |W_pin γ (fun e ↦ U (e.1 + x, e.2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ γ : Finset (Site4D N),
            |K_poly γ| * Real.exp (kappaBanachUV * (torusSpan4D N γ : ℝ)) := by
          refine Finset.sum_le_sum fun γ _ ↦ ?_
          have h1 : 1 ≤ Real.exp (kappaBanachUV * (torusSpan4D N γ : ℝ)) :=
            Real.one_le_exp (mul_nonneg hκ_nn (Nat.cast_nonneg _))
          calc |W_pin γ (fun e ↦ U (e.1 + x, e.2))|
              ≤ K_poly γ * 1 := (hW_le γ _).trans_eq (mul_one _).symm
            _ = |K_poly γ| * 1 := by rw [abs_of_nonneg (hK_nn γ)]
            _ ≤ |K_poly γ| * Real.exp (kappaBanachUV * (torusSpan4D N γ : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  calc |∑ x : Site4D N, ∑ γ : Finset (Site4D N), W_pin γ (fun e ↦ U (e.1 + x, e.2))|
      ≤ ∑ x : Site4D N, |∑ γ : Finset (Site4D N), W_pin γ (fun e ↦ U (e.1 + x, e.2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Site4D N, polymerBanachNorm kappaBanachUV (torusSpan4D N) K_poly :=
        Finset.sum_le_sum fun x _ ↦ hγ_le x
    _ = (Fintype.card (Site4D N) : ℝ) *
          polymerBanachNorm kappaBanachUV (torusSpan4D N) K_poly := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **BWS5d (`schurDressedTube_defect_eq_and_ball_le`):**
    1. Every `T : SchurDressedUVTheory G M₀` inside `InSchurDressedUVTube G L β_target` has
       `theoryDefect G T.sideTheory M₀` equal to `dressedSwapDefect4D` with continuous total
       wrapping remainders bounded by `1 / 1280` and `1 / 640` (`≤ 1 / 640` and `≤ 2 / 640`).
    2. Across the entire `SchurUVTargetBall G L β_target M₀`, `theoryDefect G S M₀` is uniformly
       bounded above by an explicit finite ceiling depending only on `(G, L, β_target, M₀)`. -/
theorem schurDressedTube_defect_eq_and_ball_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    (∀ (T : SchurDressedUVTheory G M₀), InSchurDressedUVTube G L β_target T →
      ∃ (R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ)
        (R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ),
        Continuous R_tot_h ∧ Continuous R_tot_f ∧
        (∀ U, |R_tot_h U| ≤ 1 / 1280) ∧
        (∀ V, |R_tot_f V| ≤ 1 / 640) ∧
        GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
          dressedSwapDefect4D G T.s_plaq 0 T.c_rect M₀
            (fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
              pinnedLongPolymerAction4D T.W_pin_h U + R_tot_h U)
            (fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
              pinnedLongPolymerAction4D T.W_pin_f V + R_tot_f V)) ∧
    (∃ M_ceil : ℝ, ∀ S ∈ SchurUVTargetBall G L β_target M₀,
      GradedBridgeReduction4D.theoryDefect G S M₀ ≤ M_ceil) := by
  have hbridge : ∀ (T : SchurDressedUVTheory G M₀), InSchurDressedUVTube G L β_target T →
      ∃ (R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ)
        (R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ),
        Continuous R_tot_h ∧ Continuous R_tot_f ∧
        (∀ U, |R_tot_h U| ≤ 1 / 1280) ∧
        (∀ V, |R_tot_f V| ≤ 1 / 640) ∧
        GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
          dressedSwapDefect4D G T.s_plaq 0 T.c_rect M₀
            (fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
              pinnedLongPolymerAction4D T.W_pin_h U + R_tot_h U)
            (fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
              pinnedLongPolymerAction4D T.W_pin_f V + R_tot_f V) := by
    intro T htube
    let Kh₀ : (Link4D (boxHalf4D M₀) → G) → ℝ :=
      fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
        pinnedLongPolymerAction4D T.W_pin_h U + T.R_wrap_h U
    let Kf₀ : (Link4D (boxFull4D M₀) → G) → ℝ :=
      fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
        pinnedLongPolymerAction4D T.W_pin_f V + T.R_wrap_f V
    have hKh₀_cont : Continuous Kh₀ :=
      (((continuous_const.mul T.hScl_h_cont).add (continuous_localPatch_bws5 T.hΦ_cont)).add
        (continuous_pinnedLongPolymerAction4D T.hW_h_cont)).add T.hR_h_cont
    have hKf₀_cont : Continuous Kf₀ :=
      (((continuous_const.mul T.hScl_f_cont).add (continuous_localPatch_bws5 T.hΦ_cont)).add
        (continuous_pinnedLongPolymerAction4D T.hW_f_cont)).add T.hR_f_cont
    have hBh_cont : Continuous (dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀) :=
      continuous_dressedBoltzmann4D_bws5 T.hs_cont 0 T.c_rect hKh₀_cont
    have hBf_cont : Continuous (dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀) :=
      continuous_dressedBoltzmann4D_bws5 T.hs_cont 0 T.c_rect hKf₀_cont
    set Z_h₀ := dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D M₀) Kh₀
    set Z_f₀ := dressedPartition4D G T.s_plaq 0 T.c_rect (boxFull4D M₀) Kf₀
    have hZh₀_pos : 0 < Z_h₀ := by
      unfold Z_h₀ dressedPartition4D
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBh_cont.continuousOn
      have hpos₀ : 0 < dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀ u₀ :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀ u₀ := hpos₀
        _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
              dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀ u₀ ∂(linkHaar4D G (boxHalf4D M₀)) := by
            simp
        _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀ U ∂(linkHaar4D G (boxHalf4D M₀)) :=
            integral_mono (integrable_const _)
              (hBh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun U ↦ hu₀ (Set.mem_univ U)
    have hZf₀_pos : 0 < Z_f₀ := by
      unfold Z_f₀ dressedPartition4D
      obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hBf_cont.continuousOn
      have hpos₀ : 0 < dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀ v₀ :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀ v₀ := hpos₀
        _ = ∫ _ : Link4D (boxFull4D M₀) → G,
              dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀ v₀ ∂(linkHaar4D G (boxFull4D M₀)) := by
            simp
        _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀ V ∂(linkHaar4D G (boxFull4D M₀)) :=
            integral_mono (integrable_const _)
              (hBf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun V ↦ hv₀ (Set.mem_univ V)
    set I_eh := ∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D M₀))
    set I_ef := ∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D M₀))
    set θ_h : ℝ := I_eh / (T.z_half * Z_h₀)
    set θ_f : ℝ := I_ef / (T.z_half ^ 2 * Z_f₀)
    have hden_h : 0 < T.z_half * Z_h₀ := mul_pos T.hz_half_pos hZh₀_pos
    have hden_f : 0 < T.z_half ^ 2 * Z_f₀ := mul_pos (pow_pos T.hz_half_pos 2) hZf₀_pos
    have hθ_h_le : |θ_h| ≤ 1 / 5120 := by
      rw [abs_div, abs_of_pos hden_h]
      exact (div_le_iff₀ hden_h).mpr htube.hElf_h_bd
    have hθ_f_le : |θ_f| ≤ 1 / 2560 := by
      rw [abs_div, abs_of_pos hden_f]
      exact (div_le_iff₀ hden_f).mpr htube.hElf_f_bd
    obtain ⟨h1θh_pos, hlog_θh⟩ := pos_and_abs_log_one_add_le_two_mul_abs
      (hθ_h_le.trans (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 2))
    obtain ⟨h1θf_pos, hlog_θf⟩ := pos_and_abs_log_one_add_le_two_mul_abs
      (hθ_f_le.trans (by norm_num : (1 / 2560 : ℝ) ≤ 1 / 2))
    let R_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦ T.R_wrap_h U + Real.log (1 + θ_h)
    let R_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦ T.R_wrap_f V + Real.log (1 + θ_f)
    refine ⟨R_tot_h, R_tot_f, T.hR_h_cont.add continuous_const, T.hR_f_cont.add continuous_const,
      fun U ↦ ?_, fun V ↦ ?_, ?_⟩
    · calc |T.R_wrap_h U + Real.log (1 + θ_h)|
          ≤ |T.R_wrap_h U| + |Real.log (1 + θ_h)| := abs_add_le _ _
        _ ≤ 1 / 2560 + 2 * (1 / 5120) := add_le_add (htube.hRw_h_bd U)
            (hlog_θh.trans (mul_le_mul_of_nonneg_left hθ_h_le (by norm_num)))
        _ = 1 / 1280 := by norm_num
    · calc |T.R_wrap_f V + Real.log (1 + θ_f)|
          ≤ |T.R_wrap_f V| + |Real.log (1 + θ_f)| := abs_add_le _ _
        _ ≤ 1 / 1280 + 2 * (1 / 2560) := add_le_add (htube.hRw_f_bd V)
            (hlog_θf.trans (mul_le_mul_of_nonneg_left hθ_f_le (by norm_num)))
        _ = 1 / 640 := by norm_num
    · have hPh_int : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
          T.z_half * ((1 + θ_h) * Z_h₀) := by
        have h1 : (∫ U, (T.sideTheory M₀).half U ∂(linkHaar4D G (boxHalf4D M₀))) =
            (∫ U, T.z_half * dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀ U
              ∂(linkHaar4D G (boxHalf4D M₀))) + I_eh := by
          simp_rw [T.hdensity_half]
          exact integral_add
            ((continuous_const.mul hBh_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (T.hE_h_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [h1, integral_const_mul]
        change T.z_half * Z_h₀ + I_eh = T.z_half * ((1 + θ_h) * Z_h₀)
        have hθZ : θ_h * (T.z_half * Z_h₀) = I_eh := div_mul_cancel₀ I_eh hden_h.ne'
        linear_combination -hθZ
      have hPf_int : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
          T.z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
        have h1 : (∫ V, (T.sideTheory M₀).full V ∂(linkHaar4D G (boxFull4D M₀))) =
            (∫ V, T.z_half ^ 2 * dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀ V
              ∂(linkHaar4D G (boxFull4D M₀))) + I_ef := by
          simp_rw [T.hdensity_full]
          exact integral_add
            ((continuous_const.mul hBf_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (T.hE_f_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [h1, integral_const_mul]
        change T.z_half ^ 2 * Z_f₀ + I_ef = T.z_half ^ 2 * ((1 + θ_f) * Z_f₀)
        have hθZ : θ_f * (T.z_half ^ 2 * Z_f₀) = I_ef := div_mul_cancel₀ I_ef hden_f.ne'
        linear_combination -hθZ
      have hZt_h : dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D M₀)
          (fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
            pinnedLongPolymerAction4D T.W_pin_h U + R_tot_h U) = (1 + θ_h) * Z_h₀ := by
        unfold dressedPartition4D
        have hpt : ∀ U, dressedBoltzmann4D T.s_plaq 0 T.c_rect
            (fun U' ↦ -T.β_orth * T.S_cl_h U' + localPatchAction4D T.Φ_loc U' +
              pinnedLongPolymerAction4D T.W_pin_h U' + R_tot_h U') U =
            (1 + θ_h) * dressedBoltzmann4D T.s_plaq 0 T.c_rect Kh₀ U := fun U ↦ by
          unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_h, Kh₀]
          have hexp : T.c_rect * symanzikRectAction4D T.s_plaq U +
              (-T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
                pinnedLongPolymerAction4D T.W_pin_h U + (T.R_wrap_h U + Real.log (1 + θ_h))) =
              (T.c_rect * symanzikRectAction4D T.s_plaq U +
                (-T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
                  pinnedLongPolymerAction4D T.W_pin_h U + T.R_wrap_h U)) +
                Real.log (1 + θ_h) := by ring
          rw [hexp, Real.exp_add, Real.exp_log h1θh_pos]; ring
        simp_rw [hpt]; exact integral_const_mul (1 + θ_h) _
      have hZt_f : dressedPartition4D G T.s_plaq 0 T.c_rect (boxFull4D M₀)
          (fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
            pinnedLongPolymerAction4D T.W_pin_f V + R_tot_f V) = (1 + θ_f) * Z_f₀ := by
        unfold dressedPartition4D
        have hpt : ∀ V, dressedBoltzmann4D T.s_plaq 0 T.c_rect
            (fun V' ↦ -T.β_orth * T.S_cl_f V' + localPatchAction4D T.Φ_loc V' +
              pinnedLongPolymerAction4D T.W_pin_f V' + R_tot_f V') V =
            (1 + θ_f) * dressedBoltzmann4D T.s_plaq 0 T.c_rect Kf₀ V := fun V ↦ by
          unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [R_tot_f, Kf₀]
          have hexp : T.c_rect * symanzikRectAction4D T.s_plaq V +
              (-T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
                pinnedLongPolymerAction4D T.W_pin_f V + (T.R_wrap_f V + Real.log (1 + θ_f))) =
              (T.c_rect * symanzikRectAction4D T.s_plaq V +
                (-T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
                  pinnedLongPolymerAction4D T.W_pin_f V + T.R_wrap_f V)) +
                Real.log (1 + θ_f) := by ring
          rw [hexp, Real.exp_add, Real.exp_log h1θf_pos]; ring
        simp_rw [hpt]; exact integral_const_mul (1 + θ_f) _
      unfold GradedBridgeReduction4D.theoryDefect GradedBridgeReduction4D.pairDefect
        dressedSwapDefect4D
      rw [hPh_int, hPf_int, hZt_h, hZt_f,
        Real.log_mul T.hz_half_pos.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
        Real.log_mul (pow_pos T.hz_half_pos 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne',
        Real.log_pow]
      push_cast; ring
  refine ⟨hbridge, ?_⟩
  let d : ℝ := (L.repDim : ℝ)
  let N_h : ℝ := (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ)
  let N_f : ℝ := (Fintype.card (Site4D (boxFull4D M₀)) : ℝ)
  let B_h : ℝ := cRectGenUV G L * (12 * N_h * d) + N_h * (6 * cKpUV G L) + 1
  let B_f : ℝ := cRectGenUV G L * (12 * N_f * d) + β_target * (64 * d * N_f) +
    N_f * (6 * cKpUV G L) + 1
  refine ⟨2 * B_h + B_f, fun S hS ↦ ?_⟩
  obtain ⟨T, rfl, hsT, htube⟩ := hS
  obtain ⟨R_tot_h, R_tot_f, hRh_c, hRf_c, hRh_bd, hRf_bd, hdef_eq⟩ := hbridge T htube
  obtain ⟨hfl4, hfl_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < T.β_orth := lt_of_lt_of_le hfl_pos htube.hβ_lo
  have hβt_pos : 0 < β_target := lt_of_lt_of_le hfl_pos hβt
  have hd_pos : 0 < d := by
    dsimp [d]; exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim
  have hs1_eq : T.s_plaq 1 = d := by
    rw [hsT]; exact charPlaq_one_dim L.carrier.rep
  have hs_abs : ∀ g : G, |T.s_plaq g| ≤ d := fun g ↦ by
    rw [hsT]; exact abs_charPlaq_le_dim G L.carrier.rep g
  have hcr_le : |T.c_rect| ≤ cRectGenUV G L := by
    have h1 := htube.htube_f.hrect_bound
    have h4 : 4 ≤ T.β_orth := le_trans hfl4 htube.hβ_lo
    have hC_pos : 0 < cRectGenUV G L := (oneLoopBetaShift2_pos G L).1
    have hdiv : 4 * cRectGenUV G L / T.β_orth ≤ cRectGenUV G L := by
      rw [div_le_iff₀ hβ_pos]; nlinarith
    exact h1.trans hdiv
  have hexp_fl_le1 : Real.exp (-(cLfUV * betaUVFloor G L)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    unfold cLfUV; linarith
  have hΦ_pt : ∀ p : PatchLinkIdx 2 → G, |T.Φ_loc p| ≤ 4 * cKpUV G L := fun p ↦
    (htube.hΦ_bd p).trans (by nlinarith)
  have hloc_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      |localPatchAction4D T.Φ_loc U| ≤ N_h * (4 * cKpUV G L) := fun U ↦ by
    unfold localPatchAction4D
    calc |∑ x : Site4D (boxHalf4D M₀), T.Φ_loc (patchAt4D 2 U x)|
        ≤ ∑ x : Site4D (boxHalf4D M₀), |T.Φ_loc (patchAt4D 2 U x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D (boxHalf4D M₀), (4 * cKpUV G L) :=
          Finset.sum_le_sum fun x _ ↦ hΦ_pt _
      _ = N_h * (4 * cKpUV G L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hloc_f : ∀ V : Link4D (boxFull4D M₀) → G,
      |localPatchAction4D T.Φ_loc V| ≤ N_f * (4 * cKpUV G L) := fun V ↦ by
    unfold localPatchAction4D
    calc |∑ x : Site4D (boxFull4D M₀), T.Φ_loc (patchAt4D 2 V x)|
        ≤ ∑ x : Site4D (boxFull4D M₀), |T.Φ_loc (patchAt4D 2 V x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Site4D (boxFull4D M₀), (4 * cKpUV G L) :=
          Finset.sum_le_sum fun x _ ↦ hΦ_pt _
      _ = N_f * (4 * cKpUV G L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpoly_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      |pinnedLongPolymerAction4D T.W_pin_h U| ≤ N_h * (2 * cKpUV G L) := fun U ↦ by
    have h1 := abs_pinnedLongPolymerAction4D_le_bws5 T.hK_h_nonneg T.hW_h_le_K U
    have h2 : polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀)) T.K_poly_h ≤
        2 * cKpUV G L := htube.htube_h.hpoly_bound.trans (by nlinarith)
    have hNh_nn : 0 ≤ N_h := Nat.cast_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hNh_nn)
  have hpoly_f : ∀ V : Link4D (boxFull4D M₀) → G,
      |pinnedLongPolymerAction4D T.W_pin_f V| ≤ N_f * (2 * cKpUV G L) := fun V ↦ by
    have h1 := abs_pinnedLongPolymerAction4D_le_bws5 T.hK_nonneg T.hW_f_le_K V
    have h2 : polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀)) T.K_poly ≤
        2 * cKpUV G L := htube.htube_f.hpoly_bound.trans (by nlinarith)
    have hNf_nn : 0 ≤ N_f := Nat.cast_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hNf_nn)
  let K_h : (Link4D (boxHalf4D M₀) → G) → ℝ :=
    fun U ↦ -T.β_orth * T.S_cl_h U + localPatchAction4D T.Φ_loc U +
      pinnedLongPolymerAction4D T.W_pin_h U + R_tot_h U
  let K_f : (Link4D (boxFull4D M₀) → G) → ℝ :=
    fun V ↦ -T.β_orth * T.S_cl_f V + localPatchAction4D T.Φ_loc V +
      pinnedLongPolymerAction4D T.W_pin_f V + R_tot_f V
  have hKh_cont : Continuous K_h :=
    (((continuous_const.mul T.hScl_h_cont).add (continuous_localPatch_bws5 T.hΦ_cont)).add
      (continuous_pinnedLongPolymerAction4D T.hW_h_cont)).add hRh_c
  have hKf_cont : Continuous K_f :=
    (((continuous_const.mul T.hScl_f_cont).add (continuous_localPatch_bws5 T.hΦ_cont)).add
      (continuous_pinnedLongPolymerAction4D T.hW_f_cont)).add hRf_c
  have hBh_pt : ∀ U : Link4D (boxHalf4D M₀) → G,
      dressedBoltzmann4D T.s_plaq 0 T.c_rect K_h U ≤ Real.exp B_h := fun U ↦ by
    unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    rw [zero_mul, Real.exp_zero, one_mul]
    apply Real.exp_le_exp.mpr
    have hrect : T.c_rect * symanzikRectAction4D T.s_plaq U ≤ cRectGenUV G L * (12 * N_h * d) := by
      have hr := abs_symanzikRectAction4D_le_bws5 hd_pos.le hs_abs U
      calc T.c_rect * symanzikRectAction4D T.s_plaq U
          ≤ |T.c_rect * symanzikRectAction4D T.s_plaq U| := le_abs_self _
        _ = |T.c_rect| * |symanzikRectAction4D T.s_plaq U| := abs_mul _ _
        _ ≤ cRectGenUV G L * (12 * N_h * d) :=
            mul_le_mul hcr_le hr (abs_nonneg _) (oneLoopBetaShift2_pos G L).1.le
    have hcl_np : -T.β_orth * T.S_cl_h U ≤ 0 := by
      nlinarith [T.hScl_h_nonneg U]
    have hl := (abs_le.mp (hloc_h U)).2
    have hp := (abs_le.mp (hpoly_h U)).2
    have hrw := (abs_le.mp (hRh_bd U)).2
    dsimp only [K_h, B_h]
    linarith
  have hBf_pt : ∀ V : Link4D (boxFull4D M₀) → G,
      Real.exp (-B_f) ≤ dressedBoltzmann4D T.s_plaq 0 T.c_rect K_f V := fun V ↦ by
    unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    rw [zero_mul, Real.exp_zero, one_mul]
    apply Real.exp_le_exp.mpr
    have hrect : -(cRectGenUV G L * (12 * N_f * d)) ≤
        T.c_rect * symanzikRectAction4D T.s_plaq V := by
      have hr := abs_symanzikRectAction4D_le_bws5 hd_pos.le hs_abs V
      have habs : |T.c_rect * symanzikRectAction4D T.s_plaq V| ≤
          cRectGenUV G L * (12 * N_f * d) := by
        rw [abs_mul]
        exact mul_le_mul hcr_le hr (abs_nonneg _) (oneLoopBetaShift2_pos G L).1.le
      exact (abs_le.mp habs).1
    have hcl_lo : -(β_target * (64 * d * N_f)) ≤ -T.β_orth * T.S_cl_f V := by
      have hceil := htube.hScl_f_ceil V
      rw [hs1_eq, abs_of_pos hd_pos] at hceil
      have hmul : T.β_orth * T.S_cl_f V ≤ β_target * (64 * d * N_f) :=
        mul_le_mul htube.hβ_hi hceil (T.hScl_f_nonneg V) hβt_pos.le
      linarith
    have hl := (abs_le.mp (hloc_f V)).1
    have hp := (abs_le.mp (hpoly_f V)).1
    have hrw := (abs_le.mp (hRf_bd V)).1
    dsimp only [K_f, B_f]
    linarith
  have hZh_pos : 0 < dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D M₀) K_h := by
    unfold dressedPartition4D
    have hc := continuous_dressedBoltzmann4D_bws5 T.hs_cont 0 T.c_rect hKh_cont
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    calc (0 : ℝ) < dressedBoltzmann4D T.s_plaq 0 T.c_rect K_h u₀ :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
      _ = ∫ _ : Link4D (boxHalf4D M₀) → G,
            dressedBoltzmann4D T.s_plaq 0 T.c_rect K_h u₀ ∂(linkHaar4D G (boxHalf4D M₀)) := by
          simp
      _ ≤ ∫ U, dressedBoltzmann4D T.s_plaq 0 T.c_rect K_h U ∂(linkHaar4D G (boxHalf4D M₀)) :=
          integral_mono (integrable_const _)
            (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun U ↦ hu₀ (Set.mem_univ U)
  have hZh_le : dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D M₀) K_h ≤ Real.exp B_h := by
    unfold dressedPartition4D
    have hc := continuous_dressedBoltzmann4D_bws5 T.hs_cont 0 T.c_rect hKh_cont
    calc (∫ U, dressedBoltzmann4D T.s_plaq 0 T.c_rect K_h U ∂(linkHaar4D G (boxHalf4D M₀)))
        ≤ ∫ _ : Link4D (boxHalf4D M₀) → G, Real.exp B_h ∂(linkHaar4D G (boxHalf4D M₀)) :=
          integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) hBh_pt
      _ = Real.exp B_h := by simp
  have hZf_ge : Real.exp (-B_f) ≤ dressedPartition4D G T.s_plaq 0 T.c_rect (boxFull4D M₀) K_f := by
    unfold dressedPartition4D
    have hc := continuous_dressedBoltzmann4D_bws5 T.hs_cont 0 T.c_rect hKf_cont
    calc Real.exp (-B_f)
        = ∫ _ : Link4D (boxFull4D M₀) → G, Real.exp (-B_f) ∂(linkHaar4D G (boxFull4D M₀)) := by
          simp
      _ ≤ ∫ V, dressedBoltzmann4D T.s_plaq 0 T.c_rect K_f V ∂(linkHaar4D G (boxFull4D M₀)) :=
          integral_mono (integrable_const _)
            (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hBf_pt
  have hlog_h : Real.log (dressedPartition4D G T.s_plaq 0 T.c_rect (boxHalf4D M₀) K_h) ≤ B_h := by
    rw [← Real.log_exp B_h]
    exact Real.log_le_log hZh_pos hZh_le
  have hlog_f : -B_f ≤ Real.log (dressedPartition4D G T.s_plaq 0 T.c_rect (boxFull4D M₀) K_f) := by
    rw [← Real.log_exp (-B_f)]
    exact Real.log_le_log (Real.exp_pos _) hZf_ge
  rw [hdef_eq]
  unfold dressedSwapDefect4D
  linarith

private lemma card_plaquette4D_eq_six_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Fintype.card (Plaquette4D N) = 6 * Fintype.card (Site4D N) := by
  have h1 : Fintype.card (Plaquette4D N) =
      Fintype.card (Site4D N) * Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
    Fintype.card_prod _ _
  have h6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  rw [h1, h6]; ring

private lemma card_site4D_boxFull_eq_two_mul_boxHalf (M₀ : ℕ) [NeZero M₀] :
    Fintype.card (Site4D (boxFull4D M₀)) = 2 * Fintype.card (Site4D (boxHalf4D M₀)) := by
  rw [← Fintype.card_congr (sheetSiteEquiv M₀), Fintype.card_prod, Fintype.card_bool]

private lemma S_cl_zero_ceil_and_osc_bws5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] {s : G → ℝ} (hs1_nn : 0 ≤ s 1)
    (hs_abs : ∀ g : G, |s g| ≤ s 1) :
    (∀ U : Link4D N → G,
      S_cl_zero s U ≤ 64 * |s 1| * (Fintype.card (Site4D N) : ℝ)) ∧
    Aperanton.Measure.OscBound (S_cl_zero (N := N) s) (fun _ ↦ 16 * |s 1|) := by
  have hs1_abs : |s 1| = s 1 := abs_of_nonneg hs1_nn
  refine ⟨fun U ↦ ?_, ?_⟩
  · unfold S_cl_zero wilsonDeficit4D
    have hpt : ∀ p : Plaquette4D N, s 1 - s (plaquetteHolonomy4D U p) ≤ 2 * |s 1| := fun p ↦ by
      have h := (abs_le.mp (hs_abs (plaquetteHolonomy4D U p))).1
      linarith
    calc (∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)))
        ≤ ∑ _p : Plaquette4D N, 2 * |s 1| := Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (Fintype.card (Plaquette4D N) : ℝ) * (2 * |s 1|) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 12 * |s 1| * (Fintype.card (Site4D N) : ℝ) := by
          rw [card_plaquette4D_eq_six_mul, Nat.cast_mul]; push_cast; ring
      _ ≤ 64 * |s 1| * (Fintype.card (Site4D N) : ℝ) := by
          have : 0 ≤ |s 1| * (Fintype.card (Site4D N) : ℝ) := by positivity
          linarith
  · simp_rw [hs1_abs]
    exact S_cl_zero_osc_le_sixteen hs1_nn
      (fun g ↦ (le_abs_self _).trans (hs_abs g))
      (fun g ↦ (abs_le.mp (hs_abs g)).1)

/-- **BWS5e (`bareWilson_mem_schurUVTargetBall`):**
    Bare Wilson gauge theory at any coupling `betaUVFloor G L ≤ β ≤ β_target` belongs to
    `SchurUVTargetBall G L β_target M₀` (`S_cl = S_cl_zero`, `c_rect = 0`, `Φ_loc = 0`,
    `W_pin = 0`, `R_wrap = 0`, `E_lf = 0`, `z_half = exp(β * |Plaquette4D (boxHalf4D M₀)| * s 1)`).
    Together with `exists_hot_wilsonTheory_notMem_schurUVTargetBall`, this proves
    `SchurUVTargetBall` is strictly two-sided: nonempty in the target UV window, yet excluding
    hot bare Wilson. -/
theorem bareWilson_mem_schurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target β : ℝ} (M₀ : ℕ) [NeZero M₀]
    (hβ_lo : betaUVFloor G L ≤ β) (hβ_hi : β ≤ β_target) :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
      SchurUVTargetBall G L β_target M₀ := by
  set s := L.carrier.wilsonPlaq
  have hs : Continuous s := L.carrier.continuous_wilsonPlaq
  obtain ⟨_, hfl_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < β := lt_of_lt_of_le hfl_pos hβ_lo
  have hs1_eq : s 1 = (L.repDim : ℝ) := charPlaq_one_dim L.carrier.rep
  have hs1_nn : 0 ≤ s 1 := by
    rw [hs1_eq]; exact Nat.cast_nonneg L.repDim
  have hs_abs : ∀ g : G, |s g| ≤ s 1 := fun g ↦ by
    rw [hs1_eq]; exact abs_charPlaq_le_dim G L.carrier.rep g
  have hs_max : ∀ g : G, s g ≤ s 1 := fun g ↦ (le_abs_self _).trans (hs_abs g)
  have hScl_h_cont : Continuous (S_cl_zero (N := boxHalf4D M₀) s) := by
    unfold S_cl_zero wilsonDeficit4D
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaqHol4D_bws4 p))
  have hScl_f_cont : Continuous (S_cl_zero (N := boxFull4D M₀) s) := by
    unfold S_cl_zero wilsonDeficit4D
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaqHol4D_bws4 p))
  have hScl_h_nn : ∀ U : Link4D (boxHalf4D M₀) → G, 0 ≤ S_cl_zero s U := fun U ↦
    Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hs_max _)
  have hScl_f_nn : ∀ V : Link4D (boxFull4D M₀) → G, 0 ≤ S_cl_zero s V := fun V ↦
    Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hs_max _)
  have hScl_h_vac : S_cl_zero (N := boxHalf4D M₀) s (fun _ ↦ (1 : G)) = 0 := by
    unfold S_cl_zero wilsonDeficit4D
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp1 : plaquetteHolonomy4D (fun _ : Link4D (boxHalf4D M₀) ↦ (1 : G)) p = 1 := by
      unfold plaquetteHolonomy4D; simp
    rw [hp1, sub_self]
  have hScl_f_vac : S_cl_zero (N := boxFull4D M₀) s (fun _ ↦ (1 : G)) = 0 := by
    unfold S_cl_zero wilsonDeficit4D
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp1 : plaquetteHolonomy4D (fun _ : Link4D (boxFull4D M₀) ↦ (1 : G)) p = 1 := by
      unfold plaquetteHolonomy4D; simp
    rw [hp1, sub_self]
  let z_h : ℝ := Real.exp (β * (Fintype.card (Plaquette4D (boxHalf4D M₀)) : ℝ) * s 1)
  have hcard_pf : (Fintype.card (Plaquette4D (boxFull4D M₀)) : ℝ) =
      2 * (Fintype.card (Plaquette4D (boxHalf4D M₀)) : ℝ) := by
    rw [card_plaquette4D_eq_six_mul, card_plaquette4D_eq_six_mul,
      card_site4D_boxFull_eq_two_mul_boxHalf M₀]
    push_cast; ring
  let T₀ : SchurDressedUVTheory G M₀ :=
    { sideTheory := GradedBridgeReduction4D.wilsonTheory G hs β
      β_orth := β
      c_rect := 0
      S_cl_h := S_cl_zero s
      S_cl_f := S_cl_zero s
      Φ_loc := fun _ ↦ 0
      W_pin_h := fun _ _ ↦ 0
      W_pin_f := fun _ _ ↦ 0
      K_poly_h := fun _ ↦ 0
      K_poly := fun _ ↦ 0
      hScl_h_cont := hScl_h_cont
      hScl_f_cont := hScl_f_cont
      hScl_h_nonneg := hScl_h_nn
      hScl_f_nonneg := hScl_f_nn
      hScl_h_vac := hScl_h_vac
      hScl_f_vac := hScl_f_vac
      hΦ_cont := continuous_const
      hW_h_cont := fun _ ↦ continuous_const
      hW_f_cont := fun _ ↦ continuous_const
      hW_h_long := fun _ _ _ ↦ rfl
      hW_f_long := fun _ _ _ ↦ rfl
      hW_h_pinned := fun _ _ _ ↦ rfl
      hW_f_pinned := fun _ _ _ ↦ rfl
      hK_h_nonneg := fun _ ↦ le_rfl
      hK_h_pinned := fun _ _ ↦ rfl
      hW_h_le_K := fun _ _ ↦ by simp
      hK_nonneg := fun _ ↦ le_rfl
      hK_pinned := fun _ _ ↦ rfl
      hW_f_le_K := fun _ _ ↦ by simp
      s_plaq := s
      hs_cont := hs
      β_bare := β
      hβ_bare := hβ_pos.le
      sharpnesses := []
      hsharp_pos := by intro _ h; cases h
      hpush := rfl
      hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
      z_half := z_h
      hz_half_pos := Real.exp_pos _
      R_wrap_h := fun _ ↦ 0
      R_wrap_f := fun _ ↦ 0
      E_lf_h := fun _ ↦ 0
      E_lf_f := fun _ ↦ 0
      hR_h_cont := continuous_const
      hR_f_cont := continuous_const
      hE_h_cont := continuous_const
      hE_f_cont := continuous_const
      hdensity_half := fun U ↦ by
        change wilsonBoltzmann4D s β U = _
        unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
          localPatchAction4D pinnedLongPolymerAction4D S_cl_zero wilsonDeficit4D z_h
        simp only [zero_mul, Real.exp_zero, one_mul, Finset.sum_const_zero, add_zero]
        rw [← Real.exp_add]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      hdensity_full := fun V ↦ by
        change wilsonBoltzmann4D s β V = _
        unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
          localPatchAction4D pinnedLongPolymerAction4D S_cl_zero wilsonDeficit4D z_h
        simp only [zero_mul, Real.exp_zero, one_mul, Finset.sum_const_zero, add_zero]
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_pf]
        ring }
  obtain ⟨hceil_h, hosc_h⟩ := S_cl_zero_ceil_and_osc_bws5 (N := boxHalf4D M₀) hs1_nn hs_abs
  obtain ⟨hceil_f, hosc_f⟩ := S_cl_zero_ceil_and_osc_bws5 (N := boxFull4D M₀) hs1_nn hs_abs
  have hC_rect_nn : 0 ≤ cRectGenUV G L := (oneLoopBetaShift2_pos G L).1.le
  have hbn0_f : polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀)) (fun _ ↦ (0 : ℝ)) =
      0 := by unfold polymerBanachNorm; simp
  have hbn0_h : polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀)) (fun _ ↦ (0 : ℝ)) =
      0 := by unfold polymerBanachNorm; simp
  have hZh_nn : 0 ≤ dressedPartition4D G T₀.s_plaq 0 T₀.c_rect (boxHalf4D M₀)
      (fun U' ↦ -T₀.β_orth * T₀.S_cl_h U' + localPatchAction4D T₀.Φ_loc U' +
        pinnedLongPolymerAction4D T₀.W_pin_h U' + T₀.R_wrap_h U') :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hZf_nn : 0 ≤ dressedPartition4D G T₀.s_plaq 0 T₀.c_rect (boxFull4D M₀)
      (fun V' ↦ -T₀.β_orth * T₀.S_cl_f V' + localPatchAction4D T₀.Φ_loc V' +
        pinnedLongPolymerAction4D T₀.W_pin_f V' + T₀.R_wrap_f V') :=
    integral_nonneg fun _ ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  refine ⟨T₀, rfl, rfl,
    { hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      htube_f := ⟨hβ_lo, by dsimp [T₀]; rw [abs_zero]; positivity,
        by dsimp [T₀]; rw [hbn0_f]; positivity⟩
      htube_h := ⟨hβ_lo, by dsimp [T₀]; rw [abs_zero]; positivity,
        by dsimp [T₀]; rw [hbn0_h]; positivity⟩
      hΦ_bd := fun _ ↦ by dsimp [T₀]; rw [abs_zero]; positivity
      hΦ_osc := fun _ _ _ _ ↦ by dsimp [T₀]; rw [sub_self, abs_zero]; positivity
      hScl_h_ceil := hceil_h
      hScl_f_ceil := hceil_f
      hScl_h_osc := hosc_h
      hScl_f_osc := hosc_f
      hRw_h_bd := fun _ ↦ by dsimp [T₀]; rw [abs_zero]; norm_num
      hRw_f_bd := fun _ ↦ by dsimp [T₀]; rw [abs_zero]; norm_num
      hElf_h_bd := by
        change |∫ _ : Link4D (boxHalf4D M₀) → G, (0 : ℝ) ∂(linkHaar4D G (boxHalf4D M₀))| ≤ _
        rw [integral_zero, abs_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg T₀.hz_half_pos.le hZh_nn)
      hElf_f_bd := by
        change |∫ _ : Link4D (boxFull4D M₀) → G, (0 : ℝ) ∂(linkHaar4D G (boxFull4D M₀))| ≤ _
        rw [integral_zero, abs_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg T₀.hz_half_pos.le 2) hZf_nn) }⟩

/-- **BWS5f (`exists_hot_wilsonTheory_notMem_schurUVTargetBall`):**
    Compiled `ColdClassHotWilsonGuard4D`-compatible hot exclusion: for every `(G, L)`, every
    `β_target ≥ betaUVFloor G L`, and every side `M₀ ≠ 0`, there exists a threshold `b` above
    which bare `wilsonTheory G L.carrier.continuous_wilsonPlaq β` is **excluded** from
    `SchurUVTargetBall G L β_target M₀` (refuting the `UVTargetDressedBall` flaw of Section 24). -/
theorem exists_hot_wilsonTheory_notMem_schurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉
        SchurUVTargetBall G L β_target M₀ := by
  obtain ⟨M_ceil, hceil⟩ := (schurDressedTube_defect_eq_and_ball_le G L hβt M₀).2
  obtain ⟨c, hc, hexp⟩ := general_exp_swapDefect_ge L (Nat.pos_of_ne_zero (NeZero.ne M₀))
  set t : ℝ := Real.exp (max M_ceil 0 + 1) / c
  have ht_pos : 0 < t := by dsimp [t]; positivity
  refine ⟨max 1 (t ^ 2), fun β hβ hβ0 hmem ↦ ?_⟩
  have h1 : 1 ≤ β := le_trans (le_max_left _ _) hβ.le
  have ht_sq : t ^ 2 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have ht_lt : t < Real.sqrt β := (Real.lt_sqrt ht_pos.le).mpr ht_sq
  have hexp_lt : Real.exp (max M_ceil 0 + 1) < c * Real.sqrt β := by
    have hct : c * t = Real.exp (max M_ceil 0 + 1) := by dsimp [t]; field_simp [hc.ne']
    nlinarith
  have hhot : max M_ceil 0 + 1 < swapDefect4D G L.carrier.wilsonPlaq β M₀ :=
    Real.exp_lt_exp.mp (lt_of_lt_of_le hexp_lt (hexp β h1))
  have hdef_le := hceil _ hmem
  rw [GradedBridgeReduction4D.theoryDefect_wilsonTheory G L.carrier.continuous_wilsonPlaq
    hβ0 M₀] at hdef_le
  linarith [le_max_left M_ceil 0]

/-- **BWS5g (`not_unbounded_wilsonTheory_mem_schurUVTargetBall`):**
    No `SchurUVTargetBall G L β_target M₀` (`betaUVFloor G L ≤ β_target`, `M₀ ≠ 0`) can contain
    bare `wilsonTheory G L.carrier.continuous_wilsonPlaq β` on an unbounded set of couplings, and
    any `𝒜 ⊆ SchurUVTargetBall` that is `ColdAt` side `M₀` inherits `ColdClassHotWilsonGuard4D`
    hot-Wilson exclusion. -/
theorem not_unbounded_wilsonTheory_mem_schurUVTargetBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    ¬ (∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
        GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
          SchurUVTargetBall G L β_target M₀) ∧
    (∀ {𝒜 : Set (GradedBridgeReduction4D.SideTheory G)},
      GradedBridgeReduction4D.ColdAt G 𝒜 M₀ →
      ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
        GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉ 𝒜) := by
  refine ⟨fun hunb ↦ ?_, fun hcold ↦ exists_threshold_wilsonTheory_notMem_of_coldAt L hcold⟩
  obtain ⟨b, hb⟩ := exists_hot_wilsonTheory_notMem_schurUVTargetBall G L hβt M₀
  obtain ⟨β, hBβ, hβ0, hmem⟩ := hunb (b + 1)
  exact hb β (by linarith) hβ0 hmem

end

end Aperanton.BlockedWeightSchurExtraction4D
