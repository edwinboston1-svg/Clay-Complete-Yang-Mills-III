/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
import Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D

/-!
# Single-Block-Step Non-Tree Fibre Curved Midpoint Strong Convexity and Unconditional All-Radius
  Tent-Dipole Sub-Gaussian MGF Across All Simple Lie Groups
  (`Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D`, `SBFM1`–`SBFM3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §21
(`2026-12-07 01:42 EST`, `HEAD = bef6731dc5`), answering Section 11 (lines 232–238) of
`STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md`.

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: Duhamel matrix-exponential midpoint second differences, `SNTCT3c` position-space non-tree
block coercivity, `CWMP1a` curved Haar-Jacobian midpoint convexity, `PLHJ2` dimension-free Maurey
Prékopa–Leindler sub-Gaussian concentration, and 1D Hubbard–Stratonovich integration. Zero proof
holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports, and
zero scratch imports.

## What this file proves

1. **`SBFM1` (`kappaBlockFibre`, `kappaBlockFibre_pos_and_zero_a_foil`,
   `curvedBlockFibreNegLogDensity`,
   `curvedBlockFibre_eq_boltzmann_haar_and_midpoint_strong_convex`):**
   - Defines on ONE block step's non-tree fibre `NonTreeLink4D Nc Nf` (`Nf = 2 * Nc`, flattened
     Euclidean dimension `D = Fintype.card (NonTreeLink4D Nc Nf) * m` where `H = carrierRange L`
     and `m = lieDimSubgroup H hCl`) for every compact connected simple Lie group `(G, L)`, every
     unitary fine background `V_bg : Link4D Nf → H`, and arbitrary coarse Lie field
     `B_coarse : Link4D Nc → EuclideanSpace ℝ (Fin m)` the curved negative log-density
     `curvedBlockFibreNegLogDensity` combining `-wilsonAction4D (matrixPlaq L) β`, the covariant
     soft-block stapled penalty `(β / 2) * a * ∑_ℓ ‖B_coarse ℓ - linStapledAvg ... ℓ‖²`, and
     `-∑_k log (max (2⁻ᵐ) (haarExpJacobian ...))`;
   - Because both `SNTCT3c` (`sharpNonTree_plaq_stapled_sum_le`, `1 / 364` at `a = 8`) and the
     curved BCH `O(β * θ)` cross-term `18000 * d * β * (2 * √m * r_sf + r_bg)` are linear in `β`
     and independent of `Nc`, `Nf`, and tent radius `R`, fixing a single `(β, Nc, Nf, R)`-free
     small-field radius `2 * √m * r_sf + r_bg ≤ sharpNonTreeCoercivityConst a / (288000 * d)`
     absorbs half of the `SNTCT3c` coercivity simultaneously across **all `0 ≤ β`** (from `β = 0`
     to `β → +∞`), proving exact Prékopa–Leindler midpoint strong convexity on `[-r_sf, r_sf]^D`
     with modulus
     `kappaBlockFibre L a β = (β / 2) * sharpNonTreeCoercivityConst a + killingRatio L / 48 > 0`
     (`≥ (1 / 2) * kappaPureUVBE L a β > 0`), paired with the `a = 0` foil
     (`sharpNonTreeCoercivityConst 0 = 0`).
2. **`SBFM2` (`curvedBlockFibrePlaqDipole`, `curvedBlockFibrePlaqDipole_lipschitz_l2`,
   `curvedBlockFibre_plaqDipole_unconditional_subgaussian_mgf`):**
   - For **any** `1`-Frobenius-Lipschitz curved plaquette observable family
     `φ : Plaquette4D Nf → H → ℝ` (`|φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)`, covering curved
     non-abelian Wilson/clover traces `Re tr (T_a * U_p)` with `frobNorm T_a ≤ 1`) and any
     plaquette weight `W_p : Plaquette4D Nf → ℝ`, proves on `[-r_sf, r_sf]^D` that
     `curvedBlockFibrePlaqDipole` has Euclidean Lipschitz constant
     `L_lip = Real.sqrt (384 * ∑_p (W_p p) ^ 2)` (controlled by `‖W_p‖₂²`, never `‖curl W_p‖₂²`);
   - Applies `PLHJ2` (`maurey_box_strong_midpoint_convex_subgaussian_mgf`) to prove **with ZERO
     `hlsi`, Herbst, or MGF premise** across all `0 ≤ β` and all `t : ℝ`:
     `boxProbExpect D (-r_sf) r_sf W_fibre (fun x ↦ exp(t * (X x - E_fibre X))) ≤
       exp((384 * (∑_p (W_p p) ^ 2) / kappaBlockFibre L a β) * t ^ 2)`
     (and `≤ exp(((1536 * (∑_p (W_p p) ^ 2) / (β * sharpNonTreeCoercivityConst a)) / 2) * t ^ 2)`
     for every `0 < β`, matching `σ² ≤ C * ‖W‖₂² / (β * c_a)`).
3. **`SBFM3` (`torusRmsTentPlaqProfile`,
   `curvedBlockFibre_tentProfile_allRadius_mgf_and_quad_le`):**
   - Combines `SBFM2` with `FVBL3` (`tentProfile_l2_le_inv_pow4`, Root 838) and 1D
     Hubbard–Stratonovich Fubini integration on `boxIterIntegral` to prove unconditionally across
     **every radius `1 ≤ R`**, **every doubled 4D torus `Nf = 2 * Nc`**, **every `(G, L)`**, and
     **every `0 ≤ β_min ≤ β`** both the `O(R⁻⁴ / kappaBlockFibre)` linear sub-Gaussian MGF bound
     and the quadratic exponential moment bound `≤ 2` (`exp((X - E_fibre X)² / (4 * σ_R²))`).

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- The expectation `boxProbExpect D (-r_sf) r_sf W_f` in `SBFM2`–`SBFM3` is an expectation on the
  Euclidean box `[-r_sf, r_sf]^D` of Lie chart coordinates, **not** yet a conditional law of
  `ymExpect4D` on `linkHaar4D`; the passage from the lattice gauge measure to that chart box (and
  composing across all `K` multiscale RG block steps while controlling large-field tails) is the
  open chart step.
- In numbers, with `a = 8` (`sharpNonTreeCoercivityConst 8 = 1 / 364`) and `SU(2)` (`d = 2`,
  `m = 3`), the cross-term bound `c_a / (288000 * d) = 1 / 209664000 ≈ 4.77 × 10⁻⁹` restricts
  `r_sf ≤ 1.38 × 10⁻⁹`, so the box `[-r_sf, r_sf]^D` holds typical `O(1 / √β)` thermal
  fluctuations only for deep-UV couplings of order `β ≳ 10¹⁷` and above.
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: UNCONDITIONAL, on its own object. The main
statements take no moment, Herbst or log-Sobolev premise: their hypotheses are the doubled
torus, the size of the box and of the background, and a Lipschitz observable. THE OBJECT is
`curvedBlockFibreExpect`, an expectation on a box of chart coordinates of ONE block step's
fibre around a background within `2 * r_bg` of the identity on every link; it is not a
conditional law of `ymExpect4D`, and the passage from the lattice measure to that box, the
composition over the scales and the large fields are open (the header says so). THE SIZE: the
box has half side at most about `1.4e-9` for SU(2), so it holds typical fluctuations only at
couplings of the order `1e17` and more. The scratch forged control of this module fails on an
unknown identifier, not on its claim; a control that fails on the claim is in the library's
probe folder.
-/

set_option autoImplicit false

namespace Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.LieExpHaarJacobian4D Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SmallFieldBrascampLiebFibre4D Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
open Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D

noncomputable section

/-!
## Section 1 (`SBFM1`): Single-Block-Step Curved Non-Tree Fibre Midpoint Strong Convexity
-/

/-- Single-block-step curved non-tree Prékopa–Leindler midpoint strong-convexity modulus
    `(β / 2) * sharpNonTreeCoercivityConst a + killingRatio L / 48` (after absorbing half of
    `β * sharpNonTreeCoercivityConst a` against the curved Wilson `O(β * θ)` cross-term). -/
def kappaBlockFibre
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a β : ℝ) : ℝ :=
  (β / 2) * sharpNonTreeCoercivityConst a + killingRatio L / 48

/-- **`SBFM1a` (`kappaBlockFibre_pos_and_zero_a_foil`, `0` open hyps):**
    1. For `0 < a` and `0 ≤ β_min ≤ β`, `kappaBlockFibre L a β` is strictly positive, bounded
       below by both `killingRatio L / 48` (valid at degenerate `β = 0`) and
       `(1 / 2) * kappaPureUVBE L a β`, and monotone in `β`;
    2. Foil at `a = 0`: `sharpNonTreeCoercivityConst 0 = 0` and
       `kappaBlockFibre L 0 β = killingRatio L / 48` (zero `β`-growth without block pinning). -/
theorem kappaBlockFibre_pos_and_zero_a_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ {a β_min β : ℝ}, 0 < a → 0 ≤ β_min → β_min ≤ β →
      0 < kappaBlockFibre L a β ∧
      killingRatio L / 48 ≤ kappaBlockFibre L a β ∧
      (1 / 2 : ℝ) * kappaPureUVBE L a β ≤ kappaBlockFibre L a β ∧
      kappaBlockFibre L a β_min ≤ kappaBlockFibre L a β) ∧
    (sharpNonTreeCoercivityConst 0 = 0 ∧
      ∀ β : ℝ, kappaBlockFibre L 0 β = killingRatio L / 48) := by
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  refine ⟨fun {a β_min β} ha hβ_min hβ ↦ ?_, ?_⟩
  · have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
      lt_min (by norm_num) (div_pos ha (by norm_num))
    have hβ_nn : 0 ≤ β := hβ_min.trans hβ
    have hm_nn : 0 ≤ (β / 2) * sharpNonTreeCoercivityConst a :=
      mul_nonneg (by linarith) hc_pos.le
    have hm_mono : (β_min / 2) * sharpNonTreeCoercivityConst a ≤
        (β / 2) * sharpNonTreeCoercivityConst a :=
      mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
    unfold kappaBlockFibre kappaPureUVBE
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hc0 : sharpNonTreeCoercivityConst 0 = 0 := by
      unfold sharpNonTreeCoercivityConst; norm_num
    refine ⟨hc0, fun β ↦ ?_⟩
    unfold kappaBlockFibre
    rw [hc0, mul_zero, zero_add]

/-- Canonical enumeration of the non-tree links `NonTreeLink4D Nc Nf` on a doubled 4D torus. -/
def nonTreeIndexEquiv (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    NonTreeLink4D Nc Nf ≃ Fin (Fintype.card (NonTreeLink4D Nc Nf)) :=
  Fintype.equivFin (NonTreeLink4D Nc Nf)

/-- Extracts the `NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)` Lie coordinate tuple from a
    flattened vector `x : Fin (Fintype.card (NonTreeLink4D Nc Nf) * m) → ℝ`. -/
def nonTreeVecToEucl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x : Fin (Fintype.card (NonTreeLink4D Nc Nf) *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) :
    NonTreeLink4D Nc Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))) :=
  fun w ↦ WithLp.toLp 2 (coordBlockSlice x (nonTreeIndexEquiv Nc Nf w))

/-- Tree-zero extended Euclidean Lie field `Link4D Nf → EuclideanSpace ℝ (Fin m)`. -/
def blockFibreEuclField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x : Fin (Fintype.card (NonTreeLink4D Nc Nf) *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) :
    Link4D Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))) :=
  extendTreeZero (nonTreeVecToEucl L Nc Nf x)

/-- Matrix Lie-algebra field `Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ`. -/
def blockFibreLieField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (x : Fin (Fintype.card (NonTreeLink4D Nc Nf) *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) :
    Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
  fun e ↦ (chartToLie (carrierRange L) (isClosed_carrierRange L)
    (blockFibreEuclField L Nc Nf x e)).1

/-- Curved fine-lattice unitary group configuration `U(x)(e) = V_bg(e) * expEucl(Z(x)(e))`
    around any fine-lattice unitary background `V_bg : Link4D Nf → carrierRange L`. -/
def blockFibreGroupField
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L)
    (x : Fin (Fintype.card (NonTreeLink4D Nc Nf) *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) :
    Link4D Nf → carrierRange L :=
  fun e ↦ V_bg e * expEucl (carrierRange L) (isClosed_carrierRange L)
    (blockFibreEuclField L Nc Nf x e)

/-- Full curved single-block-step non-tree fibre negative log-density combining:
    1. `-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)`,
    2. `(β / 2) * a * ∑ ℓ : Link4D Nc, ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField ...) ℓ‖²`,
    3. `-∑ k : Fin K, log (max (2⁻ᵐ) (haarExpJacobian (chartToLie (coordBlockSlice x k))))`. -/
def curvedBlockFibreNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (V_bg : Link4D Nf → carrierRange L)
    (B_coarse : Link4D Nc →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    (x : Fin (Fintype.card (NonTreeLink4D Nc Nf) *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) : ℝ :=
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  (-wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)) +
    (β / 2) * a *
      (∑ ℓ : Link4D Nc, ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2) -
    (∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
      (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))))

section DuhamelAndBlockHelpers

private def blockCoordPairEquiv (K : ℕ) {m : ℕ} (hm : 0 < m) :
    Fin K × Fin m ≃ Fin (K * m) where
  toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, by
    have hk : p.1.1 + 1 ≤ K := p.1.2
    have hj : p.2.1 < m := p.2.2
    have hmul : (p.1.1 + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
    nlinarith⟩
  invFun := fun idx ↦
    (⟨idx.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr idx.2⟩,
     ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩)
  left_inv := fun ⟨k, j⟩ ↦ by
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      have h1 : k.1 * m + j.1 = j.1 + k.1 * m := Nat.add_comm _ _
      rw [h1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, Nat.zero_add]
    · apply Fin.ext
      dsimp only
      have h1 : k.1 * m + j.1 = j.1 + k.1 * m := Nat.add_comm _ _
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  right_inv := fun idx ↦ by
    apply Fin.ext
    dsimp only
    have h1 : (idx.1 / m) * m + idx.1 % m = m * (idx.1 / m) + idx.1 % m := by
      rw [Nat.mul_comm]
    rw [h1, Nat.div_add_mod]

private lemma sum_coordBlockSlice_norm_sq (K : ℕ) {m : ℕ} (hm : 0 < m)
    (v : Fin (K * m) → ℝ) :
    (∑ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2) =
      ∑ idx : Fin (K * m), (v idx) ^ 2 := by
  have hpt : ∀ k : Fin K,
      ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 = ∑ j : Fin m, (coordBlockSlice v k j) ^ 2 :=
    fun k ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (coordBlockSlice v k))
  simp_rw [hpt, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (blockCoordPairEquiv K hm) (fun idx ↦ (v idx) ^ 2)

private lemma blockFibreFields_props
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    let m := lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    (∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (x + y) e =
        blockFibreEuclField L Nc Nf x e + blockFibreEuclField L Nc Nf y e) ∧
    (∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (c • x) e = c • blockFibreEuclField L Nc Nf x e) ∧
    (∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (x + y) e =
        blockFibreLieField L Nc Nf x e + blockFibreLieField L Nc Nf y e) ∧
    (∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreLieField L Nc Nf (c • x) e = c • blockFibreLieField L Nc Nf x e) ∧
    (∀ (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      (blockFibreLieField L Nc Nf x e)ᴴ = -blockFibreLieField L Nc Nf x e) ∧
    (∀ (v : Fin (K * m) → ℝ),
      (∑ e : Link4D Nf, frobNorm (blockFibreLieField L Nc Nf v e) ^ 2) =
        ∑ idx : Fin (K * m), (v idx) ^ 2) ∧
    (∀ (v : Fin (K * m) → ℝ),
      (∑ w : NonTreeLink4D Nc Nf, ‖nonTreeVecToEucl L Nc Nf v w‖ ^ 2) =
        ∑ idx : Fin (K * m), (v idx) ^ 2) := by
  intro m K
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hm_pos : 0 < m := by
    have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
    change 0 < Module.finrank ℝ (lieTangent H hCl); omega
  have he_add : ∀ (x y : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (x + y) e =
        blockFibreEuclField L Nc Nf x e + blockFibreEuclField L Nc Nf y e := fun x y e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  have he_smul : ∀ (c : ℝ) (x : Fin (K * m) → ℝ) (e : Link4D Nf),
      blockFibreEuclField L Nc Nf (c • x) e =
        c • blockFibreEuclField L Nc Nf x e := fun c x e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]; ext j; rfl
    · simp [he]
  have hnt_parseval : ∀ v : Fin (K * m) → ℝ,
      (∑ w : NonTreeLink4D Nc Nf, ‖nonTreeVecToEucl L Nc Nf v w‖ ^ 2) =
        ∑ idx : Fin (K * m), (v idx) ^ 2 := fun v ↦ by
    unfold nonTreeVecToEucl
    rw [Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
      (fun k ↦ ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2)]
    exact sum_coordBlockSlice_norm_sq K hm_pos v
  refine ⟨he_add, he_smul, fun x y e ↦ ?_, fun c x e ↦ ?_, fun x e ↦ ?_,
    fun v ↦ ?_, hnt_parseval⟩
  · unfold blockFibreLieField; rw [he_add, map_add]; rfl
  · unfold blockFibreLieField; rw [he_smul, map_smul]; rfl
  · unfold blockFibreLieField
    exact lieTangent_skew (chartToLie H hCl _).2
  · have hpt : ∀ e : Link4D Nf,
        frobNorm (blockFibreLieField L Nc Nf v e) = ‖blockFibreEuclField L Nc Nf v e‖ :=
      fun e ↦ frobNorm_chartToLie H hCl _
    simp_rw [hpt]
    unfold blockFibreEuclField
    rw [sum_norm_sq_extendTreeZero]
    exact hnt_parseval v

private lemma frobNorm_smul_real_sbfm {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob, norm_smul, Real.norm_eq_abs]

private lemma abs_frobInner_le_mul_sbfm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq,
      frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner A B -
          (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp [t]; field_simp [hAp.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) *
            frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith
    nlinarith [abs_nonneg (frobInner A B),
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma frobNorm_exp_mul_le_two_sbfm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1 / 4) (B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A * B) ≤ 2 * frobNorm B ∧
    frobNorm (B * NormedSpace.exp A) ≤ 2 * frobNorm B := by
  have he1 : frobNorm (NormedSpace.exp A - 1) ≤ 1 / 2 :=
    (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hB0 := frobNorm_nonneg B
  refine ⟨?_, ?_⟩
  · have hid : NormedSpace.exp A * B = B + (NormedSpace.exp A - 1) * B := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (NormedSpace.exp A - 1) B).trans
      (mul_le_mul_of_nonneg_right he1 hB0)
    linarith [frobNorm_add_le B ((NormedSpace.exp A - 1) * B)]
  · have hid : B * NormedSpace.exp A = B + B * (NormedSpace.exp A - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le B (NormedSpace.exp A - 1)).trans
      (mul_le_mul_of_nonneg_left he1 hB0)
    linarith [frobNorm_add_le B (B * (NormedSpace.exp A - 1))]

private lemma adIntegral_neg_right_sbfm {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (-Y) = -adIntegral X Y := by
  unfold adIntegral adKer
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • (-X)) * (-Y) * NormedSpace.exp (s • X)) =
      fun s ↦ -(NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)) := by
    funext s; rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [heq, intervalIntegral.integral_neg]

private lemma frobNorm_adIntegral_sub_self_le_sbfm {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 10) :
    frobNorm (adIntegral X Y - Y) ≤ 6 * frobNorm X * frobNorm Y := by
  have hsub_eq : adIntegral X Y - Y = ∫ s in (0 : ℝ)..1, (adKer X Y s - Y) := by
    have hY_eq : Y = ∫ _s in (0 : ℝ)..1, Y := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hint := intervalIntegral.integral_sub (μ := volume)
      ((continuous_adKer X Y).intervalIntegrable 0 1)
      ((continuous_const : Continuous fun _ : ℝ ↦ Y).intervalIntegrable 0 1)
    rw [← hY_eq] at hint
    exact hint.symm
  rw [hsub_eq, frobNorm_eq_frob]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - Y‖ ≤ 6 * frobNorm X * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_le1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
    rw [← frobNorm_eq_frob]
    unfold adKer
    have hid : NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X) - Y =
        ((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X) +
          Y * (NormedSpace.exp (s • X) - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hsX : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul_real_sbfm]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have hsnX : frobNorm (s • (-X)) ≤ frobNorm X := by
      rw [frobNorm_smul_real_sbfm, frobNorm_neg]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs_le1
    have he1 := (frobNorm_exp_sub_one_le (hsnX.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hsnX zero_le_two)
    have he2 := (frobNorm_exp_sub_one_le (hsX.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left hsX zero_le_two)
    have hm1 : frobNorm (((NormedSpace.exp (s • (-X)) - 1) * Y) *
          NormedSpace.exp (s • X)) ≤ 4 * frobNorm X * frobNorm Y := by
      have hr := (frobNorm_exp_mul_le_two_sbfm (hsX.trans (by linarith))
        ((NormedSpace.exp (s • (-X)) - 1) * Y)).2
      have hl := (frobNorm_mul_le _ Y).trans
        (mul_le_mul_of_nonneg_right he1 (frobNorm_nonneg Y))
      linarith
    have hm2 : frobNorm (Y * (NormedSpace.exp (s • X) - 1)) ≤
        2 * frobNorm X * frobNorm Y := by
      have h := (frobNorm_mul_le Y _).trans
        (mul_le_mul_of_nonneg_left he2 (frobNorm_nonneg Y))
      linarith
    linarith [frobNorm_add_le
      (((NormedSpace.exp (s • (-X)) - 1) * Y) * NormedSpace.exp (s • X))
      (Y * (NormedSpace.exp (s • X) - 1))]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [sub_zero, abs_one, mul_one] at hn

private lemma exp_midpoint_first_and_second_diff_le_sbfm {d : ℕ}
    {M H : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_le : r ≤ 1 / 10) (hMH : frobNorm M + frobNorm H ≤ r) :
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) - NormedSpace.exp (M - H)) - H) ≤
      22 * r * frobNorm H ∧
    frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2)) ≤
      94 * r * frobNorm H ^ 2 := by
  have hM_nn := frobNorm_nonneg M
  have hH_nn := frobNorm_nonneg H
  have hM4 : frobNorm M ≤ 1 / 4 := by linarith
  have hexpM_sub1 : frobNorm (NormedSpace.exp M - 1) ≤ 2 * r :=
    (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
  have hodd_bound : ∀ {A B : Matrix (Fin d) (Fin d) ℂ},
      frobNorm A + frobNorm B ≤ r →
      frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B) ≤
        22 * r * frobNorm B := by
    intro A B hAB
    have hA_nn := frobNorm_nonneg A
    have hB_nn := frobNorm_nonneg B
    have hA10 : frobNorm A ≤ 1 / 10 := by linarith
    have hB10 : frobNorm B ≤ 1 / 10 := by linarith
    have hA4 : frobNorm A ≤ 1 / 4 := by linarith
    have hd_pos := exp_add_sub_first_order_le hA10 hB10
    have hnegB10 : frobNorm (-B) ≤ 1 / 10 := by rw [frobNorm_neg]; exact hB10
    have hd_neg := exp_add_sub_first_order_le hA10 hnegB10
    rw [frobNorm_neg] at hd_neg
    set R_p := NormedSpace.exp (-A) * NormedSpace.exp (A + B) - 1 - adIntegral A B
    set R_m := NormedSpace.exp (-A) * NormedSpace.exp (A + (-B)) - 1 - adIntegral A (-B)
    have hdiff_id : (1 / 2 : ℝ) • (NormedSpace.exp (A + B) - NormedSpace.exp (A - B)) - B =
        NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
          NormedSpace.exp A * (adIntegral A B - B) +
          (NormedSpace.exp A - 1) * B := by
      have hp_eq : NormedSpace.exp (A + B) =
          NormedSpace.exp A * (1 + adIntegral A B + R_p) := by
        have h1 : 1 + adIntegral A B + R_p =
            NormedSpace.exp (-A) * NormedSpace.exp (A + B) := by
          dsimp only [R_p]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      have hm_eq : NormedSpace.exp (A - B) =
          NormedSpace.exp A * (1 - adIntegral A B + R_m) := by
        have h1 : 1 - adIntegral A B + R_m =
            NormedSpace.exp (-A) * NormedSpace.exp (A - B) := by
          dsimp only [R_m]
          rw [adIntegral_neg_right_sbfm, ← sub_eq_add_neg A B]; abel
        rw [h1, ← Matrix.mul_assoc, exp_mul_exp_neg A, Matrix.one_mul]
      rw [hp_eq, hm_eq]
      have hlin : (1 + adIntegral A B + R_p) - (1 - adIntegral A B + R_m) =
          (2 : ℝ) • adIntegral A B + (R_p - R_m) := by
        rw [two_smul]; abel
      rw [← Matrix.mul_sub, hlin, Matrix.mul_add, smul_add, ← Matrix.mul_smul, smul_smul]
      norm_num
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hdiff_id]
    have hR_le : frobNorm ((1 / 2 : ℝ) • (R_p - R_m)) ≤ 4 * frobNorm B ^ 2 := by
      rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [frobNorm_sub_le R_p R_m]
    have t1 : frobNorm (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m))) ≤
        8 * r * frobNorm B := by
      have hm := (frobNorm_exp_mul_le_two_sbfm hA4 _).1.trans
        (mul_le_mul_of_nonneg_left hR_le zero_le_two)
      have hBr : frobNorm B ≤ r := by linarith
      nlinarith
    have t2 : frobNorm (NormedSpace.exp A * (adIntegral A B - B)) ≤
        12 * r * frobNorm B := by
      have hadB := frobNorm_adIntegral_sub_self_le_sbfm (Y := B) hA10
      have hm := (frobNorm_exp_mul_le_two_sbfm hA4 (adIntegral A B - B)).1.trans
        (mul_le_mul_of_nonneg_left hadB zero_le_two)
      have hAr : frobNorm A ≤ r := by linarith
      nlinarith
    have t3 : frobNorm ((NormedSpace.exp A - 1) * B) ≤ 2 * r * frobNorm B := by
      have heA : frobNorm (NormedSpace.exp A - 1) ≤ 2 * r :=
        (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
      exact (frobNorm_mul_le _ B).trans (mul_le_mul_of_nonneg_right heA hB_nn)
    have htri1 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)) +
        NormedSpace.exp A * (adIntegral A B - B))
      ((NormedSpace.exp A - 1) * B)
    have htri2 := frobNorm_add_le
      (NormedSpace.exp A * ((1 / 2 : ℝ) • (R_p - R_m)))
      (NormedSpace.exp A * (adIntegral A B - B))
    linarith
  refine ⟨hodd_bound hMH, ?_⟩
  have hid_duhamel : NormedSpace.exp (-M) *
        ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
          NormedSpace.exp M) =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-M)) * H *
        ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H)))) := by
    have hp := exp_add_sub_first_order_eq M H
    have hm := exp_add_sub_first_order_eq M (-H)
    rw [adIntegral_neg_right_sbfm, sub_neg_eq_add, ← sub_eq_add_neg M H] at hm
    have hsum : NormedSpace.exp (-M) * (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
          (2 : ℝ) • NormedSpace.exp M) =
        (NormedSpace.exp (-M) * NormedSpace.exp (M + H) - 1 - adIntegral M H) +
          (NormedSpace.exp (-M) * NormedSpace.exp (M - H) - 1 + adIntegral M H) := by
      have hexp_inv : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
        have h := exp_mul_exp_neg (-M); rwa [neg_neg] at h
      rw [two_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, hexp_inv]; abel
    have hsmul : NormedSpace.exp (-M) *
          ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
            NormedSpace.exp M) =
        (1 / 2 : ℝ) • (NormedSpace.exp (-M) *
          (NormedSpace.exp (M + H) + NormedSpace.exp (M - H) -
            (2 : ℝ) • NormedSpace.exp M)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        smul_sub, smul_smul]; norm_num
    rw [hsmul, hsum, hp, hm]
    have hc1 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M + H)).sub (continuous_exp_smul M))
    have hc2 : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * (-H) *
          (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        ((continuous_exp_smul (M - H)).sub (continuous_exp_smul M))
    have hint_eq := intervalIntegral.integral_add
      (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)
    have hsmul_int := intervalIntegral.integral_smul (1 / 2 : ℝ)
      (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
            (NormedSpace.exp (s • (M + H)) - NormedSpace.exp (s • M)) +
          NormedSpace.exp (s • (-M)) * (-H) *
            (NormedSpace.exp (s • (M - H)) - NormedSpace.exp (s • M)))
      (a := 0) (b := 1) (μ := volume)
    rw [← hint_eq, ← hsmul_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul]
    congr 1; simp only [Matrix.mul_sub]; abel
  have hH2_int : (1 / 2 : ℝ) • (H ^ 2) = ∫ s in (0 : ℝ)..1, s • (H ^ 2) := by
    have hint : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
      have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        (continuous_id.intervalIntegrable 0 1)]; norm_num
    rw [intervalIntegral.integral_smul_const, hint]
  set Δ₂ := NormedSpace.exp (-M) *
    ((1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
      NormedSpace.exp M) - (1 / 2 : ℝ) • (H ^ 2)
  have hΔ₂_le : frobNorm Δ₂ ≤ 46 * r * frobNorm H ^ 2 := by
    dsimp only [Δ₂]
    rw [hid_duhamel, hH2_int]
    have hc_l : Continuous (fun s : ℝ ↦
        NormedSpace.exp (s • (-M)) * H *
          ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
            NormedSpace.exp (s • (M - H))))) :=
      ((continuous_exp_smul (-M)).mul continuous_const).mul
        (((continuous_exp_smul (M + H)).sub
          (continuous_exp_smul (M - H))).const_smul (1 / 2 : ℝ))
    have hc_r : Continuous (fun s : ℝ ↦ s • (H ^ 2)) :=
      continuous_id.smul continuous_const
    rw [← intervalIntegral.integral_sub (hc_l.intervalIntegrable (μ := volume) 0 1)
      (hc_r.intervalIntegrable (μ := volume) 0 1), frobNorm_eq_frob]
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖NormedSpace.exp (s • (-M)) * H *
            ((1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
              NormedSpace.exp (s • (M - H)))) - s • (H ^ 2)‖ ≤
          46 * r * frobNorm H ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs_abs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; exact hs.2
      rw [← frobNorm_eq_frob]
      set W_s := (1 / 2 : ℝ) • (NormedSpace.exp (s • M + s • H) -
        NormedSpace.exp (s • M - s • H))
      have hWs_eq : (1 / 2 : ℝ) • (NormedSpace.exp (s • (M + H)) -
          NormedSpace.exp (s • (M - H))) = W_s := by
        dsimp only [W_s]; rw [smul_add, smul_sub s M H]
      rw [hWs_eq]
      have hsMH : frobNorm (s • M) + frobNorm (s • H) ≤ r := by
        rw [frobNorm_smul_real_sbfm, frobNorm_smul_real_sbfm]; nlinarith
      have hWs_sub : frobNorm (W_s - s • H) ≤ 22 * r * frobNorm H := by
        have hb := hodd_bound hsMH
        have hsH : frobNorm (s • H) ≤ frobNorm H := by
          rw [frobNorm_smul_real_sbfm]
          exact mul_le_of_le_one_left hH_nn hs_abs
        exact hb.trans (mul_le_mul_of_nonneg_left hsH (by linarith))
      have hid_s : NormedSpace.exp (s • (-M)) * H * W_s - s • (H ^ 2) =
          NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)) +
            (NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)) := by
        have hH_s : H * (s • H) = s • (H ^ 2) := by rw [Matrix.mul_smul, sq]
        rw [Matrix.mul_sub, hH_s, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_assoc]; abel
      rw [hid_s]
      have hsnM4 : frobNorm (s • (-M)) ≤ 1 / 4 := by
        rw [frobNorm_smul_real_sbfm, frobNorm_neg]; nlinarith
      have hsnM_sub1 : frobNorm (NormedSpace.exp (s • (-M)) - 1) ≤ 2 * r := by
        refine (frobNorm_exp_sub_one_le (by linarith)).trans ?_
        rw [frobNorm_smul_real_sbfm, frobNorm_neg]; nlinarith
      have q1 : frobNorm (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H))) ≤
          44 * r * frobNorm H ^ 2 := by
        have hm := (frobNorm_exp_mul_le_two_sbfm hsnM4 _).1.trans
          (mul_le_mul_of_nonneg_left ((frobNorm_mul_le H _).trans
            (mul_le_mul_of_nonneg_left hWs_sub hH_nn)) zero_le_two)
        linarith [show 2 * (frobNorm H * (22 * r * frobNorm H)) =
          44 * r * frobNorm H ^ 2 by ring]
      have q2 : frobNorm ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2))) ≤
          2 * r * frobNorm H ^ 2 := by
        have hsH2 : frobNorm (s • (H ^ 2)) ≤ frobNorm H ^ 2 := by
          rw [frobNorm_smul_real_sbfm, sq, sq]
          exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs_abs).trans
            (frobNorm_mul_le H H)
        exact (frobNorm_mul_le _ _).trans
          ((mul_le_mul hsnM_sub1 hsH2 (frobNorm_nonneg _)
            (by linarith)).trans_eq (by ring))
      linarith [frobNorm_add_le
        (NormedSpace.exp (s • (-M)) * (H * (W_s - s • H)))
        ((NormedSpace.exp (s • (-M)) - 1) * (s • (H ^ 2)))]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [sub_zero, abs_one, mul_one] at hn
  have hmul_id : (1 / 2 : ℝ) • (NormedSpace.exp (M + H) + NormedSpace.exp (M - H)) -
        NormedSpace.exp M - (1 / 2 : ℝ) • (H ^ 2) =
      NormedSpace.exp M * Δ₂ + (NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)) := by
    dsimp only [Δ₂]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, exp_mul_exp_neg M, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul]; abel
  rw [hmul_id]
  have m1 : frobNorm (NormedSpace.exp M * Δ₂) ≤ 92 * r * frobNorm H ^ 2 := by
    have hm := (frobNorm_exp_mul_le_two_sbfm hM4 Δ₂).1.trans
      (mul_le_mul_of_nonneg_left hΔ₂_le zero_le_two)
    linarith
  have m2 : frobNorm ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2))) ≤
      2 * r * frobNorm H ^ 2 := by
    have hH2 : frobNorm ((1 / 2 : ℝ) • (H ^ 2)) ≤ frobNorm H ^ 2 := by
      rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      linarith [frobNorm_mul_le H H, frobNorm_nonneg (H * H)]
    exact (frobNorm_mul_le _ _).trans
      ((mul_le_mul hexpM_sub1 hH2 (frobNorm_nonneg _) (by linarith)).trans_eq (by ring))
  linarith [frobNorm_add_le (NormedSpace.exp M * Δ₂)
    ((NormedSpace.exp M - 1) * ((1 / 2 : ℝ) • (H ^ 2)))]

private lemma frobNorm_exp_sub_exp_le_two_sbfm {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : frobNorm X ≤ 1 / 44) (hY : frobNorm Y ≤ 1 / 44) :
    frobNorm (NormedSpace.exp X - NormedSpace.exp Y) ≤ 2 * frobNorm (X - Y) := by
  set M : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℝ) • (X + Y)
  set H : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℝ) • (X - Y)
  have hX_eq : M + H = X := by
    ext i j; dsimp only [M, H]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hY_eq : M - H = Y := by
    ext i j; dsimp only [M, H]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hM_le : frobNorm M ≤ 1 / 44 := by
    dsimp only [M]
    rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [frobNorm_add_le X Y]
  have hH_le : frobNorm H ≤ 1 / 44 := by
    dsimp only [H]
    rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [frobNorm_sub_le X Y]
  have hMH : frobNorm M + frobNorm H ≤ 1 / 22 := by linarith
  have hd1 := (exp_midpoint_first_and_second_diff_le_sbfm (r := 1 / 22) (by norm_num) hMH).1
  rw [hX_eq, hY_eq] at hd1
  have htri := frobNorm_add_le
    ((1 / 2 : ℝ) • (NormedSpace.exp X - NormedSpace.exp Y) - H) H
  rw [sub_add_cancel, frobNorm_smul_real_sbfm,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  have hH_norm : frobNorm H = (1 / 2 : ℝ) * frobNorm (X - Y) := by
    dsimp only [H]
    rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private lemma prod_pair_midpoint_and_odd_diff_sbfm {d : ℕ}
    (Ap Am A0 Bp Bm B0 : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2 : ℝ) • (Ap * Bp - Am * Bm) =
      (A0 + ((1 / 2 : ℝ) • (Ap + Am) - A0)) * ((1 / 2 : ℝ) • (Bp - Bm)) +
        ((1 / 2 : ℝ) • (Ap - Am)) * (B0 + ((1 / 2 : ℝ) • (Bp + Bm) - B0)) ∧
    (1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0 * B0 =
      ((1 / 2 : ℝ) • (Ap + Am) - A0) * B0 +
        A0 * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap + Am) - A0) * ((1 / 2 : ℝ) • (Bp + Bm) - B0) +
        ((1 / 2 : ℝ) • (Ap - Am)) * ((1 / 2 : ℝ) • (Bp - Bm)) := by
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hAp : Ap = (A0 + dA2) + dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hAm : Am = (A0 + dA2) - dA1 := by
    ext i j; dsimp only [dA1, dA2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBp : Bp = (B0 + dB2) + dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hBm : Bm = (B0 + dB2) - dB1 := by
    ext i j; dsimp only [dB1, dB2]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  · conv_lhs => rw [hAp, hAm, hBp, hBm]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring

private lemma two_factor_midpoint_diff_le_sbfm {d : ℕ}
    {Ap Am A0 KA Bp Bm B0 KB : Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr20 : r ≤ 1 / 20)
    (hA0 : frobNorm (A0 - 1) ≤ 2 * r) (hB0 : frobNorm (B0 - 1) ≤ 2 * r)
    (hKA : frobNorm KA ≤ r) (hKB : frobNorm KB ≤ r)
    (hdA1 : frobNorm ((1 / 2 : ℝ) • (Ap - Am) - KA) ≤ 22 * r * frobNorm KA)
    (hdB1 : frobNorm ((1 / 2 : ℝ) • (Bp - Bm) - KB) ≤ 22 * r * frobNorm KB)
    (hdA2 : frobNorm ((1 / 2 : ℝ) • (Ap + Am) - A0 - (1 / 2 : ℝ) • (KA ^ 2)) ≤
      94 * r * frobNorm KA ^ 2)
    (hdB2 : frobNorm ((1 / 2 : ℝ) • (Bp + Bm) - B0 - (1 / 2 : ℝ) • (KB ^ 2)) ≤
      94 * r * frobNorm KB ^ 2) :
    frobNorm (A0 * B0 - 1) ≤ 5 * r ∧
    frobNorm ((1 / 2 : ℝ) • (Ap * Bp - Am * Bm) - (KA + KB)) ≤
      60 * r * (frobNorm KA + frobNorm KB) ∧
    frobNorm ((1 / 2 : ℝ) • (Ap * Bp + Am * Bm) - A0 * B0 -
        ((1 / 2 : ℝ) • ((KA + KB) ^ 2) + (1 / 2 : ℝ) • (KA * KB - KB * KA))) ≤
      300 * r * (frobNorm KA ^ 2 + frobNorm KB ^ 2) := by
  set dA1 := (1 / 2 : ℝ) • (Ap - Am)
  set dA2 := (1 / 2 : ℝ) • (Ap + Am) - A0
  set dB1 := (1 / 2 : ℝ) • (Bp - Bm)
  set dB2 := (1 / 2 : ℝ) • (Bp + Bm) - B0
  have hKA_nn := frobNorm_nonneg KA
  have hKB_nn := frobNorm_nonneg KB
  have hL0 : frobNorm (A0 * B0 - 1) ≤ 5 * r := by
    have hid : A0 * B0 - 1 = (A0 - 1) + (B0 - 1) + (A0 - 1) * (B0 - 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hm := (frobNorm_mul_le (A0 - 1) (B0 - 1)).trans
      (mul_le_mul hA0 hB0 (frobNorm_nonneg _) (by positivity))
    have ht1 := frobNorm_add_le ((A0 - 1) + (B0 - 1)) ((A0 - 1) * (B0 - 1))
    have ht2 := frobNorm_add_le (A0 - 1) (B0 - 1)
    nlinarith
  have hdA1_b : frobNorm dA1 ≤ 3 * frobNorm KA := by
    have h := frobNorm_add_le (dA1 - KA) KA
    rw [sub_add_cancel] at h; nlinarith
  have hdB1_b : frobNorm dB1 ≤ 3 * frobNorm KB := by
    have h := frobNorm_add_le (dB1 - KB) KB
    rw [sub_add_cancel] at h; nlinarith
  have hKA2_b : frobNorm ((1 / 2 : ℝ) • (KA ^ 2)) ≤ frobNorm KA ^ 2 := by
    rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    linarith [frobNorm_mul_le KA KA, frobNorm_nonneg (KA * KA)]
  have hKB2_b : frobNorm ((1 / 2 : ℝ) • (KB ^ 2)) ≤ frobNorm KB ^ 2 := by
    rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
    linarith [frobNorm_mul_le KB KB, frobNorm_nonneg (KB * KB)]
  have hdA2_b : frobNorm dA2 ≤ 6 * frobNorm KA ^ 2 := by
    have h := frobNorm_add_le (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) ((1 / 2 : ℝ) • (KA ^ 2))
    rw [sub_add_cancel] at h; nlinarith [sq_nonneg (frobNorm KA)]
  have hdB2_b : frobNorm dB2 ≤ 6 * frobNorm KB ^ 2 := by
    have h := frobNorm_add_le (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) ((1 / 2 : ℝ) • (KB ^ 2))
    rw [sub_add_cancel] at h; nlinarith [sq_nonneg (frobNorm KB)]
  obtain ⟨hp1, hp2⟩ := prod_pair_midpoint_and_odd_diff_sbfm Ap Am A0 Bp Bm B0
  refine ⟨hL0, ?_, ?_⟩
  · rw [hp1]
    have hid : (A0 + dA2) * dB1 + dA1 * (B0 + dB2) - (KA + KB) =
        (dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 +
          dA1 * (B0 - 1) + dA1 * dB2 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have t3 : frobNorm ((A0 - 1) * dB1) ≤ 6 * r * frobNorm KB := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB1_b (frobNorm_nonneg _) (by positivity))
      linarith
    have t4 : frobNorm (dA2 * dB1) ≤ r * frobNorm KB := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hdB1_b (frobNorm_nonneg _) (by positivity))
      have h18 : 18 * frobNorm KA ^ 2 ≤ r := by
        nlinarith [pow_le_pow_left₀ hKA_nn hKA 2, sq_nonneg (frobNorm KA)]
      have hm := mul_le_mul_of_nonneg_right h18 hKB_nn
      linarith only [h, hm]
    have t5 : frobNorm (dA1 * (B0 - 1)) ≤ 6 * r * frobNorm KA := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hB0 (frobNorm_nonneg _) (by positivity))
      linarith
    have t6 : frobNorm (dA1 * dB2) ≤ r * frobNorm KA := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1_b hdB2_b (frobNorm_nonneg _) (by positivity))
      have h18 : 18 * frobNorm KB ^ 2 ≤ r := by
        nlinarith [pow_le_pow_left₀ hKB_nn hKB 2, sq_nonneg (frobNorm KB)]
      have hm := mul_le_mul_of_nonneg_right h18 hKA_nn
      linarith only [h, hm]
    have u1 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1 + dA1 * (B0 - 1))
      (dA1 * dB2)
    have u2 := frobNorm_add_le
      ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1 + dA2 * dB1) (dA1 * (B0 - 1))
    have u3 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB) + (A0 - 1) * dB1) (dA2 * dB1)
    have u4 := frobNorm_add_le ((dA1 - KA) + (dB1 - KB)) ((A0 - 1) * dB1)
    have u5 := frobNorm_add_le (dA1 - KA) (dB1 - KB)
    have hrK_a : 0 ≤ r * frobNorm KA := mul_nonneg hr_nn hKA_nn
    have hrK_b : 0 ≤ r * frobNorm KB := mul_nonneg hr_nn hKB_nn
    linarith only [u1, u2, u3, u4, u5, hdA1, hdB1, t3, t4, t5, t6, hrK_a, hrK_b]
  · rw [hp2]
    have hq_id : (1 / 2 : ℝ) • ((KA + KB) ^ 2) + (1 / 2 : ℝ) • (KA * KB - KB * KA) =
        (1 / 2 : ℝ) • (KA ^ 2) + (1 / 2 : ℝ) • (KB ^ 2) + KA * KB := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hq_id]
    have hid : dA2 * B0 + A0 * dB2 + dA2 * dB2 + dA1 * dB1 -
          ((1 / 2 : ℝ) • (KA ^ 2) + (1 / 2 : ℝ) • (KB ^ 2) + KA * KB) =
        (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
          (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2 +
          dA2 * dB2 + (dA1 - KA) * dB1 + KA * (dB1 - KB) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    set S2 : ℝ := frobNorm KA ^ 2 + frobNorm KB ^ 2
    have hprod_le : frobNorm KA * frobNorm KB ≤ S2 := by
      dsimp only [S2]; nlinarith [sq_nonneg (frobNorm KA - frobNorm KB)]
    have s2 : frobNorm (dA2 * (B0 - 1)) ≤ 12 * r * frobNorm KA ^ 2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hB0 (frobNorm_nonneg _) (by positivity))
      linarith
    have s4 : frobNorm ((A0 - 1) * dB2) ≤ 12 * r * frobNorm KB ^ 2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hA0 hdB2_b (frobNorm_nonneg _) (by positivity))
      linarith
    have s5 : frobNorm (dA2 * dB2) ≤ 2 * r * frobNorm KB ^ 2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA2_b hdB2_b (frobNorm_nonneg _) (by positivity))
      have h36 : 36 * frobNorm KA ^ 2 ≤ 2 * r := by
        nlinarith [pow_le_pow_left₀ hKA_nn hKA 2, sq_nonneg (frobNorm KA)]
      have hm := mul_le_mul_of_nonneg_right h36 (sq_nonneg (frobNorm KB))
      linarith only [h, hm]
    have s6 : frobNorm ((dA1 - KA) * dB1) ≤ 66 * r * S2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdA1 hdB1_b (frobNorm_nonneg _) (by positivity))
      have hm := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 66 * r)
      linarith only [h, hm]
    have s7 : frobNorm (KA * (dB1 - KB)) ≤ 22 * r * S2 := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul (le_refl (frobNorm KA)) hdB1 (frobNorm_nonneg _) hKA_nn)
      have hm := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 22 * r)
      linarith only [h, hm]
    have v1 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2 +
        dA2 * dB2 + (dA1 - KA) * dB1) (KA * (dB1 - KB))
    have v2 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2 + dA2 * dB2)
      ((dA1 - KA) * dB1)
    have v3 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2)) + (A0 - 1) * dB2) (dA2 * dB2)
    have v4 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1) +
        (dB2 - (1 / 2 : ℝ) • (KB ^ 2))) ((A0 - 1) * dB2)
    have v5 := frobNorm_add_le
      ((dA2 - (1 / 2 : ℝ) • (KA ^ 2)) + dA2 * (B0 - 1))
      (dB2 - (1 / 2 : ℝ) • (KB ^ 2))
    have v6 := frobNorm_add_le (dA2 - (1 / 2 : ℝ) • (KA ^ 2)) (dA2 * (B0 - 1))
    dsimp only [S2] at s6 s7
    have hrA2 : 0 ≤ r * frobNorm KA ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
    have hrB2 : 0 ≤ r * frobNorm KB ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
    linarith only [v1, v2, v3, v4, v5, v6, hdA2, s2, hdB2, s4, s5, s6, s7, hrA2, hrB2]

private lemma four_factor_plaq_midpoint_re_trace_le_sbfm {d : ℕ}
    {Ep1 Em1 E01 K1 Ep2 Em2 E02 K2 Ep3 Em3 E03 K3 Ep4 Em4 E04 K4 :
      Matrix (Fin d) (Fin d) ℂ} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr20 : r ≤ 1 / 20)
    (hK1_sk : K1ᴴ = -K1) (hK2_sk : K2ᴴ = -K2)
    (hK3_sk : K3ᴴ = -K3) (hK4_sk : K4ᴴ = -K4)
    (h01 : frobNorm (E01 - 1) ≤ 2 * r) (h02 : frobNorm (E02 - 1) ≤ 2 * r)
    (h03 : frobNorm (E03 - 1) ≤ 2 * r) (h04 : frobNorm (E04 - 1) ≤ 2 * r)
    (hK1 : frobNorm K1 ≤ r) (hK2 : frobNorm K2 ≤ r)
    (hK3 : frobNorm K3 ≤ r) (hK4 : frobNorm K4 ≤ r)
    (hd1_1 : frobNorm ((1 / 2 : ℝ) • (Ep1 - Em1) - K1) ≤ 22 * r * frobNorm K1)
    (hd1_2 : frobNorm ((1 / 2 : ℝ) • (Ep2 - Em2) - K2) ≤ 22 * r * frobNorm K2)
    (hd1_3 : frobNorm ((1 / 2 : ℝ) • (Ep3 - Em3) - K3) ≤ 22 * r * frobNorm K3)
    (hd1_4 : frobNorm ((1 / 2 : ℝ) • (Ep4 - Em4) - K4) ≤ 22 * r * frobNorm K4)
    (hd2_1 : frobNorm ((1 / 2 : ℝ) • (Ep1 + Em1) - E01 - (1 / 2 : ℝ) • (K1 ^ 2)) ≤
      94 * r * frobNorm K1 ^ 2)
    (hd2_2 : frobNorm ((1 / 2 : ℝ) • (Ep2 + Em2) - E02 - (1 / 2 : ℝ) • (K2 ^ 2)) ≤
      94 * r * frobNorm K2 ^ 2)
    (hd2_3 : frobNorm ((1 / 2 : ℝ) • (Ep3 + Em3) - E03 - (1 / 2 : ℝ) • (K3 ^ 2)) ≤
      94 * r * frobNorm K3 ^ 2)
    (hd2_4 : frobNorm ((1 / 2 : ℝ) • (Ep4 + Em4) - E04 - (1 / 2 : ℝ) • (K4 ^ 2)) ≤
      94 * r * frobNorm K4 ^ 2) :
    ((Matrix.trace (Ep1 * Ep2 * Ep3 * Ep4)).re +
        (Matrix.trace (Em1 * Em2 * Em3 * Em4)).re) / 2 -
      (Matrix.trace (E01 * E02 * E03 * E04)).re ≤
      -(1 / 2 : ℝ) * frobNorm (K1 + K2 + K3 + K4) ^ 2 +
        3000 * (d : ℝ) * r *
          (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 + frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
  obtain ⟨hL0, hdL1, hdL2⟩ := two_factor_midpoint_diff_le_sbfm hr_nn hr20 h01 h02 hK1 hK2
    hd1_1 hd1_2 hd2_1 hd2_2
  obtain ⟨hR0, hdR1, hdR2⟩ := two_factor_midpoint_diff_le_sbfm hr_nn hr20 h03 h04 hK3 hK4
    hd1_3 hd1_4 hd2_3 hd2_4
  set Lp := Ep1 * Ep2
  set Lm := Em1 * Em2
  set L0 := E01 * E02
  set Rp := Ep3 * Ep4
  set Rm := Em3 * Em4
  set R0 := E03 * E04
  set KL := K1 + K2
  set KR := K3 + K4
  set C := K1 + K2 + K3 + K4
  set S := frobNorm K1 ^ 2 + frobNorm K2 ^ 2 + frobNorm K3 ^ 2 + frobNorm K4 ^ 2
  set dL1 := (1 / 2 : ℝ) • (Lp - Lm)
  set dL2 := (1 / 2 : ℝ) • (Lp + Lm) - L0
  set dR1 := (1 / 2 : ℝ) • (Rp - Rm)
  set dR2 := (1 / 2 : ℝ) • (Rp + Rm) - R0
  set QL := (1 / 2 : ℝ) • (KL ^ 2) + (1 / 2 : ℝ) • (K1 * K2 - K2 * K1)
  set QR := (1 / 2 : ℝ) • (KR ^ 2) + (1 / 2 : ℝ) • (K3 * K4 - K4 * K3)
  set Q_lead := (1 / 2 : ℝ) • (C ^ 2) + (1 / 2 : ℝ) • (K1 * K2 - K2 * K1) +
    (1 / 2 : ℝ) • (K3 * K4 - K4 * K3) + (1 / 2 : ℝ) • (KL * KR - KR * KL)
  have hQ_eq : Q_lead = QL + QR + KL * KR := by
    dsimp only [Q_lead, QL, QR, C]
    have hC : K1 + K2 + K3 + K4 = KL + KR := by dsimp only [KL, KR]; abel
    rw [hC]
    simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hp_assoc : Ep1 * Ep2 * Ep3 * Ep4 = Lp * Rp ∧
      Em1 * Em2 * Em3 * Em4 = Lm * Rm ∧
      E01 * E02 * E03 * E04 = L0 * R0 :=
    ⟨Matrix.mul_assoc _ _ _, Matrix.mul_assoc _ _ _, Matrix.mul_assoc _ _ _⟩
  set dP2 := (1 / 2 : ℝ) • (Lp * Rp + Lm * Rm) - L0 * R0
  have hdP2_eq := (prod_pair_midpoint_and_odd_diff_sbfm Lp Lm L0 Rp Rm R0).2
  change dP2 = dL2 * R0 + L0 * dR2 + dL2 * dR2 + dL1 * dR1 at hdP2_eq
  have hKL_b : frobNorm KL ≤ frobNorm K1 + frobNorm K2 := frobNorm_add_le K1 K2
  have hKR_b : frobNorm KR ≤ frobNorm K3 + frobNorm K4 := frobNorm_add_le K3 K4
  have hdL1_b : frobNorm dL1 ≤ 4 * (frobNorm K1 + frobNorm K2) := by
    have h := frobNorm_add_le (dL1 - KL) KL
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dL1 - KL) ≤ 3 * (frobNorm K1 + frobNorm K2) :=
      hdL1.trans (by
        have hnn : 0 ≤ frobNorm K1 + frobNorm K2 :=
          add_nonneg (frobNorm_nonneg K1) (frobNorm_nonneg K2)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hKL_b]
  have hdR1_b : frobNorm dR1 ≤ 4 * (frobNorm K3 + frobNorm K4) := by
    have h := frobNorm_add_le (dR1 - KR) KR
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dR1 - KR) ≤ 3 * (frobNorm K3 + frobNorm K4) :=
      hdR1.trans (by
        have hnn : 0 ≤ frobNorm K3 + frobNorm K4 :=
          add_nonneg (frobNorm_nonneg K3) (frobNorm_nonneg K4)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hKR_b]
  have hQL_b : frobNorm QL ≤ 3 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
    dsimp only [QL]
    have t1 : frobNorm ((1 / 2 : ℝ) • (KL ^ 2)) ≤
        2 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
      rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le KL KL).trans
        (mul_le_mul hKL_b hKL_b (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      nlinarith only [hm, sq_nonneg (frobNorm K1 - frobNorm K2)]
    have t2 : frobNorm ((1 / 2 : ℝ) • (K1 * K2 - K2 * K1)) ≤
        frobNorm K1 ^ 2 + frobNorm K2 ^ 2 := by
      rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (K1 * K2) (K2 * K1)
      have m1 := frobNorm_mul_le K1 K2
      have m2 := frobNorm_mul_le K2 K1
      nlinarith only [hs, m1, m2, sq_nonneg (frobNorm K1 - frobNorm K2)]
    linarith only [frobNorm_add_le ((1 / 2 : ℝ) • (KL ^ 2))
      ((1 / 2 : ℝ) • (K1 * K2 - K2 * K1)), t1, t2]
  have hQR_b : frobNorm QR ≤ 3 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
    dsimp only [QR]
    have t1 : frobNorm ((1 / 2 : ℝ) • (KR ^ 2)) ≤
        2 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq]
      have hm := (frobNorm_mul_le KR KR).trans
        (mul_le_mul hKR_b hKR_b (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      nlinarith only [hm, sq_nonneg (frobNorm K3 - frobNorm K4)]
    have t2 : frobNorm ((1 / 2 : ℝ) • (K3 * K4 - K4 * K3)) ≤
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2 := by
      rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs := frobNorm_sub_le (K3 * K4) (K4 * K3)
      have m1 := frobNorm_mul_le K3 K4
      have m2 := frobNorm_mul_le K4 K3
      nlinarith only [hs, m1, m2, sq_nonneg (frobNorm K3 - frobNorm K4)]
    linarith only [frobNorm_add_le ((1 / 2 : ℝ) • (KR ^ 2))
      ((1 / 2 : ℝ) • (K3 * K4 - K4 * K3)), t1, t2]
  have hdL2_b : frobNorm dL2 ≤ 18 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
    have h := frobNorm_add_le (dL2 - QL) QL
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dL2 - QL) ≤ 15 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) :=
      hdL2.trans (by
        have hnn : 0 ≤ frobNorm K1 ^ 2 + frobNorm K2 ^ 2 :=
          add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hQL_b]
  have hdR2_b : frobNorm dR2 ≤ 18 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
    have h := frobNorm_add_le (dR2 - QR) QR
    rw [sub_add_cancel] at h
    have h1 : frobNorm (dR2 - QR) ≤ 15 * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) :=
      hdR2.trans (by
        have hnn : 0 ≤ frobNorm K3 ^ 2 + frobNorm K4 ^ 2 :=
          add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith only [hr20, hnn])
    linarith only [h, h1, hQR_b]
  have hrem_norm : frobNorm (dP2 - Q_lead) ≤ 3000 * r * S := by
    rw [hdP2_eq, hQ_eq]
    have hid : dL2 * R0 + L0 * dR2 + dL2 * dR2 + dL1 * dR1 - (QL + QR + KL * KR) =
        (dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2 +
          dL2 * dR2 + (dL1 - KL) * dR1 + KL * (dR1 - KR) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hid]
    have hsum12_34 : (frobNorm K1 + frobNorm K2) * (frobNorm K3 + frobNorm K4) ≤ 2 * S := by
      dsimp only [S]
      nlinarith only [sq_nonneg (frobNorm K1 - frobNorm K3),
        sq_nonneg (frobNorm K1 - frobNorm K4),
        sq_nonneg (frobNorm K2 - frobNorm K3),
        sq_nonneg (frobNorm K2 - frobNorm K4)]
    have p2 : frobNorm (dL2 * (R0 - 1)) ≤ 90 * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdL2_b hR0 (frobNorm_nonneg _) (by positivity))
      linarith only [h]
    have p4 : frobNorm ((L0 - 1) * dR2) ≤ 90 * r * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hL0 hdR2_b (frobNorm_nonneg _) (by positivity))
      linarith only [h]
    have p5 : frobNorm (dL2 * dR2) ≤ 40 * r * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdL2_b hdR2_b (frobNorm_nonneg _) (by positivity))
      have h324 : 18 * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) * 18 ≤ 40 * r := by
        have hk1 := pow_le_pow_left₀ (frobNorm_nonneg K1) hK1 2
        have hk2 := pow_le_pow_left₀ (frobNorm_nonneg K2) hK2 2
        have hr2_le : r ^ 2 ≤ (1 / 20 : ℝ) * r := by nlinarith only [hr_nn, hr20]
        linarith only [hk1, hk2, hr2_le, hr_nn]
      have hm := mul_le_mul_of_nonneg_right h324
        (add_nonneg (sq_nonneg (frobNorm K3)) (sq_nonneg (frobNorm K4)))
      linarith only [h, hm]
    have p6 : frobNorm ((dL1 - KL) * dR1) ≤ 480 * r * S := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hdL1 hdR1_b (frobNorm_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hr_nn)
            (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))))
      have hm := mul_le_mul_of_nonneg_left hsum12_34 (by positivity : (0 : ℝ) ≤ 240 * r)
      linarith only [h, hm]
    have p7 : frobNorm (KL * (dR1 - KR)) ≤ 120 * r * S := by
      have h := (frobNorm_mul_le _ _).trans
        (mul_le_mul hKL_b hdR1 (frobNorm_nonneg _)
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
      have hm := mul_le_mul_of_nonneg_left hsum12_34 (by positivity : (0 : ℝ) ≤ 60 * r)
      linarith only [h, hm]
    have w1 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2 +
        dL2 * dR2 + (dL1 - KL) * dR1) (KL * (dR1 - KR))
    have w2 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2 + dL2 * dR2)
      ((dL1 - KL) * dR1)
    have w3 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR) + (L0 - 1) * dR2) (dL2 * dR2)
    have w4 := frobNorm_add_le
      ((dL2 - QL) + dL2 * (R0 - 1) + (dR2 - QR)) ((L0 - 1) * dR2)
    have w5 := frobNorm_add_le ((dL2 - QL) + dL2 * (R0 - 1)) (dR2 - QR)
    have w6 := frobNorm_add_le (dL2 - QL) (dL2 * (R0 - 1))
    dsimp only [S] at p6 p7 ⊢
    have hr12 : 0 ≤ r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2) :=
      mul_nonneg hr_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hr34 : 0 ≤ r * (frobNorm K3 ^ 2 + frobNorm K4 ^ 2) :=
      mul_nonneg hr_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [w1, w2, w3, w4, w5, w6, hdL2, p2, hdR2, p4, p5, p6, p7, hr12, hr34]
  have hlhs_eq : ((Matrix.trace (Ep1 * Ep2 * Ep3 * Ep4)).re +
        (Matrix.trace (Em1 * Em2 * Em3 * Em4)).re) / 2 -
      (Matrix.trace (E01 * E02 * E03 * E04)).re = (Matrix.trace dP2).re := by
    rw [hp_assoc.1, hp_assoc.2.1, hp_assoc.2.2]
    dsimp only [dP2]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]; ring
  rw [hlhs_eq]
  have hC_skew : Cᴴ = -C := by
    dsimp only [C]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      hK1_sk, hK2_sk, hK3_sk, hK4_sk]; abel
  have htr_Qlead : (Matrix.trace Q_lead).re = -(1 / 2 : ℝ) * frobNorm C ^ 2 := by
    dsimp only [Q_lead]
    have hcomm_tr : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
        Matrix.trace (A * B - B * A) = 0 := fun A B ↦ by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      hcomm_tr K1 K2, hcomm_tr K3 K4, hcomm_tr KL KR,
      smul_zero, add_zero, add_zero, add_zero]
    have hC2 : C ^ 2 = -(Cᴴ * C) := by
      rw [sq, hC_skew, Matrix.neg_mul, neg_neg]
    rw [hC2, Matrix.trace_neg, trace_conjTranspose_mul_self_eq, frobInner_self_eq_frobNorm_sq]
    rw [smul_neg, Complex.neg_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have htr_rem : |(Matrix.trace (dP2 - Q_lead)).re| ≤
      (d : ℝ) * frobNorm (dP2 - Q_lead) := by
    have hfrob1 : (Matrix.trace (dP2 - Q_lead)).re =
        frobInner (1 : Matrix (Fin d) (Fin d) ℂ) (dP2 - Q_lead) := by
      unfold frobInner; rw [Matrix.conjTranspose_one, Matrix.one_mul]
    rw [hfrob1]
    refine (abs_frobInner_le_mul_sbfm _ _).trans ?_
    have h1_le_d : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ (d : ℝ) := by
      have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = (d : ℝ) := by
        rw [← frobInner_self_eq_frobNorm_sq]
        have htr1 := congrArg Complex.re
          (trace_conjTranspose_mul_self_eq (1 : Matrix (Fin d) (Fin d) ℂ))
        rw [Complex.ofReal_re, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.trace_one, Fintype.card_fin] at htr1
        exact htr1.symm
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [Nat.cast_zero] at hsq ⊢
        rw [sq_eq_zero_iff.mp hsq]
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hsq_le : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [hsq, sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg d) hd1
        exact (abs_le_of_sq_le_sq' hsq_le (Nat.cast_nonneg d)).2
    exact mul_le_mul_of_nonneg_right h1_le_d (frobNorm_nonneg _)
  have hsplit_tr : (Matrix.trace dP2).re =
      (Matrix.trace Q_lead).re + (Matrix.trace (dP2 - Q_lead)).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  rw [hsplit_tr, htr_Qlead]
  have hrem_hi := ((abs_le.mp htr_rem).2).trans
    (mul_le_mul_of_nonneg_left hrem_norm (Nat.cast_nonneg d))
  dsimp only [C, S] at hrem_hi ⊢
  have hrw_d : (d : ℝ) * (3000 * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 +
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2)) =
      3000 * (d : ℝ) * r * (frobNorm K1 ^ 2 + frobNorm K2 ^ 2 +
        frobNorm K3 ^ 2 + frobNorm K4 ^ 2) := by ring
  linarith only [hrem_hi, hrw_d]

private lemma sum_plaq_four_links_le_twentyFour_torus {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (g : Link4D Nf → ℝ) (hg : ∀ e, 0 ≤ g e) :
    (∑ p : Plaquette4D Nf,
      (g (p.1, p.2.1.1) + g (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
        g (shiftSite4D p.1 p.2.1.2, p.2.1.1) + g (p.1, p.2.1.2))) ≤
      24 * ∑ e : Link4D Nf, g e := by
  have hdir_le : ∀ μ : Fin 4, (∑ x : Site4D Nf, g (x, μ)) ≤
      ∑ e : Link4D Nf, g e := fun μ ↦ by
    rw [Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (fun ν _ ↦ Finset.sum_nonneg fun x _ ↦ hg (x, ν))
      (Finset.mem_univ μ)
  have hshift_eq : ∀ (μ ν : Fin 4),
      (∑ x : Site4D Nf, g (shiftSite4D x μ, ν)) =
        ∑ y : Site4D Nf, g (y, ν) := fun μ ν ↦ by
    let eqv : Site4D Nf ≃ Site4D Nf :=
      { toFun := fun x ↦ shiftSite4D x μ
        invFun := fun y ↦ unshiftSite4D y μ
        left_inv := fun x ↦ by
          funext ρ; unfold unshiftSite4D shiftSite4D
          by_cases h : ρ = μ
          · subst h; simp
          · simp [h]
        right_inv := fun y ↦ by
          funext ρ; unfold shiftSite4D unshiftSite4D
          by_cases h : ρ = μ
          · subst h; simp
          · simp [h] }
    exact Equiv.sum_comp eqv (fun y ↦ g (y, ν))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have ho_le : ∀ o : PlaqPlane4D,
      (∑ x : Site4D Nf,
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))) ≤
        4 * ∑ e : Link4D Nf, g e := fun o ↦ by
    simp only [Finset.sum_add_distrib]
    rw [hshift_eq o.1.1 o.1.2, hshift_eq o.1.2 o.1.1]
    linarith [hdir_le o.1.1, hdir_le o.1.2]
  have hc6 : Fintype.card PlaqPlane4D = 6 := by decide
  calc ∑ o : PlaqPlane4D, ∑ x : Site4D Nf,
        (g (x, o.1.1) + g (shiftSite4D x o.1.1, o.1.2) +
          g (shiftSite4D x o.1.2, o.1.1) + g (x, o.1.2))
      ≤ ∑ _o : PlaqPlane4D, 4 * ∑ e : Link4D Nf, g e :=
        Finset.sum_le_sum fun o _ ↦ ho_le o
    _ = 24 * ∑ e : Link4D Nf, g e := by
        rw [Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul]; ring

private lemma linStapledAvg_linear {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (A₁ A₂ : Link4D Nf → E) (c : ℝ) (ℓ : Link4D Nc) :
    linStapledAvg (A₁ + A₂) ℓ = linStapledAvg A₁ ℓ + linStapledAvg A₂ ℓ ∧
    linStapledAvg (c • A₁) ℓ = c • linStapledAvg A₁ ℓ := by
  have hc_add : ∀ (z : Site4D Nf) (ρ : Fin 4) (b : Bool),
      linCondStep (A₁ + A₂) z ρ b = linCondStep A₁ z ρ b + linCondStep A₂ z ρ b :=
    fun z ρ b ↦ by cases b <;> simp [linCondStep]
  have hc_smul : ∀ (z : Site4D Nf) (ρ : Fin 4) (b : Bool),
      linCondStep (c • A₁) z ρ b = c • linCondStep A₁ z ρ b :=
    fun z ρ b ↦ by cases b <;> simp [linCondStep]
  have hf_add : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (A₁ + A₂) z η σ = linFwdTrans A₁ z η σ + linFwdTrans A₂ z η σ :=
    fun z η σ ↦ by unfold linFwdTrans; simp only [hc_add]; abel
  have hf_smul : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (c • A₁) z η σ = c • linFwdTrans A₁ z η σ :=
    fun z η σ ↦ by unfold linFwdTrans; simp only [hc_smul, smul_add]
  have hl_add : ∀ (z : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (A₁ + A₂) z μ = linLongTwoStep A₁ z μ + linLongTwoStep A₂ z μ :=
    fun z μ ↦ by unfold linLongTwoStep; dsimp only [Pi.add_apply]; abel
  have hl_smul : ∀ (z : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (c • A₁) z μ = c • linLongTwoStep A₁ z μ :=
    fun z μ ↦ by unfold linLongTwoStep; dsimp only [Pi.smul_apply]; rw [smul_add]
  have hp_add : ∀ η σ, linStapledPath (A₁ + A₂) ℓ η σ =
      linStapledPath A₁ ℓ η σ + linStapledPath A₂ ℓ η σ := fun η σ ↦ by
    unfold linStapledPath; rw [hf_add, hl_add, hf_add]; abel
  have hp_smul : ∀ η σ, linStapledPath (c • A₁) ℓ η σ =
      c • linStapledPath A₁ ℓ η σ := fun η σ ↦ by
    unfold linStapledPath; rw [hf_smul, hl_smul, hf_smul, smul_sub, smul_add]
  refine ⟨?_, ?_⟩
  · unfold linStapledAvg
    simp_rw [hp_add, Finset.sum_add_distrib, smul_add]
  · unfold linStapledAvg
    simp_rw [hp_smul, ← Finset.smul_sum, smul_comm (1 / 192 : ℝ) c]

private lemma eucl_midpoint_sub_norm_sq {m : ℕ}
    (b u v : EuclideanSpace ℝ (Fin m)) :
    ‖b - (1 / 2 : ℝ) • (u + v)‖ ^ 2 =
      (‖b - u‖ ^ 2 + ‖b - v‖ ^ 2) / 2 - (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  have hpt : ∀ j : Fin m,
      (b j - (1 / 2 : ℝ) * (u j + v j)) ^ 2 =
        ((b j - u j) ^ 2 + (b j - v j) ^ 2) / 2 - (1 / 4 : ℝ) * (u j - v j) ^ 2 :=
    fun _ ↦ by ring
  have hsum : (∑ j : Fin m, (b j - ((1 / 2 : ℝ) • (u + v)) j) ^ 2) =
      ∑ j : Fin m, (((b j - u j) ^ 2 + (b j - v j) ^ 2) / 2 -
        (1 / 4 : ℝ) * (u j - v j) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ hpt j
  change (∑ j : Fin m, (b j - ((1 / 2 : ℝ) • (u + v)) j) ^ 2) = _
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rfl

private lemma continuous_curvedBlockFibreNegLogDensity
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (V_bg : Link4D Nf → carrierRange L)
    (B_coarse : Link4D Nc →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    Continuous (curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let K := Fintype.card (NonTreeLink4D Nc Nf)
  have hslice_c : ∀ k : Fin K,
      Continuous (fun x : Fin (K * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have heucl_c : ∀ e : Link4D Nf,
      Continuous (fun x : Fin (K * m) → ℝ ↦ blockFibreEuclField L Nc Nf x e) := fun e ↦ by
    unfold blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      exact hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField
    exact continuous_const.mul ((continuous_expEucl H hCl).comp (heucl_c e))
  have hw_c : Continuous (fun x : Fin (K * m) → ℝ ↦
      wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x)) := by
    unfold wilsonAction4D
    exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (continuous_matrixPlaq L).comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))
  have hpath_c : ∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      Continuous (fun x : Fin (K * m) → ℝ ↦
        linStapledPath (blockFibreEuclField L Nc Nf x) ℓ η σ) := fun ⟨y, μ⟩ η σ ↦ by
    unfold linStapledPath linFwdTrans linCondStep
    have hcond_c : ∀ (z : Site4D Nf) (ρ : Fin 4) (b : Bool),
        Continuous (fun x : Fin (K * m) → ℝ ↦
          bif b then blockFibreEuclField L Nc Nf x (z, ρ) else 0) := fun z ρ b ↦ by
      cases b
      · exact continuous_const
      · exact heucl_c (z, ρ)
    refine ((((((hcond_c _ _ _).add (hcond_c _ _ _)).add (hcond_c _ _ _)).add
      (hcond_c _ _ _)).add ((heucl_c _).add (heucl_c _))).sub
      ((((hcond_c _ _ _).add (hcond_c _ _ _)).add (hcond_c _ _ _)).add (hcond_c _ _ _)))
  have hstap_c : Continuous (fun x : Fin (K * m) → ℝ ↦
      (β / 2) * a * ∑ ℓ : Link4D Nc,
        ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2) := by
    refine continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦ ?_)
    have havg_c : Continuous (fun x : Fin (K * m) → ℝ ↦
        linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ) := by
      unfold linStapledAvg
      exact (continuous_const : Continuous fun _ : Fin (K * m) → ℝ ↦ (1 / 192 : ℝ)).smul
        (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ hpath_c ℓ η σ)
    exact ((continuous_const.sub havg_c).norm).pow 2
  have hjac_c : Continuous (fun x : Fin (K * m) → ℝ ↦
      ∑ k : Fin K, Real.log (max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))))) := by
    refine continuous_finsetSum _ fun k _ ↦ ?_
    have hm_c : Continuous (fun x : Fin (K * m) → ℝ ↦ max ((1 / 2 : ℝ) ^ m)
        (haarExpJacobian (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))) :=
      continuous_const.max ((continuous_jacEucl H hCl).comp (hslice_c k))
    exact hm_c.log fun _ ↦
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m) (le_max_left _ _)).ne'
  exact (hw_c.neg.add hstap_c).sub hjac_c

end DuhamelAndBlockHelpers

/-- Lie dimension `lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)` of `(G, L)`. -/
abbrev blockFibreLieDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℕ :=
  lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)

/-- Total Euclidean dimension `|NonTreeLink4D Nc Nf| * blockFibreLieDim L` of the single-block
    curved non-tree Lie fibre on `(Nc, Nf)`. -/
abbrev blockFibreDim
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] : ℕ :=
  Fintype.card (NonTreeLink4D Nc Nf) * blockFibreLieDim L

/-- Single-block-step curved non-tree fibre expectation on `[-r_sf, r_sf]^(blockFibreDim L Nc Nf)`.
-/
abbrev curvedBlockFibreExpect
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β r_sf : ℝ) (V_bg : Link4D Nf → carrierRange L)
    (B_coarse : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))) :
    ((Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ) → ℝ :=
  boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf
    (curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse)

/-- **`SBFM1b` (`curvedBlockFibre_eq_boltzmann_haar_and_midpoint_strong_convex`,
    `0` open hyps):**
    For every compact connected simple Lie group `(G, L)` (`H = carrierRange L`,
    `m = lieDimSubgroup H hCl`, `d = L.repDim`), there exists an explicit small-field chart
    radius `0 < r_0 ≤ min (haarChartRadius H hCl) (1 / 100)` such that on **every** doubled 4D
    torus `Nf = 2 * Nc`, for **every** `0 < a`, **every** `0 ≤ β`, **every** unitary background
    `V_bg : Link4D Nf → H` with `frobNorm ((V_bg e).1.1 - 1) ≤ 2 * r_bg`, and **every** coarse
    field `B_coarse : Link4D Nc → EuclideanSpace ℝ (Fin m)`:
    whenever `√m * r_sf ≤ r_0` and
    `2 * √m * r_sf + r_bg ≤ min (1 / 20) (sharpNonTreeCoercivityConst a / (288000 * d))`,
    1. `curvedBlockFibreNegLogDensity` is globally continuous on `ℝ^D`;
    2. On `[-r_sf, r_sf]^D`, `exp(-W_fibre x)` equals the exact curved Wilson × soft-block
       Boltzmann × Haar-Jacobian product density;
    3. `W_fibre` is `(kappaBlockFibre L a β)`-strongly midpoint-convex on `[-r_sf, r_sf]^D`:
       `W_fibre ((x + y) / 2) ≤ (W_fibre x + W_fibre y) / 2 -
         (kappaBlockFibre L a β / 8) * ∑ i : Fin D, (x i - y i) ^ 2`. -/
theorem curvedBlockFibre_eq_boltzmann_haar_and_midpoint_strong_convex
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ {a β r_sf r_bg : ℝ} (V_bg : Link4D Nf → carrierRange L)
          (B_coarse : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L))),
          0 < a → 0 ≤ β → 0 ≤ r_sf → 0 ≤ r_bg →
          Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
          (∀ e : Link4D Nf, frobNorm ((V_bg e).1.1 - 1) ≤ 2 * r_bg) →
          2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_bg ≤
            min (1 / 20) (sharpNonTreeCoercivityConst a / (288000 * (L.repDim : ℝ))) →
          Continuous (curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse) ∧
          (∀ x : Fin (blockFibreDim L Nc Nf) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
            Real.exp (-curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse x) =
              wilsonBoltzmann4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x) *
                Real.exp (-((β / 2) * a * ∑ ℓ : Link4D Nc,
                  ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2)) *
                ∏ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)), haarExpJacobian
                  (chartToLie (carrierRange L) (isClosed_carrierRange L)
                    (WithLp.toLp 2 (coordBlockSlice x k)))) ∧
          (∀ x y : Fin (blockFibreDim L Nc Nf) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
            (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse
                (fun i ↦ (x i + y i) / 2) ≤
              (curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse x +
                curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse y) / 2 -
                (kappaBlockFibre L a β / 8) *
                  ∑ i : Fin (blockFibreDim L Nc Nf), (x i - y i) ^ 2) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  let d := L.repDim
  obtain ⟨r_jac, hr_jac_pos, hr_jac_le, hjac_conv⟩ :=
    negLog_haarExpJacobian_midpoint_convex L
  set r_0 : ℝ := min r_jac (1 / 100)
  have hr_0_pos : 0 < r_0 := lt_min hr_jac_pos (by norm_num)
  have hr_0_chart : r_0 ≤ haarChartRadius H hCl := (min_le_left _ _).trans hr_jac_le
  have hr_0_100 : r_0 ≤ 1 / 100 := min_le_right _ _
  refine ⟨r_0, hr_0_pos, hr_0_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf a β r_sf r_bg V_bg B_coarse ha hβ hrsf hrbg hrm_le hV_bg hr_cap
  set K := Fintype.card (NonTreeLink4D Nc Nf)
  set W_f := curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse
  have hcont : Continuous W_f :=
    continuous_curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse
  have hslice_norm : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ k : Fin K, ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ≤ Real.sqrt (m : ℝ) * r_sf :=
    fun {v} hv k ↦ by
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hvi : coordBlockSlice v k i ∈ Set.Icc (-r_sf) r_sf := hv _
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hvi) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2
  have hWf_eq : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      W_f v = -wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg v) +
        (β / 2) * a * (∑ ℓ : Link4D Nc,
          ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf v) ℓ‖ ^ 2) -
        ∑ k : Fin K, Real.log (haarExpJacobian
          (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k)))) := fun {v} hv ↦ by
    dsimp only [W_f]
    unfold curvedBlockFibreNegLogDensity
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hn : frobNorm (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice v k))).1 ≤
        1 / 10 := by
      rw [frobNorm_chartToLie]
      exact (hslice_norm hv k).trans (hrm_le.trans (by linarith only [hr_0_100]))
    rw [max_eq_right (inv_two_pow_le_haarExpJacobian hn)]
  refine ⟨hcont, fun x hx ↦ ?_, fun x y hx hy ↦ ?_⟩
  · rw [hWf_eq hx]
    have hexp_alg : -(-wilsonAction4D (matrixPlaq L) β
          (blockFibreGroupField L Nc Nf V_bg x) +
        (β / 2) * a * (∑ ℓ : Link4D Nc,
          ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2) -
        ∑ k : Fin K, Real.log (haarExpJacobian
          (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k))))) =
        wilsonAction4D (matrixPlaq L) β (blockFibreGroupField L Nc Nf V_bg x) +
          (-((β / 2) * a * ∑ ℓ : Link4D Nc,
            ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2)) +
          ∑ k : Fin K, Real.log (haarExpJacobian
            (chartToLie H hCl (WithLp.toLp 2 (coordBlockSlice x k)))) := by ring
    rw [hexp_alg, Real.exp_add, Real.exp_add, Real.exp_sum]
    unfold wilsonBoltzmann4D
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ Real.exp_log (haarExpJacobian_pos ?_)
    rw [frobNorm_chartToLie]
    exact (hslice_norm hx k).trans (hrm_le.trans (by linarith only [hr_0_100]))
  · let mid : Fin (K * m) → ℝ := fun i ↦ (x i + y i) / 2
    have hmid_in : ∀ i, mid i ∈ Set.Icc (-r_sf) r_sf := fun i ↦
      ⟨by dsimp only [mid]; linarith only [(hx i).1, (hy i).1],
       by dsimp only [mid]; linarith only [(hx i).2, (hy i).2]⟩
    change W_f mid ≤ (W_f x + W_f y) / 2 -
      (kappaBlockFibre L a β / 8) * ∑ i : Fin (K * m), (x i - y i) ^ 2
    rw [hWf_eq hmid_in, hWf_eq hx, hWf_eq hy]
    obtain ⟨he_add, he_smul, hf_add, hf_smul, hf_skew, hf_parseval, hnt_parseval⟩ :=
      blockFibreFields_props L Nc Nf
    -- 1. Haar-Jacobian midpoint strong convexity (`CWMP1a`)
    have hjac_sum : (∑ k : Fin K,
          (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice mid k)))))) -
        ((∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice x k)))))) +
          ∑ k : Fin K, (-Real.log (haarExpJacobian (chartToLie H hCl
            (WithLp.toLp 2 (coordBlockSlice y k)))))) / 2 ≤
        -(killingRatio L / 384) * ∑ i : Fin (K * m), (x i - y i) ^ 2 := by
      have hm_pos : 0 < m := by
        have h3 : 3 ≤ Module.finrank ℝ (lieTangent H hCl) := three_le_finrank_lieTangent L
        change 0 < Module.finrank ℝ (lieTangent H hCl); omega
      have hpar := (sum_coordBlockSlice_norm_sq K hm_pos (x - y)).symm
      change _ ≤ -(killingRatio L / 384) * ∑ idx : Fin (K * m), ((x - y) idx) ^ 2
      rw [hpar, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set xk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice x k)
      set yk : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (coordBlockSlice y k)
      have hmid_k : WithLp.toLp 2 (coordBlockSlice mid k) = (1 / 2 : ℝ) • (xk + yk) := by
        ext j; dsimp [mid, xk, yk, coordBlockSlice]; ring
      have hsub_k : WithLp.toLp 2 (coordBlockSlice (x - y) k) = xk - yk := by
        ext j; rfl
      rw [hmid_k, hsub_k]
      have hjk := hjac_conv xk yk
        ((hslice_norm hx k).trans (hrm_le.trans (min_le_left _ _)))
        ((hslice_norm hy k).trans (hrm_le.trans (min_le_left _ _)))
      linarith only [hjk]
    -- 2. Covariant soft-block stapled quadratic parallelogram identity (exact for all `B_coarse`)
    have hstap_mid : ((β / 2) * a * ∑ ℓ : Link4D Nc,
          ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf mid) ℓ‖ ^ 2) -
        (((β / 2) * a * ∑ ℓ : Link4D Nc,
            ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2) +
          ((β / 2) * a * ∑ ℓ : Link4D Nc,
            ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf y) ℓ‖ ^ 2)) / 2 =
        -(1 / 8 : ℝ) * β * a * ∑ ℓ : Link4D Nc,
          ‖linStapledAvg (blockFibreEuclField L Nc Nf (x - y)) ℓ‖ ^ 2 := by
      have hmid_vec : mid = (1 / 2 : ℝ) • (x + y) := by funext i; dsimp [mid]; ring
      have hpt : ∀ ℓ : Link4D Nc,
          ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf mid) ℓ‖ ^ 2 =
            (‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf x) ℓ‖ ^ 2 +
              ‖B_coarse ℓ - linStapledAvg (blockFibreEuclField L Nc Nf y) ℓ‖ ^ 2) / 2 -
            (1 / 4 : ℝ) * ‖linStapledAvg (blockFibreEuclField L Nc Nf (x - y)) ℓ‖ ^ 2 :=
        fun ℓ ↦ by
          have he1 : blockFibreEuclField L Nc Nf mid =
              (1 / 2 : ℝ) • (blockFibreEuclField L Nc Nf x +
                blockFibreEuclField L Nc Nf y) := by
            funext e; rw [hmid_vec, he_smul, he_add]; rfl
          have he2 : blockFibreEuclField L Nc Nf (x - y) =
              blockFibreEuclField L Nc Nf x + (-1 : ℝ) • blockFibreEuclField L Nc Nf y := by
            funext e
            have hxy : x - y = x + (-1 : ℝ) • y := by funext i; dsimp; ring
            rw [hxy, he_add, he_smul]; rfl
          let fx := blockFibreEuclField L Nc Nf x
          let fy := blockFibreEuclField L Nc Nf y
          rw [he1, (linStapledAvg_linear (fx + fy) 0 (1 / 2 : ℝ) ℓ).2,
            (linStapledAvg_linear fx fy 1 ℓ).1,
            eucl_midpoint_sub_norm_sq (B_coarse ℓ),
            he2, (linStapledAvg_linear fx ((-1 : ℝ) • fy) 1 ℓ).1,
            (linStapledAvg_linear fy 0 (-1 : ℝ) ℓ).2, neg_one_smul, ← sub_eq_add_neg]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    -- 3. Curved matrix-exponential Wilson action midpoint difference around unitary `V_bg`
    set r_sf_m : ℝ := 2 * Real.sqrt (m : ℝ) * r_sf
    set r_eff : ℝ := r_sf_m + r_bg
    have hr_sf_m_nn : 0 ≤ r_sf_m := by dsimp only [r_sf_m]; positivity
    have hr_eff_nn : 0 ≤ r_eff := add_nonneg hr_sf_m_nn hrbg
    have hr_eff_20 : r_eff ≤ 1 / 20 := hr_cap.trans (min_le_left _ _)
    have hr_sf_10 : r_sf_m ≤ 1 / 10 := by linarith only [hr_eff_20, hrbg]
    set Xf := blockFibreLieField L Nc Nf x
    set Yf := blockFibreLieField L Nc Nf y
    set Mf := blockFibreLieField L Nc Nf mid
    set Hf : Link4D Nf → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e
    have hMf_H_p : ∀ e, Xf e = Mf e + Hf e := fun e ↦ by
      dsimp only [Xf, Mf, Hf]
      have h1 : mid + (1 / 2 : ℝ) • (x - y) = x := by funext i; dsimp [mid]; ring
      rw [← hf_smul, ← hf_add, h1]
    have hMf_H_m : ∀ e, Yf e = Mf e - Hf e := fun e ↦ by
      dsimp only [Yf, Mf, Hf]
      have hsub_e : Mf e - (1 / 2 : ℝ) • blockFibreLieField L Nc Nf (x - y) e =
          blockFibreLieField L Nc Nf (mid + (-(1 / 2 : ℝ)) • (x - y)) e := by
        rw [hf_add, hf_smul, neg_smul]; abel
      rw [hsub_e]; congr 2; funext i; dsimp [mid]; ring
    have hMH_norm : ∀ e, frobNorm (Mf e) + frobNorm (Hf e) ≤ r_sf_m := fun e ↦ by
      unfold Mf Hf blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left he, dite_eq_left he]
        set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
        rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          frobNorm_chartToLie, frobNorm_chartToLie]
        have hm_n := hslice_norm hmid_in k
        have hsub_eq : WithLp.toLp 2 (coordBlockSlice (x - y) k) =
            WithLp.toLp 2 (coordBlockSlice x k) -
              WithLp.toLp 2 (coordBlockSlice y k) := by ext j; rfl
        rw [hsub_eq]
        have hd_n := (norm_sub_le _ _).trans
          (add_le_add (hslice_norm hx k) (hslice_norm hy k))
        dsimp only [r_sf_m]; linarith only [hm_n, hd_n]
      · simp [he, hr_sf_m_nn]
    set Up := blockFibreGroupField L Nc Nf V_bg x
    set Um := blockFibreGroupField L Nc Nf V_bg y
    set U0 := blockFibreGroupField L Nc Nf V_bg mid
    have hlink_val : ∀ (v : Fin (K * m) → ℝ) (e : Link4D Nf),
        (blockFibreGroupField L Nc Nf V_bg v e).1.1 =
          (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf v e) ∧
        (((blockFibreGroupField L Nc Nf V_bg v e)⁻¹).1.1) =
          NormedSpace.exp (-blockFibreLieField L Nc Nf v e) * ((V_bg e)⁻¹).1.1 :=
      fun v e ↦ by
        refine ⟨rfl, ?_⟩
        have hinv_g : (blockFibreGroupField L Nc Nf V_bg v e)⁻¹ =
            (expEucl H hCl (blockFibreEuclField L Nc Nf v e))⁻¹ * (V_bg e)⁻¹ := by
          unfold blockFibreGroupField; exact mul_inv_rev _ _
        rw [hinv_g, ← expEucl_neg H hCl]
        change NormedSpace.exp (chartToLie H hCl (-blockFibreEuclField L Nc Nf v e)).1 *
          ((V_bg e)⁻¹).1.1 = _
        rw [map_neg]; rfl
    have hV_inv_diff : ∀ e : Link4D Nf,
        frobNorm (((V_bg e)⁻¹).1.1 - 1) ≤ 2 * r_bg := fun e ↦ by
      have hmul : (((V_bg e)⁻¹).1.1 - 1) * (V_bg e).1.1 = 1 - (V_bg e).1.1 := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        have hg : (V_bg e)⁻¹ * V_bg e = 1 := inv_mul_cancel (V_bg e)
        have hm : ((V_bg e)⁻¹).1.1 * (V_bg e).1.1 = 1 := congrArg (fun u : H ↦ u.1.1) hg
        rw [hm]
      have hu : frobNorm (((V_bg e)⁻¹).1.1 - 1) = frobNorm ((V_bg e).1.1 - 1) := by
        rw [← frobNorm_unitary_mul_right _ (V_bg e).1, hmul, frobNorm_sub_rev]
      rw [hu]; exact hV_bg e
    have hslot_fwd : ∀ e : Link4D Nf,
        frobNorm ((U0 e).1.1 - 1) ≤ 2 * r_eff ∧
        frobNorm (Hf e) ≤ r_eff ∧
        frobNorm ((1 / 2 : ℝ) • ((Up e).1.1 - (Um e).1.1) - Hf e) ≤
          22 * r_eff * frobNorm (Hf e) ∧
        frobNorm ((1 / 2 : ℝ) • ((Up e).1.1 + (Um e).1.1) - (U0 e).1.1 -
            (1 / 2 : ℝ) • (Hf e ^ 2)) ≤ 94 * r_eff * frobNorm (Hf e) ^ 2 := fun e ↦ by
      rw [(hlink_val mid e).1, (hlink_val x e).1, (hlink_val y e).1]
      change frobNorm ((V_bg e).1.1 * NormedSpace.exp (Mf e) - 1) ≤ _ ∧ _ ∧
        frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Xf e) -
          (V_bg e).1.1 * NormedSpace.exp (Yf e)) - Hf e) ≤ _ ∧
        frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Xf e) +
          (V_bg e).1.1 * NormedSpace.exp (Yf e)) -
          (V_bg e).1.1 * NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2)) ≤ _
      rw [hMf_H_p e, hMf_H_m e]
      have hMH := hMH_norm e
      have hM_le : frobNorm (Mf e) ≤ r_sf_m := by linarith [frobNorm_nonneg (Hf e)]
      have hH_le : frobNorm (Hf e) ≤ r_sf_m := by linarith [frobNorm_nonneg (Mf e)]
      have he0 : frobNorm (NormedSpace.exp (Mf e) - 1) ≤ 2 * r_sf_m :=
        (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
      obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_sbfm hr_sf_10 hMH
      have hb0 : frobNorm ((V_bg e).1.1 * NormedSpace.exp (Mf e) - 1) ≤ 2 * r_eff := by
        have hid : (V_bg e).1.1 * NormedSpace.exp (Mf e) - 1 =
            ((V_bg e).1.1 - 1) + (V_bg e).1.1 * (NormedSpace.exp (Mf e) - 1) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hid]
        have ht := frobNorm_add_le ((V_bg e).1.1 - 1)
          ((V_bg e).1.1 * (NormedSpace.exp (Mf e) - 1))
        rw [frobNorm_unitary_mul_left (V_bg e).1] at ht
        dsimp only [r_eff]; linarith [hV_bg e]
      have hbd1 : frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) -
            (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) - Hf e) ≤
          22 * r_eff * frobNorm (Hf e) := by
        have hid : (1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) -
              (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) - Hf e =
            (V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) -
              NormedSpace.exp (Mf e - Hf e)) - Hf e) +
            ((V_bg e).1.1 - 1) * Hf e := by
          set E_diff := NormedSpace.exp (Mf e + Hf e) - NormedSpace.exp (Mf e - Hf e)
          rw [← Matrix.mul_sub, Matrix.mul_sub (V_bg e).1.1 ((1 / 2 : ℝ) • E_diff) (Hf e),
            Matrix.mul_smul (V_bg e).1.1 (1 / 2 : ℝ) E_diff,
            Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hid]
        have ht := frobNorm_add_le
          ((V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) -
            NormedSpace.exp (Mf e - Hf e)) - Hf e))
          (((V_bg e).1.1 - 1) * Hf e)
        rw [frobNorm_unitary_mul_left (V_bg e).1] at ht
        have hm2 := (frobNorm_mul_le ((V_bg e).1.1 - 1) (Hf e)).trans
          (mul_le_mul_of_nonneg_right (hV_bg e) (frobNorm_nonneg (Hf e)))
        have h20 : 0 ≤ 20 * r_bg * frobNorm (Hf e) :=
          mul_nonneg (by positivity) (frobNorm_nonneg (Hf e))
        dsimp only [r_eff]; linarith
      have hbd2 : frobNorm ((1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) +
            (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) -
            (V_bg e).1.1 * NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2)) ≤
          94 * r_eff * frobNorm (Hf e) ^ 2 := by
        have hid : (1 / 2 : ℝ) • ((V_bg e).1.1 * NormedSpace.exp (Mf e + Hf e) +
              (V_bg e).1.1 * NormedSpace.exp (Mf e - Hf e)) -
              (V_bg e).1.1 * NormedSpace.exp (Mf e) - (1 / 2 : ℝ) • (Hf e ^ 2) =
            (V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) +
              NormedSpace.exp (Mf e - Hf e)) - NormedSpace.exp (Mf e) -
              (1 / 2 : ℝ) • (Hf e ^ 2)) +
            ((V_bg e).1.1 - 1) * ((1 / 2 : ℝ) • (Hf e ^ 2)) := by
          set E_sum := NormedSpace.exp (Mf e + Hf e) + NormedSpace.exp (Mf e - Hf e)
          rw [← Matrix.mul_add, Matrix.mul_sub (V_bg e).1.1 _ ((1 / 2 : ℝ) • (Hf e ^ 2)),
            Matrix.mul_sub (V_bg e).1.1 ((1 / 2 : ℝ) • E_sum) (NormedSpace.exp (Mf e)),
            Matrix.mul_smul (V_bg e).1.1 (1 / 2 : ℝ) E_sum,
            Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hid]
        have ht := frobNorm_add_le
          ((V_bg e).1.1 * ((1 / 2 : ℝ) • (NormedSpace.exp (Mf e + Hf e) +
            NormedSpace.exp (Mf e - Hf e)) - NormedSpace.exp (Mf e) -
            (1 / 2 : ℝ) • (Hf e ^ 2)))
          (((V_bg e).1.1 - 1) * ((1 / 2 : ℝ) • (Hf e ^ 2)))
        rw [frobNorm_unitary_mul_left (V_bg e).1] at ht
        have hH2 : frobNorm ((1 / 2 : ℝ) • (Hf e ^ 2)) ≤ (1 / 2 : ℝ) * frobNorm (Hf e) ^ 2 := by
          rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            sq (Hf e), sq (frobNorm (Hf e))]
          exact mul_le_mul_of_nonneg_left (frobNorm_mul_le (Hf e) (Hf e)) (by norm_num)
        have hm2 : frobNorm (((V_bg e).1.1 - 1) * ((1 / 2 : ℝ) • (Hf e ^ 2))) ≤
            r_bg * frobNorm (Hf e) ^ 2 := by
          have h1 := (frobNorm_mul_le _ _).trans
            (mul_le_mul (hV_bg e) hH2 (frobNorm_nonneg _) (by positivity))
          linarith
        have h93 : 0 ≤ 93 * r_bg * frobNorm (Hf e) ^ 2 := by positivity
        dsimp only [r_eff]; linarith
      exact ⟨hb0, by dsimp [r_eff]; linarith, hbd1, hbd2⟩
    have hslot_inv : ∀ e : Link4D Nf,
        frobNorm (((U0 e)⁻¹).1.1 - 1) ≤ 2 * r_eff ∧
        frobNorm (-Hf e) ≤ r_eff ∧
        frobNorm ((1 / 2 : ℝ) • (((Up e)⁻¹).1.1 - ((Um e)⁻¹).1.1) - (-Hf e)) ≤
          22 * r_eff * frobNorm (-Hf e) ∧
        frobNorm ((1 / 2 : ℝ) • (((Up e)⁻¹).1.1 + ((Um e)⁻¹).1.1) - ((U0 e)⁻¹).1.1 -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤ 94 * r_eff * frobNorm (-Hf e) ^ 2 := fun e ↦ by
      rw [(hlink_val mid e).2, (hlink_val x e).2, (hlink_val y e).2]
      change frobNorm (NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 - 1) ≤ _ ∧ _ ∧
        frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (-Xf e) * ((V_bg e)⁻¹).1.1 -
          NormedSpace.exp (-Yf e) * ((V_bg e)⁻¹).1.1) - (-Hf e)) ≤ _ ∧
        frobNorm ((1 / 2 : ℝ) • (NormedSpace.exp (-Xf e) * ((V_bg e)⁻¹).1.1 +
          NormedSpace.exp (-Yf e) * ((V_bg e)⁻¹).1.1) -
          NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 -
          (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤ _
      have hnx : -Xf e = (-Mf e) + (-Hf e) := by rw [hMf_H_p e]; abel
      have hny : -Yf e = (-Mf e) - (-Hf e) := by rw [hMf_H_m e]; abel
      rw [hnx, hny]
      have hMH : frobNorm (-Mf e) + frobNorm (-Hf e) ≤ r_sf_m := by
        rw [frobNorm_neg, frobNorm_neg]; exact hMH_norm e
      have hM_le : frobNorm (-Mf e) ≤ r_sf_m := by linarith [frobNorm_nonneg (-Hf e)]
      have hH_le : frobNorm (-Hf e) ≤ r_sf_m := by linarith [frobNorm_nonneg (-Mf e)]
      have he0 : frobNorm (NormedSpace.exp (-Mf e) - 1) ≤ 2 * r_sf_m :=
        (frobNorm_exp_sub_one_le (by linarith)).trans (by linarith)
      obtain ⟨hd1, hd2⟩ := exp_midpoint_first_and_second_diff_le_sbfm hr_sf_10 hMH
      have hVi := hV_inv_diff e
      have hb0 : frobNorm (NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 - 1) ≤ 2 * r_eff := by
        have hid : NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 - 1 =
            (NormedSpace.exp (-Mf e) - 1) * ((V_bg e)⁻¹).1.1 + (((V_bg e)⁻¹).1.1 - 1) := by
          rw [Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hid]
        have ht := frobNorm_add_le ((NormedSpace.exp (-Mf e) - 1) * ((V_bg e)⁻¹).1.1)
          (((V_bg e)⁻¹).1.1 - 1)
        rw [frobNorm_unitary_mul_right _ ((V_bg e)⁻¹).1] at ht
        dsimp only [r_eff]; linarith
      have hbd1 : frobNorm ((1 / 2 : ℝ) •
            (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 -
              NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) - (-Hf e)) ≤
          22 * r_eff * frobNorm (-Hf e) := by
        have hid : (1 / 2 : ℝ) •
              (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 -
                NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) - (-Hf e) =
            ((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) -
              NormedSpace.exp ((-Mf e) - (-Hf e))) - (-Hf e)) * ((V_bg e)⁻¹).1.1 +
            (-Hf e) * (((V_bg e)⁻¹).1.1 - 1) := by
          set E_diff := NormedSpace.exp ((-Mf e) + (-Hf e)) - NormedSpace.exp ((-Mf e) - (-Hf e))
          rw [← Matrix.sub_mul, Matrix.sub_mul ((1 / 2 : ℝ) • E_diff) (-Hf e) ((V_bg e)⁻¹).1.1,
            Matrix.smul_mul (1 / 2 : ℝ) E_diff ((V_bg e)⁻¹).1.1,
            Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hid]
        have ht := frobNorm_add_le
          (((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) -
            NormedSpace.exp ((-Mf e) - (-Hf e))) - (-Hf e)) * ((V_bg e)⁻¹).1.1)
          ((-Hf e) * (((V_bg e)⁻¹).1.1 - 1))
        rw [frobNorm_unitary_mul_right _ ((V_bg e)⁻¹).1] at ht
        have hm2 := (frobNorm_mul_le (-Hf e) (((V_bg e)⁻¹).1.1 - 1)).trans
          (mul_le_mul_of_nonneg_left hVi (frobNorm_nonneg (-Hf e)))
        have h20 : 0 ≤ 20 * r_bg * frobNorm (-Hf e) :=
          mul_nonneg (by positivity) (frobNorm_nonneg (-Hf e))
        dsimp only [r_eff]; linarith
      have hbd2 : frobNorm ((1 / 2 : ℝ) •
            (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 +
              NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) -
            NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤
          94 * r_eff * frobNorm (-Hf e) ^ 2 := by
        have hid : (1 / 2 : ℝ) •
              (NormedSpace.exp ((-Mf e) + (-Hf e)) * ((V_bg e)⁻¹).1.1 +
                NormedSpace.exp ((-Mf e) - (-Hf e)) * ((V_bg e)⁻¹).1.1) -
              NormedSpace.exp (-Mf e) * ((V_bg e)⁻¹).1.1 -
              (1 / 2 : ℝ) • ((-Hf e) ^ 2) =
            ((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) +
              NormedSpace.exp ((-Mf e) - (-Hf e))) - NormedSpace.exp (-Mf e) -
              (1 / 2 : ℝ) • ((-Hf e) ^ 2)) * ((V_bg e)⁻¹).1.1 +
            ((1 / 2 : ℝ) • ((-Hf e) ^ 2)) * (((V_bg e)⁻¹).1.1 - 1) := by
          set E_sum := NormedSpace.exp ((-Mf e) + (-Hf e)) + NormedSpace.exp ((-Mf e) - (-Hf e))
          rw [← Matrix.add_mul,
            Matrix.sub_mul _ ((1 / 2 : ℝ) • ((-Hf e) ^ 2)) ((V_bg e)⁻¹).1.1,
            Matrix.sub_mul ((1 / 2 : ℝ) • E_sum) (NormedSpace.exp (-Mf e)) ((V_bg e)⁻¹).1.1,
            Matrix.smul_mul (1 / 2 : ℝ) E_sum ((V_bg e)⁻¹).1.1,
            Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hid]
        have ht := frobNorm_add_le
          (((1 / 2 : ℝ) • (NormedSpace.exp ((-Mf e) + (-Hf e)) +
            NormedSpace.exp ((-Mf e) - (-Hf e))) - NormedSpace.exp (-Mf e) -
            (1 / 2 : ℝ) • ((-Hf e) ^ 2)) * ((V_bg e)⁻¹).1.1)
          (((1 / 2 : ℝ) • ((-Hf e) ^ 2)) * (((V_bg e)⁻¹).1.1 - 1))
        rw [frobNorm_unitary_mul_right _ ((V_bg e)⁻¹).1] at ht
        have hH2 : frobNorm ((1 / 2 : ℝ) • ((-Hf e) ^ 2)) ≤
            (1 / 2 : ℝ) * frobNorm (-Hf e) ^ 2 := by
          rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            sq (-Hf e), sq (frobNorm (-Hf e))]
          exact mul_le_mul_of_nonneg_left (frobNorm_mul_le (-Hf e) (-Hf e)) (by norm_num)
        have hm2 : frobNorm (((1 / 2 : ℝ) • ((-Hf e) ^ 2)) * (((V_bg e)⁻¹).1.1 - 1)) ≤
            r_bg * frobNorm (-Hf e) ^ 2 := by
          have h1 := (frobNorm_mul_le _ _).trans
            (mul_le_mul hH2 hVi (frobNorm_nonneg _) (by positivity))
          linarith
        have h93 : 0 ≤ 93 * r_bg * frobNorm (-Hf e) ^ 2 := by positivity
        dsimp only [r_eff]; linarith
      exact ⟨hb0, by dsimp [r_eff]; linarith, hbd1, hbd2⟩
    have hHf_skew : ∀ e, (Hf e)ᴴ = -Hf e := fun e ↦ by
      dsimp only [Hf]
      rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hf_skew, smul_neg]
    have hnHf_skew : ∀ e, (-Hf e)ᴴ = -(-Hf e) := fun e ↦ by
      rw [Matrix.conjTranspose_neg, hHf_skew, neg_neg]
    have hplaq_pt : ∀ p : Plaquette4D Nf,
        (matrixPlaq L (plaquetteHolonomy4D Up p) +
            matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
          matrixPlaq L (plaquetteHolonomy4D U0 p) ≤
        -(1 / 8 : ℝ) * frobNorm (linPlaqCurl (blockFibreLieField L Nc Nf (x - y)) p) ^ 2 +
          3000 * (d : ℝ) * r_eff *
            (frobNorm (Hf (p.1, p.2.1.1)) ^ 2 +
              frobNorm (Hf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
              frobNorm (Hf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 +
              frobNorm (Hf (p.1, p.2.1.2)) ^ 2) := fun p ↦ by
      set e1 : Link4D Nf := (p.1, p.2.1.1)
      set e2 : Link4D Nf := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      set e3 : Link4D Nf := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      set e4 : Link4D Nf := (p.1, p.2.1.2)
      obtain ⟨b01, bk1, bd11, bd21⟩ := hslot_fwd e1
      obtain ⟨b02, bk2, bd12, bd22⟩ := hslot_fwd e2
      obtain ⟨b03, bk3, bd13, bd23⟩ := hslot_inv e3
      obtain ⟨b04, bk4, bd14, bd24⟩ := hslot_inv e4
      have h4 := four_factor_plaq_midpoint_re_trace_le_sbfm hr_eff_nn hr_eff_20
        (hHf_skew e1) (hHf_skew e2) (hnHf_skew e3) (hnHf_skew e4)
        b01 b02 b03 b04 bk1 bk2 bk3 bk4 bd11 bd12 bd13 bd14 bd21 bd22 bd23 bd24
      rw [frobNorm_neg, frobNorm_neg] at h4
      have hcurl_H : Hf e1 + Hf e2 + (-Hf e3) + (-Hf e4) =
          (1 / 2 : ℝ) • linPlaqCurl (blockFibreLieField L Nc Nf (x - y)) p := by
        unfold linPlaqCurl; dsimp only [e1, e2, e3, e4, Hf]
        simp only [smul_sub, smul_add]; abel
      have hcurl_sq : -(1 / 2 : ℝ) * frobNorm (Hf e1 + Hf e2 + (-Hf e3) + (-Hf e4)) ^ 2 =
          -(1 / 8 : ℝ) *
            frobNorm (linPlaqCurl (blockFibreLieField L Nc Nf (x - y)) p) ^ 2 := by
        rw [hcurl_H, frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rw [hcurl_sq] at h4
      exact h4
    have hcurl_isom : ∀ p : Plaquette4D Nf,
        frobNorm (linPlaqCurl (blockFibreLieField L Nc Nf (x - y)) p) =
          ‖linPlaqCurl (blockFibreEuclField L Nc Nf (x - y)) p‖ := fun p ↦ by
      unfold linPlaqCurl blockFibreLieField
      have hlin : (chartToLie H hCl (blockFibreEuclField L Nc Nf (x - y) (p.1, p.2.1.1))).1 +
            (chartToLie H hCl
              (blockFibreEuclField L Nc Nf (x - y) (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1 -
            (chartToLie H hCl
              (blockFibreEuclField L Nc Nf (x - y) (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1 -
            (chartToLie H hCl (blockFibreEuclField L Nc Nf (x - y) (p.1, p.2.1.2))).1 =
          (chartToLie H hCl
            (blockFibreEuclField L Nc Nf (x - y) (p.1, p.2.1.1) +
              blockFibreEuclField L Nc Nf (x - y) (shiftSite4D p.1 p.2.1.1, p.2.1.2) -
              blockFibreEuclField L Nc Nf (x - y) (shiftSite4D p.1 p.2.1.2, p.2.1.1) -
              blockFibreEuclField L Nc Nf (x - y) (p.1, p.2.1.2))).1 := by
        simp only [map_sub, map_add]; rfl
      rw [hlin, frobNorm_chartToLie]
    have hact_sum : (-wilsonAction4D (matrixPlaq L) β U0) -
          ((-wilsonAction4D (matrixPlaq L) β Up) +
            (-wilsonAction4D (matrixPlaq L) β Um)) / 2 ≤
        -(1 / 8 : ℝ) * β *
            (∑ p : Plaquette4D Nf,
              ‖linPlaqCurl (blockFibreEuclField L Nc Nf (x - y)) p‖ ^ 2) +
          18000 * (d : ℝ) * β * r_eff * ∑ i : Fin (K * m), (x i - y i) ^ 2 := by
      have hid_act : (-wilsonAction4D (matrixPlaq L) β U0) -
            ((-wilsonAction4D (matrixPlaq L) β Up) +
              (-wilsonAction4D (matrixPlaq L) β Um)) / 2 =
          β * ∑ p : Plaquette4D Nf,
            ((matrixPlaq L (plaquetteHolonomy4D Up p) +
                matrixPlaq L (plaquetteHolonomy4D Um p)) / 2 -
              matrixPlaq L (plaquetteHolonomy4D U0 p)) := by
        unfold wilsonAction4D
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]; ring
      rw [hid_act]
      have hsum_p := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hplaq_pt p
      simp_rw [hcurl_isom] at hsum_p
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_p
      have h24 := sum_plaq_four_links_le_twentyFour_torus (fun e ↦ frobNorm (Hf e) ^ 2)
        (fun _ ↦ sq_nonneg _)
      have hHf_sum : (∑ e : Link4D Nf, frobNorm (Hf e) ^ 2) =
          (1 / 4 : ℝ) * ∑ idx : Fin (K * m), ((x - y) idx) ^ 2 := by
        rw [← hf_parseval (x - y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [Hf]
        rw [frobNorm_smul_real_sbfm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rw [hHf_sum] at h24
      have hm24 := mul_le_mul_of_nonneg_left h24
        (by positivity : (0 : ℝ) ≤ 3000 * (d : ℝ) * r_eff)
      have hcomb_p := hsum_p.trans (add_le_add le_rfl hm24)
      have hm_β := mul_le_mul_of_nonneg_left hcomb_p hβ
      exact hm_β.trans_eq (by dsimp; ring)
    -- 4. Combine `SNTCT3c`, cross-term absorption, and `CWMP1a`
    have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
      lt_min (by norm_num) (div_pos ha (by norm_num))
    have hc1 : sharpNonTreeCoercivityConst a * 364 ≤ 1 := by
      have h : sharpNonTreeCoercivityConst a ≤ 1 / 364 := min_le_left _ _
      linarith only [h]
    have hc2 : sharpNonTreeCoercivityConst a * 64 ≤ a := by
      have h : sharpNonTreeCoercivityConst a ≤ a / 64 := min_le_right _ _
      linarith only [h]
    have hsharp : (∑ i : Fin (K * m), (x i - y i) ^ 2) ≤
        64 * (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (blockFibreEuclField L Nc Nf (x - y)) ℓ‖ ^ 2) +
          364 * (∑ p : Plaquette4D Nf,
            ‖linPlaqCurl (blockFibreEuclField L Nc Nf (x - y)) p‖ ^ 2) := by
      have hsub_sq : (∑ i : Fin (K * m), (x i - y i) ^ 2) =
          ∑ idx : Fin (K * m), (x - y) idx ^ 2 := rfl
      rw [hsub_sq, ← hnt_parseval (x - y)]
      exact sharpNonTree_plaq_stapled_sum_le hNf (nonTreeVecToEucl L Nc Nf (x - y))
    have hS_avg_nn : 0 ≤ ∑ ℓ : Link4D Nc,
        ‖linStapledAvg (blockFibreEuclField L Nc Nf (x - y)) ℓ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_curl_nn : 0 ≤ ∑ p : Plaquette4D Nf,
        ‖linPlaqCurl (blockFibreEuclField L Nc Nf (x - y)) p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcoerc_one : sharpNonTreeCoercivityConst a *
          (∑ i : Fin (K * m), (x i - y i) ^ 2) ≤
        (∑ p : Plaquette4D Nf,
            ‖linPlaqCurl (blockFibreEuclField L Nc Nf (x - y)) p‖ ^ 2) +
          a * (∑ ℓ : Link4D Nc,
            ‖linStapledAvg (blockFibreEuclField L Nc Nf (x - y)) ℓ‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hsharp hc_pos.le
      have hm1 := mul_le_mul_of_nonneg_right hc1 hS_curl_nn
      have hm2 := mul_le_mul_of_nonneg_right hc2 hS_avg_nn
      linarith only [hm, hm1, hm2]
    have hcoerc_β := mul_le_mul_of_nonneg_left hcoerc_one
      (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * β)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_two L.hrepDim)
    have hr_cross : 18000 * (d : ℝ) * r_eff ≤
        (1 / 16 : ℝ) * sharpNonTreeCoercivityConst a := by
      have h1 : r_eff ≤ sharpNonTreeCoercivityConst a / (288000 * (d : ℝ)) :=
        hr_cap.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18000 * (d : ℝ))
      have hcan : 18000 * (d : ℝ) *
            (sharpNonTreeCoercivityConst a / (288000 * (d : ℝ))) =
          (1 / 16 : ℝ) * sharpNonTreeCoercivityConst a := by
        calc 18000 * (d : ℝ) *
              (sharpNonTreeCoercivityConst a / (288000 * (d : ℝ)))
            = ((1 / 16 : ℝ) * sharpNonTreeCoercivityConst a) *
                ((d : ℝ) / (d : ℝ)) := by ring
          _ = (1 / 16 : ℝ) * sharpNonTreeCoercivityConst a := by
              rw [div_self hd_pos.ne', mul_one]
      rwa [hcan] at h2
    have hcross_β : 18000 * (d : ℝ) * β * r_eff * (∑ i : Fin (K * m), (x i - y i) ^ 2) ≤
        (1 / 16 : ℝ) * β * sharpNonTreeCoercivityConst a *
          (∑ i : Fin (K * m), (x i - y i) ^ 2) := by
      have hsum_nn : 0 ≤ ∑ i : Fin (K * m), (x i - y i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_cross hβ) hsum_nn
      linarith only [hm]
    simp only [Finset.sum_neg_distrib] at hjac_sum
    unfold kappaBlockFibre
    linarith only [hjac_sum, hstap_mid, hact_sum, hcoerc_β, hcross_β]

/-!
## Section 2 (`SBFM2`): Curved Plaquette-Dipole `‖W_p‖₂` Lipschitz & Zero-Premise Sub-Gaussian MGF
-/

/-- Curved single-block-step plaquette dipole observable
    `∑ p : Plaquette4D Nf, W_p p * φ p (plaquetteHolonomy4D (blockFibreGroupField ...) p)`. -/
def curvedBlockFibrePlaqDipole
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (x : Fin (Fintype.card (NonTreeLink4D Nc Nf) *
      lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) : ℝ :=
  ∑ p : Plaquette4D Nf,
    W_p p * φ p (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)

private lemma unitary_four_prod_frob_diff_le {d : ℕ}
    (u1 u2 u3 u4 v1 v2 v3 v4 : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((u1 * u2 * u3⁻¹ * u4⁻¹).1 - (v1 * v2 * v3⁻¹ * v4⁻¹).1) ≤
      frobNorm (u1.1 - v1.1) + frobNorm (u2.1 - v2.1) +
        frobNorm (u3.1 - v3.1) + frobNorm (u4.1 - v4.1) := by
  have hinv_eq : ∀ a b : Matrix.unitaryGroup (Fin d) ℂ,
      frobNorm ((a⁻¹).1 - (b⁻¹).1) = frobNorm (a.1 - b.1) := fun a b ↦ by
    have hid : a.1 * ((a⁻¹).1 - (b⁻¹).1) * b.1 = b.1 - a.1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have ha : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
      have hb : (b⁻¹).1 * b.1 = 1 := congrArg Subtype.val (inv_mul_cancel b)
      rw [ha, Matrix.one_mul, Matrix.mul_assoc, hb, Matrix.mul_one]
    rw [← frobNorm_unitary_mul_left a, ← frobNorm_unitary_mul_right _ b, hid, frobNorm_sub_rev]
  have h2 : ∀ a1 a2 b1 b2 : Matrix.unitaryGroup (Fin d) ℂ,
      frobNorm ((a1 * a2).1 - (b1 * b2).1) ≤
        frobNorm (a1.1 - b1.1) + frobNorm (a2.1 - b2.1) := fun a1 a2 b1 b2 ↦ by
    have hid : (a1 * a2).1 - (b1 * b2).1 =
        (a1.1 - b1.1) * a2.1 + b1.1 * (a2.1 - b2.1) := by
      change a1.1 * a2.1 - b1.1 * b2.1 = _
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hid]
    have ht := frobNorm_add_le ((a1.1 - b1.1) * a2.1) (b1.1 * (a2.1 - b2.1))
    rw [frobNorm_unitary_mul_right _ a2, frobNorm_unitary_mul_left b1] at ht
    exact ht
  have t1 := h2 (u1 * u2 * u3⁻¹) u4⁻¹ (v1 * v2 * v3⁻¹) v4⁻¹
  have t2 := h2 (u1 * u2) u3⁻¹ (v1 * v2) v3⁻¹
  have t3 := h2 u1 u2 v1 v2
  rw [hinv_eq u4 v4] at t1
  rw [hinv_eq u3 v3] at t2
  linarith

/-- **`SBFM2a` (`curvedBlockFibrePlaqDipole_lipschitz_l2`, `0` open hyps):**
    Whenever `√m * r_sf ≤ 1 / 44` and every `φ p` is `1`-Frobenius-Lipschitz on `carrierRange L`,
    `curvedBlockFibrePlaqDipole` is continuous and satisfies on `[-r_sf, r_sf]^D`:
    `|X(x) - X(y)| ≤ Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
      Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2)`. -/
theorem curvedBlockFibrePlaqDipole_lipschitz_l2
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L)
    (W_p : Plaquette4D Nf → ℝ)
    (φ : Plaquette4D Nf → carrierRange L → ℝ)
    (hφ_lip : ∀ (p : Plaquette4D Nf) (u v : carrierRange L),
      |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1))
    {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr44 : Real.sqrt
      (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L) : ℝ) * r_sf ≤ 1 / 44) :
    let m := lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)
    let K := Fintype.card (NonTreeLink4D Nc Nf)
    let X := curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ
    Continuous X ∧
    ∀ x y : Fin (K * m) → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |X x - X y| ≤
        Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
          Real.sqrt (∑ i : Fin (K * m), (x i - y i) ^ 2) := by
  intro m K X
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  have hφ_cont : ∀ p : Plaquette4D Nf, Continuous (φ p) := fun p ↦ by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hc : Continuous (fun v : H ↦ frobNorm (v.1.1 - u.1.1)) :=
      continuous_frobNorm.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
    have h0 : Tendsto (fun v : H ↦ frobNorm (v.1.1 - u.1.1)) (𝓝 u) (𝓝 0) := by
      simpa only [sub_self, frobNorm_zero] using hc.tendsto u
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun v ↦ by rw [Real.dist_eq]; exact hφ_lip p v u) h0
  have hslice_c : ∀ k : Fin K,
      Continuous (fun x : Fin (K * m) → ℝ ↦ WithLp.toLp 2 (coordBlockSlice x k)) :=
    fun k ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _)
  have hgrp_c : Continuous (blockFibreGroupField L Nc Nf V_bg) := by
    refine continuous_pi fun e ↦ ?_
    unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      exact continuous_const.mul ((continuous_expEucl H hCl).comp
        (hslice_c (nonTreeIndexEquiv Nc Nf ⟨e, he⟩)))
    · simp only [he, ↓reduceDIte]; exact continuous_const
  have hX_cont : Continuous X := by
    unfold X curvedBlockFibrePlaqDipole
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((hφ_cont p).comp ((continuous_plaquetteHolonomy4D H p).comp hgrp_c))
  refine ⟨hX_cont, fun x y hx hy ↦ ?_⟩
  obtain ⟨_, _, hf_add, hf_smul, _, hf_parseval, _⟩ := blockFibreFields_props L Nc Nf
  have hlie_44 : ∀ {v : Fin (K * m) → ℝ}, (∀ i, v i ∈ Set.Icc (-r_sf) r_sf) →
      ∀ e : Link4D Nf, frobNorm (blockFibreLieField L Nc Nf v e) ≤ 1 / 44 := fun {v} hv e ↦ by
    unfold blockFibreLieField blockFibreEuclField extendTreeZero nonTreeVecToEucl
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, frobNorm_chartToLie]
      set k := nonTreeIndexEquiv Nc Nf ⟨e, he⟩
      have hsq : ‖WithLp.toLp 2 (coordBlockSlice v k)‖ ^ 2 ≤
          (Real.sqrt (m : ℝ) * r_sf) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        calc ∑ i : Fin m, (coordBlockSlice v k i) ^ 2
            = ∑ i : Fin m, |coordBlockSlice v k i| ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ ∑ _i : Fin m, r_sf ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hvi : coordBlockSlice v k i ∈ Set.Icc (-r_sf) r_sf := hv _
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hvi) 2
          _ = (m : ℝ) * r_sf ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrsf)).2.trans hr44
    · simp [he]
  let Δe : Link4D Nf → ℝ := fun e ↦ frobNorm (blockFibreLieField L Nc Nf (x - y) e)
  have hlink_lip : ∀ e : Link4D Nf,
      frobNorm ((blockFibreGroupField L Nc Nf V_bg x e).1.1 -
        (blockFibreGroupField L Nc Nf V_bg y e).1.1) ≤ 2 * Δe e := fun e ↦ by
    change frobNorm ((V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf x e) -
      (V_bg e).1.1 * NormedSpace.exp (blockFibreLieField L Nc Nf y e)) ≤ _
    rw [← Matrix.mul_sub, frobNorm_unitary_mul_left (V_bg e).1]
    have hdiff_lie : blockFibreLieField L Nc Nf x e - blockFibreLieField L Nc Nf y e =
        blockFibreLieField L Nc Nf (x - y) e := by
      have hxy : x - y = x + (-1 : ℝ) • y := by funext i; dsimp; ring
      rw [hxy, hf_add, hf_smul, neg_one_smul, ← sub_eq_add_neg]
    dsimp only [Δe]
    rw [← hdiff_lie]
    exact frobNorm_exp_sub_exp_le_two_sbfm (hlie_44 hx e) (hlie_44 hy e)
  let Sp : Plaquette4D Nf → ℝ := fun p ↦
    2 * (Δe (p.1, p.2.1.1) + Δe (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      Δe (shiftSite4D p.1 p.2.1.2, p.2.1.1) + Δe (p.1, p.2.1.2))
  have hplaq_lip : ∀ p : Plaquette4D Nf,
      |φ p (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) -
        φ p (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg y) p)| ≤ Sp p := fun p ↦ by
    refine (hφ_lip p _ _).trans ?_
    unfold plaquetteHolonomy4D
    have h4 := unitary_four_prod_frob_diff_le
      (blockFibreGroupField L Nc Nf V_bg x (p.1, p.2.1.1)).1
      (blockFibreGroupField L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1
      (blockFibreGroupField L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1
      (blockFibreGroupField L Nc Nf V_bg x (p.1, p.2.1.2)).1
      (blockFibreGroupField L Nc Nf V_bg y (p.1, p.2.1.1)).1
      (blockFibreGroupField L Nc Nf V_bg y (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1
      (blockFibreGroupField L Nc Nf V_bg y (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1
      (blockFibreGroupField L Nc Nf V_bg y (p.1, p.2.1.2)).1
    have l1 := hlink_lip (p.1, p.2.1.1)
    have l2 := hlink_lip (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    have l3 := hlink_lip (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    have l4 := hlink_lip (p.1, p.2.1.2)
    change frobNorm
      (((blockFibreGroupField L Nc Nf V_bg x (p.1, p.2.1.1)).1 *
          (blockFibreGroupField L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 *
          ((blockFibreGroupField L Nc Nf V_bg x (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1)⁻¹ *
          ((blockFibreGroupField L Nc Nf V_bg x (p.1, p.2.1.2)).1)⁻¹).1 -
        ((blockFibreGroupField L Nc Nf V_bg y (p.1, p.2.1.1)).1 *
          (blockFibreGroupField L Nc Nf V_bg y (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 *
          ((blockFibreGroupField L Nc Nf V_bg y (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1)⁻¹ *
          ((blockFibreGroupField L Nc Nf V_bg y (p.1, p.2.1.2)).1)⁻¹).1) ≤ Sp p
    dsimp only [Sp]; linarith
  have hsum_abs : |X x - X y| ≤ ∑ p : Plaquette4D Nf, |W_p p| * Sp p := by
    unfold X curvedBlockFibrePlaqDipole
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hplaq_lip p) (abs_nonneg (W_p p))
  have hcs : (∑ p : Plaquette4D Nf, |W_p p| * Sp p) ^ 2 ≤
      (∑ p : Plaquette4D Nf, (W_p p) ^ 2) * (∑ p : Plaquette4D Nf, (Sp p) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Plaquette4D Nf))
      (fun p ↦ |W_p p|) Sp
    simpa only [sq_abs] using h
  have hSp_sum : (∑ p : Plaquette4D Nf, (Sp p) ^ 2) ≤
      384 * ∑ i : Fin (K * m), (x i - y i) ^ 2 := by
    have hpt : ∀ p : Plaquette4D Nf, (Sp p) ^ 2 ≤
        16 * (Δe (p.1, p.2.1.1) ^ 2 + Δe (shiftSite4D p.1 p.2.1.1, p.2.1.2) ^ 2 +
          Δe (shiftSite4D p.1 p.2.1.2, p.2.1.1) ^ 2 + Δe (p.1, p.2.1.2) ^ 2) := fun p ↦ by
      dsimp only [Sp]
      set a1 := Δe (p.1, p.2.1.1)
      set a2 := Δe (shiftSite4D p.1 p.2.1.1, p.2.1.2)
      set a3 := Δe (shiftSite4D p.1 p.2.1.2, p.2.1.1)
      set a4 := Δe (p.1, p.2.1.2)
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
        sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
    have hs1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt p
    rw [← Finset.mul_sum] at hs1
    have h24 := sum_plaq_four_links_le_twentyFour_torus (fun e ↦ Δe e ^ 2) (fun _ ↦ sq_nonneg _)
    have hpar : (∑ e : Link4D Nf, Δe e ^ 2) = ∑ i : Fin (K * m), (x i - y i) ^ 2 :=
      hf_parseval (x - y)
    rw [hpar] at h24
    linarith
  have hsq_tot : |X x - X y| ^ 2 ≤
      (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
        (∑ i : Fin (K * m), (x i - y i) ^ 2) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    have hW_nn : 0 ≤ ∑ p : Plaquette4D Nf, (W_p p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hSp_sum hW_nn
    linarith
  have hrhs_sq : (Real.sqrt (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
        Real.sqrt (∑ i : Fin (K * m), (x i - y i) ^ 2)) ^ 2 =
      (384 * ∑ p : Plaquette4D Nf, (W_p p) ^ 2) *
        (∑ i : Fin (K * m), (x i - y i) ^ 2) := by
    rw [mul_pow,
      Real.sq_sqrt (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← hrhs_sq] at hsq_tot
  exact le_of_sq_le_sq hsq_tot (by positivity)

/-- **`SBFM2b` (`curvedBlockFibre_plaqDipole_unconditional_subgaussian_mgf`,
    `0` open hyps — ZERO `hlsi` / MGF / Herbst Premise):**
    First unconditional single-block-step fibre line of the second hypothesis
    (`HANDOFF_TO_f0b73852.md` §11 lines 232–238): across **every** compact connected simple Lie
    group `(G, L)`, **every** doubled 4D torus `Nf = 2 * Nc`, **every** `0 < a`, **every**
    `0 ≤ β` (including degenerate `β = 0`), **every** small-field unitary background `V_bg`,
    **every** coarse field `B_coarse` (arbitrary size), **every** `1`-Frobenius-Lipschitz curved
    plaquette observable family `φ`, **every** plaquette weight `W_p : Plaquette4D Nf → ℝ`, and
    **every** `t : ℝ`, on `[-r_sf, r_sf]^D` (`0 < r_sf` independent of `β, Nc, Nf, B_coarse, W_p`):
    1. `boxProbExpect D (-r_sf) r_sf W_f (fun x ↦ exp(t * (X x - E_f X))) ≤
         exp((384 * (∑_p (W_p p) ^ 2) / kappaBlockFibre L a β) * t ^ 2)`;
    2. For `0 < β`, `boxProbExpect D (-r_sf) r_sf W_f (fun x ↦ exp(t * (X x - E_f X))) ≤
         exp(((1536 * (∑_p (W_p p) ^ 2) / (β * sharpNonTreeCoercivityConst a)) / 2) * t ^ 2)`. -/
theorem curvedBlockFibre_plaqDipole_unconditional_subgaussian_mgf
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ {a β r_sf r_bg : ℝ} (V_bg : Link4D Nf → carrierRange L)
          (B_coarse : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
          (W_p : Plaquette4D Nf → ℝ)
          (φ : Plaquette4D Nf → carrierRange L → ℝ),
          0 < a → 0 ≤ β → 0 < r_sf → 0 ≤ r_bg →
          Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
          (∀ e : Link4D Nf, frobNorm ((V_bg e).1.1 - 1) ≤ 2 * r_bg) →
          2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_bg ≤
            min (1 / 20) (sharpNonTreeCoercivityConst a / (288000 * (L.repDim : ℝ))) →
          (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
            |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
          (∀ t : ℝ,
            curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
              (fun x ↦ Real.exp (t * (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ x -
                curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
                  (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ)))) ≤
              Real.exp ((384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
                kappaBlockFibre L a β) * t ^ 2)) ∧
          (0 < β → ∀ t : ℝ,
            curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
              (fun x ↦ Real.exp (t * (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ x -
                curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
                  (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ)))) ≤
              Real.exp (((1536 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) /
                (β * sharpNonTreeCoercivityConst a)) / 2) * t ^ 2)) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  obtain ⟨r_0, hr_0_pos, hr_0_chart, hr_0_100, hmid_thm⟩ :=
    curvedBlockFibre_eq_boltzmann_haar_and_midpoint_strong_convex L
  refine ⟨r_0, hr_0_pos, hr_0_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf a β r_sf r_bg V_bg B_coarse W_p φ
    ha hβ hrsf_pos hrbg hrm_le hV_bg hr_cap hφ_lip
  set D := Fintype.card (NonTreeLink4D Nc Nf) * m
  set W_f := curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse
  set X := curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ
  set E_f := boxProbExpect D (-r_sf) r_sf W_f
  obtain ⟨hWf_cont, _, hWf_sc⟩ :=
    hmid_thm hNf V_bg B_coarse ha hβ hrsf_pos.le hrbg hrm_le hV_bg hr_cap
  have hr44 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 44 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  obtain ⟨hX_cont, hX_lip⟩ :=
    curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hrsf_pos.le hr44
  have hκ_pos : 0 < kappaBlockFibre L a β :=
    ((kappaBlockFibre_pos_and_zero_a_foil L).1 ha le_rfl hβ).1
  set S_W : ℝ := ∑ p : Plaquette4D Nf, (W_p p) ^ 2
  have hSW_nn : 0 ≤ S_W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set L_lip : ℝ := Real.sqrt (384 * S_W)
  have hL_sq : L_lip ^ 2 = 384 * S_W :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hSW_nn)
  have hlt : -r_sf < r_sf := by linarith
  have h1 : ∀ t : ℝ, E_f (fun x ↦ Real.exp (t * (X x - E_f X))) ≤
      Real.exp ((384 * S_W / kappaBlockFibre L a β) * t ^ 2) := fun t ↦ by
    have hm := (maurey_box_strong_midpoint_convex_subgaussian_mgf D hlt hκ_pos
      (Real.sqrt_nonneg _) hWf_cont hX_cont hWf_sc hX_lip t).2
    rw [hL_sq] at hm
    have heq : 384 * S_W * t ^ 2 / kappaBlockFibre L a β =
        (384 * S_W / kappaBlockFibre L a β) * t ^ 2 := by ring
    rwa [heq] at hm
  refine ⟨h1, fun hβ_pos t ↦ (h1 t).trans (Real.exp_le_exp.mpr ?_)⟩
  have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
    lt_min (by norm_num) (div_pos ha (by norm_num))
  have hκ_ge : (β / 2) * sharpNonTreeCoercivityConst a ≤ kappaBlockFibre L a β := by
    unfold kappaBlockFibre; linarith [killingRatio_pos L]
  have hden_pos : 0 < (β / 2) * sharpNonTreeCoercivityConst a :=
    mul_pos (half_pos hβ_pos) hc_pos
  have hdiv : 384 * S_W / kappaBlockFibre L a β ≤
      384 * S_W / ((β / 2) * sharpNonTreeCoercivityConst a) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hκ_ge
  have hrew : 384 * S_W / ((β / 2) * sharpNonTreeCoercivityConst a) * t ^ 2 =
      ((1536 * S_W / (β * sharpNonTreeCoercivityConst a)) / 2) * t ^ 2 := by
    have hden : (β / 2) * sharpNonTreeCoercivityConst a =
        (β * sharpNonTreeCoercivityConst a) / 2 := by ring
    rw [hden, div_div_eq_mul_div]
    ring
  rw [← hrew]
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)

/-!
## Section 3 (`SBFM3`): All-Radius Tent-Dipole `O(R⁻⁴)` Linear & Quadratic Hubbard–Stratonovich MGF
-/

section BoxHubbardStratonovich

private lemma cont_finCons_prod_sbfm (D : ℕ) :
    Continuous (fun p : ℝ × (Fin D → ℝ) ↦ @Fin.cons D (fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun p : ℝ × (Fin D → ℝ) ↦
    @Fin.cons D (fun _ ↦ ℝ) p.1 p.2 k) ?_ ?_ i
  · exact continuous_fst
  · intro j; exact (continuous_apply j).comp continuous_snd

private lemma cont_finCons_const_sbfm (D : ℕ) (c : ℝ) :
    Continuous (fun xs : Fin D → ℝ ↦ @Fin.cons D (fun _ ↦ ℝ) c xs) := by
  refine continuous_pi fun i ↦ ?_
  refine @Fin.cases D (fun k ↦ Continuous fun xs : Fin D → ℝ ↦
    @Fin.cons D (fun _ ↦ ℝ) c xs k) ?_ ?_ i
  · exact continuous_const
  · intro j; exact continuous_apply j

private lemma cont_param_intervalIntegral_sbfm
    (α : Type*) [TopologicalSpace α] (a b : ℝ) {F : α → ℝ → ℝ}
    (hF : Continuous (fun p : α × ℝ ↦ F p.1 p.2)) :
    Continuous (fun y : α ↦ ∫ x in a..b, F y x) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne a b with rfl | hne
  · filter_upwards with _
    simp only [intervalIntegral.integral_same, dist_self]; exact hε
  · have hlen : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    set δ_f : ℝ := ε / (2 * |b - a|)
    have hδ_f : 0 < δ_f := div_pos hε (mul_pos zero_lt_two hlen)
    have htube : ∀ x : ℝ, ∃ (U : Set α) (V : Set ℝ),
        U ∈ 𝓝 y₀ ∧ IsOpen V ∧ x ∈ V ∧
          ∀ y ∈ U, ∀ x' ∈ V, |F y x' - F y₀ x'| < δ_f := fun x ↦ by
      have hop : IsOpen {p : α × ℝ | |F p.1 p.2 - F y₀ x| < δ_f / 2} :=
        isOpen_lt (continuous_abs.comp (hF.sub continuous_const)) continuous_const
      have hmem0 : (y₀, x) ∈ {p : α × ℝ | |F p.1 p.2 - F y₀ x| < δ_f / 2} := by
        change |F y₀ x - F y₀ x| < δ_f / 2
        rw [sub_self, abs_zero]; exact half_pos hδ_f
      obtain ⟨U, hU_nhds, V₀, hV₀_nhds, hsub⟩ := mem_nhds_prod_iff.mp (hop.mem_nhds hmem0)
      obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hV₀_nhds
      refine ⟨U, V, hU_nhds, hV_open, hxV, fun y hy x' hx' ↦ ?_⟩
      have d1 : |F y x' - F y₀ x| < δ_f / 2 := @hsub (y, x') ⟨hy, hV_sub hx'⟩
      have d2 : |F y₀ x' - F y₀ x| < δ_f / 2 :=
        @hsub (y₀, x') ⟨mem_of_mem_nhds hU_nhds, hV_sub hx'⟩
      linarith [abs_sub_le (F y x') (F y₀ x) (F y₀ x'), abs_sub_comm (F y₀ x') (F y₀ x)]
    choose U V hU_nhds hV_open hxV hUV_b using htube
    obtain ⟨t_fin, _, hcov⟩ := isCompact_uIcc (a := a) (b := b) |>.elim_nhds_subcover V
      (fun x _ ↦ (hV_open x).mem_nhds (hxV x))
    have hU_inter : (⋂ x ∈ t_fin, U x) ∈ 𝓝 y₀ :=
      (biInter_finset_mem t_fin).mpr fun x _ ↦ hU_nhds x
    filter_upwards [hU_inter] with y hy
    have hpt : ∀ x' ∈ Set.uIoc a b, ‖F y x' - F y₀ x'‖ ≤ δ_f := fun x' hx' ↦ by
      obtain ⟨x_c, hxc, hx'_in⟩ := Set.mem_iUnion₂.mp (hcov (Set.uIoc_subset_uIcc hx'))
      rw [Real.norm_eq_abs]
      exact (hUV_b x_c y (Set.mem_iInter₂.mp hy x_c hxc) x' hx'_in).le
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (a := a) (b := b) (μ := volume)
      (f := fun x ↦ F y x) (g := fun x ↦ F y₀ x)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hn
    have hp : δ_f * |b - a| = ε / 2 := by dsimp only [δ_f]; field_simp [hlen.ne']
    linarith

private lemma cont_boxIterIntegral_param_sbfm (D : ℕ) :
    ∀ {α : Type*} [TopologicalSpace α] (a b : ℝ) {F : α → (Fin D → ℝ) → ℝ},
      Continuous (fun p : α × (Fin D → ℝ) ↦ F p.1 p.2) →
      Continuous (fun y : α ↦ boxIterIntegral D a b (F y)) := by
  induction D with
  | zero =>
    intro α _ _ _ _ hF
    exact hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : α ↦ (@Fin.elim0 ℝ)))
  | succ n ih =>
    intro α _ a b F hF
    dsimp only [boxIterIntegral]
    refine cont_param_intervalIntegral_sbfm α a b ?_
    refine ih (α := α × ℝ) a b (F := fun (p : α × ℝ) xs ↦ F p.1 (Fin.cons p.2 xs)) ?_
    exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((cont_finCons_prod_sbfm n).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

private lemma boxIterIntegral_const_sbfm (D : ℕ) (a b c : ℝ) :
    boxIterIntegral D a b (fun _ ↦ c) = c * (b - a) ^ D := by
  induction D with
  | zero => simp [boxIterIntegral]
  | succ n ih =>
    dsimp only [boxIterIntegral]
    simp_rw [ih]
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma boxIterIntegral_abs_le_sbfm {a b : ℝ} (hab : a ≤ b) :
    ∀ (D : ℕ) {f : (Fin D → ℝ) → ℝ} {M : ℝ},
      0 ≤ M → Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |f x| ≤ M) →
      |boxIterIntegral D a b f| ≤ M * (b - a) ^ D
  | 0, f, M, _, _, hle => by
      dsimp only [boxIterIntegral]; rw [pow_zero, mul_one]
      exact hle Fin.elim0 (fun i ↦ Fin.elim0 i)
  | n + 1, f, M, hM, hf, hle => by
      dsimp only [boxIterIntegral]
      let G : ℝ → ℝ := fun x₀ ↦ boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs))
      have hG_c : Continuous G :=
        cont_boxIterIntegral_param_sbfm n a b (hf.comp (cont_finCons_prod_sbfm n))
      have hpt : ∀ x₀ ∈ Set.uIoc a b, ‖G x₀‖ ≤ M * (b - a) ^ n := fun x₀ hx₀ ↦ by
        rw [Set.uIoc_of_le hab] at hx₀
        have hx₀_cc : x₀ ∈ Set.Icc a b := ⟨hx₀.1.le, hx₀.2⟩
        rw [Real.norm_eq_abs]
        exact boxIterIntegral_abs_le_sbfm hab n hM
          (hf.comp (cont_finCons_const_sbfm n x₀))
          (fun xs hxs ↦ hle (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀_cc hxs i))
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hn
      exact hn.trans_eq (by ring)

private lemma boxIterIntegral_pos_sbfm {a b : ℝ} (hlt : a < b) :
    ∀ (D : ℕ) {f : (Fin D → ℝ) → ℝ},
      Continuous f →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 < f x) →
      0 < boxIterIntegral D a b f
  | 0, _, _, hp => hp Fin.elim0 (fun i ↦ Fin.elim0 i)
  | n + 1, f, hf, hp => by
      dsimp only [boxIterIntegral]
      let G : ℝ → ℝ := fun x₀ ↦ boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs))
      have hG_c : Continuous G :=
        cont_boxIterIntegral_param_sbfm n a b (hf.comp (cont_finCons_prod_sbfm n))
      have hG_pos : ∀ x₀ ∈ Set.Icc a b, 0 < G x₀ := fun x₀ hx₀ ↦
        boxIterIntegral_pos_sbfm hlt n (hf.comp (cont_finCons_const_sbfm n x₀))
          (fun xs hxs ↦ hp (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i))
      obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hlt.le) hG_c.continuousOn
      have hm_pos : 0 < G xm := hG_pos xm hxm_mem
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hlt.le
        ((continuous_const : Continuous fun _ : ℝ ↦ G xm).intervalIntegrable (μ := volume) a b)
        (hG_c.intervalIntegrable (μ := volume) a b) (fun x₀ hx₀ ↦ hxm_min hx₀)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) hm_pos) hmono

private lemma boxIterIntegral_const_mul_sbfm
    (D : ℕ) (a b c : ℝ) {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral D a b (fun x ↦ c * f x) = c * boxIterIntegral D a b f := by
  induction D with
  | zero => rfl
  | succ n ih =>
    dsimp only [boxIterIntegral]
    have hpt : ∀ x₀ : ℝ,
        boxIterIntegral n a b (fun xs ↦ c * f (Fin.cons x₀ xs)) =
          c * boxIterIntegral n a b (fun xs ↦ f (Fin.cons x₀ xs)) :=
      fun x₀ ↦ ih (hf.comp (cont_finCons_const_sbfm n x₀))
    simp_rw [hpt]
    exact intervalIntegral.integral_const_mul c _

private lemma boxIterIntegral_swap_gaussian_sbfm {a b : ℝ} (hab : a ≤ b) :
    ∀ (D : ℕ) {F : (Fin D → ℝ) → ℝ → ℝ} {C : ℝ},
      0 ≤ C →
      Continuous (fun p : (Fin D → ℝ) × ℝ ↦ F p.1 p.2) →
      (∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ u : ℝ,
        |F x u| ≤ C * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) →
      boxIterIntegral D a b (fun x ↦ ∫ u : ℝ, F x u) =
        ∫ u : ℝ, boxIterIntegral D a b (fun x ↦ F x u)
  | 0, _, _, _, _, _ => rfl
  | n + 1, F, C, hC, hF_c, hF_bd => by
      dsimp only [boxIterIntegral]
      let G : ℝ → ℝ → ℝ := fun x₀ u ↦
        boxIterIntegral n a b (fun xs ↦ F (Fin.cons x₀ xs) u)
      have hG_c : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := by
        refine cont_boxIterIntegral_param_sbfm n a b
          (F := fun (p : ℝ × ℝ) xs ↦ F (Fin.cons p.1 xs) p.2) ?_
        exact hF_c.comp (((cont_finCons_prod_sbfm n).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))
      have hih : ∀ x₀ ∈ Set.uIcc a b,
          boxIterIntegral n a b (fun xs ↦ ∫ u : ℝ, F (Fin.cons x₀ xs) u) =
            ∫ u : ℝ, G x₀ u := fun x₀ hx₀ ↦ by
        rw [Set.uIcc_of_le hab] at hx₀
        refine boxIterIntegral_swap_gaussian_sbfm hab n hC ?_ (fun xs hxs u ↦
          hF_bd (Fin.cons x₀ xs) (fun i ↦ Fin.cases hx₀ hxs i) u)
        exact hF_c.comp (((cont_finCons_const_sbfm n x₀).comp continuous_fst).prodMk
          continuous_snd)
      rw [intervalIntegral.integral_congr hih,
        intervalIntegral.integral_of_le hab,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      let H_ind : ℝ → ℝ → ℝ := fun x₀ u ↦ (Set.Ioc a b).indicator (fun x ↦ G x u) x₀
      have hlhs_eq : (fun x₀ : ℝ ↦
            (Set.Ioc a b).indicator (fun x ↦ ∫ u : ℝ, G x u) x₀) =
          fun x₀ : ℝ ↦ ∫ u : ℝ, H_ind x₀ u := by
        funext x₀
        dsimp only [H_ind]
        by_cases hx₀ : x₀ ∈ Set.Ioc a b
        · simp only [Set.indicator_of_mem hx₀]
        · simp only [Set.indicator_of_notMem hx₀, MeasureTheory.integral_zero]
      have hrhs_eq : (fun u : ℝ ↦ ∫ x₀ in a..b, G x₀ u) =
          fun u : ℝ ↦ ∫ x₀ : ℝ, H_ind x₀ u := by
        funext u
        dsimp only [H_ind]
        rw [intervalIntegral.integral_of_le hab,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
      rw [hlhs_eq, hrhs_eq]
      have hIoc_fin : volume (Set.Ioc a b) ≠ ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      have hg1 : Integrable
          (fun x₀ : ℝ ↦ (Set.Ioc a b).indicator (fun _ ↦ C * (b - a) ^ n) x₀) volume :=
        (integrableOn_const hIoc_fin).integrable_indicator measurableSet_Ioc
      have hg2 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      have hjoint : Integrable (Function.uncurry H_ind) (volume.prod volume) := by
        have hH_meas : Measurable (Function.uncurry H_ind) := by
          have heq : Function.uncurry H_ind =
              (Set.Ioc a b ×ˢ (Set.univ : Set ℝ)).indicator (Function.uncurry G) := by
            funext p
            dsimp only [Function.uncurry, H_ind]
            by_cases hp : p.1 ∈ Set.Ioc a b
            · have hpm : p ∈ Set.Ioc a b ×ˢ (Set.univ : Set ℝ) := ⟨hp, trivial⟩
              rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpm]; rfl
            · have hpm : p ∉ Set.Ioc a b ×ˢ (Set.univ : Set ℝ) := fun h ↦ hp h.1
              rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpm]
          rw [heq]
          exact hG_c.measurable.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
        refine (hg1.mul_prod hg2).mono' hH_meas.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        dsimp only [Function.uncurry, H_ind]
        by_cases hp : p.1 ∈ Set.Ioc a b
        · simp only [Set.indicator_of_mem hp]
          have hx₀ : p.1 ∈ Set.Icc a b := ⟨hp.1.le, hp.2⟩
          rw [Real.norm_eq_abs]
          have hG_c_slice : Continuous fun xs : Fin n → ℝ ↦ F (Fin.cons p.1 xs) p.2 :=
            hF_c.comp ((cont_finCons_const_sbfm n p.1).prodMk continuous_const)
          have hb1 := boxIterIntegral_abs_le_sbfm hab n
            (mul_nonneg hC (Real.exp_pos _).le) hG_c_slice
            (fun xs hxs ↦ hF_bd (Fin.cons p.1 xs) (fun i ↦ Fin.cases hx₀ hxs i) p.2)
          exact hb1.trans_eq (by ring)
        · simp only [Set.indicator_of_notMem hp, norm_zero, zero_mul, le_rfl]
      exact MeasureTheory.integral_integral_swap hjoint

/-- 1D Hubbard–Stratonovich quadratic exponential moment bound on `boxProbExpect D a b W`:
    if `E_K[exp(t * Y)] ≤ exp((σ_sq / 2) * t ^ 2)` for all `t : ℝ` (`0 < σ_sq`), then
    `E_K[exp((4 * σ_sq)⁻¹ * Y ^ 2)] ≤ 2`. -/
theorem boxProbExpect_exp_sq_le_two_of_linear_subGaussian
    (D : ℕ) {a b σ_sq : ℝ} (hlt : a < b) (hσ : 0 < σ_sq)
    {W Y : (Fin D → ℝ) → ℝ} (hW_c : Continuous W) (hY_c : Continuous Y)
    (hlin : ∀ t : ℝ,
      boxProbExpect D a b W (fun x ↦ Real.exp (t * Y x)) ≤
        Real.exp ((σ_sq / 2) * t ^ 2)) :
    boxProbExpect D a b W (fun x ↦ Real.exp ((4 * σ_sq)⁻¹ * (Y x) ^ 2)) ≤ 2 := by
  let w0 : (Fin D → ℝ) → ℝ := fun x ↦ Real.exp (-W x)
  have hw0_c : Continuous w0 := Real.continuous_exp.comp hW_c.neg
  have hZ_pos : 0 < boxIterIntegral D a b w0 :=
    boxIterIntegral_pos_sbfm hlt D hw0_c (fun _ _ ↦ Real.exp_pos _)
  set γ : ℝ := (4 * σ_sq)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  set s2γ : ℝ := Real.sqrt (2 * γ)
  let K_box : Set (Fin D → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc a b
  have hK_comp : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K_box.Nonempty := ⟨fun _ ↦ a, fun _ _ ↦ ⟨le_rfl, hlt.le⟩⟩
  obtain ⟨xm, _, hxm_max⟩ := hK_comp.exists_isMaxOn hK_ne hw0_c.continuousOn
  obtain ⟨ym, _, hym_max⟩ := hK_comp.exists_isMaxOn hK_ne (hY_c.pow 2).continuousOn
  set Cw : ℝ := w0 xm
  set Cy : ℝ := (Y ym) ^ 2
  have hCw_nn : 0 ≤ Cw := (Real.exp_pos _).le
  have hCy_nn : 0 ≤ Cy := sq_nonneg _
  let F : (Fin D → ℝ) → ℝ → ℝ := fun x u ↦
    Real.exp (s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2) * w0 x
  have hF_c : Continuous (fun p : (Fin D → ℝ) × ℝ ↦ F p.1 p.2) :=
    (Real.continuous_exp.comp
      (((continuous_const.mul (hY_c.comp continuous_fst)).mul continuous_snd).sub
        (continuous_const.mul (continuous_snd.pow 2)))).mul (hw0_c.comp continuous_fst)
  have hF_bd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → ∀ u : ℝ,
      |F x u| ≤ (Cw * Real.exp (2 * γ * Cy)) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) :=
    fun x hx u ↦ by
      have hx_mem : x ∈ K_box := fun i _ ↦ hx i
      have hw_le : w0 x ≤ Cw := hxm_max hx_mem
      have hy_le : (Y x) ^ 2 ≤ Cy := hym_max hx_mem
      dsimp only [F]
      rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have hsq_id : s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2 =
          2 * γ * (Y x) ^ 2 - (1 / 4 : ℝ) * u ^ 2 -
            ((1 / 2 : ℝ) * u - s2γ * Y x) ^ 2 := by
        have hs2 : s2γ ^ 2 = 2 * γ := Real.sq_sqrt (by positivity)
        calc s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2
            = (s2γ ^ 2) * (Y x) ^ 2 - (1 / 4 : ℝ) * u ^ 2 -
                ((1 / 2 : ℝ) * u - s2γ * Y x) ^ 2 := by ring
          _ = 2 * γ * (Y x) ^ 2 - (1 / 4 : ℝ) * u ^ 2 -
                ((1 / 2 : ℝ) * u - s2γ * Y x) ^ 2 := by rw [hs2]
      have hexp_le : Real.exp (s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2) ≤
          Real.exp (2 * γ * Cy) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hyp := mul_le_mul_of_nonneg_left hy_le (mul_pos zero_lt_two hγ_pos).le
        have hsq_nn : 0 ≤ ((1 / 2 : ℝ) * u - s2γ * Y x) ^ 2 := sq_nonneg _
        linarith
      calc Real.exp (s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2) * w0 x
          ≤ (Real.exp (2 * γ * Cy) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) * Cw :=
            mul_le_mul hexp_le hw_le (Real.exp_pos _).le (by positivity)
        _ = (Cw * Real.exp (2 * γ * Cy)) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := by ring
  have hhs_pt : (fun x : Fin D → ℝ ↦ Real.exp (γ * (Y x) ^ 2) * w0 x) =
      fun x : Fin D → ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * ∫ u : ℝ, F x u := by
    funext x
    dsimp only [F]
    rw [integral_mul_const, ← mul_assoc]
    have hbsq : (1 / 2 : ℝ) * (s2γ * Y x) ^ 2 = γ * (Y x) ^ 2 := by
      dsimp only [s2γ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h1 := hubbard_stratonovich_one_dim (s2γ * Y x)
    have hrew : (fun u : ℝ ↦ Real.exp (s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2)) =
        fun u : ℝ ↦ Real.exp ((s2γ * Y x) * u - (1 / 2 : ℝ) * u ^ 2) := by
      funext u; ring_nf
    rw [hrew, h1, hbsq]
  have hcont_int : Continuous (fun x : Fin D → ℝ ↦ ∫ u : ℝ, F x u) := by
    have hpt : (fun x : Fin D → ℝ ↦ ∫ u : ℝ, F x u) =
        fun x : Fin D → ℝ ↦ Real.sqrt (2 * Real.pi) * (Real.exp (γ * (Y x) ^ 2) * w0 x) := by
      funext x
      have h := congrFun hhs_pt x
      have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpi.ne'] at h ⊢
      linarith
    rw [hpt]
    exact continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (hY_c.pow 2))).mul hw0_c)
  unfold boxProbExpect
  rw [div_le_iff₀ hZ_pos]
  change boxIterIntegral D a b (fun x ↦ Real.exp (γ * (Y x) ^ 2) * w0 x) ≤
    2 * boxIterIntegral D a b w0
  rw [hhs_pt, boxIterIntegral_const_mul_sbfm D a b _ hcont_int,
    boxIterIntegral_swap_gaussian_sbfm hlt.le D (mul_nonneg hCw_nn (Real.exp_pos _).le)
      hF_c hF_bd]
  have hinner_le : ∀ u : ℝ,
      boxIterIntegral D a b (fun x ↦ F x u) ≤
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) * boxIterIntegral D a b w0 := fun u ↦ by
    have hpt : (fun x : Fin D → ℝ ↦ F x u) =
        fun x : Fin D → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
          (Real.exp ((s2γ * u) * Y x) * w0 x) := by
      funext x; dsimp only [F]
      have he : Real.exp (s2γ * Y x * u - (1 / 2 : ℝ) * u ^ 2) =
          Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.exp ((s2γ * u) * Y x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he, mul_assoc]
    rw [hpt, boxIterIntegral_const_mul_sbfm D a b (Real.exp (-(1 / 2 : ℝ) * u ^ 2))
      (f := fun x ↦ Real.exp ((s2γ * u) * Y x) * w0 x)
      ((Real.continuous_exp.comp (continuous_const.mul hY_c)).mul hw0_c)]
    have hl_raw := hlin (s2γ * u)
    unfold boxProbExpect at hl_raw
    have hl_u := (div_le_iff₀ hZ_pos).mp hl_raw
    have hm := mul_le_mul_of_nonneg_left hl_u (Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)).le
    have hexp_can : Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
          (Real.exp ((σ_sq / 2) * (s2γ * u) ^ 2) * boxIterIntegral D a b w0) =
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) * boxIterIntegral D a b w0 := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1; congr 1
      have hs2 : s2γ ^ 2 = 2 * (4 * σ_sq)⁻¹ := Real.sq_sqrt (by positivity)
      rw [mul_pow, hs2]
      field_simp [hσ.ne']; ring
    rwa [hexp_can] at hm
  have hint_lhs : Integrable (fun u : ℝ ↦ boxIterIntegral D a b (fun x ↦ F x u)) volume := by
    have hcont_u : Continuous (fun u : ℝ ↦ boxIterIntegral D a b (fun x ↦ F x u)) :=
      cont_boxIterIntegral_param_sbfm D a b
        (hF_c.comp (continuous_snd.prodMk continuous_fst))
    have hg : Integrable
        (fun u : ℝ ↦ ((Cw * Real.exp (2 * γ * Cy)) * (b - a) ^ D) *
          Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    refine hg.mono' hcont_u.measurable.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    have hb1 := boxIterIntegral_abs_le_sbfm hlt.le D
      (mul_nonneg (mul_nonneg hCw_nn (Real.exp_pos _).le) (Real.exp_pos _).le)
      (hF_c.comp (continuous_id.prodMk continuous_const))
      (fun x hx ↦ hF_bd x hx u)
    exact hb1.trans_eq (by ring)
  have hint_rhs : Integrable
      (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2) * boxIterIntegral D a b w0) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_const _
  have hmono_int := integral_mono hint_lhs hint_rhs hinner_le
  have hgauss : ∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2) = 2 * Real.sqrt Real.pi := by
    rw [integral_gaussian (1 / 4 : ℝ)]
    have hdiv : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
    have h4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hdiv, h4]
  rw [integral_mul_const, hgauss] at hmono_int
  have hm_pi := mul_le_mul_of_nonneg_left hmono_int
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi))
  refine hm_pi.trans ?_
  rw [← mul_assoc]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hcoef : (1 / Real.sqrt (2 * Real.pi)) * (2 * Real.sqrt Real.pi) ≤ 2 := by
    rw [Real.sqrt_mul zero_le_two]
    have hcan : (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) * (2 * Real.sqrt Real.pi) =
        2 / Real.sqrt 2 := by
      field_simp [hpi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hcan, div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    nlinarith
  exact mul_le_mul_of_nonneg_right hcoef hZ_pos.le

end BoxHubbardStratonovich

/-- Torus-wrapped RMS tent plaquette profile on `Plaquette4D Nf` anchored at `z₀ : Fin 4 → ℤ`
    for any `W_tent : SiteZ4 → ℝ` (agrees with `|W_tent z|` whenever `2 * (2 * R + 1) < Nf μ`
    and satisfies `∑_p (W_p p)² = 6 * ∑_{z ∈ boxZ4 (2*R+1)} (W_tent z)²` for **all** `Nf, R`). -/
def torusRmsTentPlaqProfile (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    (z₀ : Fin 4 → ℤ) (R : ℕ) (W_tent : SiteZ4 → ℝ) (p : Plaquette4D Nf) : ℝ :=
  Real.sqrt (∑ z ∈ (boxZ4 (2 * R + 1)).filter
    (fun z ↦ idxSite Nf (fun μ ↦ z₀ μ + z μ) = p.1), (W_tent z) ^ 2)

/-- Exact fiberwise `ℓ²` identity for `torusRmsTentPlaqProfile` across every 4D torus `Nf` and
    every radius `R : ℕ` (zero `R < Nf` wrap restriction!). -/
theorem torusRmsTentPlaqProfile_sum_sq_eq
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    (z₀ : Fin 4 → ℤ) (R : ℕ) (W_tent : SiteZ4 → ℝ) :
    (∑ p : Plaquette4D Nf, (torusRmsTentPlaqProfile Nf z₀ R W_tent p) ^ 2) =
      6 * ∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2 := by
  have hc6 : Fintype.card PlaqPlane4D = 6 := by decide
  rw [Fintype.sum_prod_type]
  have hsite : ∀ y : Site4D Nf,
      (∑ _o : PlaqPlane4D, (torusRmsTentPlaqProfile Nf z₀ R W_tent (y, _o)) ^ 2) =
        6 * ∑ z ∈ (boxZ4 (2 * R + 1)).filter
          (fun z ↦ idxSite Nf (fun μ ↦ z₀ μ + z μ) = y), (W_tent z) ^ 2 := fun y ↦ by
    have hsq : ∀ o : PlaqPlane4D,
        (torusRmsTentPlaqProfile Nf z₀ R W_tent (y, o)) ^ 2 =
          ∑ z ∈ (boxZ4 (2 * R + 1)).filter
            (fun z ↦ idxSite Nf (fun μ ↦ z₀ μ + z μ) = y), (W_tent z) ^ 2 :=
      fun _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, hc6, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [hsite, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun z ↦ (W_tent z) ^ 2)

/-- **`SBFM3` (`curvedBlockFibre_tentProfile_allRadius_mgf_and_quad_le`, `0` open hyps):**
    Unconditional all-radius (`1 ≤ R`) single-block-step curved tent-dipole linear and quadratic
    sub-Gaussian MGF bounds across **all** compact connected simple Lie groups `(G, L)`, **all**
    doubled 4D tori `Nf = 2 * Nc`, and **all** `0 ≤ β_min ≤ β` (including degenerate `β_min = 0`):
    for any `W_tent : SiteZ4 → ℝ` with `|W_tent z| ≤ C_W / R^4` (`0 < C_W`) and any plaquette
    profile `W_p : Plaquette4D Nf → ℝ` satisfying
    `∑_p (W_p p)^2 ≤ 6 * ∑_{z ∈ boxZ4 (2*R+1)} (W_tent z)^2` (such as
    `torusRmsTentPlaqProfile Nf z₀ R W_tent`), with
    `c_dip = 11063808 * C_W ^ 2 / kappaBlockFibre L a β_min` (`0 < c_dip`, scaling as
    `O(C_W ^ 2 / (β_min * sharpNonTreeCoercivityConst a))` for `0 < β_min`):
    1. `E_f[exp(t * (X - E_f X))] ≤ exp(((c_dip * R⁻⁴) / 2) * t ^ 2)` for all `t : ℝ`;
    2. `E_f[exp((4 * (c_dip * R⁻⁴))⁻¹ * (X - E_f X) ^ 2)] ≤ 2`. -/
theorem curvedBlockFibre_tentProfile_allRadius_mgf_and_quad_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ {a β_min β r_sf r_bg C_W : ℝ} {R : ℕ}
          (V_bg : Link4D Nf → carrierRange L)
          (B_coarse : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
          (W_tent : SiteZ4 → ℝ)
          (W_p : Plaquette4D Nf → ℝ)
          (φ : Plaquette4D Nf → carrierRange L → ℝ),
          0 < a → 0 ≤ β_min → β_min ≤ β → 0 < r_sf → 0 ≤ r_bg →
          0 < C_W → 1 ≤ R →
          Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
          (∀ e : Link4D Nf, frobNorm ((V_bg e).1.1 - 1) ≤ 2 * r_bg) →
          2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_bg ≤
            min (1 / 20) (sharpNonTreeCoercivityConst a / (288000 * (L.repDim : ℝ))) →
          (∀ z ∈ boxZ4 (2 * R + 1), |W_tent z| ≤ C_W / (R : ℝ) ^ 4) →
          (∑ p : Plaquette4D Nf, (W_p p) ^ 2) ≤
            6 * (∑ z ∈ boxZ4 (2 * R + 1), (W_tent z) ^ 2) →
          (∀ (p : Plaquette4D Nf) (u v : carrierRange L),
            |φ p u - φ p v| ≤ frobNorm (u.1.1 - v.1.1)) →
          0 < 11063808 * C_W ^ 2 / kappaBlockFibre L a β_min ∧
          (∀ t : ℝ,
            curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
              (fun x ↦ Real.exp (t * (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ x -
                curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
                  (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ)))) ≤
              Real.exp ((((11063808 * C_W ^ 2 / kappaBlockFibre L a β_min) *
                ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2)) ∧
          curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
            (fun x ↦ Real.exp
              ((4 * ((11063808 * C_W ^ 2 / kappaBlockFibre L a β_min) *
                ((R : ℝ)⁻¹) ^ 4))⁻¹ *
                (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ x -
                  curvedBlockFibreExpect L Nc Nf a β r_sf V_bg B_coarse
                    (curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ)) ^ 2)) ≤ 2 := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  let m := lieDimSubgroup H hCl
  obtain ⟨r_0, hr_0_pos, hr_0_chart, hr_0_100, hmgf_thm⟩ :=
    curvedBlockFibre_plaqDipole_unconditional_subgaussian_mgf L
  refine ⟨r_0, hr_0_pos, hr_0_chart, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf a β_min β r_sf r_bg C_W R V_bg B_coarse W_tent W_p φ
    ha hβ_min hβ hrsf_pos hrbg hCW hR hrm_le hV_bg hr_cap hW_tent hW_dom hφ_lip
  set D := Fintype.card (NonTreeLink4D Nc Nf) * m
  set W_f := curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse
  set X := curvedBlockFibrePlaqDipole L Nc Nf V_bg W_p φ
  set E_f := boxProbExpect D (-r_sf) r_sf W_f
  set c_dip := 11063808 * C_W ^ 2 / kappaBlockFibre L a β_min
  obtain ⟨_, _, _, hκ_mono⟩ := (kappaBlockFibre_pos_and_zero_a_foil L).1 ha hβ_min hβ
  have hκ_min_pos : 0 < kappaBlockFibre L a β_min :=
    ((kappaBlockFibre_pos_and_zero_a_foil L).1 ha le_rfl hβ_min).1
  have hcdip_pos : 0 < c_dip := div_pos (by positivity) hκ_min_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hσ_pos : 0 < c_dip * ((R : ℝ)⁻¹) ^ 4 :=
    mul_pos hcdip_pos (pow_pos (inv_pos.mpr hR_pos) 4)
  have hl2 := (tentProfile_l2_le_inv_pow4 hR W_tent hW_tent).2
  have hWp_le : (∑ p : Plaquette4D Nf, (W_p p) ^ 2) ≤
      (14406 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4 := by
    have hm := mul_le_mul_of_nonneg_left hl2 (by norm_num : (0 : ℝ) ≤ 6)
    exact hW_dom.trans (hm.trans_eq (by ring))
  have hbase := (hmgf_thm hNf V_bg B_coarse W_p φ
    ha (hβ_min.trans hβ) hrsf_pos hrbg hrm_le hV_bg hr_cap hφ_lip).1
  have hlin : ∀ t : ℝ, E_f (fun x ↦ Real.exp (t * (X x - E_f X))) ≤
      Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := fun t ↦ by
    refine (hbase t).trans (Real.exp_le_exp.mpr ?_)
    have hSW_nn : 0 ≤ ∑ p : Plaquette4D Nf, (W_p p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hd1 : 384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) / kappaBlockFibre L a β ≤
        384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) / kappaBlockFibre L a β_min :=
      div_le_div_of_nonneg_left (by positivity) hκ_min_pos hκ_mono
    have hd2 : 384 * (∑ p : Plaquette4D Nf, (W_p p) ^ 2) / kappaBlockFibre L a β_min ≤
        (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWp_le (by norm_num : (0 : ℝ) ≤ 384)) hκ_min_pos.le
      refine hm.trans_eq ?_
      dsimp only [c_dip]
      ring
    exact mul_le_mul_of_nonneg_right (hd1.trans hd2) (sq_nonneg t)
  have hWf_c : Continuous W_f :=
    continuous_curvedBlockFibreNegLogDensity L Nc Nf a β V_bg B_coarse
  have hr44 : Real.sqrt (m : ℝ) * r_sf ≤ 1 / 44 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  have hX_c : Continuous X :=
    (curvedBlockFibrePlaqDipole_lipschitz_l2 L Nc Nf V_bg W_p φ hφ_lip hrsf_pos.le hr44).1
  have hY_c : Continuous (fun x ↦ X x - E_f X) := hX_c.sub continuous_const
  have hlt : -r_sf < r_sf := by linarith
  have hquad := boxProbExpect_exp_sq_le_two_of_linear_subGaussian D hlt hσ_pos hWf_c hY_c hlin
  exact ⟨hcdip_pos, hlin, hquad⟩

end

end Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
