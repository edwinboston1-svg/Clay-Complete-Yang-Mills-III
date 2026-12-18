/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonDeterminant
import Aperanton.SquareDeficitThirdOrderAndFrames4D
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# The frame of the Lie algebra of a faithful carrier, and the paramagnetic matrix of the whole
# field of every group with a faithful carrier

Namespace `Aperanton.FrameOfAFaithfulCarrierAndParamagneticWholeField4D`.

Root 1343 (`GeneralSimpleLieParaSplit4D`), root 1374
(`ParamagneticWholeFieldOfALieSubalgebraFrame4D`) and root 1388 (`WilsonDeterminant`) state the
paramagnetic matrix and the determinant of the curved Wilson Hessian for a frame
`F : LieSubalgebraFrame d m c_R` of a Lie subalgebra of skew-Hermitian matrices. This module
builds that frame for every `C : FaithfulGaugeCarrier G d`, with the constant `C.c_R` of the
carrier, and states those results at every field of elements of the group, with no hypothesis
on a frame. It also builds a frame of the traceless skew-Hermitian matrices in every dimension,
the hypothesis `ColorFrame` of root 1332.

## What it proves
* `real_smul_eq_complex_smul`: a real multiple of a complex matrix is the complex multiple by
  the same number.
* `sum_bracket_pair_eq_killingBilinear`: for a real subspace `V` of skew-Hermitian matrices
  closed under the commutator, a family `e` in `V` with `w = ∑ j, ⟨e j, w⟩ • e j` for every
  `w ∈ V`, `Y ∈ V` and any matrix `Z`:
  `∑ a b, ⟨[e a, e b], Y⟩ ⟨[e a, e b], Z⟩ = killingBilinear e Y Z`.
* `carrierBasis`, `carrierBasis_isFrobOrthonormal`, `carrierBasis_span`,
  `frobInner_carrierBasis`: a family of `Module.finrank ℝ C.lieAlg` elements of the Lie algebra
  of the carrier, orthonormal for `⟨A, B⟩ = Re Tr (Aᴴ B)`, with `w = ∑ j, ⟨e j, w⟩ • e j` for
  every `w` of the Lie algebra.
* `carrierBasis_bracket`, `carrierBasis_killing`: the commutator of two members is a real
  combination of the members, and
  `∑ a b, ⟨[e a, e b], e c⟩ ⟨[e a, e b], e f⟩` is `C.c_R` for `c = f` and `0` otherwise.
* `carrierFrame C : LieSubalgebraFrame d (Module.finrank ℝ C.lieAlg) C.c_R`, with
  `(carrierFrame C).T a = (carrierBasis C a).1`.
* `keepsSpan_carrierFrame`, `keepsSpan_carrierFrame_inv`: for every `g : G`, the unitary matrix
  `repToUnitaryHom C.rep g` and its inverse keep the span of the frame.
* `carrierField`, `plaquetteHolonomy4D_carrierField`: `carrierField C g e` is the unitary matrix
  of `g e`; its plaquette holonomy is the unitary matrix of the plaquette holonomy of `g`.
* `wilsonHessMatPara_sq_sum_carrier`: on a torus with every period at least `3`, for every field
  `g` of elements of the group, the sum of the squares of the entries of the paramagnetic matrix
  of the whole field is `3 C.c_R ∑ p, ‖projLie (S_p)‖²`, `S_p` the `unitarySinPart` of the
  matrix of the holonomy of the plaquette `p`.
* `wilsonHessMatPara_logDet_le_carrier`: for every symmetric matrix `B` such that the forms of
  `B` and of `B` plus the paramagnetic matrix lie between `c > 0` and `Λ` times the sum of the
  squares: half the rise of the logarithm of the determinant from `B` to `B` plus the
  paramagnetic matrix is at most half the trace of `B⁻¹` times the paramagnetic matrix, less
  `3 C.c_R / (4 Λ ^ 2)` times `∑ p, ‖projLie (S_p)‖²`.
* `carrierEnergy`, `energy_carrierField`, `off_floor_with_cos_carrier`,
  `determinant_with_cos_carrier`: with `carrierEnergy C g p = ‖projLie (S_p)‖²`, `W`, `Cm`, `P`
  the three channels of the curved Wilson Hessian at the field `g` in the frame of the carrier,
  and `K` a matrix whose entries between different directions vanish: the sum of the squares of
  the entries between different directions of `K + W + Cm + P` is at least
  `(3 C.c_R / 2) ∑ p, carrierEnergy C g p`; and if `K` is symmetric and the forms of `K` and of
  `M = K + (W + Cm + P)` lie between `a > 0` and `b` times the sum of the squares, then
  `det K > 0`, `det M > 0`, `Tr (K⁻¹ W) = 0`, `Tr (K⁻¹ Cm) ≤ 0` and
  `(3 C.c_R / (8 b ^ 2)) ∑ p, carrierEnergy C g p - (1 / 2) Tr (K⁻¹ P)
  ≤ (1 / 2) (log det K - log det M)`.
* `tracelessSkew`, `exists_colorFrame`, `exists_lieSubalgebraFrame_of_dim`: the traceless
  skew-Hermitian `n × n` matrices are a real subspace; for every `n` there are a number `k` and
  `k` matrices `X i` with `ColorFrame X` (skew-Hermitian, traceless, orthonormal, with every
  traceless matrix a complex combination of them); so for every `n` there is a frame of a Lie
  subalgebra of `n × n` matrices with the constant `2 n`.

## What it stands on
Root 1388 (the determinant of the curved Hessian for a field that keeps the span of a frame),
root 1374 (the paramagnetic matrix of the whole field), root 1343 (the frame of a Lie
subalgebra), root 1345 (`lieSubalgebraFrame_of_colorFrame`), root 1332 (`ColorFrame`), root 586
(`faithfulAdjointConj`: the conjugate of an element of the Lie algebra by the matrix of a group
element lies in the Lie algebra), and `SimpleLieKillingCasimir4D` (`frobInner_parseval`,
`killingBilinear`) with `SimpleLieMatrixReduction4D` (`exists_frobOrthonormal_basis`).
-/

set_option autoImplicit false

namespace Aperanton.FrameOfAFaithfulCarrierAndParamagneticWholeField4D

open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticBlocks
open Aperanton.ParamagneticWholeField
open Aperanton.GeneralSimpleLieParaSplit4D
open Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D
open Aperanton.WeitzenbockSplitAndHaarJacobian4D
open Aperanton.CurlChannelOfTheBoxAndBlockForm4D
open Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D
open Aperanton.WilsonCrossDirection
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

noncomputable section

/-! ## Section 1. The sum over the pairs of a family of the products of two brackets -/

/-- A real multiple of a complex matrix is the complex multiple by the same number. -/
theorem real_smul_eq_complex_smul {d : ℕ} (x : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    x • M = (x : ℂ) • M := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- **The sum over the pairs of the family is the Killing form of the family.** For a real
    subspace `V` of skew-Hermitian matrices closed under the commutator, a family `e` in `V`
    that reproduces every element of `V` from its inner products, `Y ∈ V` and any `Z`:
    `∑ a b, ⟨[e a, e b], Y⟩ ⟨[e a, e b], Z⟩ = ∑ a, ⟨[e a, Y], [e a, Z]⟩`. -/
theorem sum_bracket_pair_eq_killingBilinear {d k : ℕ}
    {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hV_skew : ∀ W ∈ V, Wᴴ = -W) (hV_brack : ∀ X ∈ V, ∀ Y ∈ V, X * Y - Y * X ∈ V)
    {e : Fin k → V} (hspan : ∀ w : V, w.1 = linComb e (fun j ↦ frobInner (e j).1 w.1))
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ V) (Z : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a : Fin k, ∑ b : Fin k,
        frobInner ((e a).1 * (e b).1 - (e b).1 * (e a).1) Y *
          frobInner ((e a).1 * (e b).1 - (e b).1 * (e a).1) Z =
      killingBilinear e Y Z := by
  unfold killingBilinear
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsk : ((e a).1)ᴴ = -(e a).1 := hV_skew _ (e a).2
  have hmem : (e a).1 * Y - Y * (e a).1 ∈ V := hV_brack _ (e a).2 _ hY
  rw [frobInner_parseval hspan hmem ((e a).1 * Z - Z * (e a).1)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 := frobInner_commutator_skew hsk (e b).1 Y
  have h2 := frobInner_commutator_skew hsk (e b).1 Z
  have e1 : frobInner ((e a).1 * (e b).1 - (e b).1 * (e a).1) Y =
      -frobInner (e b).1 ((e a).1 * Y - Y * (e a).1) := by linarith
  have e2 : frobInner ((e a).1 * (e b).1 - (e b).1 * (e a).1) Z =
      -frobInner (e b).1 ((e a).1 * Z - Z * (e a).1) := by linarith
  rw [e1, e2]
  ring

/-! ## Section 2. The basis and the frame of a faithful carrier -/

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- **A basis of the Lie algebra of the carrier**, orthonormal for `Re Tr (Aᴴ B)`. -/
def carrierBasis (C : FaithfulGaugeCarrier G d) :
    Fin (Module.finrank ℝ C.lieAlg) → C.lieAlg :=
  Classical.choose (exists_frobOrthonormal_basis C.lieAlg)

/-- The basis of the carrier is orthonormal. -/
theorem carrierBasis_isFrobOrthonormal (C : FaithfulGaugeCarrier G d) :
    IsFrobOrthonormal (carrierBasis C) :=
  (Classical.choose_spec (exists_frobOrthonormal_basis C.lieAlg)).1

/-- Every element of the Lie algebra is the combination of the basis with its inner products. -/
theorem carrierBasis_span (C : FaithfulGaugeCarrier G d) (w : C.lieAlg) :
    w.1 = linComb (carrierBasis C) (fun i ↦ frobInner (carrierBasis C i).1 w.1) :=
  (Classical.choose_spec (exists_frobOrthonormal_basis C.lieAlg)).2 w

/-- The inner products of the members of the basis. -/
theorem frobInner_carrierBasis (C : FaithfulGaugeCarrier G d)
    (a b : Fin (Module.finrank ℝ C.lieAlg)) :
    frobInner (carrierBasis C a).1 (carrierBasis C b).1 = if a = b then 1 else 0 := by
  obtain ⟨hn, ho⟩ := carrierBasis_isFrobOrthonormal C
  split_ifs with h
  · subst h
    rw [frobInner_self_eq_frobNorm_sq, hn a, one_pow]
  · exact ho a b h

/-- The commutator of two members of the basis is a real combination of the members. -/
theorem carrierBasis_bracket (C : FaithfulGaugeCarrier G d)
    (a b : Fin (Module.finrank ℝ C.lieAlg)) :
    ∃ coeff : Fin (Module.finrank ℝ C.lieAlg) → ℝ,
      (carrierBasis C a).1 * (carrierBasis C b).1 - (carrierBasis C b).1 * (carrierBasis C a).1 =
        ∑ c : Fin (Module.finrank ℝ C.lieAlg), (coeff c : ℂ) • (carrierBasis C c).1 := by
  have hmem : (carrierBasis C a).1 * (carrierBasis C b).1 -
      (carrierBasis C b).1 * (carrierBasis C a).1 ∈ C.lieAlg :=
    C.hLie_brack _ (carrierBasis C a).2 _ (carrierBasis C b).2
  refine ⟨fun c ↦ frobInner (carrierBasis C c).1
    ((carrierBasis C a).1 * (carrierBasis C b).1 -
      (carrierBasis C b).1 * (carrierBasis C a).1), ?_⟩
  have h := carrierBasis_span C ⟨_, hmem⟩
  refine h.trans ?_
  unfold linComb
  exact Finset.sum_congr rfl fun c _ ↦ real_smul_eq_complex_smul _ _

/-- **The constant of the carrier in its basis.** The sum over the pairs `a`, `b` of
    `⟨[e a, e b], e c⟩ ⟨[e a, e b], e f⟩` is `C.c_R` for `c = f` and `0` otherwise. -/
theorem carrierBasis_killing (C : FaithfulGaugeCarrier G d)
    (c f : Fin (Module.finrank ℝ C.lieAlg)) :
    ∑ a : Fin (Module.finrank ℝ C.lieAlg), ∑ b : Fin (Module.finrank ℝ C.lieAlg),
        frobInner ((carrierBasis C a).1 * (carrierBasis C b).1 -
            (carrierBasis C b).1 * (carrierBasis C a).1) (carrierBasis C c).1 *
          frobInner ((carrierBasis C a).1 * (carrierBasis C b).1 -
            (carrierBasis C b).1 * (carrierBasis C a).1) (carrierBasis C f).1 =
      if c = f then C.c_R else 0 := by
  have h := sum_bracket_pair_eq_killingBilinear C.hLie_skew C.hLie_brack (carrierBasis_span C)
    (carrierBasis C c).2 (carrierBasis C f).1
  rw [C.hKilling_prop (carrierBasis C) (carrierBasis_span C) _ (carrierBasis C c).2 _
    (carrierBasis C f).2, frobInner_carrierBasis] at h
  have h' : C.c_R * (if c = f then (1 : ℝ) else 0) = if c = f then C.c_R else 0 := by
    split_ifs <;> simp
  rw [h'] at h
  exact h

/-- **THE FRAME OF A FAITHFUL CARRIER.** The basis of the Lie algebra of the carrier is a frame
    of a Lie subalgebra of skew-Hermitian matrices, with the constant `C.c_R` of the carrier. -/
def carrierFrame (C : FaithfulGaugeCarrier G d) :
    LieSubalgebraFrame d (Module.finrank ℝ C.lieAlg) C.c_R where
  T := fun a ↦ (carrierBasis C a).1
  skew := fun a ↦ C.hLie_skew _ (carrierBasis C a).2
  orth := fun a b ↦ frobInner_carrierBasis C a b
  comm_closed := fun a b ↦ carrierBasis_bracket C a b
  killing_bilin := fun c f ↦ carrierBasis_killing C c f

/-- The generators of the frame are the members of the basis. -/
theorem carrierFrame_T (C : FaithfulGaugeCarrier G d) (a : Fin (Module.finrank ℝ C.lieAlg)) :
    (carrierFrame C).T a = (carrierBasis C a).1 := rfl

/-! ## Section 3. The matrices of the group keep the span of the frame -/

/-- **The matrix of every element of the group keeps the span of the frame.** -/
theorem keepsSpan_carrierFrame (C : FaithfulGaugeCarrier G d) (g : G) :
    KeepsSpan (carrierFrame C) (repToUnitaryHom C.rep g) := by
  intro i
  change ∃ v : Fin (Module.finrank ℝ C.lieAlg) → ℝ,
    C.rep.ρ g * (carrierBasis C i).1 * (C.rep.ρ g)ᴴ =
      ∑ a : Fin (Module.finrank ℝ C.lieAlg), (v a : ℂ) • (carrierBasis C a).1
  have hmem : C.rep.ρ g * (carrierBasis C i).1 * (C.rep.ρ g)ᴴ ∈ C.lieAlg :=
    (faithfulAdjointConj C g (carrierBasis C i)).2
  refine ⟨fun a ↦ frobInner (carrierBasis C a).1
    (C.rep.ρ g * (carrierBasis C i).1 * (C.rep.ρ g)ᴴ), ?_⟩
  have h := carrierBasis_span C ⟨_, hmem⟩
  refine h.trans ?_
  unfold linComb
  exact Finset.sum_congr rfl fun a _ ↦ real_smul_eq_complex_smul _ _

/-- The inverse of the matrix of an element of the group keeps the span of the frame. -/
theorem keepsSpan_carrierFrame_inv (C : FaithfulGaugeCarrier G d) (g : G) :
    KeepsSpan (carrierFrame C) (repToUnitaryHom C.rep g)⁻¹ := by
  have h := keepsSpan_carrierFrame C g⁻¹
  rwa [map_inv] at h

/-! ## Section 4. The paramagnetic matrix of the whole field of the group -/

variable {N : Fin 4 → ℕ}

/-- The field of the unitary matrices of a field of elements of the group. -/
def carrierField (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) :
    Link4D N → Matrix.unitaryGroup (Fin d) ℂ :=
  fun e ↦ repToUnitaryHom C.rep (g e)

/-- The plaquette holonomy of the field of matrices is the matrix of the plaquette holonomy. -/
theorem plaquetteHolonomy4D_carrierField (C : FaithfulGaugeCarrier G d) (g : Link4D N → G)
    (p : Plaquette4D N) :
    plaquetteHolonomy4D (carrierField C g) p =
      repToUnitaryHom C.rep (plaquetteHolonomy4D g p) := by
  unfold plaquetteHolonomy4D carrierField
  simp only [map_mul, map_inv]

/-- **The sum of the squares of the entries of the paramagnetic matrix, for every group with a
    faithful carrier.** On a torus with every period at least `3`, at every field `g` of elements
    of the group, it is `3 C.c_R` times the sum, over the plaquettes, of the square of the norm
    of the part along the Lie algebra of `unitarySinPart` of the matrix of the holonomy. -/
theorem wilsonHessMatPara_sq_sum_carrier [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) :
    ∑ i, ∑ j, (wilsonHessMatPara (carrierField C g) (carrierFrame C).T i j) ^ 2 =
      3 * C.c_R * ∑ p : Plaquette4D N,
        frobNormSqC (projLie (carrierFrame C)
          (unitarySinPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1)) := by
  have h := wilsonHessMatPara_sq_sum_of_keepsSpan hN (carrierFrame C) (carrierField C g)
    (fun e ↦ keepsSpan_carrierFrame C (g e)) (fun e ↦ keepsSpan_carrierFrame_inv C (g e))
  have hs : ∑ p : Plaquette4D N, frobNormSqC (projLie (carrierFrame C)
        (unitarySinPart (plaquetteHolonomy4D (carrierField C g) p).1)) =
      ∑ p : Plaquette4D N, frobNormSqC (projLie (carrierFrame C)
        (unitarySinPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_carrierField]
  rw [hs] at h
  exact h

/-- **The paramagnetic matrix under the determinant, for every group with a faithful carrier.**
    On a torus with every period at least `3`, at every field `g` of elements of the group, for
    a symmetric matrix `B` such that the forms of `B` and of `B` plus the paramagnetic matrix
    lie between `c > 0` and `Λ` times the sum of the squares: half the rise of the logarithm of
    the determinant, from `B` to `B` plus the paramagnetic matrix, is at most half the trace of
    `B⁻¹` times the paramagnetic matrix, less `3 C.c_R / (4 Λ ^ 2)` times the sum, over the
    plaquettes, of the square of the norm of the part along the Lie algebra of `unitarySinPart`
    of the matrix of the holonomy. -/
theorem wilsonHessMatPara_logDet_le_carrier [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (C : FaithfulGaugeCarrier G d) (g : Link4D N → G)
    {B : Matrix (Link4D N × Fin (Module.finrank ℝ C.lieAlg))
      (Link4D N × Fin (Module.finrank ℝ C.lieAlg)) ℝ} (hB : B.IsSymm)
    {c Λ : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : Link4D N × Fin (Module.finrank ℝ C.lieAlg) → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ dotProduct v (B.mulVec v))
    (hco₁ : ∀ v : Link4D N × Fin (Module.finrank ℝ C.lieAlg) → ℝ,
      c * (∑ i, (v i) ^ 2) ≤
        dotProduct v ((B + wilsonHessMatPara (carrierField C g) (carrierFrame C).T).mulVec v))
    (hle₀ : ∀ v : Link4D N × Fin (Module.finrank ℝ C.lieAlg) → ℝ,
      dotProduct v (B.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : Link4D N × Fin (Module.finrank ℝ C.lieAlg) → ℝ,
      dotProduct v ((B + wilsonHessMatPara (carrierField C g) (carrierFrame C).T).mulVec v) ≤
        Λ * ∑ i, (v i) ^ 2) :
    (1 / 2 : ℝ) * (Real.log (B + wilsonHessMatPara (carrierField C g) (carrierFrame C).T).det -
        Real.log B.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (B⁻¹ * wilsonHessMatPara (carrierField C g) (carrierFrame C).T) -
        3 * C.c_R / (4 * Λ ^ 2) * ∑ p : Plaquette4D N,
          frobNormSqC (projLie (carrierFrame C)
            (unitarySinPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1)) := by
  have h := wilsonHessMatPara_logDet_le_of_keepsSpan hN (carrierFrame C) (carrierField C g)
    (fun e ↦ keepsSpan_carrierFrame C (g e)) (fun e ↦ keepsSpan_carrierFrame_inv C (g e))
    hB hc hco₀ hco₁ hle₀ hle₁
  have hs : ∑ p : Plaquette4D N, frobNormSqC (projLie (carrierFrame C)
        (unitarySinPart (plaquetteHolonomy4D (carrierField C g) p).1)) =
      ∑ p : Plaquette4D N, frobNormSqC (projLie (carrierFrame C)
        (unitarySinPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_carrierField]
  rw [hs] at h
  exact h

/-! ## Section 5. The determinant of the whole curved Hessian of the group -/

/-- The energy of a plaquette at a field of elements of the group: the square of the norm of
    the part along the Lie algebra of `unitarySinPart` of the matrix of its holonomy. -/
def carrierEnergy (C : FaithfulGaugeCarrier G d) (g : Link4D N → G) (p : Plaquette4D N) : ℝ :=
  frobNormSqC (projLie (carrierFrame C)
    (unitarySinPart (repToUnitaryHom C.rep (plaquetteHolonomy4D g p)).1))

/-- The energy of root 1380 at the frame and the field of the carrier is `carrierEnergy`. -/
theorem energy_carrierField (C : FaithfulGaugeCarrier G d) (g : Link4D N → G)
    (p : Plaquette4D N) :
    energy (carrierFrame C) (carrierField C g) p = carrierEnergy C g p := by
  unfold energy carrierEnergy
  rw [plaquetteHolonomy4D_carrierField]

/-- **The entries between different directions, for every group with a faithful carrier.** On a
    torus with every period at least `3`, at every field `g` of elements of the group, for every
    matrix `K` whose entries between different directions vanish: the sum of the squares of the
    entries between different directions of `K` plus the three channels of the curved Hessian is
    at least `(3 C.c_R / 2)` times the sum of the energies of the plaquettes. -/
theorem off_floor_with_cos_carrier [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (C : FaithfulGaugeCarrier G d) (g : Link4D N → G)
    (K : Matrix (Ix N (Module.finrank ℝ C.lieAlg)) (Ix N (Module.finrank ℝ C.lieAlg)) ℝ)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0) :
    (3 * C.c_R / 2) * ∑ p : Plaquette4D N, carrierEnergy C g p ≤
      ∑ i, ∑ j, (sectorOff direction
        (K + wilsonHessMatWeitz (carrierField C g) (carrierFrame C).T +
          wilsonHessMatCos (carrierField C g) (carrierFrame C).T +
          wilsonHessMatPara (carrierField C g) (carrierFrame C).T) i j) ^ 2 := by
  have h := off_floor_with_cos hN (carrierFrame C) (carrierField C g)
    (fun e ↦ keepsSpan_carrierFrame C (g e)) (fun e ↦ keepsSpan_carrierFrame_inv C (g e)) K hK
  have hs : ∑ p : Plaquette4D N, energy (carrierFrame C) (carrierField C g) p =
      ∑ p : Plaquette4D N, carrierEnergy C g p :=
    Finset.sum_congr rfl fun p _ ↦ energy_carrierField C g p
  rw [hs] at h
  exact h

/-- **THE DETERMINANT OF THE CURVED HESSIAN, FOR EVERY GROUP WITH A FAITHFUL CARRIER.** On a
    torus with every period at least `3`, at every field `g` of elements of the group, let `W`,
    `Cm`, `P` be the three channels of the curved Wilson Hessian in the frame of the carrier and
    `K` a symmetric matrix whose entries between different directions vanish, with the forms of
    `K` and of `M = K + (W + Cm + P)` between `a > 0` and `b` times the sum of the squares. Then
    `det K > 0`, `det M > 0`, `Tr (K⁻¹ W) = 0`, `Tr (K⁻¹ Cm) ≤ 0`, and
    `(3 C.c_R / (8 b²)) ∑ p, carrierEnergy C g p - (1/2) Tr (K⁻¹ P)
      ≤ (1/2) (log det K - log det M)`. -/
theorem determinant_with_cos_carrier [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    (C : FaithfulGaugeCarrier G d) (g : Link4D N → G)
    (K : Matrix (Ix N (Module.finrank ℝ C.lieAlg)) (Ix N (Module.finrank ℝ C.lieAlg)) ℝ)
    (hKs : K.IsSymm) (hK : ∀ i j, direction i ≠ direction j → K i j = 0)
    {a b : ℝ} (ha : 0 < a)
    (h1 : ∀ v : Ix N (Module.finrank ℝ C.lieAlg) → ℝ,
      a * (∑ i, (v i) ^ 2) ≤ dotProduct v (K.mulVec v))
    (h2 : ∀ v : Ix N (Module.finrank ℝ C.lieAlg) → ℝ,
      dotProduct v (K.mulVec v) ≤ b * ∑ i, (v i) ^ 2)
    (h3 : ∀ v : Ix N (Module.finrank ℝ C.lieAlg) → ℝ,
      a * (∑ i, (v i) ^ 2) ≤ dotProduct v
        ((K + (wilsonHessMatWeitz (carrierField C g) (carrierFrame C).T +
          wilsonHessMatCos (carrierField C g) (carrierFrame C).T +
          wilsonHessMatPara (carrierField C g) (carrierFrame C).T)).mulVec v))
    (h4 : ∀ v : Ix N (Module.finrank ℝ C.lieAlg) → ℝ,
      dotProduct v
        ((K + (wilsonHessMatWeitz (carrierField C g) (carrierFrame C).T +
          wilsonHessMatCos (carrierField C g) (carrierFrame C).T +
          wilsonHessMatPara (carrierField C g) (carrierFrame C).T)).mulVec v) ≤
        b * ∑ i, (v i) ^ 2) :
    0 < K.det ∧
    0 < (K + (wilsonHessMatWeitz (carrierField C g) (carrierFrame C).T +
      wilsonHessMatCos (carrierField C g) (carrierFrame C).T +
      wilsonHessMatPara (carrierField C g) (carrierFrame C).T)).det ∧
    Matrix.trace (K⁻¹ * wilsonHessMatWeitz (carrierField C g) (carrierFrame C).T) = 0 ∧
    Matrix.trace (K⁻¹ * wilsonHessMatCos (carrierField C g) (carrierFrame C).T) ≤ 0 ∧
    3 * C.c_R / (8 * b ^ 2) * ∑ p : Plaquette4D N, carrierEnergy C g p -
        (1 / 2 : ℝ) *
          Matrix.trace (K⁻¹ * wilsonHessMatPara (carrierField C g) (carrierFrame C).T) ≤
      (1 / 2 : ℝ) * (Real.log K.det -
        Real.log (K + (wilsonHessMatWeitz (carrierField C g) (carrierFrame C).T +
          wilsonHessMatCos (carrierField C g) (carrierFrame C).T +
          wilsonHessMatPara (carrierField C g) (carrierFrame C).T)).det) := by
  have h := determinant_with_cos hN (carrierFrame C) (carrierField C g)
    (fun e ↦ keepsSpan_carrierFrame C (g e)) (fun e ↦ keepsSpan_carrierFrame_inv C (g e))
    K hKs hK ha h1 h2 h3 h4
  have hs : ∑ p : Plaquette4D N, energy (carrierFrame C) (carrierField C g) p =
      ∑ p : Plaquette4D N, carrierEnergy C g p :=
    Finset.sum_congr rfl fun p _ ↦ energy_carrierField C g p
  rw [hs] at h
  exact h

/-! ## Section 6. A frame of the traceless skew-Hermitian matrices in every dimension -/

/-- The real subspace of the traceless skew-Hermitian `n × n` matrices. -/
def tracelessSkew (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ = -X ∧ Matrix.trace X = 0}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hA, hB, neg_add]
    · rw [Matrix.trace_add, hA', hB', add_zero]
  zero_mem' := ⟨by rw [Matrix.conjTranspose_zero, neg_zero], Matrix.trace_zero _ _⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    refine ⟨?_, ?_⟩
    · rw [real_smul_eq_complex_smul, Matrix.conjTranspose_smul, hA, Complex.star_def,
        Complex.conj_ofReal, smul_neg]
    · rw [Matrix.trace_smul, hA', smul_zero]

/-- **A FRAME OF THE TRACELESS SKEW-HERMITIAN MATRICES EXISTS IN EVERY DIMENSION.** For every
    `n` there are a number `k` and `k` matrices `X i` that are skew-Hermitian, traceless,
    orthonormal for `Re Tr (Aᴴ B)`, and whose complex combinations are all the traceless
    `n × n` matrices (`ColorFrame X`). -/
theorem exists_colorFrame (n : ℕ) :
    ∃ (k : ℕ) (X : Fin k → Matrix (Fin n) (Fin n) ℂ), ColorFrame X := by
  obtain ⟨e, ⟨hn, ho⟩, hspan⟩ := exists_frobOrthonormal_basis (tracelessSkew n)
  refine ⟨Module.finrank ℝ (tracelessSkew n), fun i ↦ (e i).1,
    ⟨fun i ↦ (e i).2.1, fun i ↦ (e i).2.2, ?_, ?_⟩⟩
  · intro i j
    split_ifs with h
    · subst h
      rw [frobInner_self_eq_frobNorm_sq, hn i, one_pow]
    · exact ho i j h
  · intro Z hZ
    have hDm : Z - Zᴴ ∈ tracelessSkew n := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
      · rw [Matrix.trace_sub, Matrix.trace_conjTranspose, hZ, star_zero, sub_zero]
    have hWm : Complex.I • (Z + Zᴴ) ∈ tracelessSkew n := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul,
          add_comm]
      · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hZ, star_zero,
          add_zero, smul_zero]
    have hDc : Z - Zᴴ =
        ∑ i, ((frobInner (e i).1 (Z - Zᴴ) : ℝ) : ℂ) • (e i).1 := by
      refine (hspan ⟨_, hDm⟩).trans ?_
      unfold linComb
      exact Finset.sum_congr rfl fun i _ ↦ real_smul_eq_complex_smul _ _
    have hWc : Complex.I • (Z + Zᴴ) =
        ∑ i, ((frobInner (e i).1 (Complex.I • (Z + Zᴴ)) : ℝ) : ℂ) • (e i).1 := by
      refine (hspan ⟨_, hWm⟩).trans ?_
      unfold linComb
      exact Finset.sum_congr rfl fun i _ ↦ real_smul_eq_complex_smul _ _
    have hI : Complex.I / 2 * Complex.I = -(1 / 2 : ℂ) := by
      rw [div_mul_eq_mul_div, Complex.I_mul_I]
      ring
    have hsum : (Z - Zᴴ) + (Z + Zᴴ) = (2 : ℂ) • Z := by
      rw [two_smul]
      abel
    have hZ' : Z = (1 / 2 : ℂ) • (Z - Zᴴ) - (Complex.I / 2) • (Complex.I • (Z + Zᴴ)) := by
      rw [smul_smul, hI, neg_smul, sub_neg_eq_add, ← smul_add, hsum, smul_smul]
      norm_num
    refine ⟨fun i ↦ (1 / 2 : ℂ) * ((frobInner (e i).1 (Z - Zᴴ) : ℝ) : ℂ) -
      Complex.I / 2 * ((frobInner (e i).1 (Complex.I • (Z + Zᴴ)) : ℝ) : ℂ), ?_⟩
    have hstep : (1 / 2 : ℂ) • (Z - Zᴴ) - (Complex.I / 2) • (Complex.I • (Z + Zᴴ)) =
        ∑ i, ((1 / 2 : ℂ) * ((frobInner (e i).1 (Z - Zᴴ) : ℝ) : ℂ) -
          Complex.I / 2 * ((frobInner (e i).1 (Complex.I • (Z + Zᴴ)) : ℝ) : ℂ)) • (e i).1 := by
      conv_lhs => rw [hDc, hWc]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← sub_smul]
    exact hZ'.trans hstep

/-- **The count of root 1332 with a frame that exists.** For every `n` there are a number `k`
    and a frame `X` of the traceless skew-Hermitian `n × n` matrices that is a frame of a Lie
    subalgebra with the constant `2 n`. -/
theorem exists_lieSubalgebraFrame_of_dim (n : ℕ) :
    ∃ k : ℕ, Nonempty (LieSubalgebraFrame n k (2 * (n : ℝ))) := by
  obtain ⟨k, X, hX⟩ := exists_colorFrame n
  exact ⟨k, ⟨Aperanton.SquareDeficitThirdOrderAndFrames4D.lieSubalgebraFrame_of_colorFrame hX⟩⟩

end

end Aperanton.FrameOfAFaithfulCarrierAndParamagneticWholeField4D
