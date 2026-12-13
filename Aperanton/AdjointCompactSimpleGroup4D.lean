/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D

/-!
# Reusable `AdjointCompactGroup` Functor (`2 ≤ d ≤ 500`) & Exceptional Groups `G_2, F_4,
E_6^{ad}, E_7^{ad}`

Serves `DOCS/III-COMPACT-ADJOINT-EXCEPTIONAL-GROUPS-4D-PREREGISTRATION.md` (`AG1`–`AG5`) and
`DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md` (§2.3).

## Main Results (`0 sorry`, `0` custom axioms, `0 native_decide`)

1. **`AG1` (`AdjointCompactGroup`, `adjointIsCompactConnectedSimpleLieGroup`,
   `adjointFaithfulGaugeCarrier`, `simpleLieDim_adjoint_eq`, `killingRatio_adjoint_eq_one`,
   `haar_log_jacobian_twenty_fourth_and_su2_calibration`):**
   Packages any real Lie algebra `𝔤` of dimension `d` (`2 ≤ d ≤ 500`) equipped with an `ad`-skew
   basis `b : Module.Basis (Fin d) ℝ 𝔤`, `LieIdeal` dichotomy (`I = ⊥ ∨ I = ⊤`), and a non-abelian
   witness (`∃ x y, ⁅x, y⁆ ≠ 0`) into a compact connected centerless simple matrix Lie group
   `AdjointCompactGroup b ≤ U(d)` with `simpleLieDim = d`, `killingRatio = 1`, exact
   `-(1 / 24) * adjointCasimirSq` quadratic Haar log-Jacobian trace, and sharp
   `β ^ (8 * d) * exp(-(β * δ))` even-box plaquette large-field suppression.
2. **`AG2` (`G2CompactGroup`, `g2IsCompactConnectedSimpleLieGroup`, `g2FaithfulGaugeCarrier`,
   `g2_dim14_killingRatio_and_rate`):** `14`-dimensional simply connected centerless `G_2` (`π_1
   = 1`).
3. **`AG3` (`f4Subalgebra`, `F4CompactGroup`, `f4IsCompactConnectedSimpleLieGroup`,
   `f4FaithfulGaugeCarrier`, `f4_dim52_killingRatio_and_rate`):** `52`-dimensional simply
   connected
   centerless `F_4` (`π_1 = 1`, `36 + 16 = 52` inside `E8Compact`).
4. **`AG4` (`e6Subalgebra`, `E6AdjointCompactGroup`, `e6AdIsCompactConnectedSimpleLieGroup`,
   `e6AdFaithfulGaugeCarrier`, `e6Ad_dim78_killingRatio_and_rate`):** `78`-dimensional centerless
   adjoint `E_6^{ad} = E_6^{sc} / ℤ_3` (`|π_1| = 3`, `1 + 45 + 32 = 78` inside `E8Compact`).
5. **`AG5` (`e7Subalgebra`, `E7AdjointCompactGroup`, `e7AdIsCompactConnectedSimpleLieGroup`,
   `e7AdFaithfulGaugeCarrier`, `e7Ad_dim133_killingRatio_and_rate`,
   `abelian_lieAlgebra_refused`):**
   `133`-dimensional centerless adjoint `E_7^{ad} = E_7^{sc} / ℤ_2` (`|π_1| = 2`,
   `3 + 66 + 64 = 133` inside `E8Compact`, forming the nested chain
   `f4Subalgebra ≤ e6Subalgebra ≤ e7Subalgebra ≤ E8Compact` on `u < 1, 2, 4, 8`), plus two-sided
   abelian `ℝ^d` refusal.

## Attribution & Candor (Laws 29 & 51)
Classical compact simple Lie group constructions carry `W = 0`. Neither `(UNB)` nor the
four-dimensional continuum Yang–Mills mass gap is claimed proved here.

## What this file does not prove

* No statement of this file is about the topology of the four groups beyond compactness and
  connectedness. The words "simply connected" and the values of `π_1` in the list above are the
  LABELS `pi1Order` of the data handed to the functor `adjointIsCompactConnectedSimpleLieGroup`,
  which ties a datum `Q` to the group through `Q.centerOrder = 1` and through nothing else. No
  instance `SimplyConnectedSpace` is proved here for any group, and no fundamental group is
  computed.
* The names `G_2`, `F_4`, `E_6`, `E_7` name the constructions: a real Lie algebra of dimension
  `14` and three subalgebras of `E8Compact` of dimensions `52`, `78` and `133`. What is proved of
  each is its dimension, that its only ideals are `⊥` and `⊤`, that its adjoint group is compact
  and connected with trivial centre, `killingRatio = 1`, and the large-field bound. No statement
  identifies a construction with a group of the Killing–Cartan classification; no classification
  is in the library.
* The large-field bound is a bound of `wilsonProb4D` of one plaquette deficit, for `β ≥ 1` on an
  even box. It is not a cold box, and nothing here bounds a swap defect.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AdjointCompactSimpleGroup4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix Kronecker Nat
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D Aperanton.E8JacobiAndCompactKilling4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.VerticalCurvatureConstruct

noncomputable section
section AG1Section
set_option maxSynthPendingDepth 3
/-!
## Section 1 (`AG1`, Part 1): Generic Compact Simple Adjoint Algebra, Negative-Definite Killing
Form, & Inner Derivations
-/

section GenericAdjointLieAlgebra

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤)

/-- Real `d × d` adjoint matrix of `x : 𝔤` in basis `b`. -/
def genAdMatR (x : 𝔤) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix b b (LieAlgebra.ad ℝ 𝔤 x)

private lemma genAdMatR_mulVec (x y : 𝔤) :
    (genAdMatR b x).mulVec (b.equivFun y) = b.equivFun ⁅x, y⁆ := by
  have h := LinearMap.toMatrix_mulVec_repr b b (LieAlgebra.ad ℝ 𝔤 x) y
  exact h

private lemma genAdMatR_commutator (x y : 𝔤) :
    genAdMatR b ⁅x, y⁆ = genAdMatR b x * genAdMatR b y - genAdMatR b y * genAdMatR b x := by
  unfold genAdMatR
  have h : LieAlgebra.ad ℝ 𝔤 ⁅x, y⁆ =
      LieAlgebra.ad ℝ 𝔤 x ∘ₗ LieAlgebra.ad ℝ 𝔤 y -
        LieAlgebra.ad ℝ 𝔤 y ∘ₗ LieAlgebra.ad ℝ 𝔤 x := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LieAlgebra.ad_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    exact eq_sub_of_add_eq (leibniz_lie x y z).symm
  rw [h, map_sub, LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b]

private lemma genAdMatR_add (x y : 𝔤) : genAdMatR b (x + y) = genAdMatR b x + genAdMatR b y := by
  unfold genAdMatR; rw [map_add, map_add]

private lemma genAdMatR_sub (x y : 𝔤) : genAdMatR b (x - y) = genAdMatR b x - genAdMatR b y := by
  unfold genAdMatR; rw [map_sub, map_sub]

private lemma genAdMatR_smul (r : ℝ) (x : 𝔤) : genAdMatR b (r • x) = r • genAdMatR b x := by
  unfold genAdMatR; rw [map_smul, map_smul]

private lemma genKillingForm_eq_trace_adMatR (x y : 𝔤) :
    _root_.killingForm ℝ 𝔤 x y = (genAdMatR b x * genAdMatR b y).trace := by
  rw [_root_.killingForm_apply_apply]
  unfold genAdMatR
  rw [← LinearMap.toMatrix_comp b b b, LinearMap.trace_eq_matrix_trace ℝ b]

private lemma genKillingForm_symm (_b : Module.Basis (Fin d) ℝ 𝔤) (x y : 𝔤) :
    _root_.killingForm ℝ 𝔤 x y = _root_.killingForm ℝ 𝔤 y x := by
  rw [genKillingForm_eq_trace_adMatR _b x y, genKillingForm_eq_trace_adMatR _b y x,
    Matrix.trace_mul_comm]

private lemma genKillingForm_ad_invariant (_b : Module.Basis (Fin d) ℝ 𝔤) (x y z : 𝔤) :
    _root_.killingForm ℝ 𝔤 ⁅x, y⁆ z + _root_.killingForm ℝ 𝔤 y ⁅x, z⁆ = 0 := by
  rw [genKillingForm_eq_trace_adMatR _b ⁅x, y⁆ z, genKillingForm_eq_trace_adMatR _b y ⁅x, z⁆,
    genAdMatR_commutator, genAdMatR_commutator]
  have h1 : (genAdMatR _b x * genAdMatR _b y - genAdMatR _b y * genAdMatR _b x) * genAdMatR _b z =
      (genAdMatR _b x * genAdMatR _b y) * genAdMatR _b z -
        genAdMatR _b y * (genAdMatR _b x * genAdMatR _b z) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (genAdMatR _b y)]
  have h2 : genAdMatR _b y * (genAdMatR _b x * genAdMatR _b z - genAdMatR _b z * genAdMatR _b x) =
      genAdMatR _b y * (genAdMatR _b x * genAdMatR _b z) -
        (genAdMatR _b y * genAdMatR _b z) * genAdMatR _b x := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (genAdMatR _b y) (genAdMatR _b z)]
  rw [h1, h2, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc (genAdMatR _b x) (genAdMatR _b y) (genAdMatR _b z),
    Matrix.trace_mul_comm (genAdMatR _b x) (genAdMatR _b y * genAdMatR _b z)]
  ring

/-- Any Lie algebra of dimension `d ≥ 2` with no non-trivial proper ideals is non-abelian
    (if `⁅x, y⁆ = 0` identically, `ℝ ∙ b 0` would be a proper non-zero ideal). -/
private lemma nonabelian_of_two_le_and_simple
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (hd : 2 ≤ d)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤) :
    ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0 := by
  by_contra hall
  push Not at hall
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let W₀ : Submodule ℝ 𝔤 := Submodule.span ℝ {b i₀}
  let I₀ : LieIdeal ℝ 𝔤 :=
    { toSubmodule := W₀
      lie_mem := fun {x y} _ ↦ by rw [hall x y]; exact W₀.zero_mem }
  rcases hsimple I₀ with hbot | htop
  · have hmem : b i₀ ∈ I₀ := Submodule.subset_span (Set.mem_singleton (b i₀))
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact b.ne_zero i₀ hmem
  · have hmem : b i₁ ∈ W₀ := by
      have h1 : b i₁ ∈ I₀ := by rw [htop]; trivial
      exact h1
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have hrepr := congrFun (congrArg DFunLike.coe (congrArg b.repr hr)) i₁
    have hi₀₁ : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
    simp [Module.Basis.repr_self, hi₀₁] at hrepr

/-- Injectivity of `genAdMatR b` from `LieIdeal` dichotomy + non-abelianness. -/
private lemma genAdMatR_injective
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    Function.Injective (genAdMatR b) := by
  let Z_id : LieIdeal ℝ 𝔤 :=
    { carrier := {x : 𝔤 | ∀ y : 𝔤, ⁅x, y⁆ = 0}
      zero_mem' := fun y ↦ zero_lie y
      add_mem' := fun {u v} hu hv y ↦ by rw [add_lie, hu y, hv y, add_zero]
      smul_mem' := fun r {u} hu y ↦ by rw [smul_lie, hu y, smul_zero]
      lie_mem := fun {z u} hu y ↦ by
        have h := leibniz_lie z u y
        rw [hu y, lie_zero, hu ⁅z, y⁆, add_zero] at h
        exact h.symm }
  have hZ_ne_top : Z_id ≠ ⊤ := by
    intro htop
    rcases hnonab with ⟨x₀, y₀, hne⟩
    have hx₀ : x₀ ∈ Z_id := by rw [htop]; trivial
    change ∀ y : 𝔤, ⁅x₀, y⁆ = 0 at hx₀
    exact hne (hx₀ y₀)
  have hZ_bot : Z_id = ⊥ := (hsimple Z_id).resolve_right hZ_ne_top
  intro x y hxy
  have hmem : x - y ∈ Z_id := by
    change ∀ z : 𝔤, ⁅x - y, z⁆ = 0
    intro z
    apply b.equivFun.injective
    rw [map_zero, ← genAdMatR_mulVec b, genAdMatR_sub, hxy, sub_self, Matrix.zero_mulVec]
  rw [hZ_bot, LieSubmodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Strict negative-definiteness of `_root_.killingForm ℝ 𝔤` when `genAdMatR b` is
    skew-symmetric. -/
private lemma genKillingForm_neg_of_ne_zero
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    {x : 𝔤} (hx : x ≠ 0) :
    _root_.killingForm ℝ 𝔤 x x < 0 := by
  have htr : _root_.killingForm ℝ 𝔤 x x =
      - ∑ i : Fin d, ∑ j : Fin d, (genAdMatR b x i j) ^ 2 := by
    rw [genKillingForm_eq_trace_adMatR b x x, Matrix.trace]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : genAdMatR b x j i = -genAdMatR b x i j := by
      have h := congrFun (congrFun (had_skew x) i) j
      simpa using h
    rw [hji]; ring
  rw [htr]
  have hinj := genAdMatR_injective b hsimple hnonab
  have hmat_ne : genAdMatR b x ≠ 0 :=
      fun h0 ↦ hx (hinj (by rw [h0, genAdMatR, map_zero, map_zero]))
  have hex_ij : ∃ i j : Fin d, genAdMatR b x i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hmat_ne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij_ne⟩ := hex_ij
  have hpos_ij : 0 < (genAdMatR b x i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij_ne
  have hle_sum : (genAdMatR b x i₀ j₀) ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d, (genAdMatR b x i j) ^ 2 := by
    have h1 : (genAdMatR b x i₀ j₀) ^ 2 ≤ ∑ j : Fin d, (genAdMatR b x i₀ j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ (genAdMatR b x i₀ j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have h2 : (∑ j : Fin d, (genAdMatR b x i₀ j) ^ 2) ≤
        ∑ i : Fin d, ∑ j : Fin d, (genAdMatR b x i j) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d ↦ ∑ j : Fin d, (genAdMatR b x i j) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    exact h1.trans h2
  linarith

/-- Rayleigh–Schur Killing proportionality: `_root_.killingForm ℝ 𝔤 x y = -κ * dotProduct
    (b.equivFun x) (b.equivFun y)`
    for a unique constant `κ > 0`. -/
private lemma exists_killing_scalar_of_simple
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ x y : 𝔤, _root_.killingForm ℝ 𝔤 x y = -κ * dotProduct (b.equivFun x) (b.equivFun y) := by
  have : NeZero d := ⟨by omega⟩
  let K : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ -_root_.killingForm ℝ 𝔤 (b i) (b j)
  have hK_symm : Kᵀ = K := by
    ext i j; simp [K, genKillingForm_symm b (b j) (b i)]
  have hK_bilin : ∀ x y : 𝔤,
      dotProduct (b.equivFun x) (K.mulVec (b.equivFun y)) = -_root_.killingForm ℝ 𝔤 x y := by
    intro x y
    have hB_left : ∀ (c : Fin d → ℝ) (w : 𝔤),
        _root_.killingForm ℝ 𝔤 (∑ i : Fin d, c i • b i) w =
          ∑ i : Fin d, c i * _root_.killingForm ℝ 𝔤 (b i) w := fun c w ↦ by
      let fw : 𝔤 →ₗ[ℝ] ℝ := (_root_.killingForm ℝ 𝔤).flip w
      change fw (∑ i : Fin d, c i • b i) = ∑ i : Fin d, c i * fw (b i)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
    have hB_right : ∀ (z : 𝔤) (c : Fin d → ℝ),
        _root_.killingForm ℝ 𝔤 z (∑ j : Fin d, c j • b j) =
          ∑ j : Fin d, c j * _root_.killingForm ℝ 𝔤 z (b j) := fun z c ↦ by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
    have hxy : _root_.killingForm ℝ 𝔤 x y =
        ∑ i : Fin d, b.equivFun x i *
          ∑ j : Fin d, b.equivFun y j * _root_.killingForm ℝ 𝔤 (b i) (b j) := by
      have hx_eq : x = ∑ i : Fin d, b.equivFun x i • b i := (b.sum_repr x).symm
      have hy_eq : y = ∑ j : Fin d, b.equivFun y j • b j := (b.sum_repr y).symm
      calc _root_.killingForm ℝ 𝔤 x y
          = _root_.killingForm ℝ 𝔤 (∑ i : Fin d, b.equivFun x i • b i) y := by rw [← hx_eq]
        _ = ∑ i : Fin d, b.equivFun x i * _root_.killingForm ℝ 𝔤 (b i) y := hB_left _ y
        _ = ∑ i : Fin d, b.equivFun x i *
              _root_.killingForm ℝ 𝔤 (b i) (∑ j : Fin d, b.equivFun y j • b j) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [← hy_eq]
        _ = ∑ i : Fin d, b.equivFun x i *
              ∑ j : Fin d, b.equivFun y j * _root_.killingForm ℝ 𝔤 (b i) (b j) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hB_right]
    rw [hxy]
    unfold dotProduct Matrix.mulVec
    simp only [K, Matrix.of_apply, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hK_quad : ∀ x : 𝔤,
      dotProduct (b.equivFun x) (K.mulVec (b.equivFun x)) = -_root_.killingForm ℝ 𝔤 x x :=
    fun x ↦ hK_bilin x x
  have hK_comm : ∀ x : 𝔤, K * genAdMatR b x = genAdMatR b x * K := by
    intro x
    ext i j
    simp only [Matrix.mul_apply, K, Matrix.of_apply]
    have hlhs : (∑ m : Fin d, -_root_.killingForm ℝ 𝔤 (b i) (b m) * genAdMatR b x m j) =
        -_root_.killingForm ℝ 𝔤 (b i) ⁅x, b j⁆ := by
      have hbj : ⁅x, b j⁆ = ∑ m : Fin d, genAdMatR b x m j • b m := by
        conv_lhs => rw [← b.sum_repr ⁅x, b j⁆]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm : (b.repr ⁅x, b j⁆) m = genAdMatR b x m j := by
          have hv := congrFun (genAdMatR_mulVec b x (b j)) m
          have hrepr_bj : b.equivFun (b j) = Pi.single j 1 := by
            ext r; simp [Pi.single_apply, eq_comm]
          rw [hrepr_bj, Matrix.mulVec_single_one] at hv
          exact hv.symm
        rw [hm]
      rw [hbj, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]; ring
    have hrhs : (∑ m : Fin d, genAdMatR b x i m * -_root_.killingForm ℝ 𝔤 (b m) (b j)) =
        _root_.killingForm ℝ 𝔤 ⁅x, b i⁆ (b j) := by
      have hbi : ⁅x, b i⁆ = ∑ m : Fin d, (-genAdMatR b x i m) • b m := by
        conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm : (b.repr ⁅x, b i⁆) m = -genAdMatR b x i m := by
          have hv := congrFun (genAdMatR_mulVec b x (b i)) m
          have hrepr_bi : b.equivFun (b i) = Pi.single i 1 := by
            ext r; simp [Pi.single_apply, eq_comm]
          rw [hrepr_bi, Matrix.mulVec_single_one, Matrix.col_apply] at hv
          have hsk := congrFun (congrFun (had_skew x) i) m
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
          have heq_r : (b.repr ⁅x, b i⁆) m = b.equivFun ⁅x, b i⁆ m := rfl
          linarith [hv, hsk, heq_r]
        rw [hm]
      let fbj : 𝔤 →ₗ[ℝ] ℝ := (_root_.killingForm ℝ 𝔤).flip (b j)
      change (∑ m : Fin d, genAdMatR b x i m * -fbj (b m)) = fbj ⁅x, b i⁆
      rw [hbi, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]; ring
    rw [hlhs, hrhs]
    linarith [genKillingForm_ad_invariant b x (b i) (b j)]
  -- Minimize `v ↦ dotProduct v (K.mulVec v)` on the compact unit sphere `S = {v | dotProduct v v
  -- = 1}`:
  let S : Set (Fin d → ℝ) := {v | dotProduct v v = 1}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun v : Fin d → ℝ ↦ dotProduct v v) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)
    exact isClosed_eq hcont continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : (v i) ^ 2 ≤ dotProduct v v := by
      have hsq : (v i) ^ 2 = v i * v i := sq (v i)
      rw [hsq]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ v j * v j)
        (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
    rw [hv] at hi
    simpa [Real.norm_eq_abs] using hi
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := ⟨Pi.single 0 1, by simp [S, dotProduct, Pi.single_apply]⟩
  let qform : (Fin d → ℝ) → ℝ := fun v ↦ dotProduct v (K.mulVec v)
  have hq_cont : Continuous qform := by
    have hq_eq : qform = fun v : Fin d → ℝ ↦ ∑ i : Fin d, v i * ∑ j : Fin d, K i j * v j := rfl
    rw [hq_eq]
    refine continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul ?_
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
  set κ : ℝ := qform v₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; change dotProduct v₀ v₀ =
        1 at hv₀S; rw [h0, zero_dotProduct] at hv₀S; norm_num at hv₀S
  have hκ_pos : 0 < κ := by
    set x₀ := b.equivFun.symm v₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hv₀_ne (by
      have h1 : b.equivFun x₀ = v₀ := b.equivFun.apply_symm_apply v₀
      rw [h0, map_zero] at h1; exact h1.symm)
    have hneg := genKillingForm_neg_of_ne_zero b had_skew hsimple hnonab hx₀_ne
    have hq := hK_quad x₀
    rw [b.equivFun.apply_symm_apply] at hq
    change κ = -_root_.killingForm ℝ 𝔤 x₀ x₀ at hq
    linarith
  let M : Matrix (Fin d) (Fin d) ℝ := K - κ • 1
  have hM_symm : Mᵀ = M := by
    dsimp [M]; rw [Matrix.transpose_sub, hK_symm, Matrix.transpose_smul, Matrix.transpose_one]
  have hM_psd : ∀ w : Fin d → ℝ, 0 ≤ dotProduct w (M.mulVec w) := by
    intro w
    by_cases hw0 : dotProduct w w = 0
    · have hw_eq0 : w = 0 := by
        ext i
        have hi : (w i) ^ 2 ≤ dotProduct w w := by
          rw [sq]; exact Finset.single_le_sum (f := fun j : Fin d ↦ w j * w j)
            (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
        rw [hw0] at hi
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
      rw [hw_eq0, zero_dotProduct]
    · have hw_pos : 0 < dotProduct w w := by
        rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
            mul_self_nonneg (w i)).eq_or_lt with h0 | hp
        · exact absurd h0.symm hw0
        · exact hp
      set r := Real.sqrt (dotProduct w w)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
      let u := r⁻¹ • w
      have huS : u ∈ S := by
        change dotProduct (r⁻¹ • w) (r⁻¹ • w) = 1
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hr2 : r * r = dotProduct w w := Real.mul_self_sqrt hw_pos.le
        field_simp [hr_pos.ne', hw_pos.ne']
        linarith [hr2]
      have hmin_u : κ ≤ qform u := hv₀_min huS
      have hqu : qform u = (dotProduct w w)⁻¹ * qform w := by
        dsimp only [qform, u]
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hr2 : r ^ 2 = dotProduct w w := Real.sq_sqrt hw_pos.le
        field_simp [hr_pos.ne', hw_pos.ne']
        rw [hr2]; ring
      rw [hqu] at hmin_u
      have h1 : κ * dotProduct w w ≤ qform w := by
        have hm := mul_le_mul_of_nonneg_right hmin_u hw_pos.le
        have hcancel : (dotProduct w w)⁻¹ * qform w * dotProduct w w = qform w := by
          field_simp [hw_pos.ne']
        linarith
      dsimp [M]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      dsimp [qform] at h1
      linarith
  have hv₀_ker : M.mulVec v₀ = 0 := by
    have hv₀M0 : dotProduct v₀ (M.mulVec v₀) = 0 := by
      dsimp [M]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hv₀S, mul_one]
      dsimp [κ, qform]; ring
    by_contra hne
    set w := M.mulVec v₀
    have hw_pos : 0 < dotProduct w w := by
      by_contra hle; push Not at hle
      apply hne; ext i
      have hi : (w i) ^ 2 ≤ dotProduct w w := by
        rw [sq]; exact Finset.single_le_sum (f := fun j : Fin d ↦ w j * w j)
          (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hle) (sq_nonneg _))
    set A_c := dotProduct w (M.mulVec w)
    set t := -(dotProduct w w) / (A_c + 1)
    have hA_nn : 0 ≤ A_c := hM_psd w
    have hden_pos : 0 < A_c + 1 := by linarith
    have hpsd_t := hM_psd (v₀ + t • w)
    have hsym_vw : dotProduct w (M.mulVec v₀) = dotProduct v₀ (M.mulVec w) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM_symm]
    rw [add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add,
      Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hv₀M0, zero_add, ← hsym_vw] at hpsd_t
    change 0 ≤ t * dotProduct w w + (t * dotProduct w w + t * (t * A_c)) at hpsd_t
    have hval : t * dotProduct w w + (t * dotProduct w w + t * (t * A_c)) =
        -(dotProduct w w) ^ 2 * (A_c + 2) / (A_c + 1) ^ 2 := by
      dsimp [t]; field_simp [hden_pos.ne']; ring
    rw [hval] at hpsd_t
    have hneg_num : -(dotProduct w w) ^ 2 * (A_c + 2) / (A_c + 1) ^ 2 < 0 := by
      have hsq : 0 < (dotProduct w w) ^ 2 := sq_pos_of_pos hw_pos
      have hnum : (dotProduct w w) ^ 2 * (A_c + 2) > 0 := mul_pos hsq (by linarith)
      have hdiv : 0 < ((dotProduct w w) ^ 2 * (A_c + 2)) / (A_c + 1) ^ 2 :=
          div_pos hnum (by positivity)
      have hneg_eq : -(dotProduct w w) ^ 2 * (A_c + 2) / (A_c + 1) ^ 2 =
          -(((dotProduct w w) ^ 2 * (A_c + 2)) / (A_c + 1) ^ 2) := by ring
      linarith
    linarith
  let W_κ : Submodule ℝ 𝔤 :=
    { carrier := {y : 𝔤 | M.mulVec (b.equivFun y) = 0}
      zero_mem' := by change M.mulVec (b.equivFun 0) = 0; rw [map_zero, Matrix.mulVec_zero]
      add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
        change M.mulVec (b.equivFun (y₁ + y₂)) = 0
        rw [map_add, Matrix.mulVec_add, h₁, h₂, add_zero]
      smul_mem' := fun r {y} h ↦ by
        change M.mulVec (b.equivFun (r • y)) = 0
        rw [map_smul, Matrix.mulVec_smul, h, smul_zero] }
  let I_κ : LieIdeal ℝ 𝔤 :=
    { toSubmodule := W_κ
      lie_mem := fun {x y} hy ↦ by
        change M.mulVec (b.equivFun ⁅x, y⁆) = 0
        have hy0 : M.mulVec (b.equivFun y) = 0 := hy
        rw [← genAdMatR_mulVec b x y, Matrix.mulVec_mulVec]
        have hMc : M * genAdMatR b x = genAdMatR b x * M := by
          dsimp only [M]
          rw [Matrix.sub_mul, Matrix.mul_sub, hK_comm x, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
        rw [hMc, ← Matrix.mulVec_mulVec, hy0, Matrix.mulVec_zero] }
  have hI_ne_bot : I_κ ≠ ⊥ := by
    intro hb
    have hmem : b.equivFun.symm v₀ ∈ I_κ := by
      change M.mulVec (b.equivFun (b.equivFun.symm v₀)) = 0
      rwa [b.equivFun.apply_symm_apply]
    rw [hb, LieSubmodule.mem_bot] at hmem
    exact hv₀_ne (by rw [← b.equivFun.apply_symm_apply v₀, hmem, map_zero])
  have hI_top : I_κ = ⊤ := (hsimple I_κ).resolve_left hI_ne_bot
  refine ⟨κ, hκ_pos, fun x y ↦ ?_⟩
  have hy_ker : M.mulVec (b.equivFun y) = 0 := by
    have hy : y ∈ I_κ := by rw [hI_top]; trivial
    exact hy
  have h0 : dotProduct (b.equivFun x) (M.mulVec (b.equivFun y)) = 0 := by
    rw [hy_ker, dotProduct_zero]
  dsimp only [M] at h0
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hK_bilin x y] at h0
  linarith

/-- Every derivation `D : 𝔤 →ₗ[ℝ] 𝔤` of a compact simple Lie algebra is inner (`D = ad x₀`). -/
private lemma genDerivation_eq_ad
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (D : 𝔤 →ₗ[ℝ] 𝔤) (hD : ∀ x y : 𝔤, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) :
    ∃ x₀ : 𝔤, ∀ y : 𝔤, D y = ⁅x₀, y⁆ := by
  have : Module.Finite ℝ 𝔤 := Module.Finite.of_basis b
  obtain ⟨κ, hκ_pos, hkill⟩ := exists_killing_scalar_of_simple b hd had_skew hsimple hnonab
  have hex_ℓ : ∃ ℓ : 𝔤 →ₗ[ℝ] ℝ, ∀ y z : 𝔤, ℓ ⁅y, z⁆ = _root_.killingForm ℝ 𝔤 (D y) z := by
    have had_comm : ∀ y : 𝔤,
        D ∘ₗ LieAlgebra.ad ℝ 𝔤 y =
          LieAlgebra.ad ℝ 𝔤 y ∘ₗ D + LieAlgebra.ad ℝ 𝔤 (D y) := by
      intro y; refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply]
      rw [hD y z, add_comm]
    refine ⟨{ toFun := fun w ↦ LinearMap.trace ℝ 𝔤 (D ∘ₗ LieAlgebra.ad ℝ 𝔤 w)
              map_add' := fun u v ↦ by rw [map_add, LinearMap.comp_add, map_add]
              map_smul' := fun r u ↦ by
                rw [map_smul, LinearMap.comp_smul, map_smul, RingHom.id_apply] },
      fun y z ↦ ?_⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have had_brack : LieAlgebra.ad ℝ 𝔤 ⁅y, z⁆ =
        LieAlgebra.ad ℝ 𝔤 y ∘ₗ LieAlgebra.ad ℝ 𝔤 z -
          LieAlgebra.ad ℝ 𝔤 z ∘ₗ LieAlgebra.ad ℝ 𝔤 y := by
      refine LinearMap.ext fun w ↦ ?_
      simp only [LieAlgebra.ad_apply, LinearMap.sub_apply, LinearMap.comp_apply]
      exact eq_sub_of_add_eq (leibniz_lie y z w).symm
    have hc1 : D ∘ₗ (LieAlgebra.ad ℝ 𝔤 y ∘ₗ LieAlgebra.ad ℝ 𝔤 z) =
        (D ∘ₗ LieAlgebra.ad ℝ 𝔤 y) ∘ₗ LieAlgebra.ad ℝ 𝔤 z := LinearMap.ext fun _ ↦ rfl
    have htr_cancel :
        LinearMap.trace ℝ 𝔤 ((LieAlgebra.ad ℝ 𝔤 y ∘ₗ D) ∘ₗ LieAlgebra.ad ℝ 𝔤 z) =
          LinearMap.trace ℝ 𝔤 (D ∘ₗ (LieAlgebra.ad ℝ 𝔤 z ∘ₗ LieAlgebra.ad ℝ 𝔤 y)) := by
      have ha1 : (LieAlgebra.ad ℝ 𝔤 y ∘ₗ D) ∘ₗ LieAlgebra.ad ℝ 𝔤 z =
          LieAlgebra.ad ℝ 𝔤 y ∘ₗ (D ∘ₗ LieAlgebra.ad ℝ 𝔤 z) := LinearMap.ext fun _ ↦ rfl
      have ha2 : (D ∘ₗ LieAlgebra.ad ℝ 𝔤 z) ∘ₗ LieAlgebra.ad ℝ 𝔤 y =
          D ∘ₗ (LieAlgebra.ad ℝ 𝔤 z ∘ₗ LieAlgebra.ad ℝ 𝔤 y) := LinearMap.ext fun _ ↦ rfl
      rw [ha1, LinearMap.trace_comp_comm', ha2]
    rw [had_brack, LinearMap.comp_sub, map_sub, hc1, had_comm y, LinearMap.add_comp, map_add,
      htr_cancel, add_sub_cancel_left, _root_.killingForm_apply_apply]
  obtain ⟨ℓ, hℓ_brack⟩ := hex_ℓ
  let x₀ : 𝔤 := b.equivFun.symm (fun i : Fin d ↦ (-1 / κ) * ℓ (b i))
  have hx₀_kill : ∀ w : 𝔤, _root_.killingForm ℝ 𝔤 x₀ w = ℓ w := fun w ↦ by
    rw [hkill x₀ w, b.equivFun.apply_symm_apply]
    unfold dotProduct
    have hsum : -κ * ∑ i : Fin d, (-1 / κ) * ℓ (b i) * b.equivFun w i =
        ∑ i : Fin d, b.equivFun w i * ℓ (b i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hκ_pos.ne']
    rw [hsum]
    conv_rhs => rw [← b.sum_repr w, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.map_smul, smul_eq_mul]; rfl
  refine ⟨x₀, fun y ↦ ?_⟩
  have hkill_zero : ∀ z : 𝔤, _root_.killingForm ℝ 𝔤 (D y - ⁅x₀, y⁆) z = 0 := fun z ↦ by
    rw [map_sub, LinearMap.sub_apply, ← hℓ_brack y z]
    have hinv : _root_.killingForm ℝ 𝔤 ⁅x₀, y⁆ z = _root_.killingForm ℝ 𝔤 x₀ ⁅y, z⁆ := by
      have had := genKillingForm_ad_invariant b y x₀ z
      have hsk : ⁅y, x₀⁆ = -⁅x₀, y⁆ := (lie_skew y x₀).symm
      rw [hsk, map_neg, LinearMap.neg_apply] at had
      linarith
    rw [hinv, hx₀_kill ⁅y, z⁆, sub_self]
  by_contra hne
  have hsub_ne : D y - ⁅x₀, y⁆ ≠ 0 := sub_ne_zero.mpr hne
  have hneg := genKillingForm_neg_of_ne_zero b had_skew hsimple hnonab hsub_ne
  rw [hkill_zero (D y - ⁅x₀, y⁆)] at hneg
  exact lt_irrefl 0 hneg

end GenericAdjointLieAlgebra

/-!
## Section 1 (`AG1`, Part 2): `AdjointCompactGroup b ≤ U(d)`, Connectedness, `lieTangent`,
`ℂ^d`-Irreducibility, `center = ⊥`, & `N = ⊥ ∨ N = ⊤`
-/

section GenericAdjointCompactGroup

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
variable {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤)

/-- Complex `d × d` skew-Hermitian adjoint matrix `genAdMatC b : 𝔤 →ₗ[ℝ] M_d(ℂ)`. -/
def genAdMatC : 𝔤 →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun x := (genAdMatR b x).map Complex.ofReal
  map_add' x y := by rw [genAdMatR_add]; ext i j; simp
  map_smul' r x := by rw [genAdMatR_smul]; ext i j; simp [Complex.real_smul]

private lemma genAdMatC_apply_re (x : 𝔤) (i j : Fin d) :
    (genAdMatC b x i j).re = genAdMatR b x i j := by
  simp [genAdMatC]

private lemma genAdMatC_apply_im (x : 𝔤) (i j : Fin d) :
    (genAdMatC b x i j).im = 0 := by
  simp [genAdMatC]

private lemma genAdMatC_skew (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x) (x : 𝔤) :
    (genAdMatC b x)ᴴ = -genAdMatC b x := by
  ext i j
  simp only [genAdMatC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun (had_skew x) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h, Complex.ofReal_neg]

private lemma genAdMatC_commutator (x y : 𝔤) :
    genAdMatC b ⁅x, y⁆ = genAdMatC b x * genAdMatC b y - genAdMatC b y * genAdMatC b x := by
  ext i j
  simp only [genAdMatC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.map_apply]
  have h := congrFun (congrFun (genAdMatR_commutator b x y) i) j
  simp only [Matrix.sub_apply, Matrix.mul_apply] at h
  exact_mod_cast h

private lemma genAdMatC_injective
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    Function.Injective (genAdMatC b) := by
  intro x y hxy
  apply genAdMatR_injective b hsimple hnonab
  ext i j
  have h := congrArg Complex.re (congrFun (congrFun hxy i) j)
  simpa [genAdMatC] using h

/-- Image submodule `genMatrixLieAlg b ≤ M_d(ℂ)` of `genAdMatC b`. -/
def genMatrixLieAlg : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) :=
  LinearMap.range (genAdMatC b)

private lemma finrank_genMatrixLieAlg
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    Module.finrank ℝ (genMatrixLieAlg b) = d := by
  have : FiniteDimensional ℝ 𝔤 := Module.Finite.of_basis b
  unfold genMatrixLieAlg
  rw [LinearMap.finrank_range_of_inj (genAdMatC_injective b hsimple hnonab),
    Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Associate an `ℝ`-linear endomorphism of `𝔤` to the real part of any `M : M_d(ℂ)`. -/
def matToGenLin (M : Matrix (Fin d) (Fin d) ℂ) : 𝔤 →ₗ[ℝ] 𝔤 :=
  b.equivFun.symm.toLinearMap ∘ₗ Matrix.toLin' (M.map Complex.re) ∘ₗ b.equivFun.toLinearMap

private lemma equivFun_matToGenLin (M : Matrix (Fin d) (Fin d) ℂ) (w : 𝔤) :
    b.equivFun (matToGenLin b M w) = (M.map Complex.re).mulVec (b.equivFun w) := by
  unfold matToGenLin
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
    b.equivFun.apply_symm_apply]

private lemma gen_matrix_eq_of_mulVec_eq {R₀ : Type*} [CommSemiring R₀]
    {M N : Matrix (Fin d) (Fin d) R₀}
    (h : ∀ v : Fin d → R₀, M.mulVec v = N.mulVec v) : M = N := by
  ext i j
  have hj := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
  exact hj

private lemma one_map_re_gen :
    (1 : Matrix (Fin d) (Fin d) ℂ).map Complex.re = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

private lemma one_im_zero_gen (i j : Fin d) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) i j).im = 0 := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne h]; rfl

private lemma matToGenLin_one : matToGenLin b 1 = LinearMap.id := by
  refine LinearMap.ext fun x ↦ b.equivFun.injective ?_
  rw [equivFun_matToGenLin, one_map_re_gen, Matrix.one_mulVec, LinearMap.id_apply]

private lemma matToGenLin_mul_of_im_zero {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, (M i j).im = 0) (hN : ∀ i j, (N i j).im = 0) :
    matToGenLin b (M * N) = matToGenLin b M ∘ₗ matToGenLin b N := by
  have hre : (M * N).map Complex.re = M.map Complex.re * N.map Complex.re := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
      hM, hN, mul_zero, sub_zero]
  refine LinearMap.ext fun x ↦ b.equivFun.injective ?_
  rw [equivFun_matToGenLin, LinearMap.comp_apply, equivFun_matToGenLin,
    equivFun_matToGenLin, hre, Matrix.mulVec_mulVec]

private lemma matToGenLin_genAdMatC (x : 𝔤) :
    matToGenLin b (genAdMatC b x) = LieAlgebra.ad ℝ 𝔤 x := by
  have hre : (genAdMatC b x).map Complex.re = genAdMatR b x := by
    ext i j; exact genAdMatC_apply_re b x i j
  refine LinearMap.ext fun y ↦ b.equivFun.injective ?_
  rw [equivFun_matToGenLin, hre, genAdMatR_mulVec, LieAlgebra.ad_apply]

/-- Full orthogonal Lie-algebra automorphism group `genAutFull b ≤ U(d)` of `𝔤`. -/
def genAutFull : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) where
  carrier := {u | (∀ i j : Fin d, (u.1 i j).im = 0) ∧
    (∀ x y : 𝔤, matToGenLin b u.1 ⁅x, y⁆ = ⁅matToGenLin b u.1 x, matToGenLin b u.1 y⁆)}
  one_mem' := by
    refine ⟨one_im_zero_gen, fun x y ↦ ?_⟩
    change matToGenLin b 1 ⁅x, y⁆ = ⁅matToGenLin b 1 x, matToGenLin b 1 y⁆
    rw [matToGenLin_one]; rfl
  mul_mem' := by
    rintro a c ⟨ha_im, ha_aut⟩ ⟨hc_im, hc_aut⟩
    refine ⟨fun i j ↦ ?_, fun x y ↦ ?_⟩
    · change ((a.1 * c.1) i j).im = 0
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, ha_im, hc_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    · change matToGenLin b (a.1 * c.1) ⁅x, y⁆ =
        ⁅matToGenLin b (a.1 * c.1) x, matToGenLin b (a.1 * c.1) y⁆
      rw [matToGenLin_mul_of_im_zero b ha_im hc_im]
      simp only [LinearMap.comp_apply, hc_aut, ha_aut]
  inv_mem' := by
    rintro a ⟨ha_im, ha_aut⟩
    have hinv_eq : (a⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = a.1ᴴ := by
      have hl : (a⁻¹).1 * a.1 = 1 := by change ((a⁻¹ * a).1) = 1; simp
      have hu : a.1 * a.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp a.2
      calc (a⁻¹).1 = (a⁻¹).1 * (a.1 * a.1ᴴ) := by rw [hu, Matrix.mul_one]
        _ = ((a⁻¹).1 * a.1) * a.1ᴴ := by rw [← Matrix.mul_assoc]
        _ = a.1ᴴ := by rw [hl, Matrix.one_mul]
    have hinv_im : ∀ i j : Fin d, ((a⁻¹).1 i j).im = 0 := fun i j ↦ by
      rw [hinv_eq, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, ha_im j i,
          neg_zero]
    refine ⟨hinv_im, fun x y ↦ ?_⟩
    have hleft : matToGenLin b a.1 ∘ₗ matToGenLin b (a⁻¹).1 = LinearMap.id := by
      rw [← matToGenLin_mul_of_im_zero b ha_im hinv_im]
      have hm : a.1 * (a⁻¹).1 = 1 := by change (a * a⁻¹).1 = 1; simp
      rw [hm, matToGenLin_one]
    have hright : matToGenLin b (a⁻¹).1 ∘ₗ matToGenLin b a.1 = LinearMap.id := by
      rw [← matToGenLin_mul_of_im_zero b hinv_im ha_im]
      have hm : (a⁻¹).1 * a.1 = 1 := by change (a⁻¹ * a).1 = 1; simp
      rw [hm, matToGenLin_one]
    have happ_left : ∀ z : 𝔤, matToGenLin b a.1 (matToGenLin b (a⁻¹).1 z) = z := fun z ↦
      congrFun (congrArg DFunLike.coe hleft) z
    have happ_right : ∀ z : 𝔤, matToGenLin b (a⁻¹).1 (matToGenLin b a.1 z) = z := fun z ↦
      congrFun (congrArg DFunLike.coe hright) z
    have hinj : Function.Injective (matToGenLin b a.1) := fun u v huv ↦ by
      have := congrArg (matToGenLin b (a⁻¹).1) huv
      rwa [happ_right u, happ_right v] at this
    apply hinj
    rw [happ_left ⁅x, y⁆, ha_aut, happ_left x, happ_left y]

private lemma equivFun_lie_apply (u v : 𝔤) (k : Fin d) :
    b.equivFun ⁅u, v⁆ k =
      ∑ p : Fin d, ∑ q : Fin d,
        b.equivFun ⁅b p, b q⁆ k * (b.equivFun u p * b.equivFun v q) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul, map_sum, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    have hp : (b.repr u) p = b.equivFun u p := rfl
    have hq : (b.repr v) q = b.equivFun v q := rfl
    rw [hp, hq]; ring

private lemma isClosed_genAutFull :
    IsClosed (genAutFull b : Set (Matrix.unitaryGroup (Fin d) ℂ)) := by
  have hcl1 : IsClosed {u : Matrix.unitaryGroup (Fin d) ℂ | ∀ i j, (u.1 i j).im = 0} := by
    have heq : {u : Matrix.unitaryGroup (Fin d) ℂ | ∀ i j, (u.1 i j).im = 0} =
        ⋂ i : Fin d, ⋂ j : Fin d, {u | (u.1 i j).im = 0} := by ext u; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (Complex.continuous_im.comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
        continuous_const
  have hcl2 : IsClosed {u : Matrix.unitaryGroup (Fin d) ℂ |
      ∀ x y : 𝔤, matToGenLin b u.1 ⁅x, y⁆ = ⁅matToGenLin b u.1 x, matToGenLin b u.1 y⁆} := by
    have heq : {u : Matrix.unitaryGroup (Fin d) ℂ |
        ∀ x y : 𝔤, matToGenLin b u.1 ⁅x, y⁆ = ⁅matToGenLin b u.1 x, matToGenLin b u.1 y⁆} =
        ⋂ x : 𝔤, ⋂ y : 𝔤, ⋂ k : Fin d,
          {u | b.equivFun (matToGenLin b u.1 ⁅x, y⁆) k =
            b.equivFun ⁅matToGenLin b u.1 x, matToGenLin b u.1 y⁆ k} := by
      ext u; simp only [Set.mem_iInter]
      exact ⟨fun h x y k ↦ congrFun (congrArg b.equivFun (h x y)) k,
        fun h x y ↦ b.equivFun.injective (funext fun k ↦ h x y k)⟩
    rw [heq]
    have hcont_entry : ∀ (p a : Fin d),
        Continuous (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦ (u.1 p a).re) := fun p a ↦ by
      have hm : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M p a) :=
        (continuous_apply a).comp (continuous_apply p)
      exact Complex.continuous_re.comp (hm.comp continuous_subtype_val)
    have hcont_coord : ∀ (w : 𝔤) (p : Fin d),
        Continuous (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
          b.equivFun (matToGenLin b u.1 w) p) := fun w p ↦ by
      have hfn : (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
          b.equivFun (matToGenLin b u.1 w) p) =
          fun u ↦ ∑ a : Fin d, (u.1 p a).re * b.equivFun w a := by
        ext u; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum _ fun a _ ↦ (hcont_entry p a).mul continuous_const
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun k ↦ ?_
    have hrhs_fn : (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
        b.equivFun ⁅matToGenLin b u.1 x, matToGenLin b u.1 y⁆ k) =
        fun u ↦ ∑ p : Fin d, ∑ q : Fin d,
          b.equivFun ⁅b p, b q⁆ k *
            (b.equivFun (matToGenLin b u.1 x) p * b.equivFun (matToGenLin b u.1 y) q) := by
      ext u; exact equivFun_lie_apply b _ _ k
    refine isClosed_eq (hcont_coord ⁅x, y⁆ k) ?_
    rw [hrhs_fn]
    exact continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
      continuous_const.mul ((hcont_coord x p).mul (hcont_coord y q))
  exact hcl1.inter hcl2

instance instCompactSpaceGenAutFull : CompactSpace (genAutFull b) :=
  isCompact_iff_compactSpace.mp (isClosed_genAutFull b).isCompact

/-- Identity component subgroup of `genAutFull b`. -/
def genAutConn : Subgroup (genAutFull b) where
  carrier := connectedComponent (1 : genAutFull b)
  one_mem' := mem_connectedComponent
  mul_mem' {a c} ha hc := by
    have hmul : IsPreconnected ((fun x : genAutFull b ↦
        a * x) '' connectedComponent (1 : genAutFull b)) :=
      isPreconnected_connectedComponent.image _ (continuous_const.mul continuous_id).continuousOn
    have hsub := hmul.subset_connectedComponent ⟨1, mem_connectedComponent, mul_one a⟩
    have hac : a * c ∈ connectedComponent a := hsub ⟨c, hc, rfl⟩
    rwa [← connectedComponent_eq ha] at hac
  inv_mem' {a} ha := by
    have hinv : IsPreconnected ((fun x : genAutFull b ↦
        x⁻¹) '' connectedComponent (1 : genAutFull b)) :=
      isPreconnected_connectedComponent.image _ continuous_inv.continuousOn
    exact hinv.subset_connectedComponent ⟨1, mem_connectedComponent, inv_one⟩ ⟨a, ha, rfl⟩

/-- Compact connected subgroup `adjointSubgroup b ≤ Matrix.unitaryGroup (Fin d) ℂ`. -/
def adjointSubgroup : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
  (genAutConn b).map (genAutFull b).subtype

/-- **AG1 (`AdjointCompactGroup`):** The compact connected matrix Lie group `Ad(𝔤) ≤ U(d)`. -/
abbrev AdjointCompactGroup : Type := adjointSubgroup b

@[ext] lemma adjointCompactGroup_ext {g h : AdjointCompactGroup b}
    (heq : (g.1.1 : Matrix (Fin d) (Fin d) ℂ) = h.1.1) : g = h :=
  Subtype.ext (Subtype.ext heq)

theorem isClosed_adjointSubgroup :
    IsClosed (adjointSubgroup b : Set (Matrix.unitaryGroup (Fin d) ℂ)) := by
  have hcp : IsCompact (connectedComponent (1 : genAutFull b)) :=
    isClosed_connectedComponent.isCompact
  have himg : (adjointSubgroup b : Set (Matrix.unitaryGroup (Fin d) ℂ)) =
      Subtype.val '' connectedComponent (1 : genAutFull b) := by
    ext u; simp [adjointSubgroup, genAutConn]
  rw [himg]
  exact (hcp.image continuous_subtype_val).isClosed

instance (priority := 10000) instGroupAdjointCompactGroup : Group (AdjointCompactGroup b) :=
  Subgroup.toGroup (adjointSubgroup b)
instance (priority := 10000) instMonoidAdjointCompactGroup : Monoid (AdjointCompactGroup b) :=
  (instGroupAdjointCompactGroup b).toMonoid
instance (priority :=
    10000) instMulOneClassAdjointCompactGroup : MulOneClass (AdjointCompactGroup b) :=
  (instMonoidAdjointCompactGroup b).toMulOneClass
instance instCompactSpaceAdjointCompactGroup : CompactSpace (AdjointCompactGroup b) :=
  isCompact_iff_compactSpace.mp (isClosed_adjointSubgroup b).isCompact
instance instT2SpaceAdjointCompactGroup : T2Space (AdjointCompactGroup b) := inferInstance
instance instIsTopologicalGroupAdjointCompactGroup : IsTopologicalGroup (AdjointCompactGroup b)
    := inferInstance
instance instSecondCountableAdjointCompactGroup : SecondCountableTopology (AdjointCompactGroup b)
    := by
  have emb : Topology.IsInducing (fun g : AdjointCompactGroup b ↦
      (g.1.1 : Matrix (Fin d) (Fin d) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact emb.secondCountableTopology
instance instMeasurableSpaceAdjointCompactGroup : MeasurableSpace (AdjointCompactGroup b) :=
  borel (AdjointCompactGroup b)
instance instBorelSpaceAdjointCompactGroup : BorelSpace (AdjointCompactGroup b) := ⟨rfl⟩

theorem connectedSpace_adjointCompactGroup : ConnectedSpace (AdjointCompactGroup b) := by
  let phiConn : genAutConn b → AdjointCompactGroup b := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
  have hsurj : Function.Surjective phiConn := by
    rintro ⟨u, ⟨a, ha, rfl⟩⟩; exact ⟨⟨a, ha⟩, rfl⟩
  have hcont : Continuous phiConn :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hconn : ConnectedSpace (genAutConn b) :=
    Subtype.connectedSpace ⟨⟨1, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩
  have hpre_univ : IsPreconnected (Set.univ : Set (AdjointCompactGroup b)) := by
    have himg : phiConn '' (Set.univ : Set (genAutConn b)) = Set.univ := by
      rw [Set.image_univ, hsurj.range_eq]
    rw [← himg]
    exact (@isPreconnected_univ (genAutConn b) _ hconn.toPreconnectedSpace).image phiConn
        hcont.continuousOn
  exact { toPreconnectedSpace := ⟨hpre_univ⟩, toNonempty := ⟨1⟩ }

instance instConnectedSpaceAdjointCompactGroup : ConnectedSpace (AdjointCompactGroup b) :=
  connectedSpace_adjointCompactGroup b

private lemma hasDerivAt_gen_matrix_exp_entry (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ)
    (i j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun h : ℝ ↦
      frobNorm (h⁻¹ • (NormedSpace.exp ((t + h) • A) - NormedSpace.exp (t • A)) -
        NormedSpace.exp (t • A) * A)) (𝓝[≠] 0) (𝓝 0) := by
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    set C := frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 * Real.exp (frobNorm A)) + 1
    have hC_pos : 0 < C := by
      have h1 := frobNorm_nonneg (NormedSpace.exp (t • A))
      have h2 : 0 ≤ frobNorm A ^ 2 * Real.exp (frobNorm A) := by positivity
      have h3 : 0 ≤ frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 *
          Real.exp (frobNorm A)) :=
        mul_nonneg h1 h2
      dsimp only [C]; linarith
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun h hh_ne hh_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh_dist ⊢
    have hh_le1 : |h| ≤ 1 := le_of_lt (hh_dist.trans_le (min_le_left _ _))
    have hh_lt : |h| < ε / C := hh_dist.trans_le (min_le_right _ _)
    have hcomm : Commute (t • A) (h • A) := by
      change (t • A) * (h • A) = (h • A) * (t • A)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, smul_smul, mul_comm]
    have hexp_add : NormedSpace.exp ((t + h) • A) =
        NormedSpace.exp (t • A) * NormedSpace.exp (h • A) := by
      rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]
    have hid : h⁻¹ • (NormedSpace.exp ((t + h) • A) - NormedSpace.exp (t • A)) -
        NormedSpace.exp (t • A) * A =
        h⁻¹ • (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A)) := by
      rw [hexp_add]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_sub, Matrix.mul_one,
        Algebra.mul_smul_comm, smul_sub, smul_smul, inv_mul_cancel₀ hh_ne, one_smul]
    rw [abs_of_nonneg (frobNorm_nonneg _), hid, frobNorm_smul, abs_inv]
    have hrem := exp_sub_one_sub_self_bound (h • A)
    rw [frobNorm_smul] at hrem
    have hexp_mono : Real.exp (|h| * frobNorm A) ≤ Real.exp (frobNorm A) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg A) hh_le1)
    have hprod_le : frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A)) ≤
        frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
            Real.exp (frobNorm A)) := by
      calc frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A))
          ≤ frobNorm (NormedSpace.exp (t • A)) * frobNorm (NormedSpace.exp (h • A) - 1 - h • A) :=
            frobNorm_mul_le _ _
        _ ≤ frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 * Real.exp (|h| *
            frobNorm A)) :=
            mul_le_mul_of_nonneg_left hrem (frobNorm_nonneg _)
        _ ≤ frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
            Real.exp (frobNorm A)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _)) (frobNorm_nonneg _)
    have habs_pos : 0 < |h| := abs_pos.mpr hh_ne
    calc |h|⁻¹ * frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A))
        ≤ |h|⁻¹ * (frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
            Real.exp (frobNorm A))) :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr habs_pos.le)
      _ = |h| * (frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 *
          Real.exp (frobNorm A))) := by
          field_simp [habs_pos.ne']
      _ ≤ |h| * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) habs_pos.le
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hh_lt hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have hb := hball hh_ne hh_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hb
  rw [dist_eq_norm]
  have hval : h⁻¹ • (NormedSpace.exp ((t + h) • A) i j - NormedSpace.exp (t • A) i j) -
      (NormedSpace.exp (t • A) * A) i j =
      (h⁻¹ • (NormedSpace.exp ((t + h) • A) - NormedSpace.exp (t • A)) -
        NormedSpace.exp (t • A) * A) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply]
  rw [hval]
  exact (matrix_entry_norm_le_frobNorm _ i j).trans_lt hb

private lemma hasDerivAt_re_gen {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).re) f'.re t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have h1 := hb hh_ne hh_dist
  rw [dist_eq_norm] at h1; rw [Real.dist_eq]
  have hre : h⁻¹ • ((f (t + h)).re - (f t).re) - f'.re =
      (h⁻¹ • (f (t + h) - f t) - f').re := by simp [Complex.real_smul]
  rw [hre]; exact (Complex.abs_re_le_norm _).trans_lt h1

private lemma hasDerivAt_im_gen {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).im) f'.im t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have h1 := hb hh_ne hh_dist
  rw [dist_eq_norm] at h1; rw [Real.dist_eq]
  have him : h⁻¹ • ((f (t + h)).im - (f t).im) - f'.im =
      (h⁻¹ • (f (t + h) - f t) - f').im := by simp [Complex.real_smul]
  rw [him]; exact (Complex.abs_im_le_norm _).trans_lt h1

private lemma exp_smul_comm_self_gen (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) := by
  have hpow_comm : ∀ n : ℕ, ((n !⁻¹ : ℚ) • (s • A) ^ n) * A =
      A * ((n !⁻¹ : ℚ) • (s • A) ^ n) := by
    intro n
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; congr 1
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : (s • A) * A = A * (s • A) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      calc (s • A) ^ (k + 1) * A
          = (s • A) ^ k * ((s • A) * A) := by rw [pow_succ, Matrix.mul_assoc]
        _ = ((s • A) ^ k * A) * (s • A) := by rw [h1, ← Matrix.mul_assoc]
        _ = A * (s • A) ^ (k + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  have hsum := (matrix_exp_hasSum (s • A)).tendsto_sum_nat
  have hcontL : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M * A) :=
    continuous_id.matrix_mul continuous_const
  have hcontR : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ A * M) :=
    continuous_const.matrix_mul continuous_id
  have hL := (hcontL.tendsto _).comp hsum
  have hR := (hcontR.tendsto _).comp hsum
  have heq : ((fun M ↦ M * A) ∘ fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) =
      ((fun M ↦ A * M) ∘ fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) := by
    ext1 N; simp only [Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hpow_comm n
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma exp_smul_im_zero_gen {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ p q : Fin d, (A p q).im = 0) (s : ℝ) (i j : Fin d) :
    (NormedSpace.exp (s • A) i j).im = 0 := by
  have hpow_im : ∀ (n : ℕ) (p q : Fin d), (((s • A) ^ n) p q).im = 0 := by
    intro n; induction n with
    | zero => intro p q; rw [pow_zero]; exact one_im_zero_gen p q
    | succ k ih =>
      intro p q; rw [pow_succ]
      simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.im_sum, Complex.mul_im, ih, hA, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hpart_im : ∀ N : ℕ, ((∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) i j).im = 0 := by
    intro N
    simp only [Matrix.sum_apply, Matrix.smul_apply, rat_inv_factorial_smul_eq_real,
      Complex.real_smul, Complex.im_sum, Complex.mul_im, Complex.ofReal_im, hpow_im,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hsum := (matrix_exp_hasSum (s • A)).tendsto_sum_nat
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).im) :=
    Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
  have hlim := (hcont.tendsto _).comp hsum
  have hconst : ((fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).im) ∘
      fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) = fun _ ↦ 0 := by
    ext N; exact hpart_im N
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma exp_genAdMatC_mem_genAutFull
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x) (x : 𝔤) (t : ℝ) :
    expUnitary (t • genAdMatC b x) (skew_real_smul t (genAdMatC_skew b had_skew x)) ∈ genAutFull
        b := by
  have him : ∀ (s : ℝ) (i j : Fin d), (NormedSpace.exp (s • genAdMatC b x) i j).im = 0 :=
    fun s i j ↦ exp_smul_im_zero_gen (genAdMatC_apply_im b x) s i j
  refine ⟨him t, fun y z ↦ ?_⟩
  let U : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ NormedSpace.exp (s • genAdMatC b x)
  let V : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ NormedSpace.exp (s • (-genAdMatC b x))
  have hUV : ∀ s : ℝ, U s * V s = 1 := fun s ↦ by
    dsimp [U, V]
    have hc : Commute (s • genAdMatC b x) (s • (-genAdMatC b x)) := by
      change (s • genAdMatC b x) * (s • (-genAdMatC b x)) =
        (s • (-genAdMatC b x)) * (s • genAdMatC b x)
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hV_im : ∀ s i j, (V s i j).im = 0 := fun s i j ↦
    exp_smul_im_zero_gen (fun p q ↦ by simp [genAdMatC_apply_im b x]) s i j
  let F : ℝ → 𝔤 := fun s ↦ matToGenLin b (V s) ⁅matToGenLin b (U s) y, matToGenLin b (U s) z⁆
  have hF_const : ∀ k : Fin d, b.equivFun (F t) k = b.equivFun (F 0) k := by
    intro k
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ b.equivFun (F r) k) 0 s := by
      intro s
      have hdU_re : ∀ i j : Fin d,
          HasDerivAt (fun r : ℝ ↦ (U r i j).re) (((U s * genAdMatC b x) i j).re) s := fun i j ↦
        hasDerivAt_re_gen (hasDerivAt_gen_matrix_exp_entry (genAdMatC b x) s i j)
      have hdV_re : ∀ i j : Fin d,
          HasDerivAt (fun r : ℝ ↦ (V r i j).re) (((V s * (-genAdMatC b x)) i j).re) s := fun i j ↦
        hasDerivAt_re_gen (hasDerivAt_gen_matrix_exp_entry (-genAdMatC b x) s i j)
      let c_brack : Fin d → Fin d → Fin d → ℝ := fun p q m ↦ b.equivFun ⁅b p, b q⁆ m
      have hcoord_eq : ∀ r : ℝ, b.equivFun (F r) k =
          ∑ m : Fin d, (V r k m).re *
            (∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
              ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
                (∑ c : Fin d, (U r q c).re * b.equivFun z c))) := by
        intro r
        dsimp only [F]
        set yr := matToGenLin b (U r) y
        set zr := matToGenLin b (U r) z
        have hV_act : b.equivFun (matToGenLin b (V r) ⁅yr, zr⁆) k =
            ∑ m : Fin d, (V r k m).re * b.equivFun ⁅yr, zr⁆ m := by
          rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        rw [hV_act]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        rw [equivFun_lie_apply b yr zr m]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hyr : b.equivFun yr p = ∑ a : Fin d, (U r p a).re * b.equivFun y a := by
          dsimp only [yr]; rw [equivFun_matToGenLin]; rfl
        have hzr : b.equivFun zr q = ∑ c : Fin d, (U r q c).re * b.equivFun z c := by
          dsimp only [zr]; rw [equivFun_matToGenLin]; rfl
        rw [hyr, hzr]
      simp_rw [hcoord_eq]
      have hd_U_vec : ∀ (w : 𝔤) (p : Fin d),
          HasDerivAt (fun r : ℝ ↦ ∑ a : Fin d, (U r p a).re * b.equivFun w a)
            (b.equivFun ⁅x, matToGenLin b (U s) w⁆ p) s := by
        intro w p
        have hd1 := HasDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
          (hdU_re p a).mul_const (b.equivFun w a)
        have hfn : (∑ a ∈ Finset.univ, fun r : ℝ ↦ (U r p a).re * b.equivFun w a) =
            fun r : ℝ ↦ ∑ a : Fin d, (U r p a).re * b.equivFun w a := by ext r; simp
        rw [hfn] at hd1
        have hcomm_U : U s * genAdMatC b x = genAdMatC b x * U s :=
          exp_smul_comm_self_gen (genAdMatC b x) s
        have hval : (∑ a ∈ Finset.univ, ((U s * genAdMatC b x) p a).re * b.equivFun w a) =
            b.equivFun ⁅x, matToGenLin b (U s) w⁆ p := by
          rw [hcomm_U]
          have hlin : matToGenLin b (genAdMatC b x * U s) w = ⁅x, matToGenLin b (U s) w⁆ := by
            rw [matToGenLin_mul_of_im_zero b (genAdMatC_apply_im b x) (him s),
              LinearMap.comp_apply, matToGenLin_genAdMatC, LieAlgebra.ad_apply]
          rw [← hlin, equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        rwa [hval] at hd1
      have hd_inner : ∀ m : Fin d,
          HasDerivAt (fun r : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
              ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
                (∑ c : Fin d, (U r q c).re * b.equivFun z c)))
            (b.equivFun ⁅x, ⁅matToGenLin b (U s) y, matToGenLin b (U s) z⁆⁆ m) s := by
        intro m
        have hd_q : ∀ p : Fin d,
            HasDerivAt (fun r : ℝ ↦ ∑ q : Fin d, c_brack p q m *
              ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
                (∑ c : Fin d, (U r q c).re * b.equivFun z c)))
              (∑ q ∈ Finset.univ, c_brack p q m *
                (b.equivFun ⁅x, matToGenLin b (U s) y⁆ p *
                  (∑ c : Fin d, (U s q c).re * b.equivFun z c) +
                (∑ a : Fin d, (U s p a).re * b.equivFun y a) *
                  b.equivFun ⁅x, matToGenLin b (U s) z⁆ q)) s := by
          intro p
          have hd0 := HasDerivAt.sum fun q (_ : q ∈ Finset.univ) ↦
            ((hd_U_vec y p).mul (hd_U_vec z q)).const_mul (c_brack p q m)
          have hfn : (∑ q ∈ Finset.univ, fun r : ℝ ↦ c_brack p q m *
              (((fun r ↦ ∑ a, (U r p a).re * b.equivFun y a) *
                fun r ↦ ∑ c, (U r q c).re * b.equivFun z c) r)) =
              fun r : ℝ ↦ ∑ q : Fin d, c_brack p q m *
                ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
                  (∑ c : Fin d, (U r q c).re * b.equivFun z c)) := by ext r; simp
          rwa [hfn] at hd0
        have hd1 := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hd_q p
        have hfn1 : (∑ p ∈ Finset.univ, fun r : ℝ ↦ ∑ q : Fin d, c_brack p q m *
            ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
              (∑ c : Fin d, (U r q c).re * b.equivFun z c))) =
            fun r : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
              ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
                (∑ c : Fin d, (U r q c).re * b.equivFun z c)) := by ext r; simp
        rw [hfn1] at hd1
        set ys := matToGenLin b (U s) y
        set zs := matToGenLin b (U s) z
        have hsum_val : (∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, c_brack p q m *
            (b.equivFun ⁅x, ys⁆ p * (∑ c : Fin d, (U s q c).re * b.equivFun z c) +
              (∑ a : Fin d, (U s p a).re * b.equivFun y a) * b.equivFun ⁅x, zs⁆ q)) =
            b.equivFun ⁅x, ⁅ys, zs⁆⁆ m := by
          have hys : ∀ p, (∑ a : Fin d, (U s p a).re * b.equivFun y a) = b.equivFun ys p :=
              fun p ↦ by
            dsimp only [ys]; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
          have hzs : ∀ q, (∑ c : Fin d, (U s q c).re * b.equivFun z c) = b.equivFun zs q :=
              fun q ↦ by
            dsimp only [zs]; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
          simp_rw [hys, hzs, mul_add, Finset.sum_add_distrib]
          rw [← equivFun_lie_apply b ⁅x, ys⁆ zs m, ← equivFun_lie_apply b ys ⁅x, zs⁆ m,
            ← Pi.add_apply, ← map_add, ← leibniz_lie x ys zs]
        rwa [hsum_val] at hd1
      have hd_tot := HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
        (hdV_re k m).mul (hd_inner m)
      have hfn_tot : (∑ m ∈ Finset.univ,
          ((fun r ↦ (V r k m).re) * fun r ↦ ∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
            ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
              (∑ c : Fin d, (U r q c).re * b.equivFun z c)))) =
          fun r : ℝ ↦ ∑ m : Fin d, (V r k m).re *
            (∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
              ((∑ a : Fin d, (U r p a).re * b.equivFun y a) *
                (∑ c : Fin d, (U r q c).re * b.equivFun z c))) := by ext r; simp
      rw [hfn_tot] at hd_tot
      set ws := ⁅matToGenLin b (U s) y, matToGenLin b (U s) z⁆
      have hws_val : ∀ m : Fin d,
          (∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
            ((∑ a : Fin d, (U s p a).re * b.equivFun y a) *
              (∑ c : Fin d, (U s q c).re * b.equivFun z c))) = b.equivFun ws m := by
        intro m
        set ys := matToGenLin b (U s) y
        set zs := matToGenLin b (U s) z
        have hys : ∀ p, (∑ a : Fin d, (U s p a).re * b.equivFun y a) = b.equivFun ys p :=
            fun p ↦ by
          dsimp only [ys]; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        have hzs : ∀ q, (∑ c : Fin d, (U s q c).re * b.equivFun z c) = b.equivFun zs q :=
            fun q ↦ by
          dsimp only [zs]; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        simp_rw [hys, hzs]
        exact (equivFun_lie_apply b ys zs m).symm
      have hzero_sum : (∑ m ∈ Finset.univ,
          (((V s * (-genAdMatC b x)) k m).re *
            (∑ p : Fin d, ∑ q : Fin d, c_brack p q m *
              ((∑ a : Fin d, (U s p a).re * b.equivFun y a) *
                (∑ c : Fin d, (U s q c).re * b.equivFun z c))) +
            (V s k m).re * b.equivFun ⁅x, ws⁆ m)) = 0 := by
        simp_rw [hws_val, Finset.sum_add_distrib]
        have hterm1 : (∑ m : Fin d, ((V s * (-genAdMatC b x)) k m).re * b.equivFun ws m) =
            -(b.equivFun (matToGenLin b (V s) ⁅x, ws⁆) k) := by
          rw [Matrix.mul_neg]
          have hlin : matToGenLin b (V s * genAdMatC b x) ws = matToGenLin b (V s) ⁅x, ws⁆ := by
            rw [matToGenLin_mul_of_im_zero b (hV_im s) (genAdMatC_apply_im b x),
              LinearMap.comp_apply, matToGenLin_genAdMatC, LieAlgebra.ad_apply]
          rw [← hlin, equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct,
              ← Finset.sum_neg_distrib]
        have hterm2 : (∑ m : Fin d, (V s k m).re * b.equivFun ⁅x, ws⁆ m) =
            b.equivFun (matToGenLin b (V s) ⁅x, ws⁆) k := by
          rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        rw [hterm1, hterm2, neg_add_cancel]
      rwa [hzero_sum] at hd_tot
    exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
      (fun s ↦ (hderiv0 s).deriv) t 0
  have hFeq : F t = F 0 := b.equivFun.injective (funext hF_const)
  have hF0 : F 0 = ⁅y, z⁆ := by
    dsimp only [F, U, V]
    simp only [zero_smul, NormedSpace.exp_zero, matToGenLin_one, LinearMap.id_apply]
  rw [hF0] at hFeq
  have happ := congrArg (matToGenLin b (U t)) hFeq
  dsimp only [F] at happ
  rw [← LinearMap.comp_apply, ← matToGenLin_mul_of_im_zero b (him t) (hV_im t),
    hUV t, matToGenLin_one, LinearMap.id_apply] at happ
  exact happ.symm

def adjointExp (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (x : 𝔤) (t : ℝ) : AdjointCompactGroup b :=
  ⟨expUnitary (t • genAdMatC b x) (skew_real_smul t (genAdMatC_skew b had_skew x)), by
    refine ⟨⟨expUnitary (t • genAdMatC b x) (skew_real_smul t (genAdMatC_skew b had_skew x)),
      exp_genAdMatC_mem_genAutFull b had_skew x t⟩, ?_, rfl⟩
    let γ : ℝ → genAutFull b := fun s ↦
      ⟨expUnitary (s • genAdMatC b x) (skew_real_smul s (genAdMatC_skew b had_skew x)),
        exp_genAdMatC_mem_genAutFull b had_skew x s⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_matrix_exp.comp (continuous_id.smul continuous_const))
            _) _
    have hγ0 : γ 0 = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp ((0 : ℝ) • genAdMatC b x) = 1; simp
    exact (isConnected_range hγ_cont).isPreconnected.subset_connectedComponent ⟨0, hγ0⟩ ⟨t, rfl⟩⟩

theorem lieTangent_adjointSubgroup_eq
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) = genMatrixLieAlg b := by
  refine le_antisymm ?_ ?_
  · intro X hX
    have hmem_aut : ∀ t : ℝ, expUnitary (t • X) (skew_real_smul t hX.1) ∈ genAutFull b := by
      intro t; rcases hX.2 t with ⟨a, _, ha_eq⟩; rw [← ha_eq]; exact a.2
    have hX_im : ∀ i j : Fin d, (X i j).im = 0 := by
      intro i j
      have hd0 := hasDerivAt_im_gen (hasDerivAt_gen_matrix_exp_entry X 0 i j)
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hd0
      have hconst : (fun s : ℝ ↦ (NormedSpace.exp (s • X) i j).im) = fun _ ↦ 0 := by
        ext s; exact (hmem_aut s).1 i j
      rw [hconst] at hd0
      exact hd0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    let D : 𝔤 →ₗ[ℝ] 𝔤 := matToGenLin b X
    have hD_der : ∀ y z : 𝔤, D ⁅y, z⁆ = ⁅D y, z⁆ + ⁅y, D z⁆ := by
      intro y z; apply b.equivFun.injective; ext k
      let W : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ NormedSpace.exp (s • X)
      have hdW_re : ∀ i j : Fin d, HasDerivAt (fun s : ℝ ↦ (W s i j).re) ((X i j).re) 0 := by
        intro i j
        have hd0 := hasDerivAt_re_gen (hasDerivAt_gen_matrix_exp_entry X 0 i j)
        simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using hd0
      have hd_coord : ∀ (w : 𝔤) (p : Fin d),
          HasDerivAt (fun s : ℝ ↦ b.equivFun (matToGenLin b (W s) w) p)
            (b.equivFun (D w) p) 0 := by
        intro w p
        have hfn : (fun s : ℝ ↦ b.equivFun (matToGenLin b (W s) w) p) =
            fun s : ℝ ↦ ∑ a : Fin d, (W s p a).re * b.equivFun w a := by
          ext s; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        rw [hfn]
        have hd1 := HasDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
          (hdW_re p a).mul_const (b.equivFun w a)
        have hfn1 : (∑ a ∈ Finset.univ, fun s : ℝ ↦ (W s p a).re * b.equivFun w a) =
            fun s : ℝ ↦ ∑ a : Fin d, (W s p a).re * b.equivFun w a := by ext s; simp
        rw [hfn1] at hd1
        have hval : (∑ a ∈ Finset.univ, (X p a).re * b.equivFun w a) = b.equivFun (D w) p := by
          dsimp only [D]; rw [equivFun_matToGenLin]; simp [Matrix.mulVec, dotProduct]
        rwa [hval] at hd1
      have hd_lhs := hd_coord ⁅y, z⁆ k
      have hd_rhs : HasDerivAt
          (fun s : ℝ ↦ b.equivFun ⁅matToGenLin b (W s) y, matToGenLin b (W s) z⁆ k)
          (b.equivFun (⁅D y, z⁆ + ⁅y, D z⁆) k) 0 := by
        have hfn : (fun s : ℝ ↦ b.equivFun ⁅matToGenLin b (W s) y, matToGenLin b (W s) z⁆ k) =
            fun s : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d, b.equivFun ⁅b p, b q⁆ k *
              (b.equivFun (matToGenLin b (W s) y) p * b.equivFun (matToGenLin b (W s) z) q) := by
          ext s; exact equivFun_lie_apply b _ _ k
        rw [hfn]
        have hd_p : ∀ p : Fin d,
            HasDerivAt (fun s : ℝ ↦ ∑ q : Fin d, b.equivFun ⁅b p, b q⁆ k *
              (b.equivFun (matToGenLin b (W s) y) p * b.equivFun (matToGenLin b (W s) z) q))
              (∑ q ∈ Finset.univ, b.equivFun ⁅b p, b q⁆ k *
                (b.equivFun (D y) p * b.equivFun (matToGenLin b (W 0) z) q +
                  b.equivFun (matToGenLin b (W 0) y) p * b.equivFun (D z) q)) 0 := by
          intro p
          have hd0 := HasDerivAt.sum fun q (_ : q ∈ Finset.univ) ↦
            ((hd_coord y p).mul (hd_coord z q)).const_mul (b.equivFun ⁅b p, b q⁆ k)
          have hfn0 : (∑ q ∈ Finset.univ, fun s : ℝ ↦ b.equivFun ⁅b p, b q⁆ k *
              (((fun s ↦ b.equivFun (matToGenLin b (W s) y) p) *
                fun s ↦ b.equivFun (matToGenLin b (W s) z) q) s)) =
              fun s : ℝ ↦ ∑ q : Fin d, b.equivFun ⁅b p, b q⁆ k *
                (b.equivFun (matToGenLin b (W s) y) p *
                    b.equivFun (matToGenLin b (W s) z) q) := by
            ext s; simp
          rwa [hfn0] at hd0
        have hd1 := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hd_p p
        have hfn1 : (∑ p ∈ Finset.univ, fun s : ℝ ↦ ∑ q : Fin d, b.equivFun ⁅b p, b q⁆ k *
            (b.equivFun (matToGenLin b (W s) y) p * b.equivFun (matToGenLin b (W s) z) q)) =
            fun s : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d, b.equivFun ⁅b p, b q⁆ k *
              (b.equivFun (matToGenLin b (W s) y) p * b.equivFun (matToGenLin b (W s) z) q) := by
          ext s; simp
        rw [hfn1] at hd1
        have hW0 : matToGenLin b (W 0) = LinearMap.id := by
          dsimp only [W]; rw [zero_smul, NormedSpace.exp_zero, matToGenLin_one]
        rw [hW0] at hd1
        simp only [LinearMap.id_apply, mul_add, Finset.sum_add_distrib] at hd1
        rw [← equivFun_lie_apply b (D y) z k, ← equivFun_lie_apply b y (D z) k,
          ← Pi.add_apply, ← map_add] at hd1
        exact hd1
      have hfun_eq : (fun s : ℝ ↦ b.equivFun (matToGenLin b (W s) ⁅y, z⁆) k) =
          (fun s : ℝ ↦ b.equivFun ⁅matToGenLin b (W s) y, matToGenLin b (W s) z⁆ k) := by
        ext s; exact congrFun (congrArg b.equivFun ((hmem_aut s).2 y z)) k
      rw [hfun_eq] at hd_lhs
      exact hd_lhs.unique hd_rhs
    obtain ⟨x₀, hx₀⟩ := genDerivation_eq_ad b hd had_skew hsimple hnonab D hD_der
    refine ⟨x₀, ?_⟩
    have hD_eq : D = matToGenLin b (genAdMatC b x₀) := by
      rw [matToGenLin_genAdMatC]; exact LinearMap.ext fun y ↦ hx₀ y
    have hcol : (genAdMatC b x₀).map Complex.re = X.map Complex.re := by
      refine gen_matrix_eq_of_mulVec_eq fun v ↦ ?_
      set w := b.equivFun.symm v
      have hw : b.equivFun w = v := b.equivFun.apply_symm_apply v
      have heq_w : b.equivFun (matToGenLin b (genAdMatC b x₀) w) = b.equivFun (D w) :=
        congrArg b.equivFun (congrFun (congrArg DFunLike.coe hD_eq.symm) w)
      dsimp only [D] at heq_w
      rw [equivFun_matToGenLin, equivFun_matToGenLin, hw] at heq_w
      exact heq_w
    ext i j; apply Complex.ext
    · exact congrFun (congrFun hcol i) j
    · rw [genAdMatC_apply_im, hX_im]
  · rintro X ⟨x, rfl⟩
    refine ⟨genAdMatC_skew b had_skew x, fun t ↦ (adjointExp b had_skew x t).2⟩

theorem finrank_lieTangent_adjointSubgroup
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    Module.finrank ℝ (lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)) = d := by
  rw [lieTangent_adjointSubgroup_eq b hd had_skew hsimple hnonab,
    finrank_genMatrixLieAlg b hsimple hnonab]

/-- Canonical `d`-dimensional continuous unitary representation of `AdjointCompactGroup b`. -/
def adjointFundRep : ContUnitaryRep (AdjointCompactGroup b) d where
  ρ g := g.1.1
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary g := Matrix.mem_unitaryGroup_iff.mp g.1.2
  ρ_cont i j := by
    have hm : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hm.comp (continuous_subtype_val.comp continuous_subtype_val)

private def genEmbedC (a c : 𝔤) : Fin d → ℂ :=
  fun i ↦ (b.equivFun a i : ℂ) + Complex.I * (b.equivFun c i : ℂ)

private lemma genEmbedC_re_im (v : Fin d → ℂ) :
    genEmbedC b (b.equivFun.symm (fun i ↦ (v i).re))
      (b.equivFun.symm (fun i ↦ (v i).im)) = v := by
  ext i; simp only [genEmbedC, b.equivFun.apply_symm_apply]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (v i)

private lemma genEmbedC_zero : genEmbedC b 0 0 = 0 := by ext i; simp [genEmbedC]

private lemma genEmbedC_add (a₁ c₁ a₂ c₂ : 𝔤) :
    genEmbedC b (a₁ + a₂) (c₁ + c₂) = genEmbedC b a₁ c₁ + genEmbedC b a₂ c₂ := by
  ext i; simp only [genEmbedC, map_add, Pi.add_apply, Complex.ofReal_add]; ring

private lemma genEmbedC_neg (a c : 𝔤) :
    genEmbedC b (-a) (-c) = -genEmbedC b a c := by
  ext i; simp only [genEmbedC, map_neg, Pi.neg_apply, Complex.ofReal_neg]; ring

private lemma genEmbedC_sub (a₁ c₁ a₂ c₂ : 𝔤) :
    genEmbedC b (a₁ - a₂) (c₁ - c₂) = genEmbedC b a₁ c₁ - genEmbedC b a₂ c₂ := by
  ext i; simp only [genEmbedC, map_sub, Pi.sub_apply, Complex.ofReal_sub]; ring

private lemma genEmbedC_real_smul (r : ℝ) (a c : 𝔤) :
    genEmbedC b (r • a) (r • c) = (r : ℂ) • genEmbedC b a c := by
  ext i; simp only [genEmbedC, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

private lemma genEmbedC_I_smul (a c : 𝔤) :
    Complex.I • genEmbedC b a c = genEmbedC b (-c) a := by
  ext i
  simp only [genEmbedC, map_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_neg]
  rw [mul_add, ← mul_assoc, Complex.I_mul_I]; ring

private lemma genEmbedC_adMatC (x a c : 𝔤) :
    (genAdMatC b x).mulVec (genEmbedC b a c) = genEmbedC b ⁅x, a⁆ ⁅x, c⁆ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, genAdMatC, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.map_apply, genEmbedC]
  have ha := congrFun (genAdMatR_mulVec b x a) i
  have hc := congrFun (genAdMatR_mulVec b x c) i
  simp only [Matrix.mulVec, dotProduct] at ha hc
  have hsplit : (∑ j : Fin d, (genAdMatR b x i j : ℂ) *
      ((b.equivFun a j : ℂ) + Complex.I * (b.equivFun c j : ℂ))) =
      (((∑ j : Fin d, genAdMatR b x i j * b.equivFun a j : ℝ) : ℂ) +
        Complex.I * ((∑ j : Fin d, genAdMatR b x i j * b.equivFun c j : ℝ) : ℂ)) := by
    push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  exact congrArg₂ (fun u v : ℝ ↦ (u : ℂ) + Complex.I * (v : ℂ)) ha hc

theorem adjointFundRep_isSubspaceIrreducible
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    IsSubspaceIrreducible (adjointFundRep b) := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨by omega, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hW_cl : IsClosed (W : Set (Fin d → ℂ)) :=
      (W.restrictScalars ℝ).closed_of_finiteDimensional
    have had_inv : ∀ (x : 𝔤) (v : Fin d → ℂ), v ∈ W → (genAdMatC b x).mulVec v ∈ W := by
      intro x v hv
      have hseq_mem : ∀ n : ℕ,
          (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) •
            (((adjointFundRep b).ρ (adjointExp b had_skew x (1 / (n +
                1 : ℝ)))).mulVec v - v) ∈ W := by
        intro n
        exact W.smul_mem _ (W.sub_mem (hW (adjointExp b had_skew x (1 / (n + 1 : ℝ))) v hv) hv)
      have hseq_lim : Tendsto (fun n : ℕ ↦
          (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) •
            (((adjointFundRep b).ρ (adjointExp b had_skew x (1 / (n + 1 : ℝ)))).mulVec v - v))
          atTop (𝓝 ((genAdMatC b x).mulVec v)) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        have hentry : ∀ j : Fin d,
            Tendsto (fun n : ℕ ↦
              (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) *
                (NormedSpace.exp ((1 / (n + 1 : ℝ)) • genAdMatC b x) i j -
                  (1 : Matrix (Fin d) (Fin d) ℂ) i j))
              atTop (𝓝 (genAdMatC b x i j)) := by
          intro j
          have hd0 := hasDerivAt_gen_matrix_exp_entry (genAdMatC b x) 0 i j
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd0
          simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, zero_add] at hd0
          have hnhds : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Filter.Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
          exact (hd0.comp hnhds).congr fun n ↦ by
            dsimp only [Function.comp]; rw [Complex.real_smul, Complex.ofReal_inv]
        have hsum_tend := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦
          (hentry j).mul_const (v j)
        have hgoal_eq : ((genAdMatC b x).mulVec v) i = ∑ j : Fin d, genAdMatC b x i j * v j := rfl
        rw [hgoal_eq]
        refine hsum_tend.congr fun n ↦ ?_
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        change (∑ j : Fin d, (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹ *
            (NormedSpace.exp ((1 / (n + 1 : ℝ)) • genAdMatC b x) i j -
              (1 : Matrix (Fin d) (Fin d) ℂ) i j)) * v j) =
          ((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹ *
            ((NormedSpace.exp ((1 / (n + 1 : ℝ)) • genAdMatC b x)).mulVec v i - v i)
        have hv_id : v i = (1 : Matrix (Fin d) (Fin d) ℂ).mulVec v i := by simp
        conv_rhs => rw [hv_id]
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hW_cl.mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_mem)
    let J₁ : LieIdeal ℝ 𝔤 :=
      { carrier := {a : 𝔤 | ∃ c : 𝔤, genEmbedC b a c ∈ W}
        zero_mem' := ⟨0, by rw [genEmbedC_zero]; exact W.zero_mem⟩
        add_mem' := fun {a₁ a₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
          ⟨c₁ + c₂, by rw [genEmbedC_add]; exact W.add_mem hc₁ hc₂⟩
        smul_mem' := fun r {a} ⟨c, hc⟩ ↦
          ⟨r • c, by rw [genEmbedC_real_smul]; exact W.smul_mem (r : ℂ) hc⟩
        lie_mem := fun {x a} ⟨c, hc⟩ ↦
          ⟨⁅x, c⁆, by rw [← genEmbedC_adMatC]; exact had_inv x _ hc⟩ }
    have hJ₁_ne_bot : J₁ ≠ ⊥ := by
      obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      set a := b.equivFun.symm (fun i ↦ (v i).re)
      set c := b.equivFun.symm (fun i ↦ (v i).im)
      have hv_eq : genEmbedC b a c = v := genEmbedC_re_im b v
      by_cases ha0 : a = 0
      · have hc0 : c ≠ 0 := fun hc ↦ hv_ne (by rw [← hv_eq, ha0, hc, genEmbedC_zero])
        intro hJbot
        have hc_mem : c ∈ J₁ := by
          change ∃ c₀ : 𝔤, genEmbedC b c c₀ ∈ W
          refine ⟨0, ?_⟩
          have h1 : genEmbedC b 0 c ∈ W := by rw [← ha0, hv_eq]; exact hvW
          have h2 : (-Complex.I) • genEmbedC b 0 c = genEmbedC b c 0 := by
            rw [neg_smul, genEmbedC_I_smul, ← genEmbedC_neg, neg_neg, neg_zero]
          rw [← h2]; exact W.smul_mem (-Complex.I) h1
        rw [hJbot, LieSubmodule.mem_bot] at hc_mem
        exact hc0 hc_mem
      · intro hJbot
        have ha_mem : a ∈ J₁ := ⟨c, hv_eq.symm ▸ hvW⟩
        rw [hJbot, LieSubmodule.mem_bot] at ha_mem
        exact ha0 ha_mem
    have hJ₁_top : J₁ = ⊤ := (hsimple J₁).resolve_left hJ₁_ne_bot
    let J₀ : LieIdeal ℝ 𝔤 :=
      { carrier := {a : 𝔤 | genEmbedC b a 0 ∈ W}
        zero_mem' := by change genEmbedC b 0 0 ∈ W; rw [genEmbedC_zero]; exact W.zero_mem
        add_mem' := fun {a₁ a₂} h₁ h₂ ↦ by
          change genEmbedC b (a₁ + a₂) 0 ∈ W
          have := W.add_mem h₁ h₂; rwa [← genEmbedC_add, add_zero] at this
        smul_mem' := fun r {a} h ↦ by
          change genEmbedC b (r • a) 0 ∈ W
          have := W.smul_mem (r : ℂ) h; rwa [← genEmbedC_real_smul, smul_zero] at this
        lie_mem := fun {x a} h ↦ by
          change genEmbedC b ⁅x, a⁆ 0 ∈ W
          have := had_inv x _ h; rwa [genEmbedC_adMatC, lie_zero] at this }
    rcases hsimple J₀ with hJ₀_bot | hJ₀_top
    · exfalso
      have huniq : ∀ (a c₁ c₂ : 𝔤),
          genEmbedC b a c₁ ∈ W → genEmbedC b a c₂ ∈ W → c₁ = c₂ := by
        intro a c₁ c₂ h₁ h₂
        have hdiff : genEmbedC b 0 (c₁ - c₂) ∈ W := by
          have := W.sub_mem h₁ h₂; rwa [← genEmbedC_sub, sub_self] at this
        have hreal : genEmbedC b (c₁ - c₂) 0 ∈ W := by
          have h2 : (-Complex.I) • genEmbedC b 0 (c₁ - c₂) = genEmbedC b (c₁ - c₂) 0 := by
            rw [neg_smul, genEmbedC_I_smul, ← genEmbedC_neg, neg_neg, neg_zero]
          rw [← h2]; exact W.smul_mem (-Complex.I) hdiff
        have hmem0 : c₁ - c₂ ∈ J₀ := hreal
        rw [hJ₀_bot, LieSubmodule.mem_bot] at hmem0
        exact sub_eq_zero.mp hmem0
      have hex : ∀ a : 𝔤, ∃ c : 𝔤, genEmbedC b a c ∈ W := fun a ↦ by
        have ha : a ∈ J₁ := by rw [hJ₁_top]; trivial
        exact ha
      let J_map : 𝔤 →ₗ[ℝ] 𝔤 :=
        { toFun := fun a ↦ Classical.choose (hex a)
          map_add' := fun a₁ a₂ ↦ by
            refine huniq (a₁ + a₂) _ _ (Classical.choose_spec (hex (a₁ + a₂))) ?_
            rw [genEmbedC_add]
            exact W.add_mem (Classical.choose_spec (hex a₁)) (Classical.choose_spec (hex a₂))
          map_smul' := fun r a ↦ by
            refine huniq (r • a) _ _ (Classical.choose_spec (hex (r • a))) ?_
            change genEmbedC b (r • a) (r • Classical.choose (hex a)) ∈ W
            rw [genEmbedC_real_smul]
            exact W.smul_mem (r : ℂ) (Classical.choose_spec (hex a)) }
      have hJ_mem : ∀ a : 𝔤, genEmbedC b a (J_map a) ∈ W := fun a ↦ Classical.choose_spec (hex a)
      have hJ_sq : ∀ a : 𝔤, J_map (J_map a) = -a := by
        intro a
        have h1 : genEmbedC b (-J_map a) a ∈ W := by
          rw [← genEmbedC_I_smul]; exact W.smul_mem Complex.I (hJ_mem a)
        have h2 : J_map (-J_map a) = a := huniq (-J_map a) _ _ (hJ_mem (-J_map a)) h1
        rw [map_neg] at h2; exact neg_eq_iff_eq_neg.mp h2
      have hJ_lie : ∀ x a : 𝔤, J_map ⁅x, a⁆ = ⁅x, J_map a⁆ := fun x a ↦
        huniq ⁅x, a⁆ _ _ (hJ_mem ⁅x, a⁆)
          (by rw [← genEmbedC_adMatC]; exact had_inv x _ (hJ_mem a))
      have had_J_sq : ∀ x : 𝔤,
          LieAlgebra.ad ℝ 𝔤 (J_map x) ∘ₗ LieAlgebra.ad ℝ 𝔤 (J_map x) =
            -(LieAlgebra.ad ℝ 𝔤 x ∘ₗ LieAlgebra.ad ℝ 𝔤 x) := by
        intro x; refine LinearMap.ext fun a ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LieAlgebra.ad_apply]
        have hJx : ∀ u : 𝔤, ⁅J_map x, u⁆ = J_map ⁅x, u⁆ := fun u ↦ by
          have hsk1 : ⁅J_map x, u⁆ = -⁅u, J_map x⁆ := (lie_skew (J_map x) u).symm
          have hsk2 : -⁅u, x⁆ = ⁅x, u⁆ := lie_skew x u
          rw [hsk1, ← hJ_lie u x, ← map_neg, hsk2]
        rw [hJx, hJx, ← hJ_lie x ⁅x, a⁆, hJ_sq]
      set x₀ : 𝔤 := b 0
      have hx₀_ne : x₀ ≠ 0 := b.ne_zero 0
      have hJx₀_ne : J_map x₀ ≠ 0 := by
        intro h0
        have := congrArg J_map h0
        rw [map_zero, hJ_sq] at this
        exact hx₀_ne (neg_eq_zero.mp this)
      have hkill_rel : _root_.killingForm ℝ 𝔤 (J_map x₀) (J_map x₀) =
          -_root_.killingForm ℝ 𝔤 x₀ x₀ := by
        rw [_root_.killingForm_apply_apply, _root_.killingForm_apply_apply, had_J_sq, map_neg]
      have hk1 := genKillingForm_neg_of_ne_zero b had_skew hsimple hnonab hx₀_ne
      have hk2 := genKillingForm_neg_of_ne_zero b had_skew hsimple hnonab hJx₀_ne
      linarith
    · rw [eq_top_iff]; intro v _
      set a := b.equivFun.symm (fun i ↦ (v i).re)
      set c := b.equivFun.symm (fun i ↦ (v i).im)
      have ha0 : a ∈ J₀ := by rw [hJ₀_top]; trivial
      have hc0 : c ∈ J₀ := by rw [hJ₀_top]; trivial
      have haW : genEmbedC b a 0 ∈ W := ha0
      have hcW : genEmbedC b c 0 ∈ W := hc0
      have hIcW : genEmbedC b 0 c ∈ W := by
        have h := W.smul_mem Complex.I hcW; rwa [genEmbedC_I_smul, neg_zero] at h
      have hsum := W.add_mem haW hIcW
      rw [← genEmbedC_add, add_zero, zero_add, genEmbedC_re_im] at hsum
      exact hsum

def adjointGaugeCarrier
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    CompactNonAbelianGaugeCarrier (AdjointCompactGroup b) d where
  rep := adjointFundRep b
  two_le_dim := hd
  subspace_irred := adjointFundRep_isSubspaceIrreducible b hd had_skew hsimple hnonab

private lemma adjointCompactGroup_conj_adMatC (g : AdjointCompactGroup b) (Y : 𝔤) :
    g.1.1 * genAdMatC b Y * (g⁻¹).1.1 = genAdMatC b (matToGenLin b g.1.1 Y) := by
  rcases g.2 with ⟨ag, _, hag⟩
  have hg_im : ∀ i j : Fin d, (g.1.1 i j).im = 0 := by rw [← hag]; exact ag.2.1
  have hg_aut : ∀ x y : 𝔤,
      matToGenLin b g.1.1 ⁅x, y⁆ = ⁅matToGenLin b g.1.1 x, matToGenLin b g.1.1 y⁆ := by
    rw [← hag]; exact ag.2.2
  rcases (g⁻¹).2 with ⟨ag_inv, _, hag_inv⟩
  have hginv_im : ∀ i j : Fin d, ((g⁻¹).1.1 i j).im = 0 := by rw [← hag_inv]; exact ag_inv.2.1
  have hprod_im : ∀ i j : Fin d, ((g.1.1 * genAdMatC b Y * (g⁻¹).1.1) i j).im = 0 := by
    intro i j
    set M1 : Matrix (Fin d) (Fin d) ℂ := g.1.1 * genAdMatC b Y
    have h1_im : ∀ p q : Fin d, (M1 p q).im = 0 := fun p q ↦ by
      dsimp only [M1]
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hg_im, genAdMatC_apply_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    change ((M1 * (g⁻¹).1.1) i j).im = 0
    simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, h1_im, hginv_im,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hlin_eq : matToGenLin b (g.1.1 * genAdMatC b Y * (g⁻¹).1.1) =
      matToGenLin b (genAdMatC b (matToGenLin b g.1.1 Y)) := by
    have h1_im : ∀ p q : Fin d, ((g.1.1 * genAdMatC b Y) p q).im = 0 := fun p q ↦ by
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hg_im, genAdMatC_apply_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    rw [matToGenLin_mul_of_im_zero b h1_im hginv_im,
      matToGenLin_mul_of_im_zero b hg_im (genAdMatC_apply_im b Y),
      matToGenLin_genAdMatC, matToGenLin_genAdMatC]
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hg_aut]
    have hcancel : matToGenLin b g.1.1 (matToGenLin b (g⁻¹).1.1 z) = z := by
      have h := matToGenLin_mul_of_im_zero b hg_im hginv_im
      have hm : g.1.1 * (g⁻¹).1.1 = 1 := by change (g * g⁻¹).1.1 = 1; simp
      rw [hm, matToGenLin_one] at h
      exact congrFun (congrArg DFunLike.coe h.symm) z
    rw [hcancel]
  have hcol : (g.1.1 * genAdMatC b Y * (g⁻¹).1.1).map Complex.re =
      (genAdMatC b (matToGenLin b g.1.1 Y)).map Complex.re := by
    refine gen_matrix_eq_of_mulVec_eq fun v ↦ ?_
    set w := b.equivFun.symm v
    have hw : b.equivFun w = v := b.equivFun.apply_symm_apply v
    have heq_w := congrArg b.equivFun (congrFun (congrArg DFunLike.coe hlin_eq) w)
    rw [equivFun_matToGenLin, equivFun_matToGenLin, hw] at heq_w
    exact heq_w
  ext i j; apply Complex.ext
  · exact congrFun (congrFun hcol i) j
  · rw [hprod_im, genAdMatC_apply_im]

private lemma adjointCompactGroup_conj_exp (g : AdjointCompactGroup b) (M : Matrix (Fin d) (Fin
    d) ℂ) :
    g.1.1 * NormedSpace.exp M * (g⁻¹).1.1 = NormedSpace.exp (g.1.1 * M * (g⁻¹).1.1) := by
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
    { val := g.1.1
      inv := (g⁻¹).1.1
      val_inv := by change (g * g⁻¹).1.1 = 1; simp
      inv_val := by change (g⁻¹ * g).1.1 = 1; simp }
  exact (Matrix.exp_units_conj u M).symm

theorem adjointCompactGroup_center_eq_bot
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    Subgroup.center (AdjointCompactGroup b) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Subgroup.mem_bot]
  rcases z.2 with ⟨az, _, haz⟩
  have hz_im : ∀ i j : Fin d, (z.1.1 i j).im = 0 := by rw [← haz]; exact az.2.1
  have hcomm_ad : ∀ x : 𝔤, matToGenLin b z.1.1 x = x := by
    intro x
    have hmat_comm : z.1.1 * genAdMatC b x * (z⁻¹).1.1 = genAdMatC b x := by
      have hexp_eq : ∀ s : ℝ, NormedSpace.exp (s • (z.1.1 * genAdMatC b x * (z⁻¹).1.1)) =
          NormedSpace.exp (s • genAdMatC b x) := by
        intro s
        have h1 : s • (z.1.1 * genAdMatC b x * (z⁻¹).1.1) =
            z.1.1 * (s • genAdMatC b x) * (z⁻¹).1.1 := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        rw [h1, ← adjointCompactGroup_conj_exp]
        have hzc : z * adjointExp b had_skew x s * z⁻¹ = adjointExp b had_skew x s := by
          have hc := (Subgroup.mem_center_iff.mp hz (adjointExp b had_skew x s)).symm
          calc z * adjointExp b had_skew x s * z⁻¹ = adjointExp b had_skew x s * z * z⁻¹ :=
              by rw [hc]
            _ = adjointExp b had_skew x s := by rw [mul_assoc, mul_inv_cancel, mul_one]
        exact congrArg (fun g : AdjointCompactGroup b ↦ g.1.1) hzc
      ext i j
      have hd1 := hasDerivAt_gen_matrix_exp_entry (z.1.1 * genAdMatC b x * (z⁻¹).1.1) 0 i j
      have hd2 := hasDerivAt_gen_matrix_exp_entry (genAdMatC b x) 0 i j
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hd1 hd2
      have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (z.1.1 * genAdMatC b x * (z⁻¹).1.1)) i j) =
          fun s : ℝ ↦ NormedSpace.exp (s • genAdMatC b x) i j := by
        ext s; rw [hexp_eq s]
      rw [hfun] at hd1
      exact hd1.unique hd2
    rw [adjointCompactGroup_conj_adMatC] at hmat_comm
    exact genAdMatC_injective b hsimple hnonab hmat_comm
  have hcol : z.1.1.map Complex.re = (1 : Matrix (Fin d) (Fin d) ℂ).map Complex.re := by
    refine gen_matrix_eq_of_mulVec_eq fun v ↦ ?_
    set w := b.equivFun.symm v
    have hw : b.equivFun w = v := b.equivFun.apply_symm_apply v
    have heq_w := congrArg b.equivFun (hcomm_ad w)
    rw [equivFun_matToGenLin, hw] at heq_w
    rw [heq_w, one_map_re_gen, Matrix.one_mulVec]
  apply adjointCompactGroup_ext; ext i j; apply Complex.ext
  · exact congrFun (congrFun hcol i) j
  · change (z.1.1 i j).im = ((1 : Matrix (Fin d) (Fin d) ℂ) i j).im
    rw [hz_im, one_im_zero_gen]

theorem adjointCompactGroup_center_card
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    Nat.card (Subgroup.center (AdjointCompactGroup b)) = 1 := by
  rw [adjointCompactGroup_center_eq_bot b had_skew hsimple hnonab]
  exact Subgroup.card_bot

private lemma exists_invGenAdMatC
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    ∃ invMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] 𝔤,
      (∀ x : 𝔤, invMap (genAdMatC b x) = x) ∧
      (∀ M₁ M₂ : Matrix (Fin d) (Fin d) ℂ,
        M₁.map Complex.re = M₂.map Complex.re → invMap M₁ = invMap M₂) := by
  obtain ⟨κ, hκ_pos, hkill⟩ := exists_killing_scalar_of_simple b hd had_skew hsimple hnonab
  let invMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] 𝔤 :=
    { toFun := fun M ↦ (-1 / κ : ℝ) • ∑ i : Fin d,
        ((genAdMatR b (b i) * M.map Complex.re).trace) • b i
      map_add' := fun M₁ M₂ ↦ by
        have hre : (M₁ + M₂).map Complex.re = M₁.map Complex.re + M₂.map Complex.re := by
          ext p q; simp
        rw [hre]
        have hsum : (∑ i : Fin d,
            ((genAdMatR b (b i) * (M₁.map Complex.re + M₂.map Complex.re)).trace) • b i) =
            (∑ i : Fin d, ((genAdMatR b (b i) * M₁.map Complex.re).trace) • b i) +
              (∑ i : Fin d, ((genAdMatR b (b i) * M₂.map Complex.re).trace) • b i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, Matrix.trace_add, add_smul]
        rw [hsum, smul_add]
      map_smul' := fun r M ↦ by
        have hre : (r • M).map Complex.re = r • M.map Complex.re := by
          ext p q; simp [Complex.real_smul]
        rw [hre, RingHom.id_apply, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.mul_smul_comm, Matrix.trace_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring }
  refine ⟨invMap, fun x ↦ ?_, fun M₁ M₂ hM ↦ ?_⟩
  · dsimp only [invMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hre : (genAdMatC b x).map Complex.re = genAdMatR b x := by
      ext p q; exact genAdMatC_apply_re b x p q
    rw [hre]
    have htr : ∀ i : Fin d,
        (genAdMatR b (b i) * genAdMatR b x).trace = -κ * b.equivFun x i := by
      intro i
      rw [← genKillingForm_eq_trace_adMatR b (b i) x, hkill (b i) x]
      have hbi : b.equivFun (b i) = Pi.single i 1 := by
        ext r; simp [Pi.single_apply, eq_comm]
      rw [hbi, single_dotProduct, one_mul]
    simp_rw [htr]
    apply b.equivFun.injective; ext k
    simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · have hbk : b.equivFun (b k) k = 1 := by simp
      rw [hbk]; field_simp [hκ_pos.ne']
    · intro i _ hik
      have hbi : b.equivFun (b i) k = 0 := by simp [hik]
      rw [hbi]; ring
    · intro h; exact absurd (Finset.mem_univ k) h
  · dsimp only [invMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [hM]

private lemma exists_projLie_injective_radius_gen :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ u₁ u₂ : AdjointCompactGroup b,
      frobNorm (u₁.1.1 - 1) < δ₁ → frobNorm (u₂.1.1 - 1) < δ₁ →
      projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (u₁.1.1 - 1) =
        projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (u₂.1.1 - 1) →
      u₁ = u₂ := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ :=
    exists_ball_subset_exp_lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)
  refine ⟨min (δ₀ / 4) (1 / 40), lt_min (by positivity) (by norm_num),
    fun u₁ u₂ hu₁ hu₂ hproj ↦ ?_⟩
  set δ₁ := min (δ₀ / 4) (1 / 40)
  have hδ₁_lt_δ₀ : 2 * δ₁ < δ₀ := by have := min_le_left (δ₀ / 4) (1 / 40); linarith
  have hδ₁_le : δ₁ ≤ 1 / 40 := min_le_right _ _
  set w : AdjointCompactGroup b := u₁ * u₂⁻¹
  have hw_diff : w.1.1 - 1 = (u₁.1.1 - u₂.1.1) * (u₂⁻¹).1 := by
    have hmul : u₂.1.1 * (u₂⁻¹).1.1 = 1 := by change (u₂ * u₂⁻¹).1.1 = 1; simp
    calc w.1.1 - 1 = u₁.1.1 * (u₂⁻¹).1.1 - u₂.1.1 * (u₂⁻¹).1.1 := by rw [hmul]; rfl
      _ = (u₁.1.1 - u₂.1.1) * (u₂⁻¹).1 := by rw [Matrix.sub_mul]
  have hw_norm : frobNorm (w.1.1 - 1) < 2 * δ₁ := by
    rw [hw_diff, frobNorm_unitary_mul_right _ (u₂⁻¹).1]
    have htri : u₁.1.1 - u₂.1.1 = (u₁.1.1 - 1) - (u₂.1.1 - 1) := by ext i j; simp
    rw [htri]; linarith [frobNorm_sub_le (u₁.1.1 - 1) (u₂.1.1 - 1)]
  obtain ⟨P, hP_mem, hP_le, hw_exp⟩ := hsurj w.1 w.2 (hw_norm.trans hδ₁_lt_δ₀)
  have hP_tenth : frobNorm P ≤ 1 / 10 := by linarith
  have hexp_rem : frobNorm (NormedSpace.exp P - 1 - P) ≤ 2 * frobNorm P ^ 2 := by
    have hr := exp_sub_one_sub_self_bound P
    have hexp2 : Real.exp (frobNorm P) ≤ 2 := by
      have h1 : Real.exp (-(frobNorm P)) ≥ 1 - frobNorm P := by
        linarith [Real.add_one_le_exp (-(frobNorm P))]
      have hmul : Real.exp (frobNorm P) * (1 - frobNorm P) ≤ 1 := by
        calc Real.exp (frobNorm P) * (1 - frobNorm P)
            ≤ Real.exp (frobNorm P) * Real.exp (-(frobNorm P)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (frobNorm P)]
    calc frobNorm (NormedSpace.exp P - 1 - P)
        ≤ frobNorm P ^ 2 * Real.exp (frobNorm P) := hr
      _ ≤ frobNorm P ^ 2 * 2 := mul_le_mul_of_nonneg_left hexp2 (sq_nonneg _)
      _ = 2 * frobNorm P ^ 2 := by ring
  have hexp_sub1 : frobNorm (NormedSpace.exp P - 1) ≤ 2 * frobNorm P := by
    have hid : NormedSpace.exp P - 1 = P + (NormedSpace.exp P - 1 - P) := by ext i j; simp
    rw [hid]; nlinarith [frobNorm_add_le P (NormedSpace.exp P - 1 - P), frobNorm_nonneg P]
  have hu_diff : u₁.1.1 - u₂.1.1 =
      P + ((NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := by
    have hw_val : w.1.1 = NormedSpace.exp P := congrArg Subtype.val hw_exp
    have hu₁_eq : u₁.1.1 = w.1.1 * u₂.1.1 := by
      change u₁.1.1 = (u₁ * u₂⁻¹ * u₂).1.1; rw [inv_mul_cancel_right]
    rw [hu₁_eq, hw_val, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hproj0 : projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (u₁.1.1 - u₂.1.1) =
      0 := by
    have heq : u₁.1.1 - u₂.1.1 = (u₁.1.1 - 1) - (u₂.1.1 - 1) := by ext i j; simp
    rw [heq, projLie_sub, hproj, sub_self]
  have hprojP : projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) P = P := by
    have horth := projLie_orth (adjointSubgroup b) (isClosed_adjointSubgroup b) P
      (P - projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) P)
      ((lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)).sub_mem hP_mem (projLie_mem
          _ _ P))
    rw [frobInner_self_eq_frobNorm_sq] at horth
    exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))).symm
  have hP_eq_neg_proj : P = -projLie (adjointSubgroup b) (isClosed_adjointSubgroup b)
      ((NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := by
    set R := (NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)
    have hsub : projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (u₁.1.1 - u₂.1.1) -
        projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) R =
        projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) P := by
      have hdiff_R : (u₁.1.1 - u₂.1.1) - R = P := by rw [hu_diff]; ext i j; simp
      rw [← projLie_sub, hdiff_R]
    rw [hproj0, zero_sub, hprojP] at hsub
    exact hsub.symm
  have hP_bound : frobNorm P ≤ (1 / 2 : ℝ) * frobNorm P := by
    set R := (NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)
    have hn1 : frobNorm P =
        frobNorm (projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) R) := by
      conv_lhs => rw [hP_eq_neg_proj, frobNorm_neg]
    have hn2 := projLie_frobNorm_le (adjointSubgroup b) (isClosed_adjointSubgroup b) R
    have hn3 := frobNorm_add_le (NormedSpace.exp P - 1 - P) ((NormedSpace.exp P -
        1) * (u₂.1.1 - 1))
    have hn4 : frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1)) ≤ (2 * frobNorm P) * δ₁ :=
      (frobNorm_mul_le _ _).trans (mul_le_mul hexp_sub1 hu₂.le (frobNorm_nonneg _)
        (by linarith [frobNorm_nonneg P]))
    nlinarith [frobNorm_nonneg P]
  have hP0 : P = 0 := frobNorm_eq_zero.mp (by linarith [frobNorm_nonneg P])
  have hw1 : w = 1 := by
    apply adjointCompactGroup_ext
    have hw_val : w.1.1 = NormedSpace.exp P := congrArg Subtype.val hw_exp
    rw [hw_val, hP0, NormedSpace.exp_zero]; rfl
  exact mul_inv_eq_one.mp hw1

private lemma single_factor_lip_bounds_gen {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1) (hB : frobNorm B ≤ 1)
    {ρ s t : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 20) (hs : |s| ≤ ρ) (ht : |t| ≤ ρ) :
    frobNorm (NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) -
        NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B))) ≤ 4 * |s - t| ∧
      frobNorm (NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1) ≤ 4 * |s| ∧
      frobNorm ((NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1 - s • (A - B)) -
        (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B)) - 1 - t • (A - B))) ≤
        16 * ρ * |s - t| := by
  have hsA_tenth : frobNorm (s • A) ≤ 1 / 10 := by
    rw [frobNorm_smul]; nlinarith [abs_nonneg s, frobNorm_nonneg A]
  have htA_tenth : frobNorm (t • A) ≤ 1 / 10 := by
    rw [frobNorm_smul]; nlinarith [abs_nonneg t, frobNorm_nonneg A]
  have hsB_tenth : frobNorm (-(s • B)) ≤ 1 / 10 := by
    rw [frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg s, frobNorm_nonneg B]
  have htB_tenth : frobNorm (-(t • B)) ≤ 1 / 10 := by
    rw [frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg t, frobNorm_nonneg B]
  have h0_tenth : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 10 := by simp
  have hexp_le_two : ∀ {x : ℝ}, x ≤ 1 / 5 → Real.exp x ≤ 2 := fun {x} hx ↦ by
    have h1 : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
    have hmul : Real.exp x * (1 - x) ≤ 1 := by
      calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos x]
  have hdA : frobNorm (s • A - t • A) ≤ |s - t| := by
    rw [← sub_smul, frobNorm_smul]; nlinarith [abs_nonneg (s - t), frobNorm_nonneg A]
  have hdB : frobNorm (-(s • B) - -(t • B)) ≤ |s - t| := by
    have heq : -(s • B) - -(t • B) = -((s - t) • B) := by
      rw [sub_smul]; ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]
      ring
    rw [heq, frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg (s - t), frobNorm_nonneg B]
  have hremA : frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) ≤
      4 * ρ * |s - t| := by
    have hr := exp_sub_exp_sub_linear_bound (s • A) (t • A)
    have hsum_n : frobNorm (s • A) + frobNorm (t • A) ≤ 2 * ρ := by
      rw [frobNorm_smul, frobNorm_smul]; nlinarith [abs_nonneg s, abs_nonneg t, frobNorm_nonneg A]
    have he2 : Real.exp (frobNorm (s • A) + frobNorm (t • A)) ≤ 2 := hexp_le_two (by linarith)
    calc frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A))
        ≤ (frobNorm (s • A) + frobNorm (t • A)) *
            Real.exp (frobNorm (s • A) + frobNorm (t • A)) * frobNorm (s • A - t • A) := hr
      _ ≤ (2 * ρ * 2) * |s - t| :=
          mul_le_mul (mul_le_mul hsum_n he2 (Real.exp_pos _).le (by positivity)) hdA
            (frobNorm_nonneg _) (by positivity)
      _ = 4 * ρ * |s - t| := by ring
  have hremB : frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) -
      (-(s • B) - -(t • B))) ≤ 4 * ρ * |s - t| := by
    have hr := exp_sub_exp_sub_linear_bound (-(s • B)) (-(t • B))
    have hsum_n : frobNorm (-(s • B)) + frobNorm (-(t • B)) ≤ 2 * ρ := by
      rw [frobNorm_neg, frobNorm_neg, frobNorm_smul, frobNorm_smul]
      nlinarith [abs_nonneg s, abs_nonneg t, frobNorm_nonneg B]
    have he2 : Real.exp (frobNorm (-(s • B)) + frobNorm (-(t • B))) ≤ 2 :=
        hexp_le_two (by linarith)
    calc frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) -
        -(t • B)))
        ≤ (frobNorm (-(s • B)) + frobNorm (-(t • B))) *
            Real.exp (frobNorm (-(s • B)) + frobNorm (-(t • B))) *
            frobNorm (-(s • B) - -(t • B)) := hr
      _ ≤ (2 * ρ * 2) * |s - t| :=
          mul_le_mul (mul_le_mul hsum_n he2 (Real.exp_pos _).le (by positivity)) hdB
            (frobNorm_nonneg _) (by positivity)
      _ = 4 * ρ * |s - t| := by ring
  have hlipA : frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A)) ≤
      (3 / 2 : ℝ) * |s - t| :=
    (exp_biLipschitz_tenth hsA_tenth htA_tenth).2.trans (mul_le_mul_of_nonneg_left hdA (by
        positivity))
  have hlipB : frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B))) ≤
      (3 / 2 : ℝ) * |s - t| :=
    (exp_biLipschitz_tenth hsB_tenth htB_tenth).2.trans (mul_le_mul_of_nonneg_left hdB (by
        positivity))
  have heA_s : frobNorm (NormedSpace.exp (s • A) - 1) ≤ (3 / 2 : ℝ) * |s| := by
    have h := (exp_biLipschitz_tenth hsA_tenth h0_tenth).2
    rw [NormedSpace.exp_zero, sub_zero, frobNorm_smul] at h
    nlinarith [abs_nonneg s, frobNorm_nonneg A]
  have heA_t : frobNorm (NormedSpace.exp (t • A) - 1) ≤ (3 / 2 : ℝ) * |t| := by
    have h := (exp_biLipschitz_tenth htA_tenth h0_tenth).2
    rw [NormedSpace.exp_zero, sub_zero, frobNorm_smul] at h
    nlinarith [abs_nonneg t, frobNorm_nonneg A]
  have heB_s : frobNorm (NormedSpace.exp (-(s • B)) - 1) ≤ (3 / 2 : ℝ) * |s| := by
    have h := (exp_biLipschitz_tenth hsB_tenth h0_tenth).2
    rw [NormedSpace.exp_zero, sub_zero, frobNorm_neg, frobNorm_smul] at h
    nlinarith [abs_nonneg s, frobNorm_nonneg B]
  set eAs := NormedSpace.exp (s • A) - 1
  set eAt := NormedSpace.exp (t • A) - 1
  set eBs := NormedSpace.exp (-(s • B)) - 1
  set eBt := NormedSpace.exp (-(t • B)) - 1
  have heA_diff : eAs - eAt = NormedSpace.exp (s • A) - NormedSpace.exp (t • A) := by
    dsimp [eAs, eAt]; ext i j; simp
  have heB_diff : eBs - eBt = NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) := by
    dsimp [eBs, eBt]; ext i j; simp
  have hprod_eq : ∀ (M N : Matrix (Fin d) (Fin d) ℂ),
      M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := fun M N ↦ by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hprod_cross : frobNorm (eAs * eBs - eAt * eBt) ≤ 6 * ρ * |s - t| := by
    have hbilin : ∀ X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ,
        X₁ * Y₁ - X₂ * Y₂ = (X₁ - X₂) * Y₁ + X₂ * (Y₁ - Y₂) := fun X₁ X₂ Y₁ Y₂ ↦ by
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    have hid : eAs * eBs - eAt * eBt = (eAs - eAt) * eBs + eAt * (eBs - eBt) :=
      hbilin eAs eAt eBs eBt
    rw [hid]
    have hm1 := frobNorm_add_le ((eAs - eAt) * eBs) (eAt * (eBs - eBt))
    have hm2 : frobNorm ((eAs - eAt) * eBs) ≤ ((3 / 2 : ℝ) * |s - t|) * ((3 / 2 : ℝ) * ρ) :=
      (frobNorm_mul_le _ _).trans
        (mul_le_mul (by rwa [heA_diff]) (heB_s.trans (by linarith)) (frobNorm_nonneg _) (by
            positivity))
    have hm3 : frobNorm (eAt * (eBs - eBt)) ≤ ((3 / 2 : ℝ) * ρ) * ((3 / 2 : ℝ) * |s - t|) :=
      (frobNorm_mul_le _ _).trans
        (mul_le_mul (heA_t.trans (by linarith)) (by rwa [heB_diff]) (frobNorm_nonneg _) (by
            positivity))
    nlinarith [abs_nonneg (s - t)]
  refine ⟨?_, ?_, ?_⟩
  · have hid : NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) -
        NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B)) =
        (eAs - eAt) + (eBs - eBt) + (eAs * eBs - eAt * eBt) := by
      have h1 := hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))
      have h2 := hprod_eq (NormedSpace.exp (t • A)) (NormedSpace.exp (-(t • B)))
      change _ = (eAs - eAt) + (eBs - eBt) + (eAs * eBs - eAt * eBt)
      ext i j
      have h1ij := congrFun (congrFun h1 i) j
      have h2ij := congrFun (congrFun h2 i) j
      dsimp only [eAs, eAt, eBs, eBt] at h1ij h2ij ⊢
      simp only [Matrix.sub_apply, Matrix.add_apply] at h1ij h2ij ⊢
      linear_combination h1ij - h2ij
    rw [hid]
    have ht1 := frobNorm_add_le ((eAs - eAt) + (eBs - eBt)) (eAs * eBs - eAt * eBt)
    have ht2 := frobNorm_add_le (eAs - eAt) (eBs - eBt)
    have hlipA' : frobNorm (eAs - eAt) ≤ (3 / 2 : ℝ) * |s - t| := by rwa [heA_diff]
    have hlipB' : frobNorm (eBs - eBt) ≤ (3 / 2 : ℝ) * |s - t| := by rwa [heB_diff]
    have hρ_st : 6 * ρ * |s - t| ≤ (3 / 10 : ℝ) * |s - t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (s - t))
    linarith [abs_nonneg (s - t)]
  · rw [hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))]
    have ht1 := frobNorm_add_le (eAs + eBs) (eAs * eBs)
    have ht2 := frobNorm_add_le eAs eBs
    have hm : frobNorm (eAs * eBs) ≤ ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ) :=
      (frobNorm_mul_le _ _).trans (mul_le_mul heA_s (heB_s.trans (by linarith))
        (frobNorm_nonneg _) (by linarith [abs_nonneg s]))
    have hρ_s : ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ) ≤ (9 / 80 : ℝ) * |s| := by
      have h1 : (3 / 2 : ℝ) * ρ ≤ 3 / 40 := by linarith
      calc ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ)
          ≤ ((3 / 2 : ℝ) * |s|) * (3 / 40) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (9 / 80 : ℝ) * |s| := by ring
    linarith [abs_nonneg s]
  · have hid : (NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1 - s • (A - B)) -
        (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • B)) - 1 - t • (A - B)) =
        (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) +
          (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) - -(t • B))) +
          (eAs * eBs - eAt * eBt) := by
      have h1 := hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))
      have h2 := hprod_eq (NormedSpace.exp (t • A)) (NormedSpace.exp (-(t • B)))
      ext i j
      have h1ij := congrFun (congrFun h1 i) j
      have h2ij := congrFun (congrFun h2 i) j
      dsimp only [eAs, eAt, eBs, eBt] at h1ij h2ij ⊢
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul] at h1ij h2ij ⊢
      linear_combination h1ij - h2ij
    rw [hid]
    have ht1 := frobNorm_add_le
      ((NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) +
        (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) - -(t • B))))
      (eAs * eBs - eAt * eBt)
    have ht2 := frobNorm_add_le
      (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A))
      (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) - (-(s • B) - -(t • B)))
    have hsum14 : 4 * ρ * |s - t| + 4 * ρ * |s - t| + 6 * ρ * |s - t| ≤ 16 * ρ * |s - t| := by
      have hnn : 0 ≤ ρ * |s - t| := mul_nonneg hρ0 (abs_nonneg (s - t))
      linarith
    exact (ht1.trans (add_le_add (ht2.trans (add_le_add hremA hremB)) hprod_cross)).trans hsum14

private lemma adjointCompactGroup_normal_span_basis
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (N : Subgroup (AdjointCompactGroup b)) (hN : N.Normal) (hbot : N ≠ ⊥) :
    ∃ (b_N : Module.Basis (Fin d) ℝ 𝔤)
      (nk : Fin d → AdjointCompactGroup b) (Xk : Fin d → 𝔤),
      (∀ k : Fin d, nk k ∈ N) ∧
      (∀ k : Fin d, Xk k - matToGenLin b (nk k).1.1 (Xk k) = b_N k) := by
  have : FiniteDimensional ℝ 𝔤 := Module.Finite.of_basis b
  have hex_g₀ : ∃ g₀ ∈ N, g₀ ≠ 1 := by
    by_contra hall; apply hbot; rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
    by_contra hg1; exact hall ⟨g, hg, hg1⟩
  obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := hex_g₀
  have hex_x₀ : ∃ x₀ : 𝔤, x₀ - matToGenLin b g₀.1.1 x₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hg₀_ne
    rcases g₀.2 with ⟨ag, _, hag⟩
    have hg_im : ∀ i j : Fin d, (g₀.1.1 i j).im = 0 := by rw [← hag]; exact ag.2.1
    have hcol : g₀.1.1.map Complex.re = (1 : Matrix (Fin d) (Fin d) ℂ).map Complex.re := by
      refine gen_matrix_eq_of_mulVec_eq fun v ↦ ?_
      set w := b.equivFun.symm v
      have hw : b.equivFun w = v := b.equivFun.apply_symm_apply v
      have hw_eq : matToGenLin b g₀.1.1 w = w := (sub_eq_zero.mp (hall w)).symm
      have heq_w := congrArg b.equivFun hw_eq
      rw [equivFun_matToGenLin, hw] at heq_w
      rw [heq_w, one_map_re_gen, Matrix.one_mulVec]
    apply adjointCompactGroup_ext; ext i j; apply Complex.ext
    · exact congrFun (congrFun hcol i) j
    · change (g₀.1.1 i j).im = ((1 : Matrix (Fin d) (Fin d) ℂ) i j).im
      rw [hg_im, one_im_zero_gen]
  obtain ⟨x₀, hx₀_ne⟩ := hex_x₀
  let S_gen : Set 𝔤 := {w : 𝔤 | ∃ n ∈ N, ∃ x : 𝔤, w = x - matToGenLin b n.1.1 x}
  set W_N : Submodule ℝ 𝔤 := Submodule.span ℝ S_gen
  set W_coord : Submodule ℝ (Fin d → ℝ) := W_N.map b.equivFun.toLinearMap
  have hWcoord_cl : IsClosed (W_coord : Set (Fin d → ℝ)) := W_coord.closed_of_finiteDimensional
  have hWN_lie : ∀ (y : 𝔤) {w : 𝔤}, w ∈ W_N → ⁅y, w⁆ ∈ W_N := by
    intro y w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro w₀ ⟨n, hn, x, rfl⟩
      set w₀ := x - matToGenLin b n.1.1 x
      have hseq_mem : ∀ k : ℕ,
          b.equivFun ((1 / (k + 1 : ℝ) : ℝ)⁻¹ •
            (matToGenLin b (adjointExp b had_skew y (1 / (k +
                1 : ℝ))).1.1 w₀ - w₀)) ∈ W_coord := by
        intro k
        set u := adjointExp b had_skew y (1 / (k + 1 : ℝ))
        set n' := u * n * u⁻¹
        have hn' : n' ∈ N := hN.conj_mem n hn u
        have hu_im : ∀ i j : Fin d, (u.1.1 i j).im = 0 := by
          rcases u.2 with ⟨au, _, hau⟩; rw [← hau]; exact au.2.1
        have hn_im : ∀ i j : Fin d, (n.1.1 i j).im = 0 := by
          rcases n.2 with ⟨an, _, han⟩; rw [← han]; exact an.2.1
        have hn'_im : ∀ i j : Fin d, (n'.1.1 i j).im = 0 := by
          rcases n'.2 with ⟨an', _, han'⟩; rw [← han']; exact an'.2.1
        have hconj_act : matToGenLin b u.1.1 (matToGenLin b n.1.1 x) =
            matToGenLin b n'.1.1 (matToGenLin b u.1.1 x) := by
          rw [← LinearMap.comp_apply, ← matToGenLin_mul_of_im_zero b hu_im hn_im,
            ← LinearMap.comp_apply, ← matToGenLin_mul_of_im_zero b hn'_im hu_im]
          have hmul : n' * u = u * n := by dsimp [n']; group
          have hmat : (n'.1.1 : Matrix (Fin d) (Fin d) ℂ) * u.1.1 = u.1.1 * n.1.1 :=
            congrArg (fun g : AdjointCompactGroup b ↦ g.1.1) hmul
          rw [← hmat]
        have hmem_u : matToGenLin b u.1.1 w₀ ∈ W_N := by
          dsimp only [w₀]; rw [map_sub, hconj_act]
          exact Submodule.subset_span ⟨n', hn', matToGenLin b u.1.1 x, rfl⟩
        exact ⟨_, W_N.smul_mem _ (W_N.sub_mem hmem_u (Submodule.subset_span ⟨n, hn, x, rfl⟩)),
            rfl⟩
      have hcoord : Tendsto (fun k : ℕ ↦
          b.equivFun ((1 / (k + 1 : ℝ) : ℝ)⁻¹ •
            (matToGenLin b (adjointExp b had_skew y (1 / (k + 1 : ℝ))).1.1 w₀ - w₀)))
          atTop (𝓝 (b.equivFun ⁅y, w₀⁆)) := by
        refine tendsto_pi_nhds.mpr fun p ↦ ?_
        have hentry : ∀ q : Fin d,
            Tendsto (fun k : ℕ ↦
              (1 / (k + 1 : ℝ) : ℝ)⁻¹ *
                ((NormedSpace.exp ((1 / (k + 1 : ℝ)) • genAdMatC b y) p q).re -
                  ((1 : Matrix (Fin d) (Fin d) ℂ) p q).re))
              atTop (𝓝 (genAdMatR b y p q)) := by
          intro q
          have hd0 := hasDerivAt_re_gen (hasDerivAt_gen_matrix_exp_entry (genAdMatC b y) 0 p q)
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd0
          simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, zero_add,
            genAdMatC_apply_re] at hd0
          have hnhds : Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Filter.Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩
          exact (hd0.comp hnhds).congr fun k ↦ by dsimp only [Function.comp]; rfl
        have hsum_t := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun q _ ↦
          (hentry q).mul_const (b.equivFun w₀ q)
        have hgoal : b.equivFun ⁅y, w₀⁆ p = ∑ q : Fin d, genAdMatR b y p q * b.equivFun w₀ q := by
          rw [← genAdMatR_mulVec]; rfl
        rw [hgoal]
        refine hsum_t.congr fun k ↦ ?_
        simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hw₀_id : b.equivFun w₀ p =
            ∑ q : Fin d, ((1 : Matrix (Fin d) (Fin d) ℂ) p q).re * b.equivFun w₀ q := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hqp; simp [Matrix.one_apply_ne (Ne.symm hqp)]
          · intro h; exact absurd (Finset.mem_univ p) h
        have hexp_act : b.equivFun (matToGenLin b (adjointExp b had_skew y (1 / (k +
            1 : ℝ))).1.1 w₀) p =
            ∑ q : Fin d, (NormedSpace.exp ((1 / (k + 1 : ℝ)) • genAdMatC b y) p q).re *
              b.equivFun w₀ q := by
          rw [equivFun_matToGenLin]; simp [adjointExp, Matrix.mulVec, dotProduct]
        rw [hexp_act, hw₀_id, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      rcases hWcoord_cl.mem_of_tendsto hcoord (Filter.Eventually.of_forall hseq_mem) with
        ⟨u_mem, hu_WN, hu_eq⟩
      exact b.equivFun.injective hu_eq ▸ hu_WN
    · rw [lie_zero]; exact W_N.zero_mem
    · intro u v _ _ hu hv; rw [lie_add]; exact W_N.add_mem hu hv
    · intro r u _ hu; rw [lie_smul]; exact W_N.smul_mem r hu
  let J_N : LieIdeal ℝ 𝔤 := { toSubmodule := W_N, lie_mem := fun {y w} hw ↦ hWN_lie y hw }
  have hJN_ne_bot : J_N ≠ ⊥ := by
    intro hb
    have hmem : x₀ - matToGenLin b g₀.1.1 x₀ ∈ J_N :=
      Submodule.subset_span ⟨g₀, hg₀_mem, x₀, rfl⟩
    rw [hb, LieSubmodule.mem_bot] at hmem
    exact hx₀_ne hmem
  have hJN_top : J_N = ⊤ := (hsimple J_N).resolve_left hJN_ne_bot
  have hWN_top : Submodule.span ℝ S_gen = ⊤ := congrArg LieSubmodule.toSubmodule hJN_top
  obtain ⟨b_set, hb_sub, hspan_b, hli_b⟩ := exists_linearIndependent ℝ S_gen
  have hfin_b : Finite b_set := hli_b.finite
  let : Fintype b_set := @Fintype.ofFinite b_set hfin_b
  let b_raw : Module.Basis b_set ℝ 𝔤 :=
    Module.Basis.mk hli_b (by rw [Subtype.range_coe, hspan_b, hWN_top])
  have hcard_b : Fintype.card b_set = d := by
    have h := Module.finrank_eq_card_basis b_raw
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at h
    exact h.symm
  let e_idx : Fin d ≃ b_set := (Fintype.equivFinOfCardEq hcard_b).symm
  let b_N : Module.Basis (Fin d) ℝ 𝔤 := b_raw.reindex e_idx.symm
  have hb_N_mem : ∀ k : Fin d, b_N k ∈ S_gen := fun k ↦ by
    have : b_N k = (e_idx k : 𝔤) := by simp [b_N, b_raw]
    rw [this]; exact hb_sub (e_idx k).2
  choose nk hnk_mem Xk hXk_eq using hb_N_mem
  exact ⟨b_N, nk, Xk, hnk_mem, fun k ↦ (hXk_eq k).symm⟩

private lemma exists_lin_map_l1_le_frobNorm_gen
    (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin d → ℝ))
    (hre : ∀ M₁ M₂ : Matrix (Fin d) (Fin d) ℂ,
      M₁.map Complex.re = M₂.map Complex.re → L M₁ = L M₂) :
    ∃ C_L : ℝ, 1 ≤ C_L ∧
      ∀ M : Matrix (Fin d) (Fin d) ℂ, (∑ k : Fin d, |L M k|) ≤ C_L * frobNorm M := by
  let E_re : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ :=
    fun p q ↦ Matrix.of fun i j ↦ if i = p ∧ j = q then 1 else 0
  have hE_re : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      M.map Complex.re = (∑ p : Fin d, ∑ q : Fin d, (M p q).re • E_re p q).map Complex.re := by
    intro M; ext i j
    simp only [E_re, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hqj; simp [hqj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro p _ hpi; exact Finset.sum_eq_zero fun q _ ↦ by simp [hpi.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  refine ⟨1 + ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d, |L (E_re p q) k|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    fun M ↦ ?_⟩
  have hLM : L M = ∑ p : Fin d, ∑ q : Fin d, (M p q).re • L (E_re p q) := by
    rw [hre M _ (hE_re M), map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ map_smul L ((M p q).re) (E_re p q)
  have hentry_re : ∀ p q : Fin d, |(M p q).re| ≤ frobNorm M := fun p q ↦
    (Complex.abs_re_le_norm (M p q)).trans (matrix_entry_norm_le_frobNorm M p q)
  rw [hLM]
  calc (∑ k : Fin d, |(∑ p : Fin d, ∑ q : Fin d, (M p q).re • L (E_re p q)) k|)
      ≤ ∑ k : Fin d, ∑ p : Fin d, ∑ q : Fin d, |(M p q).re| * |L (E_re p q) k| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [abs_mul]
    _ = ∑ p : Fin d, ∑ q : Fin d, |(M p q).re| * ∑ k : Fin d, |L (E_re p q) k| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p : Fin d, ∑ q : Fin d, frobNorm M * ∑ k : Fin d, |L (E_re p q) k| :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (hentry_re p q) (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    _ = (∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d, |L (E_re p q) k|) * frobNorm M := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ (1 + ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d, |L (E_re p q) k|) * frobNorm M :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (frobNorm_nonneg M)

private lemma adjointCompactGroup_commProduct_map
    (hd : 2 ≤ d)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (N : Subgroup (AdjointCompactGroup b)) (hN : N.Normal) (hbot : N ≠ ⊥) :
    ∃ (G_map : (Fin d → ℝ) → AdjointCompactGroup b)
      (L_inv : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin d → ℝ))
      (remD : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℂ)
      (C_L : ℝ),
      1 ≤ C_L ∧
      (∀ c : Fin d → ℝ, G_map c ∈ N) ∧
      remD 0 = 0 ∧
      (∀ {P : Matrix (Fin d) (Fin d) ℂ},
        P ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) →
        (G_map (L_inv P)).1.1 - 1 - remD (L_inv P) = P) ∧
      (∀ M : Matrix (Fin d) (Fin d) ℂ, (∑ k : Fin d, |L_inv M k|) ≤ C_L * frobNorm M) ∧
      (∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 → ∀ c c' : Fin d → ℝ,
        (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
        frobNorm ((G_map c').1.1 - 1) ≤ 4 * (d : ℝ) * ρ ∧
        frobNorm (remD c - remD c') ≤
          (32 * (d : ℝ) + 16 * (d : ℝ) ^ 2) * ρ * ∑ k : Fin d, |c k - c' k|) := by
  obtain ⟨b_N, nk, Xk, hnk_mem, hXk_eq⟩ :=
    adjointCompactGroup_normal_span_basis b had_skew hsimple N hN hbot
  obtain ⟨invMap, hinv_ad, hinv_re⟩ := exists_invGenAdMatC b hd had_skew hsimple hnonab
  let R_sum : ℝ := 1 + ∑ j : Fin d, frobNorm (genAdMatC b (Xk j))
  have hR_pos : 0 < R_sum :=
    lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)
  have hXk_le_R : ∀ k : Fin d, frobNorm (genAdMatC b (Xk k)) ≤ R_sum := fun k ↦
    (Finset.single_le_sum (f := fun j : Fin d ↦ frobNorm (genAdMatC b (Xk j)))
      (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
  let lam0 : ℝ := 1 / R_sum
  have hlam0_pos : 0 < lam0 := div_pos zero_lt_one hR_pos
  have hR_lam0 : R_sum * lam0 = 1 := mul_one_div_cancel hR_pos.ne'
  let X' : Fin d → 𝔤 := fun k ↦ lam0 • Xk k
  let A : Fin d → Matrix (Fin d) (Fin d) ℂ := fun k ↦ genAdMatC b (X' k)
  let B : Fin d → Matrix (Fin d) (Fin d) ℂ :=
      fun k ↦ genAdMatC b (matToGenLin b (nk k).1.1 (X' k))
  have hAB_sub : ∀ k : Fin d, A k - B k = lam0 • genAdMatC b (b_N k) := fun k ↦ by
    dsimp only [A, B, X']
    rw [map_smul, map_smul, map_smul, ← smul_sub, ← map_sub, hXk_eq k]
  have hA_norm : ∀ k : Fin d, frobNorm (A k) ≤ 1 := fun k ↦ by
    dsimp only [A, X']
    rw [map_smul, frobNorm_smul, abs_of_pos hlam0_pos]
    have h1 : lam0 * frobNorm (genAdMatC b (Xk k)) ≤ lam0 * R_sum :=
      mul_le_mul_of_nonneg_left (hXk_le_R k) hlam0_pos.le
    rwa [mul_comm lam0 R_sum, hR_lam0] at h1
  have hB_norm : ∀ k : Fin d, frobNorm (B k) ≤ 1 := fun k ↦ by
    have hconj : B k = (nk k).1.1 * A k * ((nk k)⁻¹).1.1 :=
      (adjointCompactGroup_conj_adMatC b (nk k) (X' k)).symm
    rw [hconj, frobNorm_unitary_mul_right _ ((nk k)⁻¹).1, frobNorm_unitary_mul_left (nk k).1]
    exact hA_norm k
  let commFactor : Fin d → ℝ → AdjointCompactGroup b :=
    fun k s ↦ adjointExp b had_skew (X' k) s * nk k * (adjointExp b had_skew (X' k) s)⁻¹ *
        (nk k)⁻¹
  have hcomm_mem : ∀ (k : Fin d) (s : ℝ), commFactor k s ∈ N := fun k s ↦ by
    dsimp only [commFactor]
    exact N.mul_mem (hN.conj_mem (nk k) (hnk_mem k) (adjointExp b had_skew (X' k) s))
      (N.inv_mem (hnk_mem k))
  have hcomm_mat : ∀ (k : Fin d) (s : ℝ),
      (commFactor k s).1.1 = NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • B k)) := by
    intro k s
    have hexp_inv : ((adjointExp b had_skew (X' k) s)⁻¹).1.1 = NormedSpace.exp (-(s • A k)) := by
      have hmul : (adjointExp b had_skew (X' k) s).1.1 * NormedSpace.exp (-(s • A k)) = 1 := by
        change NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • A k)) = 1
        have hc : Commute (s • A k) (-(s • A k)) := by
          change (s • A k) * -(s • A k) = -(s • A k) * (s • A k); simp
        rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
      have hl : ((adjointExp b had_skew (X' k) s)⁻¹).1.1 *
          (adjointExp b had_skew (X' k) s).1.1 = 1 := by
        change ((adjointExp b had_skew (X' k) s)⁻¹ * adjointExp b had_skew (X' k) s).1.1 = 1; simp
      calc ((adjointExp b had_skew (X' k) s)⁻¹).1.1
          = ((adjointExp b had_skew (X' k) s)⁻¹).1.1 *
              ((adjointExp b had_skew (X' k) s).1.1 * NormedSpace.exp (-(s • A k))) := by
            rw [hmul, Matrix.mul_one]
        _ = (((adjointExp b had_skew (X' k) s)⁻¹).1.1 *
              (adjointExp b had_skew (X' k) s).1.1) * NormedSpace.exp (-(s • A k)) := by
            rw [← Matrix.mul_assoc]
        _ = NormedSpace.exp (-(s • A k)) := by rw [hl, Matrix.one_mul]
    have hconj : (nk k).1.1 * NormedSpace.exp (-(s • A k)) * ((nk k)⁻¹).1.1 =
        NormedSpace.exp (-(s • B k)) := by
      rw [adjointCompactGroup_conj_exp]; congr 1
      rw [Matrix.mul_neg, Matrix.neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      dsimp only [A, B]; rw [adjointCompactGroup_conj_adMatC]
    change (adjointExp b had_skew (X' k) s).1.1 * (nk k).1.1 *
      ((adjointExp b had_skew (X' k) s)⁻¹).1.1 * ((nk k)⁻¹).1.1 = _
    rw [hexp_inv, Matrix.mul_assoc (adjointExp b had_skew (X' k) s).1.1,
      Matrix.mul_assoc (adjointExp b had_skew (X' k) s).1.1, hconj]
    rfl
  let L_inv : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] (Fin d → ℝ) :=
    R_sum • (b_N.equivFun.toLinearMap ∘ₗ invMap)
  have hL_re : ∀ M₁ M₂ : Matrix (Fin d) (Fin d) ℂ,
      M₁.map Complex.re = M₂.map Complex.re → L_inv M₁ = L_inv M₂ := fun M₁ M₂ hM ↦ by
    dsimp only [L_inv]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hinv_re M₁ M₂ hM]
  have hL_id : ∀ {P : Matrix (Fin d) (Fin d) ℂ},
      P ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) →
      ∑ k : Fin d, L_inv P k • (A k - B k) = P := by
    intro P hP
    rw [lieTangent_adjointSubgroup_eq b hd had_skew hsimple hnonab] at hP
    rcases hP with ⟨x, rfl⟩
    have hterm : ∀ k : Fin d, L_inv (genAdMatC b x) k • (A k - B k) =
        genAdMatC b ((b_N.repr x) k • b_N k) := fun k ↦ by
      rw [hAB_sub k]
      have hLk : L_inv (genAdMatC b x) k = R_sum * (b_N.repr x) k := by
        dsimp only [L_inv]
        rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          hinv_ad x, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
      rw [hLk, smul_smul, mul_right_comm R_sum _ lam0, hR_lam0, one_mul, map_smul]
    simp_rw [hterm]
    rw [← map_sum, b_N.sum_repr]
  obtain ⟨C_L, hCL_ge1, hCL_bound⟩ := exists_lin_map_l1_le_frobNorm_gen L_inv hL_re
  let prodGroup : ℕ → (Fin d → ℝ) → AdjointCompactGroup b :=
    fun j c ↦ Nat.rec 1 (fun m acc ↦
      if hm : m < d then acc * commFactor ⟨m, hm⟩ (c ⟨m, hm⟩) else acc) j
  let linSum : ℕ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun j c ↦ Nat.rec 0 (fun m acc ↦
      if hm : m < d then acc + c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else acc) j
  have hprod_zero : ∀ c, prodGroup 0 c = 1 := fun _ ↦ rfl
  have hprod_succ : ∀ m c, prodGroup (m + 1) c =
      if hm : m < d then prodGroup m c * commFactor ⟨m, hm⟩ (c ⟨m, hm⟩) else prodGroup m c :=
    fun _ _ ↦ rfl
  have hlin_zero : ∀ c, linSum 0 c = 0 := fun _ ↦ rfl
  have hlin_succ : ∀ m c, linSum (m + 1) c =
      if hm : m < d then linSum m c + c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else linSum m c :=
    fun _ _ ↦ rfl
  have hprod_mem : ∀ j c, prodGroup j c ∈ N := fun j c ↦ by
    induction j with
    | zero => rw [hprod_zero]; exact N.one_mem
    | succ m ih =>
        rw [hprod_succ]
        split_ifs with hm
        · exact N.mul_mem ih (hcomm_mem _ _)
        · exact ih
  have hlin_d : ∀ c : Fin d → ℝ, linSum d c = ∑ k : Fin d, c k • (A k - B k) := by
    intro c
    have hrange : ∀ j : ℕ, j ≤ d →
        linSum j c = ∑ m ∈ Finset.range j,
          (if hm : m < d then c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else 0) := by
      intro j hj; induction j with
      | zero => simp [hlin_zero]
      | succ m ih =>
        have hm : m < d := Nat.lt_of_succ_le hj
        rw [hlin_succ, dite_eq_left hm, Finset.sum_range_succ, dite_eq_left hm, ih hm.le]
    rw [hrange d le_rfl]
    refine Finset.sum_bij (fun m hm ↦ (⟨m, Finset.mem_range.mp hm⟩ : Fin d))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ h ↦ congrArg Fin.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, Fin.eta k k.2⟩)
      (fun m hm ↦ by rw [dite_eq_left (Finset.mem_range.mp hm)])
  let remMat : ℕ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun j c ↦ (prodGroup j c).1.1 - 1 - linSum j c
  have hrem_zero_vec : ∀ j : ℕ, prodGroup j 0 = 1 ∧ linSum j 0 = 0 ∧ remMat j 0 = 0 := by
    intro j; induction j with
    | zero => exact ⟨rfl, rfl, by simp [remMat, hprod_zero, hlin_zero]⟩
    | succ m ih =>
      rcases ih with ⟨hp0, hl0, _⟩
      have hp1 : prodGroup (m + 1) 0 = 1 := by
        rw [hprod_succ]; split_ifs with hm
        · rw [hp0, one_mul]; apply adjointCompactGroup_ext; rw [hcomm_mat]; simp
        · exact hp0
      have hl1 : linSum (m + 1) 0 = 0 := by rw [hlin_succ]; split_ifs with hm <;> simp [hl0]
      exact ⟨hp1, hl1, by simp [remMat, hp1, hl1]⟩
  have hprod_lip : ∀ (j : ℕ), j ≤ d → ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 →
      ∀ (c c' : Fin d → ℝ),
        (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
        frobNorm ((prodGroup j c).1.1 - (prodGroup j c').1.1) ≤
          4 * ∑ k : Fin d, |c k - c' k| ∧
        frobNorm ((prodGroup j c').1.1 - 1) ≤ 4 * (j : ℝ) * ρ ∧
        frobNorm (remMat j c - remMat j c') ≤
          (32 * (j : ℝ) + 16 * (j : ℝ) ^ 2) * ρ * ∑ k : Fin d, |c k - c' k| := by
    intro j hj ρ hρ0 hρ20 c c' hc hc'
    set S := ∑ k : Fin d, |c k - c' k|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    induction j with
    | zero => simp [remMat, hprod_zero, hlin_zero, hS_nn]
    | succ m ih =>
      have hm : m < d := Nat.lt_of_succ_le hj
      rcases ih hm.le with ⟨ih_diff, ih_one, ih_rem⟩
      set km : Fin d := ⟨m, hm⟩
      have hkm_le_S : |c km - c' km| ≤ S :=
        Finset.single_le_sum (f := fun k : Fin d ↦ |c k - c' k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ km)
      obtain ⟨hf_lip, hf_one_c, hf_rem⟩ := single_factor_lip_bounds_gen (hA_norm km) (hB_norm km)
        hρ0 hρ20 (hc km) (hc' km)
      obtain ⟨_, hf_one_c', _⟩ := single_factor_lip_bounds_gen (hA_norm km) (hB_norm km)
        hρ0 hρ20 (hc' km) (hc' km)
      rw [← hcomm_mat km (c km), ← hcomm_mat km (c' km)] at hf_lip hf_rem
      rw [← hcomm_mat km (c km)] at hf_one_c
      rw [← hcomm_mat km (c' km)] at hf_one_c'
      have hpartial : ∀ r : ℕ, r ≤ d →
          frobNorm ((prodGroup r c).1.1 - (prodGroup r c').1.1) ≤
            4 * ∑ i ∈ Finset.range r,
              (if hi : i < d then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0) := by
        intro r hr; induction r with
        | zero => simp [hprod_zero]
        | succ q ihq =>
          have hq : q < d := Nat.lt_of_succ_le hr
          set kq : Fin d := ⟨q, hq⟩
          obtain ⟨hq_lip, _, _⟩ := single_factor_lip_bounds_gen (hA_norm kq) (hB_norm kq)
            hρ0 hρ20 (hc kq) (hc' kq)
          rw [← hcomm_mat kq (c kq), ← hcomm_mat kq (c' kq)] at hq_lip
          rw [hprod_succ q c, hprod_succ q c', dite_eq_left hq, dite_eq_left hq,
            Finset.sum_range_succ, dite_eq_left hq]
          change frobNorm ((prodGroup q c).1.1 * (commFactor kq (c kq)).1.1 -
              (prodGroup q c').1.1 * (commFactor kq (c' kq)).1.1) ≤ _
          have hid : (prodGroup q c).1.1 * (commFactor kq (c kq)).1.1 -
              (prodGroup q c').1.1 * (commFactor kq (c' kq)).1.1 =
              ((prodGroup q c).1.1 - (prodGroup q c').1.1) * (commFactor kq (c kq)).1.1 +
                (prodGroup q c').1.1 * ((commFactor kq (c kq)).1.1 -
                    (commFactor kq (c' kq)).1.1) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
          rw [hid]
          have ht := frobNorm_add_le
            (((prodGroup q c).1.1 - (prodGroup q c').1.1) * (commFactor kq (c kq)).1.1)
            ((prodGroup q c').1.1 * ((commFactor kq (c kq)).1.1 - (commFactor kq (c' kq)).1.1))
          rw [frobNorm_unitary_mul_right _ (commFactor kq (c kq)).1,
            frobNorm_unitary_mul_left (prodGroup q c').1] at ht
          linarith [ihq hq.le]
      have hrange_le_S : ∀ r : ℕ, r ≤ d →
          (∑ i ∈ Finset.range r, (if hi : i < d then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0)) ≤ S := by
        intro r hr
        have hsub : (Finset.range r).attach.image
            (fun x : {i // i ∈ Finset.range r} ↦
              (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin d)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have h1 : (∑ i ∈ Finset.range r,
            (if hi : i < d then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0)) =
            ∑ k ∈ (Finset.range r).attach.image
              (fun x : {i // i ∈ Finset.range r} ↦
                (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin d)),
              |c k - c' k| := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach (Finset.range r)]
            exact Finset.sum_congr rfl fun x _ ↦ by
              rw [dite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp x.2) hr)]
          · intro x _ y _ hxy; exact Subtype.ext (congrArg Fin.val hxy)
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      refine ⟨(hpartial (m + 1) hj).trans
          (mul_le_mul_of_nonneg_left (hrange_le_S (m + 1) hj) (by norm_num)), ?_, ?_⟩
      · rw [hprod_succ m c', dite_eq_left hm]
        change frobNorm ((prodGroup m c').1.1 * (commFactor km (c' km)).1.1 - 1) ≤ _
        have hid : (prodGroup m c').1.1 * (commFactor km (c' km)).1.1 - 1 =
            ((prodGroup m c').1.1 - 1) * (commFactor km (c' km)).1.1 +
              ((commFactor km (c' km)).1.1 - 1) := by
          rw [Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
        rw [hid]
        have ht := frobNorm_add_le
          (((prodGroup m c').1.1 - 1) * (commFactor km (c' km)).1.1)
          ((commFactor km (c' km)).1.1 - 1)
        rw [frobNorm_unitary_mul_right _ (commFactor km (c' km)).1] at ht
        have hc'_le : 4 * |c' km| ≤ 4 * ρ := by linarith [hc' km]
        push_cast; linarith
      · dsimp only [remMat] at ih_rem ⊢
        rw [hprod_succ m c, hprod_succ m c', hlin_succ m c, hlin_succ m c',
          dite_eq_left hm, dite_eq_left hm, dite_eq_left hm, dite_eq_left hm]
        set Pc := (prodGroup m c).1.1
        set Pc' := (prodGroup m c').1.1
        set Mc := (commFactor km (c km)).1.1
        set Mc' := (commFactor km (c' km)).1.1
        set Lc := linSum m c
        set Lc' := linSum m c'
        set Rc := Mc - 1 - c km • (A km - B km)
        set Rc' := Mc' - 1 - c' km • (A km - B km)
        have hid : (Pc * Mc - 1 - (Lc + c km • (A km - B km))) -
            (Pc' * Mc' - 1 - (Lc' + c' km • (A km - B km))) =
            ((Pc - 1 - Lc) - (Pc' - 1 - Lc')) + (Rc - Rc') +
              ((Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc')) := by
          have hprod_one : ∀ M N : Matrix (Fin d) (Fin d) ℂ,
              M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := fun M N ↦ by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.one_mul]
            abel
          have hcross : (Pc - 1) * (Mc - 1) - (Pc' - 1) * (Mc' - 1) =
              (Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc') := by
            have hp_sub : Pc - Pc' = (Pc - 1) - (Pc' - 1) :=
                (sub_sub_sub_cancel_right Pc Pc' 1).symm
            have hm_sub : Mc - Mc' = (Mc - 1) - (Mc' - 1) :=
                (sub_sub_sub_cancel_right Mc Mc' 1).symm
            rw [hp_sub, hm_sub, Matrix.sub_mul (Pc - 1) (Pc' - 1) (Mc - 1),
              Matrix.mul_sub (Pc' - 1) (Mc - 1) (Mc' - 1)]
            abel
          dsimp only [Rc, Rc']
          rw [hprod_one Pc Mc, hprod_one Pc' Mc', ← hcross]; abel
        change frobNorm ((Pc * Mc - 1 - (Lc + c km • (A km - B km))) -
            (Pc' * Mc' - 1 - (Lc' + c' km • (A km - B km)))) ≤ _
        rw [hid]
        have ht1 := frobNorm_add_le (((Pc - 1 - Lc) - (Pc' - 1 - Lc')) + (Rc - Rc'))
          ((Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc'))
        have ht2 := frobNorm_add_le ((Pc - 1 - Lc) - (Pc' - 1 - Lc')) (Rc - Rc')
        have ht3 := frobNorm_add_le ((Pc - Pc') * (Mc - 1)) ((Pc' - 1) * (Mc - Mc'))
        have hm1 : frobNorm ((Pc - Pc') * (Mc - 1)) ≤ (4 * S) * (4 * ρ) :=
          (frobNorm_mul_le _ _).trans (mul_le_mul ih_diff (hf_one_c.trans (by linarith [hc km]))
            (frobNorm_nonneg _) (by positivity))
        have hm2 : frobNorm ((Pc' - 1) * (Mc - Mc')) ≤ (4 * (m : ℝ) * ρ) * (4 * S) :=
          (frobNorm_mul_le _ _).trans (mul_le_mul ih_one (hf_lip.trans (by linarith))
            (frobNorm_nonneg _) (by positivity))
        have hf_rem_S : frobNorm (Rc - Rc') ≤ 16 * ρ * S :=
          hf_rem.trans (mul_le_mul_of_nonneg_left hkm_le_S (by positivity))
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hρS_nn : 0 ≤ ρ * S := mul_nonneg hρ0 hS_nn
        push_cast; nlinarith
  refine ⟨prodGroup d, L_inv, remMat d, C_L, hCL_ge1, hprod_mem d, (hrem_zero_vec d).2.2,
    fun {P} hP ↦ ?_, hCL_bound, fun {ρ} hρ0 hρ20 c c' hc hc' ↦ ?_⟩
  · dsimp only [remMat]; rw [hlin_d (L_inv P), hL_id hP]; abel
  · have h := hprod_lip d le_rfl hρ0 hρ20 c c' hc hc'
    exact ⟨h.2.1, h.2.2⟩

theorem adjointCompactGroup_normal_dichotomy
    (hd : 2 ≤ d) (hd_max : d ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (N : Subgroup (AdjointCompactGroup b)) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨G_map, L_inv, remD, C_L, hCL_ge1, hG_mem, hrem_zero, hG_lin, hCL_bound, hG_lip⟩ :=
      adjointCompactGroup_commProduct_map b hd had_skew hsimple hnonab N hN hbot
    obtain ⟨δ₁, hδ₁_pos, hinj_proj⟩ := exists_projLie_injective_radius_gen b
    have hCL_pos : 0 < C_L := by linarith
    have hd_real : (d : ℝ) ≤ 500 := by exact_mod_cast hd_max
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    set ρ : ℝ := min (1 / 20) (min (1 / (10000000 * C_L)) (δ₁ / 4000))
    have hρ_pos : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hρ_le20 : ρ ≤ 1 / 20 := min_le_left _ _
    have hρ_CL : 5000000 * ρ * C_L ≤ 1 / 2 := by
      have hle : ρ ≤ 1 / (10000000 * C_L) := (min_le_right _ _).trans (min_le_left _ _)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 5000000)) hCL_pos.le
      have hval : 5000000 * (1 / (10000000 * C_L)) * C_L = 1 / 2 := by
        field_simp [hCL_pos.ne']; ring
      rwa [hval] at hm
    have hρ_δ₁ : 4 * (d : ℝ) * ρ < δ₁ := by
      have hle : ρ ≤ δ₁ / 4000 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    set r_target : ℝ := min (ρ / (2 * C_L)) δ₁
    have hr_pos : 0 < r_target := lt_min (div_pos hρ_pos (by positivity)) hδ₁_pos
    have hball_in_N : ∀ h : AdjointCompactGroup b, frobNorm (h.1.1 - 1) < r_target → h ∈ N := by
      intro h hh_lt
      set Z := projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (h.1.1 - 1)
      have hZ_mem : Z ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) :=
          projLie_mem _ _ _
      have hZ_norm : frobNorm Z ≤ ρ / (2 * C_L) :=
        (projLie_frobNorm_le _ _ _).trans (hh_lt.le.trans (min_le_left _ _))
      let F_rem : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
        fun P ↦ projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (remD (L_inv P))
      have hFrem_zero : F_rem 0 = 0 := by
          dsimp only [F_rem]; rw [map_zero, hrem_zero, projLie_zero]
      have hFrem_lip : ∀ P₁ P₂ : Matrix (Fin d) (Fin d) ℂ,
          frobNorm P₁ ≤ ρ / C_L → frobNorm P₂ ≤ ρ / C_L →
          frobNorm (F_rem P₁ - F_rem P₂) ≤ (1 / 2 : ℝ) * frobNorm (P₁ - P₂) := by
        intro P₁ P₂ hP₁ hP₂
        have hc₁ : ∀ k, |L_inv P₁ k| ≤ ρ := fun k ↦ by
          have h1 : |L_inv P₁ k| ≤ ∑ j : Fin d, |L_inv P₁ j| :=
            Finset.single_le_sum (f := fun j : Fin d ↦ |L_inv P₁ j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
          have h2 : C_L * frobNorm P₁ ≤ ρ := by
            calc C_L * frobNorm P₁ ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP₁ hCL_pos.le
              _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
          exact h1.trans ((hCL_bound P₁).trans h2)
        have hc₂ : ∀ k, |L_inv P₂ k| ≤ ρ := fun k ↦ by
          have h1 : |L_inv P₂ k| ≤ ∑ j : Fin d, |L_inv P₂ j| :=
            Finset.single_le_sum (f := fun j : Fin d ↦ |L_inv P₂ j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
          have h2 : C_L * frobNorm P₂ ≤ ρ := by
            calc C_L * frobNorm P₂ ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP₂ hCL_pos.le
              _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
          exact h1.trans ((hCL_bound P₂).trans h2)
        have hrem_lip := (hG_lip hρ_pos.le hρ_le20 (L_inv P₁) (L_inv P₂) hc₁ hc₂).2
        have hsub_Linv : (∑ k : Fin d, |L_inv P₁ k - L_inv P₂ k|) ≤ C_L * frobNorm (P₁ - P₂) := by
          have heq : ∀ k, L_inv P₁ k - L_inv P₂ k = L_inv (P₁ - P₂) k := fun k ↦ by
            rw [map_sub]; rfl
          simp_rw [heq]; exact hCL_bound (P₁ - P₂)
        have hcoef : (32 * (d : ℝ) + 16 * (d : ℝ) ^ 2) ≤ 5000000 := by nlinarith
        dsimp only [F_rem]; rw [← projLie_sub]
        calc frobNorm (projLie (adjointSubgroup b) (isClosed_adjointSubgroup b)
              (remD (L_inv P₁) - remD (L_inv P₂)))
            ≤ frobNorm (remD (L_inv P₁) - remD (L_inv P₂)) := projLie_frobNorm_le _ _ _
          _ ≤ (32 * (d : ℝ) +
              16 * (d : ℝ) ^ 2) * ρ * ∑ k : Fin d, |L_inv P₁ k - L_inv P₂ k| := hrem_lip
          _ ≤ 5000000 * ρ * (C_L * frobNorm (P₁ - P₂)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef hρ_pos.le) hsub_Linv
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          _ = (5000000 * ρ * C_L) * frobNorm (P₁ - P₂) := by ring
          _ ≤ (1 / 2 : ℝ) * frobNorm (P₁ - P₂) :=
              mul_le_mul_of_nonneg_right hρ_CL (frobNorm_nonneg _)
      let iter : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦ Nat.rec 0 (fun _ Pn ↦ Z - F_rem Pn) n
      have hiter0 : iter 0 = 0 := rfl
      have hiter_succ : ∀ n, iter (n + 1) = Z - F_rem (iter n) := fun _ ↦ rfl
      have hiter_mem : ∀ n,
          iter n ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) := by
        intro n; induction n with
        | zero => exact (lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)).zero_mem
        | succ m _ =>
          rw [hiter_succ]
          exact (lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)).sub_mem hZ_mem
              (projLie_mem _ _ _)
      have hiter_ball : ∀ n, frobNorm (iter n) ≤ ρ / C_L := by
        intro n; induction n with
        | zero => rw [hiter0, frobNorm_zero]; positivity
        | succ m ih =>
          rw [hiter_succ]
          have hlip := hFrem_lip (iter m) 0 ih (by rw [frobNorm_zero]; positivity)
          rw [hFrem_zero, sub_zero, sub_zero] at hlip
          have hhalf : ρ / (2 * C_L) = (1 / 2 : ℝ) * (ρ / C_L) := by ring
          linarith [frobNorm_sub_le Z (F_rem (iter m))]
      have hiter_step : ∀ n, frobNorm (iter (n + 1) - iter n) ≤ frobNorm Z * (1 / 2 : ℝ) ^ n := by
        intro n; induction n with
        | zero => rw [hiter_succ, hiter0, hFrem_zero, sub_zero, sub_zero, pow_zero, mul_one]
        | succ m ih =>
          have hdiff : iter (m + 2) - iter (m + 1) = F_rem (iter m) - F_rem (iter (m + 1)) := by
            rw [hiter_succ (m + 1), hiter_succ m]; ext i j; simp
          rw [hdiff]
          have hlip := hFrem_lip (iter m) (iter (m + 1)) (hiter_ball m) (hiter_ball (m + 1))
          rw [frobNorm_sub_rev (iter m) (iter (m + 1))] at hlip
          calc frobNorm (F_rem (iter m) - F_rem (iter (m + 1)))
              ≤ (1 / 2 : ℝ) * frobNorm (iter (m + 1) - iter m) := hlip
            _ ≤ (1 / 2 : ℝ) * (frobNorm Z * (1 / 2 : ℝ) ^ m) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
            _ = frobNorm Z * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      obtain ⟨P_star, hP_conv, hP_bound⟩ := cauchy_matrix_converges (frobNorm_nonneg Z) hiter_step
      rw [hiter0, sub_zero] at hP_bound
      have hP_mem : P_star ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) :=
        (isClosed_lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)).mem_of_tendsto
            hP_conv
          (Filter.Eventually.of_forall hiter_mem)
      have hP_ball : frobNorm P_star ≤ ρ / C_L := by
        have hhalf : 2 * (ρ / (2 * C_L)) = ρ / C_L := by field_simp [hCL_pos.ne']
        linarith
      have hFrem_tend : Tendsto (fun n ↦ F_rem (iter n)) atTop (𝓝 (F_rem P_star)) := by
        have hnorm0 : Tendsto (fun n ↦ frobNorm (iter n - P_star)) atTop (𝓝 0) := by
          have hsub : Tendsto (fun n ↦ iter n - P_star) atTop (𝓝 0) := by
            simpa using hP_conv.sub_const P_star
          have h0 : Tendsto (frobNorm ∘ fun n ↦ iter n - P_star) atTop (𝓝 (frobNorm 0)) :=
            (continuous_frobNorm.tendsto 0).comp hsub
          rw [frobNorm_zero] at h0; exact h0.congr fun _ ↦ rfl
        have hhalf0 : Tendsto (fun n ↦ (1 / 2 : ℝ) * frobNorm (iter n - P_star)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hnorm0
        have hFnorm0 : Tendsto (fun n ↦ frobNorm (F_rem (iter n) - F_rem P_star)) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ frobNorm_nonneg _)
            (fun n ↦ hFrem_lip (iter n) P_star (hiter_ball n) hP_ball) hhalf0
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hFnorm0 ε hε
        refine ⟨N₀, fun n hn ↦ ?_⟩
        have hb := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hb
        rw [dist_eq_norm]
        exact (matrix_entry_norm_le_frobNorm (F_rem (iter n) - F_rem P_star) i j).trans_lt hb
      have hfixed : P_star = Z - F_rem P_star :=
        tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hP_conv)
          ((tendsto_const_nhds (x := Z)).sub hFrem_tend)
      set u_star := G_map (L_inv P_star)
      have hu_mem_N : u_star ∈ N := hG_mem (L_inv P_star)
      have hc_star : ∀ k, |L_inv P_star k| ≤ ρ := fun k ↦ by
        have h1 : |L_inv P_star k| ≤ ∑ j : Fin d, |L_inv P_star j| :=
          Finset.single_le_sum (f := fun j : Fin d ↦ |L_inv P_star j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
        have h2 : C_L * frobNorm P_star ≤ ρ := by
          calc C_L * frobNorm P_star ≤ C_L * (ρ / C_L) :=
              mul_le_mul_of_nonneg_left hP_ball hCL_pos.le
            _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
        exact h1.trans ((hCL_bound P_star).trans h2)
      have hu_norm : frobNorm (u_star.1.1 - 1) < δ₁ :=
        ((hG_lip hρ_pos.le hρ_le20 (L_inv P_star) (L_inv P_star) hc_star hc_star).1).trans_lt
            hρ_δ₁
      have hproj_Pstar : projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) P_star =
          P_star := by
        have horth := projLie_orth (adjointSubgroup b) (isClosed_adjointSubgroup b) P_star
          (P_star - projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) P_star)
          ((lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b)).sub_mem hP_mem
              (projLie_mem _ _ P_star))
        rw [frobInner_self_eq_frobNorm_sq] at horth
        exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))).symm
      have hproj_eq : projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (u_star.1.1 -
          1) = Z := by
        have hid : (u_star.1.1 - 1) - remD (L_inv P_star) = P_star := hG_lin hP_mem
        have hsub := projLie_sub (adjointSubgroup b) (isClosed_adjointSubgroup b)
          (u_star.1.1 - 1) (remD (L_inv P_star))
        rw [hid, hproj_Pstar] at hsub
        change P_star =
            projLie (adjointSubgroup b) (isClosed_adjointSubgroup b) (u_star.1.1 - 1) -
                F_rem P_star at hsub
        exact (sub_left_inj.mp (hfixed.symm.trans hsub)).symm
      have h_eq : h = u_star :=
        hinj_proj h u_star (hh_lt.trans_le (min_le_right _ _)) hu_norm hproj_eq.symm
      exact h_eq ▸ hu_mem_N
    have hnhds : (N : Set (AdjointCompactGroup b)) ∈ 𝓝 (1 : AdjointCompactGroup b) := by
      set B_open : Set (AdjointCompactGroup b) :=
          {h : AdjointCompactGroup b | frobNorm (h.1.1 - 1) < r_target}
      have hopen : IsOpen B_open :=
        isOpen_lt (continuous_frobNorm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
          continuous_const
      have h1B : (1 : AdjointCompactGroup b) ∈ B_open := by
        change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) < r_target
        simpa using hr_pos
      exact Filter.mem_of_superset (hopen.mem_nhds h1B) hball_in_N
    have hcl_top := subgroup_closure_eq_top_of_mem_nhds_one hnhds
    rwa [Subgroup.closure_eq] at hcl_top

theorem adjoint_isSimpleGroup
    (hd : 2 ≤ d) (hd_max : d ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0) :
    IsSimpleGroup (AdjointCompactGroup b ⧸ Subgroup.center (AdjointCompactGroup b)) := by
  have : NeZero d := ⟨by omega⟩
  have hnt : Nontrivial (AdjointCompactGroup b ⧸ Subgroup.center (AdjointCompactGroup b)) := by
    set x₀ := b 0
    have hx₀_ne : x₀ ≠ 0 := b.ne_zero 0
    set t₀ : ℝ := 1 / (20 * (frobNorm (genAdMatC b x₀) + 1))
    have ht₀_pos : 0 < t₀ := by have := frobNorm_nonneg (genAdMatC b x₀); positivity
    refine ⟨⟨QuotientGroup.mk (adjointExp b had_skew x₀ t₀), 1, ?_⟩⟩
    intro heq
    have hmem : adjointExp b had_skew x₀ t₀ ∈ Subgroup.center (AdjointCompactGroup b) :=
      (QuotientGroup.eq_one_iff _).mp heq
    rw [adjointCompactGroup_center_eq_bot b had_skew hsimple hnonab, Subgroup.mem_bot] at hmem
    have hmat1 : NormedSpace.exp (t₀ • genAdMatC b x₀) = 1 :=
      congrArg (fun g : AdjointCompactGroup b ↦ g.1.1) hmem
    have hnorm_le : frobNorm (t₀ • genAdMatC b x₀) ≤ 1 / 10 := by
      rw [frobNorm_smul, abs_of_pos ht₀_pos]; dsimp only [t₀]
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith [frobNorm_nonneg (genAdMatC b x₀)])]
      linarith [frobNorm_nonneg (genAdMatC b x₀)]
    have hbi := (exp_biLipschitz_tenth hnorm_le
      (by simp : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 10)).1
    rw [hmat1, NormedSpace.exp_zero, sub_self, frobNorm_zero, sub_zero] at hbi
    have hfn0 : frobNorm (t₀ • genAdMatC b x₀) = 0 := by
        linarith [frobNorm_nonneg (t₀ • genAdMatC b x₀)]
    have had0 : genAdMatC b x₀ = 0 :=
      (smul_eq_zero.mp (frobNorm_eq_zero.mp hfn0)).resolve_left ht₀_pos.ne'
    exact hx₀_ne (genAdMatC_injective b hsimple hnonab (had0.trans (map_zero _).symm))
  refine ⟨fun K hK ↦ ?_⟩
  let Npre : Subgroup (AdjointCompactGroup b) :=
    K.comap (QuotientGroup.mk' (Subgroup.center (AdjointCompactGroup b)))
  have hNpre : Npre.Normal := normal_comap_hom _ K hK
  rcases adjointCompactGroup_normal_dichotomy b hd hd_max had_skew hsimple hnonab Npre hNpre with
      hbot | htop
  · left; rw [eq_bot_iff]; intro q hq; rw [Subgroup.mem_bot]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Npre := hq
    rw [hbot, Subgroup.mem_bot] at hg; rw [hg]; rfl
  · right; rw [eq_top_iff]; intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Npre := by rw [htop]; trivial
    exact hg

/-- **AG1a (`adjointIsCompactConnectedSimpleLieGroup`):** Reusable
    `IsCompactConnectedSimpleLieGroup`
    functor for any real simple Lie algebra `𝔤` (`2 ≤ d ≤ 500`) with `ad`-skew basis `b` and
    centerless `CentralQuotientDatum` (`Q.centerOrder = 1`).
    Non-abelianness (`∃ x y, ⁅x, y⁆ ≠ 0`) is derived internally via
    `nonabelian_of_two_le_and_simple`. -/
def adjointIsCompactConnectedSimpleLieGroup
    (hd : 2 ≤ d) (hd_max : d ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (Q : CentralQuotientDatum) (hQ_center : Q.centerOrder = 1) :
    IsCompactConnectedSimpleLieGroup (AdjointCompactGroup b) :=
  { connected := connectedSpace_adjointCompactGroup b
    repDim := d
    hrepDim := hd
    carrier := adjointGaugeCarrier b hd had_skew hsimple hnonab
    quotientDatum := Q
    hCenter_finite := by
      rw [adjointCompactGroup_center_eq_bot b had_skew hsimple hnonab]
      exact Set.finite_singleton 1
    hCenter_card := by
      rw [adjointCompactGroup_center_card b had_skew hsimple hnonab, hQ_center]
    hClosedNormal_dichotomy := fun N hN _ ↦ by
      rcases adjointCompactGroup_normal_dichotomy b hd hd_max had_skew hsimple hnonab N hN with
        hbot | htop
      · right; rw [hbot]; exact bot_le
      · left; exact htop
    hAdjointSimple := adjoint_isSimpleGroup b hd hd_max had_skew hsimple hnonab }

/-- **AG1b (`adjointFaithfulGaugeCarrier`):** Canonical `FaithfulGaugeCarrier` on
    `AdjointCompactGroup b`. -/
def adjointFaithfulGaugeCarrier
    (hd : 2 ≤ d) (hd_max : d ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (Q : CentralQuotientDatum) (hQ_center : Q.centerOrder = 1) :
    FaithfulGaugeCarrier (AdjointCompactGroup b) d :=
  FaithfulGaugeCarrier.ofSimpleLieGroup
    (adjointIsCompactConnectedSimpleLieGroup b hd hd_max had_skew hsimple hnonab Q hQ_center)
    (fun _ _ hgh ↦ adjointCompactGroup_ext b hgh)

/-- **AG1c (`simpleLieDim_adjoint_eq`):** `simpleLieDim = d` on
    `adjointIsCompactConnectedSimpleLieGroup`. -/
theorem simpleLieDim_adjoint_eq
    (hd : 2 ≤ d) (hd_max : d ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (Q : CentralQuotientDatum) (hQ_center : Q.centerOrder = 1) :
    simpleLieDim
      (adjointIsCompactConnectedSimpleLieGroup b hd hd_max had_skew hsimple hnonab Q hQ_center) =
      d := by
  let L := adjointIsCompactConnectedSimpleLieGroup b hd hd_max had_skew hsimple hnonab Q hQ_center
  have hmem_to_sub :
      ∀ u : Matrix.unitaryGroup (Fin d) ℂ, u ∈ carrierRange L ↔ u ∈ adjointSubgroup b :=
    fun u ↦ ⟨by rintro ⟨g, rfl⟩; exact g.2, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩
  have htan : lieTangent (carrierRange L) (isClosed_carrierRange L) =
      lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) := by
    ext X
    exact ⟨fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_to_sub _).mp (hexp t)⟩,
      fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_to_sub _).mpr (hexp t)⟩⟩
  change Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) = d
  rw [htan]
  exact finrank_lieTangent_adjointSubgroup b hd had_skew hsimple hnonab

/-- **AG1d (`killingRatio_adjoint_eq_one`):** `killingRatio = 1` for every `AdjointCompactGroup
    b`. -/
theorem killingRatio_adjoint_eq_one
    (hd : 2 ≤ d) (hd_max : d ≤ 500)
    (had_skew : ∀ x : 𝔤, (genAdMatR b x)ᵀ = -genAdMatR b x)
    (hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤)
    (hnonab : ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0)
    (Q : CentralQuotientDatum) (hQ_center : Q.centerOrder = 1) :
    killingRatio
      (adjointIsCompactConnectedSimpleLieGroup b hd hd_max had_skew hsimple hnonab Q hQ_center) =
      1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨κ, hκ_pos, hkill⟩ := exists_killing_scalar_of_simple b hd had_skew hsimple hnonab
  have hfrob_eq : ∀ x y : 𝔤,
      frobInner (genAdMatC b x) (genAdMatC b y) =
        κ * dotProduct (b.equivFun x) (b.equivFun y) := by
    intro x y
    unfold frobInner
    have hconj : (genAdMatC b x)ᴴ * genAdMatC b y = -(genAdMatC b x * genAdMatC b y) := by
      rw [genAdMatC_skew b had_skew x, Matrix.neg_mul]
    rw [hconj, Matrix.trace_neg, Complex.neg_re]
    have htr :
        ((genAdMatC b x * genAdMatC b y).trace).re =
          (genAdMatR b x * genAdMatR b y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, genAdMatC, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.map_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [htr, ← genKillingForm_eq_trace_adMatR b x y, hkill x y]
    ring
  have hsκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsκ_sq : (1 / Real.sqrt κ) * (1 / Real.sqrt κ) * κ = 1 := by
    have h := Real.mul_self_sqrt hκ_pos.le
    field_simp [hsκ_pos.ne']
    linarith
  have hbi_dot : ∀ i : Fin d, ∀ y : 𝔤,
      dotProduct (b.equivFun (b i)) (b.equivFun y) = b.equivFun y i := by
    intro i y
    have hbi : b.equivFun (b i) = Pi.single i 1 := by
      ext r; simp [Pi.single_apply, eq_comm]
    rw [hbi, single_dotProduct, one_mul]
  let e_sub : Fin d → lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) := fun i ↦
    ⟨(1 / Real.sqrt κ : ℝ) • genAdMatC b (b i),
      (SetLike.ext_iff.mp (lieTangent_adjointSubgroup_eq b hd had_skew hsimple hnonab) _).mpr
        ⟨(1 / Real.sqrt κ : ℝ) • b i, map_smul (genAdMatC b) _ _⟩⟩
  have hspan_sub : ∀ w : lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b),
      w.1 = linComb e_sub (fun i ↦ frobInner (e_sub i).1 w.1) := by
    intro w
    obtain ⟨y, hy⟩ :=
      (SetLike.ext_iff.mp (lieTangent_adjointSubgroup_eq b hd had_skew hsimple hnonab) w.1).mp w.2
    rw [← hy]; unfold linComb; dsimp only [e_sub]
    have hterm : ∀ i : Fin d,
        frobInner ((1 / Real.sqrt κ : ℝ) • genAdMatC b (b i)) (genAdMatC b y) •
          ((1 / Real.sqrt κ : ℝ) • genAdMatC b (b i)) =
          (b.equivFun y i) • genAdMatC b (b i) := fun i ↦ by
      rw [frobInner_smul_left, hfrob_eq, hbi_dot, smul_smul]; congr 1
      linear_combination (b.equivFun y i) * hsκ_sq
    simp_rw [hterm, ← map_smul, ← map_sum, b.sum_equivFun]
  let X₀ : Matrix (Fin d) (Fin d) ℂ := genAdMatC b (b 0)
  have hX₀_sub : X₀ ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) :=
    (SetLike.ext_iff.mp (lieTangent_adjointSubgroup_eq b hd had_skew hsimple hnonab) X₀).mpr
      ⟨b 0, rfl⟩
  have had_sub : adMat e_sub X₀ = genAdMatR b (b 0) := by
    ext i j; unfold adMat; dsimp only [e_sub, X₀]
    have hcomm : genAdMatC b (b 0) * ((1 / Real.sqrt κ : ℝ) • genAdMatC b (b j)) -
        ((1 / Real.sqrt κ : ℝ) • genAdMatC b (b j)) * genAdMatC b (b 0) =
      (1 / Real.sqrt κ : ℝ) • genAdMatC b ⁅b 0, b j⁆ := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← genAdMatC_commutator]
    rw [hcomm, frobInner_smul_left, frobInner_smul_right, hfrob_eq, hbi_dot]
    have hentry : b.equivFun ⁅b 0, b j⁆ i = genAdMatR b (b 0) i j := by
      rw [← genAdMatR_mulVec]; have hbj : b.equivFun (b j) = Pi.single j 1 := by
        ext r; simp [Pi.single_apply, eq_comm]
      rw [hbj, Matrix.mulVec_single_one]; rfl
    rw [hentry]; linear_combination (genAdMatR b (b 0) i j) * hsκ_sq
  have hb0_norm : dotProduct (b.equivFun (b 0)) (b.equivFun (b 0)) = 1 := by
    rw [hbi_dot]; simp
  have hkill_sub : killingBilinear e_sub X₀ X₀ = κ := by
    rw [killingBilinear_eq_neg_trace_adMat (fun _ hW ↦ lieTangent_skew hW)
      (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB) e_sub hspan_sub hX₀_sub,
      had_sub, ← genKillingForm_eq_trace_adMatR b (b 0) (b 0), hkill (b 0) (b 0), hb0_norm]
    ring
  have hfrob_sub : frobInner X₀ X₀ = κ := by
    dsimp only [X₀]; rw [hfrob_eq, hb0_norm, mul_one]
  let L := adjointIsCompactConnectedSimpleLieGroup b hd hd_max had_skew hsimple hnonab Q hQ_center
  have hmem_to_sub :
      ∀ u : Matrix.unitaryGroup (Fin d) ℂ, u ∈ carrierRange L ↔ u ∈ adjointSubgroup b :=
    fun u ↦ ⟨by rintro ⟨g, rfl⟩; exact g.2, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩
  have htan_iff : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      M ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) ↔
        M ∈ lieTangent (adjointSubgroup b) (isClosed_adjointSubgroup b) := fun M ↦
    ⟨fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_to_sub _).mp (hexp t)⟩,
     fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_to_sub _).mpr (hexp t)⟩⟩
  let e_L : Fin d → lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    fun i ↦ ⟨(e_sub i).1, (htan_iff _).mpr (e_sub i).2⟩
  have hspan_L : ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb e_L (fun i ↦ frobInner (e_L i).1 w.1) :=
    fun w ↦ hspan_sub ⟨w.1, (htan_iff _).mp w.2⟩
  have hX₀_L : X₀ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    (htan_iff X₀).mpr hX₀_sub
  have hprop := killingBilinear_eq_killingRatio L e_L hspan_L hX₀_L hX₀_L
  have hk_eq : killingBilinear e_L X₀ X₀ = κ := hkill_sub
  have hf_eq : @frobInner L.repDim X₀ X₀ = κ := hfrob_sub
  rw [hk_eq, hf_eq] at hprop
  have : (1 - killingRatio L) * κ = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hκ_pos.ne')).symm

end GenericAdjointCompactGroup

/-- **AG1e (`haar_log_jacobian_twenty_fourth_and_su2_calibration`):**
Universal `-(1 / 24) * adjointCasimirSq` quadratic Haar log-Jacobian coefficient (`1 / 24 ≠ 1 /
12`)
and `SU(2)` half-density calibration. -/
theorem haar_log_jacobian_twenty_fourth_and_su2_calibration
    {G₀ : Type*} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
    [CompactSpace G₀] [T2Space G₀] [SecondCountableTopology G₀]
    [MeasurableSpace G₀] [BorelSpace G₀]
    (L₀ : IsCompactConnectedSimpleLieGroup G₀) :
    ((1 / 6 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 / 24 ∧ (1 / 24 : ℝ) ≠ 1 / 12) ∧
    (∀ θ : ℝ, (1 - (θ / 2) ^ 2 / 6) - 1 = -(1 / 24 : ℝ) * θ ^ 2 ∧
      (1 - (θ / 2) ^ 2 / 6) ^ 2 - (1 - (1 / 12 : ℝ) * θ ^ 2) = (1 / 576 : ℝ) * θ ^ 4) ∧
    (∀ X ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup),
      -(1 / 24 : ℝ) *
        adjointCasimirSq (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup) X =
        -(1 / 6 : ℝ) * frobNorm X ^ 2) ∧
    (∀ X ∈ lieTangent (carrierRange L₀) (isClosed_carrierRange L₀), X ≠ 0 →
      -(1 / 24 : ℝ) * adjointCasimirSq (canonicalLieBasis L₀) X =
        -(1 / 24 : ℝ) * killingRatio L₀ * frobNorm X ^ 2 ∧
      -(1 / 24 : ℝ) * adjointCasimirSq (canonicalLieBasis L₀) X < 0) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun θ ↦ ⟨by ring, by ring⟩,
    fun X hX ↦ ?_, fun X hX hXne ↦ ?_⟩
  · rw [adjointCasimirSq_eq_killingRatio su2IsCompactConnectedSimpleLieGroup
      (canonicalLieBasis su2IsCompactConnectedSimpleLieGroup)
      (span_canonicalLieBasis su2IsCompactConnectedSimpleLieGroup) hX,
      killingRatio_su2_eq_kappaFund.1]
    ring
  · have heq := adjointCasimirSq_eq_killingRatio L₀ (canonicalLieBasis L₀)
      (span_canonicalLieBasis L₀) hX
    have hfn_pos : 0 < frobNorm X := by
      rcases (frobNorm_nonneg X).eq_or_lt with h0 | hp
      · exact absurd (frobNorm_eq_zero.mp h0.symm) hXne
      · exact hp
    have hkr_pos := killingRatio_pos L₀
    refine ⟨by rw [heq]; ring, ?_⟩
    rw [heq]
    have hpos : 0 < (1 / 24 : ℝ) * killingRatio L₀ * frobNorm X ^ 2 := by positivity
    linarith

end AG1Section

/-!
## Section 2 (`AG2`): Simply Connected Centerless `G_2` (`d = 14`, `π_1 = 1`, `|Z| = 1`)
-/

set_option maxSynthPendingDepth 6

/-- Dedicated `ℝ`-Lie algebra wrapper around `g2LieAlgebra ≤ 𝔰𝔬(7)` (`dim_ℝ = 14`). -/
@[ext]
structure G2RealLieAlg : Type where
  val : g2LieAlgebra

instance : Zero G2RealLieAlg := ⟨⟨0⟩⟩
instance : Add G2RealLieAlg := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg G2RealLieAlg := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub G2RealLieAlg := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ G2RealLieAlg := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ G2RealLieAlg := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℝ G2RealLieAlg := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : AddCommGroup G2RealLieAlg where
  add_assoc a b c := G2RealLieAlg.ext (add_assoc a.val b.val c.val)
  zero_add a := G2RealLieAlg.ext (zero_add a.val)
  add_zero a := G2RealLieAlg.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := G2RealLieAlg.ext (zero_smul ℕ a.val)
  nsmul_succ n a := G2RealLieAlg.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := G2RealLieAlg.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := G2RealLieAlg.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := G2RealLieAlg.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := G2RealLieAlg.ext (neg_add_cancel a.val)
  add_comm a b := G2RealLieAlg.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := G2RealLieAlg.ext (sub_eq_add_neg a.val b.val)

instance : Module ℝ G2RealLieAlg where
  one_smul a := G2RealLieAlg.ext (one_smul ℝ a.val)
  mul_smul r s a := G2RealLieAlg.ext (mul_smul r s a.val)
  smul_zero r := G2RealLieAlg.ext (smul_zero r)
  smul_add r a b := G2RealLieAlg.ext (smul_add r a.val b.val)
  add_smul r s a := G2RealLieAlg.ext (add_smul r s a.val)
  zero_smul a := G2RealLieAlg.ext (zero_smul ℝ a.val)

instance : Bracket G2RealLieAlg G2RealLieAlg :=
  ⟨fun x y ↦ ⟨⟨x.val.1 * y.val.1 - y.val.1 * x.val.1,
    g2LieAlgebra_commutator_mem x.val.2 y.val.2⟩⟩⟩

instance : LieRing G2RealLieAlg where
  add_lie x y z := by
    apply G2RealLieAlg.ext; apply Subtype.ext
    change (x.val.1 + y.val.1) * z.val.1 - z.val.1 * (x.val.1 + y.val.1) =
      (x.val.1 * z.val.1 - z.val.1 * x.val.1) + (y.val.1 * z.val.1 - z.val.1 * y.val.1)
    noncomm_ring
  lie_add x y z := by
    apply G2RealLieAlg.ext; apply Subtype.ext
    change x.val.1 * (y.val.1 + z.val.1) - (y.val.1 + z.val.1) * x.val.1 =
      (x.val.1 * y.val.1 - y.val.1 * x.val.1) + (x.val.1 * z.val.1 - z.val.1 * x.val.1)
    noncomm_ring
  lie_self x := by
    apply G2RealLieAlg.ext; apply Subtype.ext
    change x.val.1 * x.val.1 - x.val.1 * x.val.1 = 0; simp
  leibniz_lie x y z := by
    apply G2RealLieAlg.ext; apply Subtype.ext
    change x.val.1 * (y.val.1 * z.val.1 - z.val.1 * y.val.1) -
        (y.val.1 * z.val.1 - z.val.1 * y.val.1) * x.val.1 =
      ((x.val.1 * y.val.1 - y.val.1 * x.val.1) * z.val.1 -
        z.val.1 * (x.val.1 * y.val.1 - y.val.1 * x.val.1)) +
      (y.val.1 * (x.val.1 * z.val.1 - z.val.1 * x.val.1) -
        (x.val.1 * z.val.1 - z.val.1 * x.val.1) * y.val.1)
    noncomm_ring

instance : LieAlgebra ℝ G2RealLieAlg where
  lie_smul r x y := by
    apply G2RealLieAlg.ext; apply Subtype.ext
    change x.val.1 * (r • y.val.1) - (r • y.val.1) * x.val.1 =
      r • (x.val.1 * y.val.1 - y.val.1 * x.val.1)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

private def g2IntGen (k : Fin 14) : G2RealLieAlg :=
  ⟨⟨g2BasisMat k, g2BasisMat_mem k⟩⟩

private def g2RealEquiv : G2RealLieAlg ≃ₗ[ℝ] (Fin 14 → ℝ) where
  toFun x := g2CoordsEquiv x.val
  map_add' x y := g2CoordsEquiv.map_add x.val y.val
  map_smul' r x := g2CoordsEquiv.map_smul r x.val
  invFun c := ⟨g2CoordsEquiv.symm c⟩
  left_inv x := G2RealLieAlg.ext (g2CoordsEquiv.symm_apply_apply x.val)
  right_inv c := g2CoordsEquiv.apply_symm_apply c

private lemma g2RealEquiv_symm_eq (c : Fin 14 → ℝ) :
    g2RealEquiv.symm c = ∑ k : Fin 14, c k • g2IntGen k := by
  apply G2RealLieAlg.ext; apply Subtype.ext
  change (∑ k : Fin 14, c k • g2BasisMat k) = (∑ k : Fin 14, c k • g2IntGen k).val.1
  have hsum : ∀ (s : Finset (Fin 14)) (f : Fin 14 → G2RealLieAlg),
      (∑ k ∈ s, f k).val.1 = ∑ k ∈ s, (f k).val.1 := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  rw [hsum]; rfl

private lemma g2RealEquiv_intGen (k : Fin 14) :
    g2RealEquiv (g2IntGen k) = Pi.single k 1 := by
  apply g2RealEquiv.symm.injective
  rw [g2RealEquiv.symm_apply_apply, g2RealEquiv_symm_eq]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Exact integer `14 × 14` structure matrices of `G2RealLieAlg` in `g2IntGen`. -/
private def g2AdInt (a : Fin 14) : Matrix (Fin 14) (Fin 14) ℤ :=
  Matrix.of fun i j ↦
    let C := g2BasisInt a * g2BasisInt j - g2BasisInt j * g2BasisInt a
    let u : Fin 7 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then -C (u + 4) (u + 5) else -C (u + 2) (u + 6)

private lemma g2RealEquiv_lie_intGen (a : Fin 14) (y : G2RealLieAlg) :
    g2RealEquiv ⁅g2IntGen a, y⁆ =
      ((g2AdInt a).map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv y) := by
  have hy : y = ∑ j : Fin 14, g2RealEquiv y j • g2IntGen j := by
    rw [← g2RealEquiv_symm_eq, g2RealEquiv.symm_apply_apply]
  conv_lhs => rw [hy]
  rw [lie_sum, map_sum]
  ext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lie_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (g2RealEquiv y j)]
  congr 1
  change g2Coords ⟨g2BasisMat a * g2BasisMat j - g2BasisMat j * g2BasisMat a, _⟩ i = _
  have hmap : g2BasisMat a * g2BasisMat j - g2BasisMat j * g2BasisMat a =
      (g2BasisInt a * g2BasisInt j - g2BasisInt j * g2BasisInt a).map (Int.cast : ℤ → ℂ) := by
    ext r s; simp [g2BasisMat, Matrix.mul_apply]
  dsimp only [g2Coords, g2AdInt, Matrix.of_apply]
  rw [hmap]
  split_ifs <;> simp [Matrix.map_apply]

-- Orthonormal `ad`-skew basis `g2AdBasis : Module.Basis (Fin 14) ℝ G2RealLieAlg`:
private def g2Inner (x y : G2RealLieAlg) : ℝ :=
  -(1 / 4 : ℝ) * ((x.val.1 * y.val.1).trace).re

private lemma g2Inner_symm (x y : G2RealLieAlg) : g2Inner x y = g2Inner y x := by
  unfold g2Inner; rw [Matrix.trace_mul_comm]

private lemma g2Inner_ad_skew (x y z : G2RealLieAlg) :
    g2Inner ⁅x, y⁆ z + g2Inner y ⁅x, z⁆ = 0 := by
  unfold g2Inner
  have htr : ((x.val.1 * y.val.1 - y.val.1 * x.val.1) * z.val.1).trace +
      (y.val.1 * (x.val.1 * z.val.1 - z.val.1 * x.val.1)).trace = 0 := by
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_assoc x.val.1 y.val.1 z.val.1,
      Matrix.trace_mul_comm x.val.1 (y.val.1 * z.val.1), Matrix.mul_assoc y.val.1 x.val.1 z.val.1,
      Matrix.mul_assoc y.val.1 z.val.1 x.val.1]
    ring
  have hre := congrArg Complex.re htr
  simp only [Complex.add_re, Complex.zero_re] at hre
  change -(1 / 4 : ℝ) * ((x.val.1 * y.val.1 - y.val.1 * x.val.1) * z.val.1).trace.re +
      -(1 / 4 : ℝ) * (y.val.1 * (x.val.1 * z.val.1 - z.val.1 * x.val.1)).trace.re = 0
  linarith

private lemma g2BasisInt_trace_gram :
    ∀ a b : Fin 14,
      -(g2BasisInt a * g2BasisInt b).trace =
        if a.val / 2 ≠ b.val / 2 then 0 else if a = b then 4 else 2 := by
  decide +kernel

private lemma g2Inner_intGen (a b : Fin 14) :
    g2Inner (g2IntGen a) (g2IntGen b) =
      if a.val / 2 ≠ b.val / 2 then 0 else if a = b then 1 else 1 / 2 := by
  unfold g2Inner g2IntGen
  have hmap : g2BasisMat a * g2BasisMat b =
      (g2BasisInt a * g2BasisInt b).map (Int.cast : ℤ → ℂ) := by
    ext r s; simp [g2BasisMat, Matrix.mul_apply]
  have htr : ((g2BasisMat a * g2BasisMat b).trace).re =
      ((g2BasisInt a * g2BasisInt b).trace : ℝ) := by
    rw [hmap, Matrix.trace, Matrix.trace]
    simp [Matrix.diag_apply, Complex.re_sum]
  rw [htr]
  have hg := g2BasisInt_trace_gram a b
  have hgr : -((g2BasisInt a * g2BasisInt b).trace : ℝ) =
      ((-(g2BasisInt a * g2BasisInt b).trace : ℤ) : ℝ) := by push_cast; ring
  have hmul : -(1 / 4 : ℝ) * ((g2BasisInt a * g2BasisInt b).trace : ℝ) =
      (1 / 4 : ℝ) * -((g2BasisInt a * g2BasisInt b).trace : ℝ) := by ring
  rw [hmul, hgr, hg]
  split_ifs <;> norm_num

private def g2OrthoVec (k : Fin 14) : G2RealLieAlg :=
  let k0 : Fin 14 := ⟨2 * (k.val / 2), by omega⟩
  let k1 : Fin 14 := ⟨2 * (k.val / 2) + 1, by omega⟩
  if k.val % 2 = 0 then g2IntGen k0 - g2IntGen k1
  else (1 / Real.sqrt 3) • (g2IntGen k0 + g2IntGen k1)

private lemma g2Inner_bilin_left (c : Fin 14 → ℝ) (y : G2RealLieAlg) :
    g2Inner (∑ k : Fin 14, c k • g2OrthoVec k) y =
      ∑ k : Fin 14, c k * g2Inner (g2OrthoVec k) y := by
  let fy : G2RealLieAlg →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ g2Inner x y
      map_add' := fun x₁ x₂ ↦ by
        unfold g2Inner
        change -(1 / 4 : ℝ) * (((x₁.val.1 + x₂.val.1) * y.val.1).trace).re = _
        rw [add_mul, Matrix.trace_add, Complex.add_re]; ring
      map_smul' := fun r x ↦ by
        unfold g2Inner
        change -(1 / 4 : ℝ) * (((r • x.val.1) * y.val.1).trace).re = _
        rw [Algebra.smul_mul_assoc, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; simp; ring }
  change fy (∑ k : Fin 14, c k • g2OrthoVec k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fy.map_smul, smul_eq_mul]; rfl

private lemma g2OrthoVec_orthonormal (i j : Fin 14) :
    g2Inner (g2OrthoVec i) (g2OrthoVec j) = if i = j then 1 else 0 := by
  have hs3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) * 3 = 1 := by
    have hp : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [hp.ne']; linarith
  have hadd_l : ∀ a b z : G2RealLieAlg, g2Inner (a + b) z = g2Inner a z + g2Inner b z := by
    intro a b z; unfold g2Inner
    change -(1 / 4 : ℝ) * (((a.val.1 + b.val.1) * z.val.1).trace).re = _
    rw [add_mul, Matrix.trace_add, Complex.add_re]; ring
  have hsub_l : ∀ a b z : G2RealLieAlg, g2Inner (a - b) z = g2Inner a z - g2Inner b z := by
    intro a b z; unfold g2Inner
    change -(1 / 4 : ℝ) * (((a.val.1 - b.val.1) * z.val.1).trace).re = _
    rw [sub_mul, Matrix.trace_sub, Complex.sub_re]; ring
  have hsmul_l : ∀ (r : ℝ) (a z : G2RealLieAlg), g2Inner (r • a) z = r * g2Inner a z := by
    intro r a z; unfold g2Inner
    change -(1 / 4 : ℝ) * (((r • a.val.1) * z.val.1).trace).re = _
    rw [Algebra.smul_mul_assoc, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; simp; ring
  have hadd_r : ∀ z a b : G2RealLieAlg, g2Inner z (a + b) = g2Inner z a + g2Inner z b := by
    intro z a b; rw [g2Inner_symm, hadd_l, g2Inner_symm a, g2Inner_symm b]
  have hsub_r : ∀ z a b : G2RealLieAlg, g2Inner z (a - b) = g2Inner z a - g2Inner z b := by
    intro z a b; rw [g2Inner_symm, hsub_l, g2Inner_symm a, g2Inner_symm b]
  have hsmul_r : ∀ (r : ℝ) (z a : G2RealLieAlg), g2Inner z (r • a) = r * g2Inner z a := by
    intro r z a; rw [g2Inner_symm, hsmul_l, g2Inner_symm a]
  dsimp only [g2OrthoVec]
  set i0 : Fin 14 := ⟨2 * (i.val / 2), by omega⟩
  set i1 : Fin 14 := ⟨2 * (i.val / 2) + 1, by omega⟩
  set j0 : Fin 14 := ⟨2 * (j.val / 2), by omega⟩
  set j1 : Fin 14 := ⟨2 * (j.val / 2) + 1, by omega⟩
  by_cases hblk : i.val / 2 = j.val / 2
  · have hj0 : j0 = i0 := Fin.ext (by simp [i0, j0, hblk])
    have hj1 : j1 = i1 := Fin.ext (by simp [i1, j1, hblk])
    rw [hj0, hj1]
    have h00 : g2Inner (g2IntGen i0) (g2IntGen i0) = 1 := by
      rw [g2Inner_intGen]; simp
    have h11 : g2Inner (g2IntGen i1) (g2IntGen i1) = 1 := by
      rw [g2Inner_intGen]; simp
    have h01 : g2Inner (g2IntGen i0) (g2IntGen i1) = 1 / 2 := by
      rw [g2Inner_intGen]
      have hd : i0.val / 2 = i1.val / 2 := by dsimp [i0, i1]; omega
      have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      simp [hd, hne]
    have h10 : g2Inner (g2IntGen i1) (g2IntGen i0) = 1 / 2 := by rw [g2Inner_symm, h01]
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp only [hj, hij, ↓reduceIte, hsub_l, hsub_r, h00, h01, h10, h11]; ring
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hi, hj, hij, ↓reduceIte, hsub_l, hsmul_r, hadd_r, h00, h01, h10, h11]; ring
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hi, hj, hij, ↓reduceIte, hsmul_l, hadd_l, hsub_r, h00, h01, h10, h11]; ring
    · have hij : i = j := Fin.ext (by omega)
      simp only [hj, hij, ↓reduceIte, hsmul_l, hsmul_r, hadd_l, hadd_r, h00, h01, h10, h11]
      linear_combination hs3
  · have hij : i ≠ j := fun h ↦ hblk (h ▸ rfl)
    have hoff : ∀ (a b : Fin 14), a.val / 2 = i.val / 2 → b.val / 2 = j.val / 2 →
        g2Inner (g2IntGen a) (g2IntGen b) = 0 := fun a b ha hb ↦ by
      rw [g2Inner_intGen]; rw [ha, hb]; simp [hblk]
    have hi0 : i0.val / 2 = i.val / 2 := by dsimp [i0]; omega
    have hi1 : i1.val / 2 = i.val / 2 := by dsimp [i1]; omega
    have hj0 : j0.val / 2 = j.val / 2 := by dsimp [j0]; omega
    have hj1 : j1.val / 2 = j.val / 2 := by dsimp [j1]; omega
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp [hi, hj, hij, hsub_l, hsub_r, hadd_l, hadd_r, hsmul_l, hsmul_r,
        hoff i0 j0 hi0 hj0, hoff i0 j1 hi0 hj1, hoff i1 j0 hi1 hj0, hoff i1 j1 hi1 hj1]

/-- Orthonormal `ad`-skew basis of `G2RealLieAlg` (`dim_ℝ = 14`). -/
def g2AdBasis : Module.Basis (Fin 14) ℝ G2RealLieAlg :=
  Module.Basis.mk
    (show LinearIndependent ℝ g2OrthoVec by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have h0 : g2Inner (∑ i : Fin 14, c i • g2OrthoVec i) (g2OrthoVec k) = 0 := by
        have hz : (0 : G2RealLieAlg).val.1 = 0 := rfl
        rw [hc]; unfold g2Inner; rw [hz]; simp
      rw [g2Inner_bilin_left] at h0
      simp only [g2OrthoVec_orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h0
      exact h0)
    (by
      intro x _
      have hgen : ∀ u : Fin 7,
          g2IntGen ⟨2 * u.val, by omega⟩ ∈ Submodule.span ℝ (Set.range g2OrthoVec) ∧
          g2IntGen ⟨2 * u.val + 1, by omega⟩ ∈ Submodule.span ℝ (Set.range g2OrthoVec) := by
        intro u
        let k0 : Fin 14 := ⟨2 * u.val, by omega⟩
        let k1 : Fin 14 := ⟨2 * u.val + 1, by omega⟩
        have hv0 : g2OrthoVec k0 = g2IntGen k0 - g2IntGen k1 := by
          dsimp [g2OrthoVec, k0, k1]
          have hd : (2 * u.val) / 2 = u.val := by omega
          have hm : (2 * u.val) % 2 = 0 := by omega
          simp [hd, hm]
        have hv1 : g2OrthoVec k1 = (1 / Real.sqrt 3) • (g2IntGen k0 + g2IntGen k1) := by
          dsimp [g2OrthoVec, k0, k1]
          have hd : (2 * u.val + 1) / 2 = u.val := by omega
          have hm : (2 * u.val + 1) % 2 = 1 := by omega
          simp [hd, hm]
        have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsum_mem : g2IntGen k0 + g2IntGen k1 ∈ Submodule.span ℝ (Set.range g2OrthoVec) := by
          have hm1 : Real.sqrt 3 • g2OrthoVec k1 ∈ Submodule.span ℝ (Set.range g2OrthoVec) :=
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k1, rfl⟩)
          rwa [hv1, smul_smul, mul_one_div_cancel hs3_ne, one_smul] at hm1
        have hdiff_mem : g2IntGen k0 - g2IntGen k1 ∈ Submodule.span ℝ (Set.range g2OrthoVec) := by
          rw [← hv0]; exact Submodule.subset_span ⟨k0, rfl⟩
        constructor
        · have h := Submodule.smul_mem (Submodule.span ℝ (Set.range g2OrthoVec)) (1 / 2 : ℝ)
            (Submodule.add_mem _ hsum_mem hdiff_mem)
          convert h using 1; module
        · have h := Submodule.smul_mem (Submodule.span ℝ (Set.range g2OrthoVec)) (1 / 2 : ℝ)
            (Submodule.sub_mem _ hsum_mem hdiff_mem)
          convert h using 1; module
      have hx : x = ∑ k : Fin 14, g2RealEquiv x k • g2IntGen k := by
        rw [← g2RealEquiv_symm_eq, g2RealEquiv.symm_apply_apply]
      rw [hx]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      let u : Fin 7 := ⟨k.val / 2, by omega⟩
      by_cases hk : k.val % 2 = 0
      · have hk_eq : k = ⟨2 * u.val, by omega⟩ := Fin.ext (by dsimp [u]; omega)
        rw [hk_eq]; exact (hgen u).1
      · have hk_eq : k = ⟨2 * u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
        rw [hk_eq]; exact (hgen u).2)

private lemma g2AdBasis_ad_skew (x : G2RealLieAlg) :
    (genAdMatR g2AdBasis x)ᵀ = -genAdMatR g2AdBasis x := by
  have hb : ∀ k : Fin 14, g2AdBasis k = g2OrthoVec k := fun k ↦ by simp [g2AdBasis]
  have hrepr : ∀ (z : G2RealLieAlg) (i : Fin 14),
      g2AdBasis.repr z i = g2Inner (g2AdBasis i) z := fun z i ↦ by
    have hz : ∑ k : Fin 14, g2AdBasis.repr z k • g2OrthoVec k = z := by
      conv_rhs => rw [← g2AdBasis.sum_repr z]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hb k]
    have hval : g2Inner (∑ k : Fin 14, g2AdBasis.repr z k • g2OrthoVec k) (g2OrthoVec i) =
        g2AdBasis.repr z i := by
      rw [g2Inner_bilin_left]
      simp only [g2OrthoVec_orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hz] at hval
    rw [hb i, g2Inner_symm, hval]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, genAdMatR, LinearMap.toMatrix_apply,
    LieAlgebra.ad_apply, hrepr]
  have hsk := g2Inner_ad_skew x (g2AdBasis i) (g2AdBasis j)
  rw [g2Inner_symm (g2AdBasis j)] at *
  linarith [g2Inner_symm ⁅x, g2AdBasis i⁆ (g2AdBasis j)]

-- Exact integer `decide +kernel` simplicity certificates for `G2RealLieAlg`
-- (tabular `!![...]` witnesses avoid nested function-closure unfolding in WHNF):
private def g2AdLit (a : Fin 14) : Matrix (Fin 14) (Fin 14) ℤ :=
  match a with
  | ⟨0, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1;
        0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0]
  | ⟨3, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
        -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨5, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
        0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
        -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨6, _⟩ =>
      !![
        0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | ⟨7, _⟩ =>
      !![
        0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
  | ⟨8, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
        0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
  | ⟨9, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
        0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]
  | ⟨10, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
        0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨11, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨12, _⟩ =>
      !![
        0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0;
        0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨13, _⟩ =>
      !![
        0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
        0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma g2AdInt_eq_lit : ∀ a i j : Fin 14, g2AdInt a i j = g2AdLit a i j := by
  have h : ∀ a : Fin 14, g2AdInt a = g2AdLit a := by decide +kernel
  exact fun a i j ↦ congrFun (congrFun (h a) i) j

private def g2AdHLit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 1;
    0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, -3, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 4, -3, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -4, -5, 0, 0, 0, 0, 0, 0, 0, 0]
private def g2S1Lit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -4, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -8, -25, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 6, -4, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -25, 24, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 24, -25, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -49, -24, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17, 8;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -17]
private def g2S2Lit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 16, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 272, 625, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -120, 16, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1201, -1200, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1200, 1201, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2401, 1200, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 353, -272;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -272, 353]
private def g2S3Lit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -64, 2016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -729, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -7448, -15625, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -4096, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2016, -64, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -58825, 58824, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 58824, -58825, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -117649, -58824, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8177, 7448;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7448, -8177]
private def g2S4Lit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 256, -32640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 6561, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 192032, 390625, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 65536, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -32640, 256, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2882401, -2882400, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -2882400, 2882401, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5764801, 2882400, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 198593, -192032;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -192032, 198593]
private def g2S5Lit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1024, 523776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1048576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -59049, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -4853288, -9765625, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1048576, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 523776, -1024, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -141237625, 141237624, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 141237624, -141237625, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -282475249, -141237624, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4912337, 4853288;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4853288, -4912337]

private lemma g2Powers_certs :
    (∀ i j : Fin 14, g2AdLit 0 i j + 3 * g2AdLit 1 i j = g2AdHLit i j) ∧
    (∀ i j : Fin 14, (g2AdHLit * g2AdHLit) i j = g2S1Lit i j) ∧
    (∀ i j : Fin 14, (g2S1Lit * g2S1Lit) i j = g2S2Lit i j) ∧
    (∀ i j : Fin 14, (g2S1Lit * g2S2Lit) i j = g2S3Lit i j) ∧
    (∀ i j : Fin 14, (g2S1Lit * g2S3Lit) i j = g2S4Lit i j) ∧
    (∀ i j : Fin 14, (g2S1Lit * g2S4Lit) i j = g2S5Lit i j) := by
  have h1 : (Matrix.of fun i j : Fin 14 ↦ g2AdLit 0 i j + 3 * g2AdLit 1 i j) = g2AdHLit := by
    decide +kernel
  have h2 : g2AdHLit * g2AdHLit = g2S1Lit := by decide +kernel
  have h3 : g2S1Lit * g2S1Lit = g2S2Lit := by decide +kernel
  have h4 : g2S1Lit * g2S2Lit = g2S3Lit := by decide +kernel
  have h5 : g2S1Lit * g2S3Lit = g2S4Lit := by decide +kernel
  have h6 : g2S1Lit * g2S4Lit = g2S5Lit := by decide +kernel
  exact ⟨fun i j ↦ congrFun (congrFun h1 i) j, fun i j ↦ congrFun (congrFun h2 i) j,
    fun i j ↦ congrFun (congrFun h3 i) j, fun i j ↦ congrFun (congrFun h4 i) j,
    fun i j ↦ congrFun (congrFun h5 i) j, fun i j ↦ congrFun (congrFun h6 i) j⟩

private def g2KerStackLit : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 1;
    0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7, -3, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 4, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 4, -3, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -4, -5, 0, 0, 0, 0, 0, 0, 0, 0;
    -3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def g2KerLeftInvInt : Matrix (Fin 14) (Fin 14) ℤ :=
  !![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 840;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -840, -2520;
    0, 0, 0, 0, -105, -420, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -210, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -280, -280, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 224, 56, 0, 0;
    0, 210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    420, 105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 120, -360, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -120, -480, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -480, -360, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 840, 840, 0, 0, 0, 0, 0, 0;
    0, 0, 56, -168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 224, 168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma g2KerStack_certs :
    (∀ r : Fin 12, ∀ j : Fin 14,
      g2KerStackLit ⟨r.val, by omega⟩ j = g2AdHLit ⟨r.val + 2, by omega⟩ j) ∧
    (∀ j : Fin 14, g2KerStackLit 12 j = (g2AdHLit * g2AdLit 3) 2 j) ∧
    (∀ j : Fin 14, g2KerStackLit 13 j = (g2AdHLit * g2AdLit 11) 11 j) ∧
    (∀ i j : Fin 14, (g2KerLeftInvInt * g2KerStackLit) i j =
      if i = j then (840 : ℤ) else 0) := by
  decide +kernel

private def g2PolyCoeffs (r : Fin 6) : Fin 6 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![705600, 341524, 54157, 3615, 103, 1]
  | ⟨1, _⟩ => ![176400, 217681, 44500, 3318, 100, 1]
  | ⟨2, _⟩ => ![78400, 107636, 32005, 2863, 95, 1]
  | ⟨3, _⟩ => ![44100, 62689, 20812, 2310, 88, 1]
  | ⟨4, _⟩ => ![28224, 40756, 14197, 1743, 79, 1]
  | ⟨5, _⟩ => ![14400, 21076, 7645, 1023, 55, 1]

private def g2LagWeights : Fin 6 → ℤ := ![1155, -2816, 2673, -1280, 275, -7]
private def g2RootLam : Fin 6 → ℤ := ![1, 2, 3, 4, 5, 7]
private def g2SpanDens : Fin 6 → ℤ := ![3, 2, 3, 6, 2, 2]

private def g2PolyLit (r : Fin 6) : Matrix (Fin 14) (Fin 14) ℤ :=
  match r with
  | ⟨0, _⟩ =>
      !![
        705600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 705600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 207360, 207360, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 207360, 207360, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -207360, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 414720, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
      !![
        176400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 176400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -170100, -85050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -85050, -170100, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
      !![
        78400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 78400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 179200, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -89600, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89600, 89600;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89600, 89600]
  | ⟨3, _⟩ =>
      !![
        44100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 44100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 187110, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, -374220, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -374220, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 187110, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ =>
      !![
        28224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 28224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 870912, 1741824, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 870912, -870912;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -870912, 870912]
  | ⟨5, _⟩ =>
      !![
        14400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 14400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -34214400, 34214400, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 34214400, -34214400, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -68428800, -34214400, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def g2UInt (r : Fin 6) : Fin 14 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ => ![0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨5, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0]

private def g2VInt (r : Fin 6) : Fin 14 → ℤ :=
  match r with
  | ⟨0, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
  | ⟨3, _⟩ => ![0, 0, 0, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]
  | ⟨5, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]

private def g2CInt (r : Fin 6) : Matrix (Fin 2) (Fin 14) ℤ :=
  match r with
  | ⟨0, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 207360, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 207360, 207360, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, -170100, -340200, 0, 0, 0, 0, 0, 0;
        0, 0, -340200, -170100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -268800, -268800;
        0, 0, 0, 0, -268800, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, -748440, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, -748440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4354560, 4354560;
        0, 0, 0, 0, 4354560, 8709120, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨5, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -479001600, -239500800, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 239500800, -239500800, 0, 0, 0, 0]

private def g2UVMatInt (r : Fin 6) : Matrix (Fin 14) (Fin 2) ℤ :=
  Matrix.of fun i c ↦ if c = 0 then g2UInt r i else g2VInt r i

private lemma g2Lagrange_and_proj_certs :
    (∀ r : Fin 6, ∀ i j : Fin 14,
      g2PolyLit r i j = g2PolyCoeffs r 0 * (1 : Matrix (Fin 14) (Fin 14) ℤ) i j +
        g2PolyCoeffs r 1 * g2S1Lit i j + g2PolyCoeffs r 2 * g2S2Lit i j +
        g2PolyCoeffs r 3 * g2S3Lit i j + g2PolyCoeffs r 4 * g2S4Lit i j +
        g2PolyCoeffs r 5 * g2S5Lit i j) ∧
    (∀ i j : Fin 14,
      ((∑ r : Fin 6, g2LagWeights r • g2PolyLit r) * g2AdHLit) i j =
        (479001600 : ℤ) * g2AdHLit i j) ∧
    (∀ r : Fin 6, ∀ i j : Fin 14,
      (g2PolyLit r * g2AdHLit) i j = (g2UVMatInt r * g2CInt r) i j) ∧
    (∀ r : Fin 6, ∀ i : Fin 14,
      g2AdHLit.mulVec (g2UInt r) i = g2RootLam r * g2VInt r i ∧
      g2AdHLit.mulVec (g2VInt r) i = -g2RootLam r * g2UInt r i) := by
  have h1 : ∀ r : Fin 6, g2PolyLit r = Matrix.of fun i j : Fin 14 ↦
      g2PolyCoeffs r 0 * (1 : Matrix (Fin 14) (Fin 14) ℤ) i j +
        g2PolyCoeffs r 1 * g2S1Lit i j + g2PolyCoeffs r 2 * g2S2Lit i j +
        g2PolyCoeffs r 3 * g2S3Lit i j + g2PolyCoeffs r 4 * g2S4Lit i j +
        g2PolyCoeffs r 5 * g2S5Lit i j := by
    decide +kernel
  have h2 : (∑ r : Fin 6, g2LagWeights r • g2PolyLit r) * g2AdHLit =
      Matrix.of fun i j : Fin 14 ↦ (479001600 : ℤ) * g2AdHLit i j := by
    decide +kernel
  have h3 : ∀ r : Fin 6, g2PolyLit r * g2AdHLit = g2UVMatInt r * g2CInt r := by
    decide +kernel
  have h4 : ∀ r : Fin 6,
      g2AdHLit.mulVec (g2UInt r) = (fun i : Fin 14 ↦ g2RootLam r * g2VInt r i) ∧
      g2AdHLit.mulVec (g2VInt r) = fun i : Fin 14 ↦ -g2RootLam r * g2UInt r i := by
    decide +kernel
  exact ⟨fun r i j ↦ congrFun (congrFun (h1 r) i) j, fun i j ↦ congrFun (congrFun h2 i) j,
    fun r i j ↦ congrFun (congrFun (h3 r) i) j,
    fun r i ↦ ⟨congrFun (h4 r).1 i, congrFun (h4 r).2 i⟩⟩

private def g2WordKind (r : Fin 6) (m : Fin 14) : ℕ × Fin 14 × Fin 14 :=
  match r with
  | ⟨0, _⟩ => ![
      (0, 0, 0), (1, 0, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0),
      (1, 7, 0), (1, 11, 0), (1, 12, 0), (1, 13, 0), (2, 2, 3), (2, 2, 6), (2, 2, 12)] m
  | ⟨1, _⟩ => ![
      (0, 0, 0), (1, 0, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 8, 0), (1, 9, 0),
      (1, 10, 0), (1, 11, 0), (1, 12, 0), (1, 13, 0), (2, 4, 4), (2, 4, 10), (2, 4, 13)] m
  | ⟨2, _⟩ => ![
      (0, 0, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 6, 0), (1, 7, 0), (1, 8, 0),
      (1, 9, 0), (1, 10, 0), (1, 11, 0), (1, 12, 0), (2, 2, 3), (2, 2, 6), (2, 2, 11)] m
  | ⟨3, _⟩ => ![
      (0, 0, 0), (1, 0, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0), (1, 8, 0), (1, 9, 0),
      (1, 10, 0), (1, 11, 0), (1, 12, 0), (1, 13, 0), (2, 4, 4), (2, 4, 10), (2, 4, 12)] m
  | ⟨4, _⟩ => ![
      (0, 0, 0), (1, 0, 0), (1, 2, 0), (1, 3, 0), (1, 6, 0), (1, 7, 0), (1, 8, 0),
      (1, 9, 0), (1, 10, 0), (1, 11, 0), (1, 12, 0), (2, 2, 3), (2, 2, 6), (2, 2, 10)] m
  | ⟨5, _⟩ => ![
      (0, 0, 0), (1, 0, 0), (1, 2, 0), (1, 3, 0), (1, 4, 0), (1, 5, 0), (1, 6, 0),
      (1, 7, 0), (1, 10, 0), (1, 12, 0), (1, 13, 0), (2, 2, 3), (2, 2, 6), (2, 2, 12)] m

private def g2SpanMatLit (r : Fin 6) : Matrix (Fin 14) (Fin 14) ℤ :=
  match r with
  | ⟨0, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -3;
        0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -3, -2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
      !![
        0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
        0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -3;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 3;
        0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0;
        -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -2, -3, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0]
  | ⟨3, _⟩ =>
      !![
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0;
        -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0;
        2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0;
        0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3;
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -1, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -2;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
        0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]
  | ⟨5, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1;
        0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
        -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

private def g2SpanInvInt (r : Fin 6) : Matrix (Fin 14) (Fin 14) ℤ :=
  match r with
  | ⟨0, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0;
        0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1;
        3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0;
        -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ =>
      !![
        0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
        0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ =>
      !![
        0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0;
        0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0;
        -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
        -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ =>
      !![
        0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0;
        4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -4;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -4, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0;
        0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0]
  | ⟨4, _⟩ =>
      !![
        0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
        0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
        -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨5, _⟩ =>
      !![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0;
        0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
        1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0;
        2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma g2SpanMat_certs :
    (∀ r : Fin 6, ∀ i m : Fin 14,
      g2SpanMatLit r i m =
        let w := g2WordKind r m
        if w.1 = 0 then g2UInt r i
        else if w.1 = 1 then (g2AdLit w.2.1).mulVec (g2UInt r) i
        else (g2AdLit w.2.1).mulVec ((g2AdLit w.2.2).mulVec (g2UInt r)) i) ∧
    (∀ r : Fin 6, ∀ i j : Fin 14,
      (g2SpanMatLit r * g2SpanInvInt r) i j =
        if i = j then g2SpanDens r else 0) := by
  have h1 : ∀ r : Fin 6, g2SpanMatLit r = Matrix.of fun i m : Fin 14 ↦
      (let w := g2WordKind r m
       if w.1 = 0 then g2UInt r i
       else if w.1 = 1 then (g2AdLit w.2.1).mulVec (g2UInt r) i
       else (g2AdLit w.2.1).mulVec ((g2AdLit w.2.2).mulVec (g2UInt r)) i) := by
    decide +kernel
  have h2 : ∀ r : Fin 6, g2SpanMatLit r * g2SpanInvInt r =
      Matrix.of fun i j : Fin 14 ↦ if i = j then g2SpanDens r else 0 := by
    decide +kernel
  exact ⟨fun r i m ↦ congrFun (congrFun (h1 r) i) m, fun r i j ↦ congrFun (congrFun (h2 r) i) j⟩

private lemma g2_intMat_cast_mul {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma g2RealEquiv_lie_lit (a : Fin 14) (y : G2RealLieAlg) :
    g2RealEquiv ⁅g2IntGen a, y⁆ =
      ((g2AdLit a).map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv y) := by
  have hmat : g2AdInt a = g2AdLit a := Matrix.ext (g2AdInt_eq_lit a)
  rw [g2RealEquiv_lie_intGen, hmat]

private def g2H : G2RealLieAlg := g2IntGen 0 + (3 : ℝ) • g2IntGen 1

private lemma g2RealEquiv_adH (z : G2RealLieAlg) :
    g2RealEquiv ⁅g2H, z⁆ = (g2AdHLit.map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv z) := by
  dsimp [g2H]
  rw [add_lie, smul_lie, map_add, map_smul, g2RealEquiv_lie_lit, g2RealEquiv_lie_lit]
  ext i
  have h01 : ∀ j : Fin 14,
      (g2AdLit 0 i j : ℝ) + 3 * (g2AdLit 1 i j : ℝ) = (g2AdHLit i j : ℝ) := fun j ↦ by
    exact_mod_cast g2Powers_certs.1 i j
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← h01 j]; ring

private lemma exists_g2_adH_ne_zero {J : LieIdeal ℝ G2RealLieAlg}
    {x₀ : G2RealLieAlg} (hx₀J : x₀ ∈ J) (hx₀_ne : x₀ ≠ 0) :
    ∃ y : G2RealLieAlg, y ∈ J ∧ ⁅g2H, y⁆ ≠ 0 := by
  by_contra hall; push Not at hall
  have hy0 : ⁅g2H, x₀⁆ = 0 := hall x₀ hx₀J
  have hy1 : ⁅g2H, ⁅g2IntGen 3, x₀⁆⁆ = 0 := hall _ (J.lie_mem hx₀J)
  have hy2 : ⁅g2H, ⁅g2IntGen 11, x₀⁆⁆ = 0 := hall _ (J.lie_mem hx₀J)
  let v := g2RealEquiv x₀
  have hstack0 : (g2KerStackLit.map (Int.cast : ℤ → ℝ)).mulVec v = 0 := by
    ext r; simp only [Pi.zero_apply]
    by_cases hr12 : r.val < 12
    · have hrow : ∀ j : Fin 14, g2KerStackLit r j = g2AdHLit ⟨r.val + 2, by omega⟩ j :=
        g2KerStack_certs.1 ⟨r.val, hr12⟩
      have hv0 := congrFun (congrArg g2RealEquiv hy0) ⟨r.val + 2, by omega⟩
      rw [g2RealEquiv_adH, map_zero, Pi.zero_apply] at hv0
      simpa [Matrix.mulVec, dotProduct, hrow] using hv0
    · by_cases hr_eq : r.val = 12
      · have hr12' : r = 12 := Fin.ext hr_eq
        rw [hr12']
        have hrow := g2KerStack_certs.2.1
        have hv1 := congrFun (congrArg g2RealEquiv hy1) 2
        rw [g2RealEquiv_adH, g2RealEquiv_lie_lit, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul,
          map_zero, Pi.zero_apply] at hv1
        simpa [Matrix.mulVec, dotProduct, hrow] using hv1
      · have hr13 : r = 13 := Fin.ext (by omega)
        rw [hr13]
        have hrow := g2KerStack_certs.2.2.1
        have hv2 := congrFun (congrArg g2RealEquiv hy2) 11
        rw [g2RealEquiv_adH, g2RealEquiv_lie_lit, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul,
          map_zero, Pi.zero_apply] at hv2
        simpa [Matrix.mulVec, dotProduct, hrow] using hv2
  have hprod := congrArg ((g2KerLeftInvInt.map (Int.cast : ℤ → ℝ)).mulVec) hstack0
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul] at hprod
  apply hx₀_ne; apply g2RealEquiv.injective; rw [map_zero]; ext i
  have hi := congrFun hprod i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · rw [g2KerStack_certs.2.2.2 i i] at hi; simpa [v] using hi
  · intro j _ hji; rw [g2KerStack_certs.2.2.2 i j]; simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private def g2SqOp (z : G2RealLieAlg) : G2RealLieAlg := ⁅g2H, ⁅g2H, z⁆⁆

private def g2PolyOp (r : Fin 6) (z : G2RealLieAlg) : G2RealLieAlg :=
  let c := g2PolyCoeffs r
  let z1 := g2SqOp z; let z2 := g2SqOp z1; let z3 := g2SqOp z2
  let z4 := g2SqOp z3; let z5 := g2SqOp z4
  (c 0 : ℝ) • z + (c 1 : ℝ) • z1 + (c 2 : ℝ) • z2 +
    (c 3 : ℝ) • z3 + (c 4 : ℝ) • z4 + (c 5 : ℝ) • z5

private lemma g2PolyOp_mem (J : LieIdeal ℝ G2RealLieAlg) (r : Fin 6)
    {z : G2RealLieAlg} (hz : z ∈ J) : g2PolyOp r z ∈ J := by
  have hS : ∀ {w : G2RealLieAlg}, w ∈ J → g2SqOp w ∈ J := fun {w} hw ↦ J.lie_mem (J.lie_mem hw)
  have hz1 := hS hz; have hz2 := hS hz1; have hz3 := hS hz2
  have hz4 := hS hz3; have hz5 := hS hz4
  exact J.add_mem (J.add_mem (J.add_mem (J.add_mem (J.add_mem
    (J.smul_mem _ hz) (J.smul_mem _ hz1)) (J.smul_mem _ hz2))
    (J.smul_mem _ hz3)) (J.smul_mem _ hz4)) (J.smul_mem _ hz5)

private lemma g2RealEquiv_polyOp (r : Fin 6) (z : G2RealLieAlg) :
    g2RealEquiv (g2PolyOp r z) =
      ((g2PolyLit r).map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv z) := by
  have hS1 : g2AdHLit * g2AdHLit = g2S1Lit := Matrix.ext g2Powers_certs.2.1
  have hS2 : g2S1Lit * g2S1Lit = g2S2Lit := Matrix.ext g2Powers_certs.2.2.1
  have hS3 : g2S1Lit * g2S2Lit = g2S3Lit := Matrix.ext g2Powers_certs.2.2.2.1
  have hS4 : g2S1Lit * g2S3Lit = g2S4Lit := Matrix.ext g2Powers_certs.2.2.2.2.1
  have hS5 : g2S1Lit * g2S4Lit = g2S5Lit := Matrix.ext g2Powers_certs.2.2.2.2.2
  have hS_eq : ∀ w : G2RealLieAlg, g2RealEquiv (g2SqOp w) =
      (g2S1Lit.map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv w) := fun w ↦ by
    dsimp [g2SqOp]; rw [g2RealEquiv_adH, g2RealEquiv_adH, Matrix.mulVec_mulVec,
      ← g2_intMat_cast_mul, hS1]
  dsimp [g2PolyOp]
  have e1 := hS_eq z
  have e2 : g2RealEquiv (g2SqOp (g2SqOp z)) =
      (g2S2Lit.map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv z) := by
    rw [hS_eq, e1, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul, hS2]
  have e3 : g2RealEquiv (g2SqOp (g2SqOp (g2SqOp z))) =
      (g2S3Lit.map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv z) := by
    rw [hS_eq, e2, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul, hS3]
  have e4 : g2RealEquiv (g2SqOp (g2SqOp (g2SqOp (g2SqOp z)))) =
      (g2S4Lit.map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv z) := by
    rw [hS_eq, e3, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul, hS4]
  have e5 : g2RealEquiv (g2SqOp (g2SqOp (g2SqOp (g2SqOp (g2SqOp z))))) =
      (g2S5Lit.map (Int.cast : ℤ → ℝ)).mulVec (g2RealEquiv z) := by
    rw [hS_eq, e4, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul, hS5]
  simp only [map_add, map_smul, e1, e2, e3, e4, e5]
  ext i
  have hdef : ∀ j : Fin 14, (g2PolyLit r i j : ℝ) =
      (g2PolyCoeffs r 0 : ℝ) * (if i = j then 1 else 0) +
      (g2PolyCoeffs r 1 : ℝ) * (g2S1Lit i j : ℝ) +
      (g2PolyCoeffs r 2 : ℝ) * (g2S2Lit i j : ℝ) +
      (g2PolyCoeffs r 3 : ℝ) * (g2S3Lit i j : ℝ) +
      (g2PolyCoeffs r 4 : ℝ) * (g2S4Lit i j : ℝ) +
      (g2PolyCoeffs r 5 : ℝ) * (g2S5Lit i j : ℝ) := fun j ↦ by
    have h := congrArg (Int.cast : ℤ → ℝ) (g2Lagrange_and_proj_certs.1 r i j)
    simpa [Matrix.one_apply] using h
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    smul_eq_mul, hdef]
  have hid : (g2PolyCoeffs r 0 : ℝ) * g2RealEquiv z i =
      ∑ j : Fin 14, (g2PolyCoeffs r 0 : ℝ) * (if i = j then 1 else 0) * g2RealEquiv z j := by
    simp [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  rw [hid]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_g2_polyOp_ne_zero {y : G2RealLieAlg} (hHy_ne : ⁅g2H, y⁆ ≠ 0) :
    ∃ r : Fin 6, g2PolyOp r ⁅g2H, y⁆ ≠ 0 := by
  by_contra hall_r; push Not at hall_r
  have hsum0 : ∑ r : Fin 6, (g2LagWeights r : ℝ) • g2RealEquiv (g2PolyOp r ⁅g2H, y⁆) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [hall_r r, map_zero, smul_zero]
  have hsum_eq : ∑ r : Fin 6, (g2LagWeights r : ℝ) • g2RealEquiv (g2PolyOp r ⁅g2H, y⁆) =
      (479001600 : ℝ) • g2RealEquiv ⁅g2H, y⁆ := by
    simp_rw [g2RealEquiv_polyOp, g2RealEquiv_adH, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul]
    ext i
    have hcert : ∀ j : Fin 14,
        ∑ r : Fin 6, g2LagWeights r * (g2PolyLit r * g2AdHLit) i j =
          479001600 * g2AdHLit i j := fun j ↦ by
      have h := g2Lagrange_and_proj_certs.2.1 i j
      rw [Finset.sum_mul, Matrix.sum_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (g2LagWeights r • g2PolyLit r) i k = g2LagWeights r * g2PolyLit r i k := rfl
      rw [hk, mul_assoc]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, smul_eq_mul]
    calc ∑ r : Fin 6, (g2LagWeights r : ℝ) *
          ∑ j : Fin 14, ((g2PolyLit r * g2AdHLit) i j : ℝ) * g2RealEquiv y j
        = ∑ j : Fin 14, (∑ r : Fin 6, (g2LagWeights r : ℝ) *
            ((g2PolyLit r * g2AdHLit) i j : ℝ)) * g2RealEquiv y j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (479001600 : ℝ) *
            ∑ j : Fin 14, (g2AdHLit i j : ℝ) * g2RealEquiv y j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : ∑ r : Fin 6, (g2LagWeights r : ℝ) * ((g2PolyLit r * g2AdHLit) i j : ℝ) =
              (479001600 : ℝ) * (g2AdHLit i j : ℝ) := by
            exact_mod_cast hcert j
          rw [hj, mul_assoc]
  rw [hsum_eq] at hsum0
  apply hHy_ne; apply g2RealEquiv.injective; rw [map_zero]
  ext i; have hi := congrFun hsum0 i; simpa using hi

private theorem g2RealLieAlg_ideal_dichotomy (J : LieIdeal ℝ G2RealLieAlg) :
    J = ⊥ ∨ J = ⊤ := by
  classical
  by_cases hbot : J = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x : G2RealLieAlg, x ∈ J ∧ x ≠ 0 := by
      by_contra hall; push Not at hall; apply hbot; rw [eq_bot_iff]
      intro x hx; rw [LieSubmodule.mem_bot]; exact hall x hx
    obtain ⟨x₀, hx₀J, hx₀_ne⟩ := hex
    obtain ⟨y, hyJ, hHy_ne⟩ := exists_g2_adH_ne_zero hx₀J hx₀_ne
    obtain ⟨r, hzr_ne⟩ := exists_g2_polyOp_ne_zero hHy_ne
    let zr := g2PolyOp r ⁅g2H, y⁆
    have hzrJ : zr ∈ J := g2PolyOp_mem J r (J.lie_mem hyJ)
    let Ur : G2RealLieAlg := g2RealEquiv.symm (fun i ↦ (g2UInt r i : ℝ))
    let Vr : G2RealLieAlg := g2RealEquiv.symm (fun i ↦ (g2VInt r i : ℝ))
    let CrR := (g2CInt r).map (Int.cast : ℤ → ℝ)
    let α : ℝ := (CrR.mulVec (g2RealEquiv y)) 0
    let β : ℝ := (CrR.mulVec (g2RealEquiv y)) 1
    have hzr_decomp : zr = α • Ur + β • Vr := by
      apply g2RealEquiv.injective
      dsimp [zr]
      rw [g2RealEquiv_polyOp, g2RealEquiv_adH, Matrix.mulVec_mulVec, ← g2_intMat_cast_mul,
        map_add, map_smul, map_smul, g2RealEquiv.apply_symm_apply, g2RealEquiv.apply_symm_apply]
      have hp := g2Lagrange_and_proj_certs.2.2.1 r
      have hpR : (g2PolyLit r * g2AdHLit).map (Int.cast : ℤ → ℝ) =
          (g2UVMatInt r).map (Int.cast : ℤ → ℝ) * CrR := by
        rw [← g2_intMat_cast_mul]; congr 1; exact Matrix.ext hp
      rw [hpR, ← Matrix.mulVec_mulVec]
      ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g2UVMatInt, α, β]
      ring
    have hαβ_pos : 0 < α ^ 2 + β ^ 2 := by
      by_contra hle
      have h0 : α ^ 2 + β ^ 2 ≤ 0 := not_lt.mp hle
      have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      apply hzr_ne; change zr = 0; rw [hzr_decomp, hα0, hβ0, zero_smul, zero_smul, add_zero]
    have hH_Ur : ⁅g2H, Ur⁆ = (g2RootLam r : ℝ) • Vr := by
      apply g2RealEquiv.injective
      rw [g2RealEquiv_adH, map_smul, g2RealEquiv.apply_symm_apply, g2RealEquiv.apply_symm_apply]
      ext i
      have hiR := congrArg (Int.cast : ℤ → ℝ) (g2Lagrange_and_proj_certs.2.2.2 r i).1
      simpa [Matrix.mulVec, dotProduct] using hiR
    have hH_Vr : ⁅g2H, Vr⁆ = -(g2RootLam r : ℝ) • Ur := by
      apply g2RealEquiv.injective
      rw [g2RealEquiv_adH, map_smul, g2RealEquiv.apply_symm_apply, g2RealEquiv.apply_symm_apply]
      ext i
      have hiR := congrArg (Int.cast : ℤ → ℝ) (g2Lagrange_and_proj_certs.2.2.2 r i).2
      simpa [Matrix.mulVec, dotProduct] using hiR
    have hlam_pos : (0 : ℝ) < g2RootLam r := by
      fin_cases r <;> norm_num [g2RootLam]
    have hUrJ : Ur ∈ J := by
      have hcomb_mem : ((g2RootLam r : ℝ) * α) • zr - β • ⁅g2H, zr⁆ ∈ J :=
        J.sub_mem (J.smul_mem _ hzrJ) (J.smul_mem _ (J.lie_mem hzrJ))
      have hcomb_eq : ((g2RootLam r : ℝ) * α) • zr - β • ⁅g2H, zr⁆ =
          ((g2RootLam r : ℝ) * (α ^ 2 + β ^ 2)) • Ur := by
        rw [hzr_decomp, lie_add, lie_smul, lie_smul, hH_Ur, hH_Vr]
        module
      rw [hcomb_eq] at hcomb_mem
      have hne : (g2RootLam r : ℝ) * (α ^ 2 + β ^ 2) ≠ 0 := (mul_pos hlam_pos hαβ_pos).ne'
      have hsc := J.smul_mem ((g2RootLam r : ℝ) * (α ^ 2 + β ^ 2))⁻¹ hcomb_mem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsc
    let wordVec (m : Fin 14) : G2RealLieAlg :=
      let w := g2WordKind r m
      if w.1 = 0 then Ur
      else if w.1 = 1 then ⁅g2IntGen w.2.1, Ur⁆
      else ⁅g2IntGen w.2.1, ⁅g2IntGen w.2.2, Ur⁆⁆
    have hword_mem : ∀ m : Fin 14, wordVec m ∈ J := fun m ↦ by
      dsimp [wordVec]; split_ifs
      · exact hUrJ
      · exact J.lie_mem hUrJ
      · exact J.lie_mem (J.lie_mem hUrJ)
    have hword_coords : ∀ m i : Fin 14,
        g2RealEquiv (wordVec m) i = (g2SpanMatLit r i m : ℝ) := fun m i ↦ by
      have hcert := congrArg (Int.cast : ℤ → ℝ) (g2SpanMat_certs.1 r i m)
      rw [hcert]; dsimp [wordVec]; split_ifs with h0 h1
      · rw [g2RealEquiv.apply_symm_apply]
      · rw [g2RealEquiv_lie_lit, g2RealEquiv.apply_symm_apply]; simp [Matrix.mulVec, dotProduct]
      · rw [g2RealEquiv_lie_lit, g2RealEquiv_lie_lit, g2RealEquiv.apply_symm_apply]
        simp [Matrix.mulVec, dotProduct]
    have hden_ne : (g2SpanDens r : ℝ) ≠ 0 := by fin_cases r <;> norm_num [g2SpanDens]
    have hgen_all : ∀ j : Fin 14, g2IntGen j ∈ J := fun j ↦ by
      have hsumJ : ∑ m : Fin 14, (g2SpanInvInt r m j : ℝ) • wordVec m ∈ J :=
        J.sum_mem fun m _ ↦ J.smul_mem _ (hword_mem m)
      have hsum_eq : ∑ m : Fin 14, (g2SpanInvInt r m j : ℝ) • wordVec m =
          (g2SpanDens r : ℝ) • g2IntGen j := by
        apply g2RealEquiv.injective
        rw [map_sum, map_smul, g2RealEquiv_intGen]
        ext i
        have hminv := congrArg (Int.cast : ℤ → ℝ) (g2SpanMat_certs.2 r i j)
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hword_coords]
        have lhs_eq : (∑ m : Fin 14, (g2SpanInvInt r m j : ℝ) * (g2SpanMatLit r i m : ℝ)) =
            (((g2SpanMatLit r * g2SpanInvInt r) i j : ℤ) : ℝ) := by
          simp [Matrix.mul_apply, mul_comm]
        rw [lhs_eq, hminv]
        by_cases hij : i = j <;> simp [hij]
      rw [hsum_eq] at hsumJ
      have hsc := J.smul_mem (g2SpanDens r : ℝ)⁻¹ hsumJ
      rwa [smul_smul, inv_mul_cancel₀ hden_ne, one_smul] at hsc
    rw [eq_top_iff]; intro z _
    have hz : z = ∑ j : Fin 14, g2RealEquiv z j • g2IntGen j := by
      rw [← g2RealEquiv_symm_eq, g2RealEquiv.symm_apply_apply]
    rw [hz]; exact J.sum_mem fun j _ ↦ J.smul_mem _ (hgen_all j)

private lemma g2RealLieAlg_nonabelian : ∃ x y : G2RealLieAlg, ⁅x, y⁆ ≠ 0 := by
  refine ⟨g2IntGen 0, g2IntGen 6, fun h0 ↦ ?_⟩
  have hc := congrFun (congrArg g2RealEquiv h0) 3
  rw [g2RealEquiv_lie_lit, map_zero, Pi.zero_apply, g2RealEquiv_intGen] at hc
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hc
  rw [Finset.sum_eq_single (6 : Fin 14)] at hc
  · have hv : g2AdLit 0 3 6 = 1 := by decide +kernel
    rw [hv] at hc; simp at hc
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

instance instIsSimpleLieAlgebraG2 : LieAlgebra.IsSimple ℝ G2RealLieAlg where
  eq_bot_or_eq_top := g2RealLieAlg_ideal_dichotomy
  non_abelian := fun hab ↦ by
    obtain ⟨x, y, hne⟩ := g2RealLieAlg_nonabelian
    exact hne (hab.trivial x y)

/-- **AG2 (`G2CompactGroup`):** Compact connected centerless simple Lie group `G_2 ≤ U(14)`. -/
abbrev G2CompactGroup : Type := AdjointCompactGroup g2AdBasis

/-- **AG2a (`g2IsCompactConnectedSimpleLieGroup`):** `IsCompactConnectedSimpleLieGroup` on
    `G2CompactGroup` (`d = 14`, `π_1 = 1`, `|Z| = 1`). -/
def g2IsCompactConnectedSimpleLieGroup : IsCompactConnectedSimpleLieGroup G2CompactGroup :=
  adjointIsCompactConnectedSimpleLieGroup g2AdBasis (by decide) (by decide)
    g2AdBasis_ad_skew g2RealLieAlg_ideal_dichotomy g2RealLieAlg_nonabelian
    CompactSimpleGaugeFamily.g2.toCentralQuotientDatum rfl

/-- **AG2b (`g2FaithfulGaugeCarrier`):** `FaithfulGaugeCarrier G2CompactGroup 14`. -/
def g2FaithfulGaugeCarrier : FaithfulGaugeCarrier G2CompactGroup 14 :=
  adjointFaithfulGaugeCarrier g2AdBasis (by decide) (by decide)
    g2AdBasis_ad_skew g2RealLieAlg_ideal_dichotomy g2RealLieAlg_nonabelian
    CompactSimpleGaugeFamily.g2.toCentralQuotientDatum rfl

theorem g2CompactGroup_center_eq_bot : Subgroup.center G2CompactGroup = ⊥ :=
  adjointCompactGroup_center_eq_bot g2AdBasis g2AdBasis_ad_skew
    g2RealLieAlg_ideal_dichotomy g2RealLieAlg_nonabelian

theorem g2CompactGroup_normal_dichotomy
    (N : Subgroup G2CompactGroup) (hN : N.Normal) : N = ⊥ ∨ N = ⊤ :=
  adjointCompactGroup_normal_dichotomy g2AdBasis (by decide) (by decide)
    g2AdBasis_ad_skew g2RealLieAlg_ideal_dichotomy g2RealLieAlg_nonabelian N hN

/-- **AG2c (`g2_dim14_killingRatio_and_rate`):** `simpleLieDim = 14`, `killingRatio = 1`,
    `0 < afOneLoopStep13`, and `β ^ 112 * exp(-(β * δ))` even-box large-field suppression. -/
theorem g2_dim14_killingRatio_and_rate :
    simpleLieDim g2IsCompactConnectedSimpleLieGroup = 14 ∧
    killingRatio g2IsCompactConnectedSimpleLieGroup = 1 ∧
    0 < afOneLoopStep13 G2CompactGroup g2IsCompactConnectedSimpleLieGroup ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G2CompactGroup g2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ (14 : ℝ) -
              g2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 112 * Real.exp (-(β * δ))) := by
  have hdim : simpleLieDim g2IsCompactConnectedSimpleLieGroup = 14 :=
    simpleLieDim_adjoint_eq g2AdBasis (by decide) (by decide)
      g2AdBasis_ad_skew g2RealLieAlg_ideal_dichotomy g2RealLieAlg_nonabelian
      CompactSimpleGaugeFamily.g2.toCentralQuotientDatum rfl
  have hkr : killingRatio g2IsCompactConnectedSimpleLieGroup = 1 :=
    killingRatio_adjoint_eq_one g2AdBasis (by decide) (by decide)
      g2AdBasis_ad_skew g2RealLieAlg_ideal_dichotomy g2RealLieAlg_nonabelian
      CompactSimpleGaugeFamily.g2.toCentralQuotientDatum rfl
  refine ⟨hdim, hkr, (afOneLoopStep13_pos G2CompactGroup g2IsCompactConnectedSimpleLieGroup).1, ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox g2IsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb
  exact hb

/-!
## Sections 3–5 (`AG3`–`AG5`): Centralizer Chain `f4Subalgebra ≤ e6Subalgebra ≤ e7Subalgebra`
-/

/-- Elementary bosonic generator `⟨(so16Elem a b, 0)⟩ ∈ E8Compact`. -/
def e8BosElem (a b : Fin 16) : E8Compact := ⟨(so16Elem a b, 0)⟩

/-- Elementary spinor basis vector `⟨(0, Pi.single k 1)⟩ ∈ E8Compact`. -/
def e8SpinElem (k : Fin 8 × Fin 16) : E8Compact := ⟨(0, Pi.single k 1)⟩

private lemma so16_skew_entry' (A : so16Submodule) (i j : Fin 16) : A.1 j i = -A.1 i j := by
  have h := congrFun (congrFun A.2 i) j; simpa using h

private lemma so16_diag_zero' (A : so16Submodule) (i : Fin 16) : A.1 i i = 0 := by
  have h := so16_skew_entry' A i i; linarith

private lemma e8BosElem_diag (a : Fin 16) : e8BosElem a a = 0 := by
  apply E8Compact.ext; apply Prod.ext
  · exact so16Elem_diag a
  · rfl

private lemma e8BosElem_swap (a b : Fin 16) : e8BosElem b a = -e8BosElem a b := by
  apply E8Compact.ext; apply Prod.ext
  · simp only [e8BosElem, e8Compact_neg_val, Prod.fst_neg]; exact so16Elem_swap a b
  · simp [e8BosElem]

private lemma e8Compact_so16_half_sum (B : so16Submodule) :
    (⟨(B, 0)⟩ : E8Compact) =
      (1 / 2 : ℝ) • ∑ a : Fin 16, ∑ b : Fin 16, B.1 a b • e8BosElem a b := by
  have h1 : ∀ (s : Finset (Fin 16)) (f : Fin 16 → E8Compact),
      (∑ i ∈ s, f i).val.1 = ∑ i ∈ s, (f i).val.1 := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have h2 : ∀ (s : Finset (Fin 16)) (f : Fin 16 → E8Compact),
      (∑ i ∈ s, f i).val.2 = ∑ i ∈ s, (f i).val.2 := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  apply E8Compact.ext; apply Prod.ext
  · rw [e8Compact_smul_val, Prod.smul_fst, h1]
    simp_rw [h1, e8Compact_smul_val, Prod.smul_fst, e8BosElem]
    exact so16_eq_half_sum_elem B
  · rw [e8Compact_smul_val, Prod.smul_snd, h2]
    simp_rw [h2, e8Compact_smul_val, Prod.smul_snd, e8BosElem, smul_zero,
      Finset.sum_const_zero, smul_zero]

private lemma bracket_e8BosElem (a b c d : Fin 16) :
    ⁅e8BosElem a b, e8BosElem c d⁆ =
      (if b = c then (1 : ℝ) else 0) • e8BosElem a d -
      (if a = c then (1 : ℝ) else 0) • e8BosElem b d -
      (if b = d then (1 : ℝ) else 0) • e8BosElem a c +
      (if a = d then (1 : ℝ) else 0) • e8BosElem b c := by
  have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) 0).1 = 0 := by
    change (e8SpinorBilinLin 0 0).1 = 0; rw [map_zero]; rfl
  have ha0 : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, e8SpinorAct M 0 = 0 := fun M ↦ by
    change e8SpinorActLin M 0 = 0; rw [map_zero]
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext
    change ((so16Elem a b).1 * (so16Elem c d).1 - (so16Elem c d).1 * (so16Elem a b).1) +
        (-1 : ℝ) • (e8SpinorBilin 0 0).1 = _
    rw [hb0, smul_zero, add_zero, so16Elem_comm a b c d]; rfl
  · change e8SpinorAct (so16Elem a b).1 0 - e8SpinorAct (so16Elem c d).1 0 = _
    rw [ha0, ha0, sub_self]
    simp only [e8Compact_sub_val, e8Compact_add_val, e8Compact_smul_val, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd, e8BosElem, smul_zero, sub_zero, add_zero]

private lemma e8Inner_bosElem_left {a b : Fin 16} (hab : a < b) (x : E8Compact) :
    e8Inner (e8BosElem a b) x = x.val.1.1 a b := by
  unfold e8Inner e8BosElem
  simp only [zero_dotProduct, add_zero, so16Elem_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (if μ = a ∧ ν = b then (1 : ℝ) else 0) * x.val.1.1 μ ν) = x.val.1.1 a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro ν _ hν; simp [hν]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (if μ = b ∧ ν = a then (1 : ℝ) else 0) * x.val.1.1 μ ν) = x.val.1.1 b a := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro ν _ hν; simp [hν]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hne : a ≠ b := hab.ne
  rw [h1, h2, so16_skew_entry' x.val.1 a b]; ring

private lemma e8Inner_spinElem_left (k : Fin 8 × Fin 16) (x : E8Compact) :
    e8Inner (e8SpinElem k) x = x.val.2 k := by
  unfold e8Inner e8SpinElem; simp

/-- Centralizer `LieSubalgebra` of any finite list `S ⊂ E8Compact` (3-line Jacobi closure). -/
def centralizerSubalg (S : List E8Compact) : LieSubalgebra ℝ E8Compact where
  carrier := {x : E8Compact | ∀ q ∈ S, ⁅q, x⁆ = 0}
  zero_mem' q _ := lie_zero q
  add_mem' {x y} hx hy q hq := by rw [lie_add, hx q hq, hy q hq, add_zero]
  smul_mem' r {x} hx q hq := by rw [lie_smul, hx q hq, smul_zero]
  lie_mem' {x y} hx hy q hq := by
    rw [leibniz_lie, hx q hq, hy q hq, zero_lie, lie_zero, add_zero]

/-- Centralizing `𝔰𝔲(2)_+ ⊂ 𝔰𝔲(3) ⊂ 𝔤_2` generators in `𝔰𝔬(7)_{0..6} ⊂ E8Compact`. -/
def qE7_1 : E8Compact := e8BosElem 3 4 + e8BosElem 5 6
def qE7_2 : E8Compact := e8BosElem 3 5 - e8BosElem 4 6
def qE6_3 : E8Compact := e8BosElem 1 2 - e8BosElem 3 4
def qE6_4 : E8Compact := e8BosElem 1 3 + e8BosElem 2 4
def qF4_5 : E8Compact := e8BosElem 0 1 - e8BosElem 3 6
def qF4_6 : E8Compact := e8BosElem 0 2 + e8BosElem 3 5

/-- **AG5a (`e7Subalgebra`):** `133`-dimensional centralizer in `E8Compact` of
    `𝔰𝔲(2)_+ = ⟨qE7_1, qE7_2⟩`. -/
def e7Subalgebra : LieSubalgebra ℝ E8Compact :=
  centralizerSubalg [qE7_1, qE7_2]

/-- **AG4a (`e6Subalgebra`):** `78`-dimensional centralizer in `E8Compact` of
    `𝔰𝔲(3) = ⟨qE7_1, qE7_2, qE6_3, qE6_4⟩`. -/
def e6Subalgebra : LieSubalgebra ℝ E8Compact :=
  centralizerSubalg [qE7_1, qE7_2, qE6_3, qE6_4]

/-- **AG3a (`f4Subalgebra`):** `52`-dimensional centralizer in `E8Compact` of
    `⟨qE7_1, qE7_2, qE6_3, qE6_4, qF4_5, qF4_6⟩`. -/
def f4Subalgebra : LieSubalgebra ℝ E8Compact :=
  centralizerSubalg [qE7_1, qE7_2, qE6_3, qE6_4, qF4_5, qF4_6]

theorem f4Subalgebra_le_e6Subalgebra : f4Subalgebra ≤ e6Subalgebra := by
  intro x hx q hq
  exact hx q (by simp only [List.mem_cons] at hq ⊢; tauto)

theorem e6Subalgebra_le_e7Subalgebra : e6Subalgebra ≤ e7Subalgebra := by
  intro x hx q hq
  exact hx q (by simp only [List.mem_cons] at hq ⊢; tauto)

-- Auxiliary bosonic combinations `J_6 ∈ e6Subalgebra` and `R_1, R_2, R_3 ∈ e7Subalgebra`:
def j6Elem : E8Compact := e8BosElem 1 2 + e8BosElem 3 4 - e8BosElem 5 6
def r1Elem : E8Compact := e8BosElem 3 4 - e8BosElem 5 6
def r2Elem : E8Compact := e8BosElem 3 5 + e8BosElem 4 6
def r3Elem : E8Compact := e8BosElem 3 6 - e8BosElem 4 5

-- Kronecker formulas for `clifford16WeylG` and `e8SpinorGen`:
private lemma majorana9Real_eq_intCast (p : Fin 9) :
    majorana9Real p = (maj9Int p).map Int.cast := by
  unfold majorana9Real maj9Int
  by_cases h1 : p.val < 7
  · simp only [h1, ↓reduceDIte]
    ext i j
    rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
    rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    change (((octLeftInt ⟨p.val, h1⟩).map Int.cast) ⊗ₖ !![(0 : ℝ), 1; -1, 0]) (vi, εi) (vj, εj) =
      Int.cast ((octLeftInt ⟨p.val, h1⟩ ⊗ₖ !![(0 : ℤ), 1; -1, 0]) (vi, εi) (vj, εj))
    fin_cases εi <;> fin_cases εj <;> simp [Matrix.kroneckerMap_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : p.val = 7
    · simp only [h2, ↓reduceIte]
      ext i j
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      change ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![(0 : ℝ), 1; 1, 0]) (vi, εi) (vj, εj) =
        Int.cast (((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ !![(0 : ℤ), 1; 1, 0]) (vi, εi) (vj, εj))
      by_cases hv : vi = vj <;> fin_cases εi <;> fin_cases εj <;>
        simp [hv, Matrix.kroneckerMap_apply]
    · simp only [h2, ↓reduceIte]
      ext i j
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      change ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![(1 : ℝ), 0; 0, -1]) (vi, εi) (vj, εj) =
        Int.cast (((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ !![(1 : ℤ), 0; 0, -1]) (vi, εi) (vj, εj))
      by_cases hv : vi = vj <;> fin_cases εi <;> fin_cases εj <;>
        simp [hv, Matrix.kroneckerMap_apply]

private lemma clifford16WeylG_kronecker (μ : Fin 16) :
    clifford16WeylG μ =
      if h : μ.val < 7 then
        ((octLeftInt ⟨μ.val, h⟩).map Int.cast) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ)
      else
        (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ ((maj9Int ⟨μ.val - 7, by omega⟩).map Int.cast) := by
  by_cases h : μ.val < 7
  · unfold clifford16WeylG; simp only [h, ↓reduceDIte]; rfl
  · unfold clifford16WeylG; simp only [h, ↓reduceDIte, majorana9Real_eq_intCast]

private def octPairInt (a b : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  octLeftInt a * (octLeftInt b)ᵀ - octLeftInt b * (octLeftInt a)ᵀ

private lemma octLeft_and_maj9_int_certs :
    (∀ u : Fin 7, ∀ i j : Fin 8, octLeftInt u j i = -octLeftInt u i j) ∧
    (∀ u : Fin 7, ∀ v : Fin 8, octLeftInt u v 0 = if v.val = u.val + 1 then 1 else 0) ∧
    (∀ a b : Fin 7, octPairInt a b 0 0 = 0) ∧
    (∀ p : Fin 9, ∀ i j : Fin 16, maj9Int p j i = maj9Int p i j) ∧
    (∀ p : Fin 9, (maj9Int p).trace = 0) ∧
    (∀ p q : Fin 9, (maj9Int p * maj9Int q).trace = if p = q then 16 else 0) ∧
    (∀ p : Fin 9, maj9Int p 0 0 = if p.val = 8 then 1 else 0) := by
  have h1 : ∀ u : Fin 7, (octLeftInt u)ᵀ = -octLeftInt u := by decide +kernel
  have h2 : ∀ u : Fin 7, (fun v : Fin 8 ↦ octLeftInt u v 0) =
      fun v : Fin 8 ↦ if v.val = u.val + 1 then 1 else 0 := by decide +kernel
  have h3 : ∀ a : Fin 7, (fun b : Fin 7 ↦ octPairInt a b 0 0) = fun _ : Fin 7 ↦ 0 := by
    decide +kernel
  have h4 : ∀ p : Fin 9, (maj9Int p)ᵀ = maj9Int p := by decide +kernel
  have h5 : ∀ p : Fin 9, (maj9Int p).trace = 0 := by decide +kernel
  have h6 : ∀ p : Fin 9, (fun q : Fin 9 ↦ (maj9Int p * maj9Int q).trace) =
      fun q : Fin 9 ↦ if p = q then 16 else 0 := by decide +kernel
  have h7 : ∀ p : Fin 9, maj9Int p 0 0 = if p.val = 8 then 1 else 0 := by decide +kernel
  exact ⟨fun u i j ↦ congrFun (congrFun (h1 u) i) j, fun u v ↦ congrFun (h2 u) v,
    fun a b ↦ congrFun (h3 a) b, fun p i j ↦ congrFun (congrFun (h4 p) i) j, h5,
    fun p q ↦ congrFun (h6 p) q, h7⟩

private lemma e8SpinorGen_lt7_lt7 {a b : Fin 16} (ha : a.val < 7) (hb : b.val < 7)
    (v u : Fin 8) (t s : Fin 16) :
    e8SpinorGen a b (v, t) (u, s) =
      (1 / 4 : ℝ) * (octPairInt ⟨a.val, ha⟩ ⟨b.val, hb⟩ v u : ℝ) *
        (if t = s then 1 else 0) := by
  unfold e8SpinorGen
  rw [clifford16WeylG_kronecker a, clifford16WeylG_kronecker b]
  simp only [ha, hb, ↓reduceDIte]
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul,
    octPairInt, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  push_cast; ring

private lemma e8SpinorGen_lt7_ge7 {a b : Fin 16} (ha : a.val < 7) (hb : 7 ≤ b.val)
    (v u : Fin 8) (t s : Fin 16) :
    e8SpinorGen a b (v, t) (u, s) =
      (1 / 2 : ℝ) * (octLeftInt ⟨a.val, ha⟩ v u : ℝ) *
        (maj9Int ⟨b.val - 7, by omega⟩ t s : ℝ) := by
  have hbn : ¬ b.val < 7 := by omega
  unfold e8SpinorGen
  rw [clifford16WeylG_kronecker a, clifford16WeylG_kronecker b]
  simp only [ha, hbn, ↓reduceDIte]
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  have hsk : ((octLeftInt ⟨a.val, ha⟩).map (Int.cast : ℤ → ℝ))ᵀ =
      -((octLeftInt ⟨a.val, ha⟩).map (Int.cast : ℤ → ℝ)) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply]
    exact_mod_cast octLeft_and_maj9_int_certs.1 ⟨a.val, ha⟩ i j
  have hsy : ((maj9Int ⟨b.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ))ᵀ =
      (maj9Int ⟨b.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast octLeft_and_maj9_int_certs.2.2.2.1 ⟨b.val - 7, by omega⟩ i j
  rw [hsk, hsy]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply,
    Matrix.map_apply, smul_eq_mul]
  ring

private lemma e8SpinorGen_ge7_ge7 {a b : Fin 16} (ha : 7 ≤ a.val) (hb : 7 ≤ b.val)
    (v u : Fin 8) (t s : Fin 16) :
    e8SpinorGen a b (v, t) (u, s) =
      if v = u then e8SpinorGen a b (0, t) (0, s) else 0 := by
  have han : ¬ a.val < 7 := by omega
  have hbn : ¬ b.val < 7 := by omega
  unfold e8SpinorGen
  rw [clifford16WeylG_kronecker a, clifford16WeylG_kronecker b]
  simp only [han, hbn, ↓reduceDIte]
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul]
  by_cases hvu : v = u <;> simp [hvu, Matrix.kroneckerMap_apply]

-- Exact characterization of `⁅qGen r, x⁆ = 0` for the 6 centralizer generators:
private def qGen (r : Fin 6) : E8Compact :=
  match r with
  | ⟨0, _⟩ => qE7_1
  | ⟨1, _⟩ => qE7_2
  | ⟨2, _⟩ => qE6_3
  | ⟨3, _⟩ => qE6_4
  | ⟨4, _⟩ => qF4_5
  | ⟨5, _⟩ => qF4_6

private def qPairs (r : Fin 6) : (Fin 7 × Fin 7) × ℤ × (Fin 7 × Fin 7) :=
  match r with
  | ⟨0, _⟩ => ((3, 4), 1, (5, 6))
  | ⟨1, _⟩ => ((3, 5), -1, (4, 6))
  | ⟨2, _⟩ => ((1, 2), -1, (3, 4))
  | ⟨3, _⟩ => ((1, 3), 1, (2, 4))
  | ⟨4, _⟩ => ((0, 1), -1, (3, 6))
  | ⟨5, _⟩ => ((0, 2), 1, (3, 5))

private def qMat7Int (r : Fin 6) : Matrix (Fin 7) (Fin 7) ℤ :=
  let p := qPairs r
  let e (a b : Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
    Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else if i = b ∧ j = a then -1 else 0
  e p.1.1 p.1.2 + p.2.1 • e p.2.2.1 p.2.2.2

private def qOct8Int (r : Fin 6) : Matrix (Fin 8) (Fin 8) ℤ :=
  let p := qPairs r
  octPairInt p.1.1 p.1.2 + p.2.1 • octPairInt p.2.2.1 p.2.2.2

private lemma qGram_certs :
    (∀ r : Fin 2, ∀ v u : Fin 8, u.val < 4 → qOct8Int ⟨r.val, by omega⟩ v u = 0) ∧
    (∀ r : Fin 4, ∀ v u : Fin 8, u.val < 2 → qOct8Int ⟨r.val, by omega⟩ v u = 0) ∧
    (∀ r : Fin 6, ∀ v : Fin 8, qOct8Int r v 0 = 0) ∧
    (∀ u u' : Fin 8,
      (∑ r : Fin 2, (qOct8Int ⟨r.val, by omega⟩)ᵀ * qOct8Int ⟨r.val, by omega⟩) u u' =
        if u = u' ∧ 4 ≤ u.val then 32 else 0) ∧
    (∀ u u' : Fin 8,
      (∑ r : Fin 4, (qOct8Int ⟨r.val, by omega⟩)ᵀ * qOct8Int ⟨r.val, by omega⟩) u u' =
        if u = u' then (![0, 0, 32, 32, 64, 64, 32, 32] : Fin 8 → ℤ) u else 0) ∧
    (∀ u u' : Fin 8,
      (∑ r : Fin 6, (qOct8Int r)ᵀ * qOct8Int r) u u' =
        if u = u' then (![0, 32, 48, 48, 96, 64, 48, 48] : Fin 8 → ℤ) u else 0) ∧
    (∀ a b : Fin 7,
      (∑ r : Fin 2, (qMat7Int ⟨r.val, by omega⟩)ᵀ * qMat7Int ⟨r.val, by omega⟩) a b =
        if a = b ∧ 3 ≤ a.val then 2 else 0) ∧
    (∀ a b : Fin 7,
      (∑ r : Fin 4, (qMat7Int ⟨r.val, by omega⟩)ᵀ * qMat7Int ⟨r.val, by omega⟩) a b =
        if a = b then (![0, 2, 2, 4, 4, 2, 2] : Fin 7 → ℤ) a else 0) ∧
    (∀ a b : Fin 7,
      (∑ r : Fin 6, (qMat7Int r)ᵀ * qMat7Int r) a b =
        if a = b then (![2, 3, 3, 6, 4, 3, 3] : Fin 7 → ℤ) a else 0) := by
  have h1 : ∀ r : Fin 2, (Matrix.of fun v u : Fin 8 ↦
      if u.val < 4 then qOct8Int ⟨r.val, by omega⟩ v u else 0) = 0 := by decide +kernel
  have h2 : ∀ r : Fin 4, (Matrix.of fun v u : Fin 8 ↦
      if u.val < 2 then qOct8Int ⟨r.val, by omega⟩ v u else 0) = 0 := by decide +kernel
  have h3 : ∀ r : Fin 6, (fun v : Fin 8 ↦ qOct8Int r v 0) = 0 := by decide +kernel
  have h4 : (∑ r : Fin 2, (qOct8Int ⟨r.val, by omega⟩)ᵀ * qOct8Int ⟨r.val, by omega⟩) =
      Matrix.of fun u u' : Fin 8 ↦ if u = u' ∧ 4 ≤ u.val then 32 else 0 := by decide +kernel
  have h5 : (∑ r : Fin 4, (qOct8Int ⟨r.val, by omega⟩)ᵀ * qOct8Int ⟨r.val, by omega⟩) =
      Matrix.of fun u u' : Fin 8 ↦
        if u = u' then (![0, 0, 32, 32, 64, 64, 32, 32] : Fin 8 → ℤ) u else 0 := by
    decide +kernel
  have h6 : (∑ r : Fin 6, (qOct8Int r)ᵀ * qOct8Int r) =
      Matrix.of fun u u' : Fin 8 ↦
        if u = u' then (![0, 32, 48, 48, 96, 64, 48, 48] : Fin 8 → ℤ) u else 0 := by
    decide +kernel
  have h7 : (∑ r : Fin 2, (qMat7Int ⟨r.val, by omega⟩)ᵀ * qMat7Int ⟨r.val, by omega⟩) =
      Matrix.of fun a b : Fin 7 ↦ if a = b ∧ 3 ≤ a.val then 2 else 0 := by decide +kernel
  have h8 : (∑ r : Fin 4, (qMat7Int ⟨r.val, by omega⟩)ᵀ * qMat7Int ⟨r.val, by omega⟩) =
      Matrix.of fun a b : Fin 7 ↦ if a = b then (![0, 2, 2, 4, 4, 2, 2] : Fin 7 → ℤ) a else 0 := by
    decide +kernel
  have h9 : (∑ r : Fin 6, (qMat7Int r)ᵀ * qMat7Int r) =
      Matrix.of fun a b : Fin 7 ↦ if a = b then (![2, 3, 3, 6, 4, 3, 3] : Fin 7 → ℤ) a else 0 := by
    decide +kernel
  refine ⟨fun r v u hu ↦ ?_, fun r v u hu ↦ ?_, fun r v ↦ congrFun (h3 r) v,
    fun u u' ↦ congrFun (congrFun h4 u) u', fun u u' ↦ congrFun (congrFun h5 u) u',
    fun u u' ↦ congrFun (congrFun h6 u) u', fun a b ↦ congrFun (congrFun h7 a) b,
    fun a b ↦ congrFun (congrFun h8 a) b, fun a b ↦ congrFun (congrFun h9 a) b⟩
  · have h := congrFun (congrFun (h1 r) v) u
    rw [Matrix.of_apply, ite_eq_left hu] at h
    exact h
  · have h := congrFun (congrFun (h2 r) v) u
    rw [Matrix.of_apply, ite_eq_left hu] at h
    exact h

private lemma qGen_bos_eq (r : Fin 6) (i j : Fin 16) :
    (qGen r).val.1.1 i j =
      if hi : i.val < 7 then
        if hj : j.val < 7 then (qMat7Int r ⟨i.val, hi⟩ ⟨j.val, hj⟩ : ℝ) else 0
      else 0 := by
  have he : ∀ (a b : Fin 7), a ≠ b →
      (so16Elem ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).1 i j =
        if hi : i.val < 7 then
          if hj : j.val < 7 then
            ((if (⟨i.val, hi⟩ : Fin 7) = a ∧ (⟨j.val, hj⟩ : Fin 7) = b then (1 : ℤ)
              else if (⟨i.val, hi⟩ : Fin 7) = b ∧ (⟨j.val, hj⟩ : Fin 7) = a then -1 else 0) : ℝ)
          else 0
        else 0 := fun a b hab ↦ by
    have hab_v : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    rw [so16Elem_apply]
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have h1 : ¬ (i = ⟨a.val, by omega⟩ ∧ j = ⟨b.val, by omega⟩) := by
        rintro ⟨_, hjb⟩; rw [hjb] at hj; exact hj b.isLt
      have h2 : ¬ (i = ⟨b.val, by omega⟩ ∧ j = ⟨a.val, by omega⟩) := by
        rintro ⟨_, hja⟩; rw [hja] at hj; exact hj a.isLt
      simp [hi, hj, h1, h2]
    · have h1 : ¬ (i = ⟨a.val, by omega⟩ ∧ j = ⟨b.val, by omega⟩) := by
        rintro ⟨hia, _⟩; rw [hia] at hi; exact hi a.isLt
      have h2 : ¬ (i = ⟨b.val, by omega⟩ ∧ j = ⟨a.val, by omega⟩) := by
        rintro ⟨hib, _⟩; rw [hib] at hi; exact hi b.isLt
      simp [hi, h1, h2]
    · have h1 : ¬ (i = ⟨a.val, by omega⟩ ∧ j = ⟨b.val, by omega⟩) := by
        rintro ⟨hia, _⟩; rw [hia] at hi; exact hi a.isLt
      have h2 : ¬ (i = ⟨b.val, by omega⟩ ∧ j = ⟨a.val, by omega⟩) := by
        rintro ⟨hib, _⟩; rw [hib] at hi; exact hi b.isLt
      simp [hi, h1, h2]
  fin_cases r <;> dsimp only
  · change (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(4 : Fin 7).val, _⟩).1 i j +
      (so16Elem ⟨(5 : Fin 7).val, _⟩ ⟨(6 : Fin 7).val, _⟩).1 i j = _
    rw [he 3 4 (by decide), he 5 6 (by decide)]
    dsimp [qMat7Int, qPairs]; split_ifs <;> push_cast <;> ring
  · change (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(5 : Fin 7).val, _⟩).1 i j -
      (so16Elem ⟨(4 : Fin 7).val, _⟩ ⟨(6 : Fin 7).val, _⟩).1 i j = _
    rw [he 3 5 (by decide), he 4 6 (by decide)]
    dsimp [qMat7Int, qPairs]; split_ifs <;> push_cast <;> ring
  · change (so16Elem ⟨(1 : Fin 7).val, _⟩ ⟨(2 : Fin 7).val, _⟩).1 i j -
      (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(4 : Fin 7).val, _⟩).1 i j = _
    rw [he 1 2 (by decide), he 3 4 (by decide)]
    dsimp [qMat7Int, qPairs]; split_ifs <;> push_cast <;> ring
  · change (so16Elem ⟨(1 : Fin 7).val, _⟩ ⟨(3 : Fin 7).val, _⟩).1 i j +
      (so16Elem ⟨(2 : Fin 7).val, _⟩ ⟨(4 : Fin 7).val, _⟩).1 i j = _
    rw [he 1 3 (by decide), he 2 4 (by decide)]
    dsimp [qMat7Int, qPairs]; split_ifs <;> push_cast <;> ring
  · change (so16Elem ⟨(0 : Fin 7).val, _⟩ ⟨(1 : Fin 7).val, _⟩).1 i j -
      (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(6 : Fin 7).val, _⟩).1 i j = _
    rw [he 0 1 (by decide), he 3 6 (by decide)]
    dsimp [qMat7Int, qPairs]; split_ifs <;> push_cast <;> ring
  · change (so16Elem ⟨(0 : Fin 7).val, _⟩ ⟨(2 : Fin 7).val, _⟩).1 i j +
      (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(5 : Fin 7).val, _⟩).1 i j = _
    rw [he 0 2 (by decide), he 3 5 (by decide)]
    dsimp [qMat7Int, qPairs]; split_ifs <;> push_cast <;> ring

private lemma lie_qGen_iff (r : Fin 6) (x : E8Compact) :
    ⁅qGen r, x⁆ = 0 ↔
      ((qGen r).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen r).val.1.1 = 0) ∧
      (∀ (v : Fin 8) (s : Fin 16),
        ∑ u : Fin 8, (qOct8Int r v u : ℝ) * x.val.2 (u, s) = 0) := by
  have hzero2 : (qGen r).val.2 = 0 := by
    fin_cases r <;> dsimp [qGen, qE7_1, qE7_2, qE6_3, qE6_4, qF4_5, qF4_6, e8BosElem] <;>
      simp only [add_zero, sub_zero]
  have hb0 : (e8SpinorBilin (qGen r).val.2 x.val.2).1 = 0 := by
    rw [hzero2]; change (e8SpinorBilinLin 0 x.val.2).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
  have ha0 : e8SpinorAct x.val.1.1 (qGen r).val.2 = 0 := by
    rw [hzero2]; change e8SpinorActLin x.val.1.1 0 = 0; rw [map_zero]
  have hsp : ∀ (v : Fin 8) (s : Fin 16),
      e8SpinorAct (qGen r).val.1.1 x.val.2 (v, s) =
        (1 / 4 : ℝ) * ∑ u : Fin 8, (qOct8Int r v u : ℝ) * x.val.2 (u, s) := by
    intro v s
    have hact_pair : ∀ (a b : Fin 7),
        e8SpinorAct (so16Elem ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).1 x.val.2 (v, s) =
          (1 / 4 : ℝ) * ∑ u : Fin 8, (octPairInt a b v u : ℝ) * x.val.2 (u, s) := fun a b ↦ by
      rw [e8SpinorAct_so16Elem]
      unfold Matrix.mulVec dotProduct
      rw [Fintype.sum_prod_type]
      have ha : (⟨a.val, by omega⟩ : Fin 16).val < 7 := a.isLt
      have hb : (⟨b.val, by omega⟩ : Fin 16).val < 7 := b.isLt
      simp_rw [e8SpinorGen_lt7_lt7 ha hb v _ s _]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro t _ hts; simp [Ne.symm hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hlin : ∀ (M N : Matrix (Fin 16) (Fin 16) ℝ),
        e8SpinorAct (M + N) x.val.2 = e8SpinorAct M x.val.2 + e8SpinorAct N x.val.2 ∧
        e8SpinorAct (M - N) x.val.2 = e8SpinorAct M x.val.2 - e8SpinorAct N x.val.2 := by
      intro M N
      exact ⟨by change e8SpinorActLin (M + N) _ = _; rw [map_add]; rfl,
             by change e8SpinorActLin (M - N) _ = _; rw [map_sub]; rfl⟩
    fin_cases r <;> dsimp only
    · change e8SpinorAct ((so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(4 : Fin 7).val, _⟩).1 +
        (so16Elem ⟨(5 : Fin 7).val, _⟩ ⟨(6 : Fin 7).val, _⟩).1) x.val.2 (v, s) = _
      rw [(hlin _ _).1, Pi.add_apply, hact_pair 3 4, hact_pair 5 6, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [qOct8Int, qPairs]; push_cast; ring
    · change e8SpinorAct ((so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(5 : Fin 7).val, _⟩).1 -
        (so16Elem ⟨(4 : Fin 7).val, _⟩ ⟨(6 : Fin 7).val, _⟩).1) x.val.2 (v, s) = _
      rw [(hlin _ _).2, Pi.sub_apply, hact_pair 3 5, hact_pair 4 6, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [qOct8Int, qPairs]; push_cast; ring
    · change e8SpinorAct ((so16Elem ⟨(1 : Fin 7).val, _⟩ ⟨(2 : Fin 7).val, _⟩).1 -
        (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(4 : Fin 7).val, _⟩).1) x.val.2 (v, s) = _
      rw [(hlin _ _).2, Pi.sub_apply, hact_pair 1 2, hact_pair 3 4, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [qOct8Int, qPairs]; push_cast; ring
    · change e8SpinorAct ((so16Elem ⟨(1 : Fin 7).val, _⟩ ⟨(3 : Fin 7).val, _⟩).1 +
        (so16Elem ⟨(2 : Fin 7).val, _⟩ ⟨(4 : Fin 7).val, _⟩).1) x.val.2 (v, s) = _
      rw [(hlin _ _).1, Pi.add_apply, hact_pair 1 3, hact_pair 2 4, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [qOct8Int, qPairs]; push_cast; ring
    · change e8SpinorAct ((so16Elem ⟨(0 : Fin 7).val, _⟩ ⟨(1 : Fin 7).val, _⟩).1 -
        (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(6 : Fin 7).val, _⟩).1) x.val.2 (v, s) = _
      rw [(hlin _ _).2, Pi.sub_apply, hact_pair 0 1, hact_pair 3 6, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [qOct8Int, qPairs]; push_cast; ring
    · change e8SpinorAct ((so16Elem ⟨(0 : Fin 7).val, _⟩ ⟨(2 : Fin 7).val, _⟩).1 +
        (so16Elem ⟨(3 : Fin 7).val, _⟩ ⟨(5 : Fin 7).val, _⟩).1) x.val.2 (v, s) = _
      rw [(hlin _ _).1, Pi.add_apply, hact_pair 0 2, hact_pair 3 5, ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [qOct8Int, qPairs]; push_cast; ring
  constructor
  · intro h0
    have hfst : ⁅qGen r, x⁆.val.1.1 = 0 := by rw [h0]; rfl
    have hsnd : ⁅qGen r, x⁆.val.2 = 0 := by rw [h0]; rfl
    change ((qGen r).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen r).val.1.1) +
      (-1 : ℝ) • (e8SpinorBilin (qGen r).val.2 x.val.2).1 = 0 at hfst
    rw [hb0, smul_zero, add_zero] at hfst
    refine ⟨hfst, fun v s ↦ ?_⟩
    have hvs := congrFun hsnd (v, s)
    change (e8SpinorAct (qGen r).val.1.1 x.val.2 - e8SpinorAct x.val.1.1 (qGen r).val.2) (v, s) =
      0 at hvs
    rw [ha0, sub_zero, hsp v s] at hvs
    linarith
  · rintro ⟨hfst, hsnd⟩
    apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      change ((qGen r).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen r).val.1.1) +
        (-1 : ℝ) • (e8SpinorBilin (qGen r).val.2 x.val.2).1 = 0
      rw [hb0, smul_zero, add_zero, hfst]
    · ext ⟨v, s⟩
      change (e8SpinorAct (qGen r).val.1.1 x.val.2 - e8SpinorAct x.val.1.1 (qGen r).val.2) (v, s) =
        0
      rw [ha0, sub_zero, hsp v s, hsnd v s, mul_zero]

private lemma sum_fin16_eq_sum_fin7 (f : Fin 16 → ℝ)
    (hf0 : ∀ m : Fin 16, ¬ m.val < 7 → f m = 0) :
    (∑ m : Fin 16, f m) = ∑ k : Fin 7, f ⟨k.val, by omega⟩ := by
  let emb : Fin 7 ↪ Fin 16 :=
    ⟨fun k ↦ ⟨k.val, by omega⟩, fun x y h ↦ Fin.ext (congrArg (fun z : Fin 16 ↦ z.val) h)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
  · exact Finset.sum_map Finset.univ emb f
  · intro m _ hm
    apply hf0 m
    intro hlt
    exact hm (Finset.mem_map.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma gram_sum_rearrange {m n : ℕ} (M : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℝ) (u₀ : Fin n) :
    (∑ r : Fin m, ∑ a : Fin n, (M r a u₀ : ℝ) * ∑ u : Fin n, (M r a u : ℝ) * v u) =
      ∑ u : Fin n, (((∑ r : Fin m, (M r)ᵀ * M r) u₀ u : ℤ) : ℝ) * v u := by
  calc (∑ r : Fin m, ∑ a : Fin n, (M r a u₀ : ℝ) * ∑ u : Fin n, (M r a u : ℝ) * v u)
      = ∑ r : Fin m, ∑ u : Fin n, ∑ a : Fin n, (M r a u₀ : ℝ) * ((M r a u : ℝ) * v u) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ u : Fin n, ∑ r : Fin m, ∑ a : Fin n, (M r a u₀ : ℝ) * ((M r a u : ℝ) * v u) :=
          Finset.sum_comm
    _ = ∑ u : Fin n, (((∑ r : Fin m, (M r)ᵀ * M r) u₀ u : ℤ) : ℝ) * v u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum,
            Int.cast_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma comm_qGen_entry (r : Fin 6) (A : Matrix (Fin 16) (Fin 16) ℝ)
    (a b : Fin 7) :
    ((qGen r).val.1.1 * A - A * (qGen r).val.1.1) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
      ∑ k : Fin 7,
        ((qMat7Int r a k : ℝ) * A ⟨k.val, by omega⟩ ⟨b.val, by omega⟩ -
         A ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ * (qMat7Int r k b : ℝ)) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  rw [sum_fin16_eq_sum_fin7]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qGen_bos_eq r ⟨a.val, by omega⟩ ⟨k.val, by omega⟩,
        qGen_bos_eq r ⟨k.val, by omega⟩ ⟨b.val, by omega⟩]
    simp [a.isLt, b.isLt, k.isLt]
  · intro m hm
    rw [qGen_bos_eq r ⟨a.val, by omega⟩ m, qGen_bos_eq r m ⟨b.val, by omega⟩]
    simp [a.isLt, hm]

private lemma comm_qGen_ge7 (r : Fin 6) (A : Matrix (Fin 16) (Fin 16) ℝ)
    (a : Fin 7) {ν : Fin 16} (hν : 7 ≤ ν.val) :
    ((qGen r).val.1.1 * A - A * (qGen r).val.1.1) ⟨a.val, by omega⟩ ν =
      ∑ k : Fin 7, (qMat7Int r a k : ℝ) * A ⟨k.val, by omega⟩ ν := by
  have hνn : ¬ ν.val < 7 := by omega
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  have hr0 : ∑ m : Fin 16, A ⟨a.val, by omega⟩ m * (qGen r).val.1.1 m ν = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [qGen_bos_eq r m ν]
    by_cases hm : m.val < 7 <;> simp [hm, hνn]
  rw [hr0, sub_zero, sum_fin16_eq_sum_fin7]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qGen_bos_eq r ⟨a.val, by omega⟩ ⟨k.val, by omega⟩]; simp [a.isLt, k.isLt]
  · intro m hm
    rw [qGen_bos_eq r ⟨a.val, by omega⟩ m]; simp [a.isLt, hm]

private lemma mem_e7Subalgebra_only_if {x : E8Compact} (hx : x ∈ e7Subalgebra) :
    (∀ μ ν : Fin 16, (3 ≤ μ.val ∧ μ.val ≤ 6) →
      x.val.1.1 μ ν =
        x.val.1.1 3 4 * r1Elem.val.1.1 μ ν +
        x.val.1.1 3 5 * r2Elem.val.1.1 μ ν +
        x.val.1.1 3 6 * r3Elem.val.1.1 μ ν) ∧
    (∀ u : Fin 8, ∀ s : Fin 16, 4 ≤ u.val → x.val.2 (u, s) = 0) := by
  have hmem : ⁅qGen 0, x⁆ = 0 ∧ ⁅qGen 1, x⁆ = 0 := by
    simpa [e7Subalgebra, centralizerSubalg, qGen] using hx
  obtain ⟨hb0, hs0⟩ := (lie_qGen_iff 0 x).mp hmem.1
  obtain ⟨hb1, hs1⟩ := (lie_qGen_iff 1 x).mp hmem.2
  have hspin : ∀ u : Fin 8, ∀ s : Fin 16, 4 ≤ u.val → x.val.2 (u, s) = 0 := by
    intro u₀ s hu₀
    have hs_r : ∀ r : Fin 2, ∀ v : Fin 8,
        ∑ u : Fin 8, (qOct8Int ⟨r.val, by omega⟩ v u : ℝ) * x.val.2 (u, s) = 0 := by
      intro r v; fin_cases r <;> dsimp only
      · exact hs0 v s
      · exact hs1 v s
    have hgram : ∑ r : Fin 2, ∑ v : Fin 8,
        (qOct8Int ⟨r.val, by omega⟩ v u₀ : ℝ) *
          ∑ u : Fin 8, (qOct8Int ⟨r.val, by omega⟩ v u : ℝ) * x.val.2 (u, s) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hs_r r v, mul_zero]
    rw [gram_sum_rearrange (fun r : Fin 2 ↦ qOct8Int ⟨r.val, by omega⟩)
      (fun u ↦ x.val.2 (u, s)) u₀] at hgram
    rw [Finset.sum_eq_single u₀] at hgram
    · rw [qGram_certs.2.2.2.1 u₀ u₀, ite_eq_left (c := u₀ = u₀ ∧ 4 ≤ u₀.val) ⟨rfl, hu₀⟩] at hgram
      exact (mul_eq_zero.mp hgram).resolve_left (by norm_num)
    · intro u _ hu; rw [qGram_certs.2.2.2.1 u₀ u]; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  refine ⟨fun μ ν hμ ↦ ?_, hspin⟩
  by_cases hν7 : 7 ≤ ν.val
  · have hm_r : ∀ r : Fin 2, ∀ a : Fin 7,
        ∑ k : Fin 7,
          (qMat7Int ⟨r.val, by omega⟩ a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ν = 0 := by
      intro r a
      rw [← comm_qGen_ge7 ⟨r.val, by omega⟩ x.val.1.1 a hν7]
      fin_cases r <;> dsimp only
      · change ((qGen 0).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 0).val.1.1) _ _ = 0
        rw [hb0]; rfl
      · change ((qGen 1).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 1).val.1.1) _ _ = 0
        rw [hb1]; rfl
    let m₀ : Fin 7 := ⟨μ.val, by omega⟩
    have hm_eq : (⟨m₀.val, by omega⟩ : Fin 16) = μ := Fin.ext rfl
    have hgram : ∑ r : Fin 2, ∑ a : Fin 7,
        (qMat7Int ⟨r.val, by omega⟩ a m₀ : ℝ) *
          ∑ k : Fin 7, (qMat7Int ⟨r.val, by omega⟩ a k : ℝ) *
            x.val.1.1 ⟨k.val, by omega⟩ ν = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hm_r r a, mul_zero]
    rw [gram_sum_rearrange (fun r : Fin 2 ↦ qMat7Int ⟨r.val, by omega⟩)
      (fun k ↦ x.val.1.1 ⟨k.val, by omega⟩ ν) m₀] at hgram
    rw [Finset.sum_eq_single m₀] at hgram
    · rw [qGram_certs.2.2.2.2.2.2.1 m₀ m₀] at hgram
      have hm3 : 3 ≤ m₀.val := hμ.1
      rw [ite_eq_left (c := m₀ = m₀ ∧ 3 ≤ m₀.val) ⟨rfl, hm3⟩, hm_eq] at hgram
      have hx0 : x.val.1.1 μ ν = 0 := (mul_eq_zero.mp hgram).resolve_left (by norm_num)
      have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 μ ν = 0 := by
        intro c d hc hd; rw [so16Elem_apply]
        have h1 : ¬ (μ = c ∧ ν = d) := by rintro ⟨_, hνd⟩; rw [hνd] at hν7; omega
        have h2 : ¬ (μ = d ∧ ν = c) := by rintro ⟨_, hνc⟩; rw [hνc] at hν7; omega
        simp [h1, h2]
      have hr1 : r1Elem.val.1.1 μ ν = 0 := by
        change (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν = 0
        rw [hn 3 4 (by decide) (by decide), hn 5 6 (by decide) (by decide), sub_self]
      have hr2 : r2Elem.val.1.1 μ ν = 0 := by
        change (so16Elem 3 5).1 μ ν + (so16Elem 4 6).1 μ ν = 0
        rw [hn 3 5 (by decide) (by decide), hn 4 6 (by decide) (by decide), add_zero]
      have hr3 : r3Elem.val.1.1 μ ν = 0 := by
        change (so16Elem 3 6).1 μ ν - (so16Elem 4 5).1 μ ν = 0
        rw [hn 3 6 (by decide) (by decide), hn 4 5 (by decide) (by decide), sub_self]
      rw [hr1, hr2, hr3, hx0]; ring
    · intro k _ hk; rw [qGram_certs.2.2.2.2.2.2.1 m₀ k]; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  · have hsk : ∀ i j : Fin 16, x.val.1.1 j i = -x.val.1.1 i j := so16_skew_entry' x.val.1
    have hd0 : ∀ i : Fin 16, x.val.1.1 i i = 0 := so16_diag_zero' x.val.1
    have he0 : ∀ a b : Fin 7,
        ∑ k : Fin 7, ((qMat7Int 0 a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ⟨b.val, by omega⟩ -
          x.val.1.1 ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ * (qMat7Int 0 k b : ℝ)) = 0 := by
      intro a b; rw [← comm_qGen_entry 0 x.val.1.1 a b, hb0]; rfl
    have he1 : ∀ a b : Fin 7,
        ∑ k : Fin 7, ((qMat7Int 1 a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ⟨b.val, by omega⟩ -
          x.val.1.1 ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ * (qMat7Int 1 k b : ℝ)) = 0 := by
      intro a b; rw [← comm_qGen_entry 1 x.val.1.1 a b, hb1]; rfl
    by_cases hν3 : ν.val < 3
    · have eq_mix : ∀ (i : Fin 3),
          x.val.1.1 ⟨i.val, by omega⟩ 3 = 0 ∧ x.val.1.1 ⟨i.val, by omega⟩ 4 = 0 ∧
          x.val.1.1 ⟨i.val, by omega⟩ 5 = 0 ∧ x.val.1.1 ⟨i.val, by omega⟩ 6 = 0 := by
        intro i
        have c4 := he0 ⟨i.val, by omega⟩ 3; have c3 := he0 ⟨i.val, by omega⟩ 4
        have c6 := he0 ⟨i.val, by omega⟩ 5; have c5 := he0 ⟨i.val, by omega⟩ 6
        fin_cases i <;>
          (simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
             Matrix.of_apply] at c4 c3 c6 c5
           norm_num at c4 c3 c6 c5
           exact ⟨c3, c4, c5, c6⟩)
      have hm := eq_mix ⟨ν.val, hν3⟩
      have hν_eq : (⟨(⟨ν.val, hν3⟩ : Fin 3).val, by omega⟩ : Fin 16) = ν := Fin.ext rfl
      rw [hν_eq] at hm
      have hn : ∀ c d : Fin 16, 3 ≤ c.val → 3 ≤ d.val → (so16Elem c d).1 μ ν = 0 := by
        intro c d hc hd; rw [so16Elem_apply]
        have h1 : ¬ (μ = c ∧ ν = d) := by rintro ⟨_, hνd⟩; rw [hνd] at hν3; omega
        have h2 : ¬ (μ = d ∧ ν = c) := by rintro ⟨_, hνc⟩; rw [hνc] at hν3; omega
        simp [h1, h2]
      have hr1 : r1Elem.val.1.1 μ ν = 0 := by
        change (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν = 0
        rw [hn 3 4 (by decide) (by decide), hn 5 6 (by decide) (by decide), sub_self]
      have hr2 : r2Elem.val.1.1 μ ν = 0 := by
        change (so16Elem 3 5).1 μ ν + (so16Elem 4 6).1 μ ν = 0
        rw [hn 3 5 (by decide) (by decide), hn 4 6 (by decide) (by decide), add_zero]
      have hr3 : r3Elem.val.1.1 μ ν = 0 := by
        change (so16Elem 3 6).1 μ ν - (so16Elem 4 5).1 μ ν = 0
        rw [hn 3 6 (by decide) (by decide), hn 4 5 (by decide) (by decide), sub_self]
      rw [hr1, hr2, hr3, mul_zero, mul_zero, mul_zero, add_zero, add_zero, hsk ν μ]
      have hμc : μ = 3 ∨ μ = 4 ∨ μ = 5 ∨ μ = 6 := by
        rcases hμ with ⟨h1, h2⟩
        have : μ.val = 3 ∨ μ.val = 4 ∨ μ.val = 5 ∨ μ.val = 6 := by omega
        rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
      rcases hμc with rfl | rfl | rfl | rfl <;> linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    · have eq_56 : x.val.1.1 5 6 = -x.val.1.1 3 4 := by
        have c := he1 3 6
        simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply] at c; norm_num [hd0] at c; linarith
      have eq_46 : x.val.1.1 4 6 = x.val.1.1 3 5 := by
        have c := he0 3 6
        simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply] at c; norm_num [hd0] at c; linarith
      have eq_45 : x.val.1.1 4 5 = -x.val.1.1 3 6 := by
        have c := he0 3 5
        simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
          Matrix.of_apply] at c; norm_num [hd0] at c; linarith
      have hμc : μ = 3 ∨ μ = 4 ∨ μ = 5 ∨ μ = 6 := by
        rcases hμ with ⟨h1, h2⟩
        have : μ.val = 3 ∨ μ.val = 4 ∨ μ.val = 5 ∨ μ.val = 6 := by omega
        rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
      have hνc : ν = 3 ∨ ν = 4 ∨ ν = 5 ∨ ν = 6 := by
        have : ν.val = 3 ∨ ν.val = 4 ∨ ν.val = 5 ∨ ν.val = 6 := by omega
        rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
      rcases hμc with rfl | rfl | rfl | rfl <;> rcases hνc with rfl | rfl | rfl | rfl <;>
        (simp only [r1Elem, r2Elem, r3Elem, e8BosElem, e8Compact_add_val, e8Compact_sub_val,
           Prod.fst_add, Prod.fst_sub, Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply,
           Matrix.sub_apply, so16Elem_apply]
         norm_num
         all_goals
           linarith [hsk 3 4, hsk 3 5, hsk 3 6, hsk 4 5, hsk 4 6, hsk 5 6,
             hd0 3, hd0 4, hd0 5, hd0 6, eq_56, eq_46, eq_45])

/-- Exact coordinate equivalence for `x ∈ e7Subalgebra` (`133 = 3 + 66 + 64`). -/
private lemma mem_e7Subalgebra_iff (x : E8Compact) :
    x ∈ e7Subalgebra ↔
      (∀ μ ν : Fin 16, (3 ≤ μ.val ∧ μ.val ≤ 6) →
        x.val.1.1 μ ν =
          x.val.1.1 3 4 * r1Elem.val.1.1 μ ν +
          x.val.1.1 3 5 * r2Elem.val.1.1 μ ν +
          x.val.1.1 3 6 * r3Elem.val.1.1 μ ν) ∧
      (∀ u : Fin 8, ∀ s : Fin 16, 4 ≤ u.val → x.val.2 (u, s) = 0) := by
  refine ⟨mem_e7Subalgebra_only_if, ?_⟩
  have hmem_iff : x ∈ e7Subalgebra ↔ ⁅qGen 0, x⁆ = 0 ∧ ⁅qGen 1, x⁆ = 0 := by
    simp [e7Subalgebra, centralizerSubalg, qGen]
  rw [hmem_iff, lie_qGen_iff 0 x, lie_qGen_iff 1 x]
  rintro ⟨hbos, hspin⟩
  have hsk : ∀ i j : Fin 16, x.val.1.1 j i = -x.val.1.1 i j := so16_skew_entry' x.val.1
  have hbos_symm : ∀ μ ν : Fin 16, (3 ≤ ν.val ∧ ν.val ≤ 6) →
      x.val.1.1 μ ν =
        x.val.1.1 3 4 * r1Elem.val.1.1 μ ν +
        x.val.1.1 3 5 * r2Elem.val.1.1 μ ν +
        x.val.1.1 3 6 * r3Elem.val.1.1 μ ν := by
    intro μ ν hν
    rw [← neg_neg (x.val.1.1 μ ν), ← hsk μ ν, hbos ν μ hν,
      so16_skew_entry' r1Elem.val.1 ν μ, so16_skew_entry' r2Elem.val.1 ν μ,
      so16_skew_entry' r3Elem.val.1 ν μ]
    ring
  have check_r : ∀ r : Fin 2,
      ((qGen ⟨r.val, by omega⟩).val.1.1 * x.val.1.1 -
        x.val.1.1 * (qGen ⟨r.val, by omega⟩).val.1.1 = 0) ∧
      (∀ (v : Fin 8) (s : Fin 16),
        ∑ u : Fin 8, (qOct8Int ⟨r.val, by omega⟩ v u : ℝ) * x.val.2 (u, s) = 0) := by
    intro r
    refine ⟨?_, fun v s ↦ ?_⟩
    · ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
      have hq_supp : ∀ a b : Fin 16, ¬ (3 ≤ a.val ∧ a.val ≤ 6) →
          (qGen ⟨r.val, by omega⟩).val.1.1 a b = 0 := by
        intro a b ha
        fin_cases r <;> dsimp only
        · change (so16Elem 3 4).1 a b + (so16Elem 5 6).1 a b = 0
          rw [so16Elem_apply, so16Elem_apply]
          have n1 : ¬ (a = 3 ∧ b = 4) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n2 : ¬ (a = 4 ∧ b = 3) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n3 : ¬ (a = 5 ∧ b = 6) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n4 : ¬ (a = 6 ∧ b = 5) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          simp [n1, n2, n3, n4]
        · change (so16Elem 3 5).1 a b - (so16Elem 4 6).1 a b = 0
          rw [so16Elem_apply, so16Elem_apply]
          have n1 : ¬ (a = 3 ∧ b = 5) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n2 : ¬ (a = 5 ∧ b = 3) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n3 : ¬ (a = 4 ∧ b = 6) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n4 : ¬ (a = 6 ∧ b = 4) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          simp [n1, n2, n3, n4]
      have hq_supp_r : ∀ a b : Fin 16, ¬ (3 ≤ b.val ∧ b.val ≤ 6) →
          (qGen ⟨r.val, by omega⟩).val.1.1 a b = 0 := by
        intro a b hb
        rw [so16_skew_entry' (qGen ⟨r.val, by omega⟩).val.1 b a, hq_supp b a hb, neg_zero]
      have hsum1 : ∑ m : Fin 16, (qGen ⟨r.val, by omega⟩).val.1.1 i m * x.val.1.1 m j =
          ∑ m : Fin 16, (qGen ⟨r.val, by omega⟩).val.1.1 i m *
            (x.val.1.1 3 4 * r1Elem.val.1.1 m j +
             x.val.1.1 3 5 * r2Elem.val.1.1 m j +
             x.val.1.1 3 6 * r3Elem.val.1.1 m j) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : 3 ≤ m.val ∧ m.val ≤ 6
        · rw [hbos m j hm]
        · rw [hq_supp_r i m hm, zero_mul, zero_mul]
      have hsum2 : ∑ m : Fin 16, x.val.1.1 i m * (qGen ⟨r.val, by omega⟩).val.1.1 m j =
          ∑ m : Fin 16,
            (x.val.1.1 3 4 * r1Elem.val.1.1 i m +
             x.val.1.1 3 5 * r2Elem.val.1.1 i m +
             x.val.1.1 3 6 * r3Elem.val.1.1 i m) *
            (qGen ⟨r.val, by omega⟩).val.1.1 m j := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : 3 ≤ m.val ∧ m.val ≤ 6
        · rw [hbos_symm i m hm]
        · rw [hq_supp m j hm, mul_zero, mul_zero]
      rw [hsum1, hsum2]
      have hcomm_r : ∀ R ∈ ([r1Elem, r2Elem, r3Elem] : List E8Compact),
          ((qGen ⟨r.val, by omega⟩).val.1.1 * R.val.1.1 -
            R.val.1.1 * (qGen ⟨r.val, by omega⟩).val.1.1) i j = 0 := by
        intro R hR
        have hbr : ⁅qGen ⟨r.val, by omega⟩, R⁆ = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
          fin_cases r <;> rcases hR with rfl | rfl | rfl <;>
            (dsimp [qGen, qE7_1, qE7_2, r1Elem, r2Elem, r3Elem]
             simp only [add_lie, sub_lie, lie_add, lie_sub, bracket_e8BosElem]
             norm_num [e8BosElem_diag, e8BosElem_swap 3 4, e8BosElem_swap 3 5,
               e8BosElem_swap 3 6, e8BosElem_swap 4 5, e8BosElem_swap 4 6, e8BosElem_swap 5 6]
             all_goals abel)
        have h0 : ⁅qGen ⟨r.val, by omega⟩, R⁆.val.1.1 i j = 0 := by rw [hbr]; rfl
        have hb0' : (e8SpinorBilin (qGen ⟨r.val, by omega⟩).val.2 R.val.2).1 = 0 := by
          have hz : (qGen ⟨r.val, by omega⟩).val.2 = 0 := by
            fin_cases r <;> dsimp [qGen, qE7_1, qE7_2, e8BosElem] <;>
              simp only [add_zero, sub_zero]
          rw [hz]; change (e8SpinorBilinLin 0 _).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
        change (((qGen ⟨r.val, by omega⟩).val.1.1 * R.val.1.1 -
          R.val.1.1 * (qGen ⟨r.val, by omega⟩).val.1.1) +
          (-1 : ℝ) • (e8SpinorBilin (qGen ⟨r.val, by omega⟩).val.2 R.val.2).1) i j = 0 at h0
        rw [hb0', smul_zero, add_zero] at h0
        exact h0
      have hr1 := hcomm_r r1Elem (by simp)
      have hr2 := hcomm_r r2Elem (by simp)
      have hr3 := hcomm_r r3Elem (by simp)
      simp only [Matrix.sub_apply, Matrix.mul_apply] at hr1 hr2 hr3
      have expand_eq :
          (∑ m : Fin 16, (qGen ⟨r.val, by omega⟩).val.1.1 i m *
            (x.val.1.1 3 4 * r1Elem.val.1.1 m j + x.val.1.1 3 5 * r2Elem.val.1.1 m j +
             x.val.1.1 3 6 * r3Elem.val.1.1 m j)) -
          (∑ m : Fin 16,
            (x.val.1.1 3 4 * r1Elem.val.1.1 i m + x.val.1.1 3 5 * r2Elem.val.1.1 i m +
             x.val.1.1 3 6 * r3Elem.val.1.1 i m) * (qGen ⟨r.val, by omega⟩).val.1.1 m j) =
          x.val.1.1 3 4 * ((∑ m, (qGen ⟨r.val, by omega⟩).val.1.1 i m * r1Elem.val.1.1 m j) -
            ∑ m, r1Elem.val.1.1 i m * (qGen ⟨r.val, by omega⟩).val.1.1 m j) +
          x.val.1.1 3 5 * ((∑ m, (qGen ⟨r.val, by omega⟩).val.1.1 i m * r2Elem.val.1.1 m j) -
            ∑ m, r2Elem.val.1.1 i m * (qGen ⟨r.val, by omega⟩).val.1.1 m j) +
          x.val.1.1 3 6 * ((∑ m, (qGen ⟨r.val, by omega⟩).val.1.1 i m * r3Elem.val.1.1 m j) -
            ∑ m, r3Elem.val.1.1 i m * (qGen ⟨r.val, by omega⟩).val.1.1 m j) := by
        simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [expand_eq]
      linear_combination (x.val.1.1 3 4) * hr1 + (x.val.1.1 3 5) * hr2 + (x.val.1.1 3 6) * hr3
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u.val < 4
      · rw [qGram_certs.1 r v u hu, Int.cast_zero, zero_mul]
      · rw [hspin u s (by omega), mul_zero]
  exact ⟨check_r 0, check_r 1⟩

private lemma mem_e6Subalgebra_only_if {x : E8Compact} (hx : x ∈ e6Subalgebra) :
    (∀ μ ν : Fin 16, (1 ≤ μ.val ∧ μ.val ≤ 6) →
      x.val.1.1 μ ν = x.val.1.1 1 2 * j6Elem.val.1.1 μ ν) ∧
    (∀ u : Fin 8, ∀ s : Fin 16, 2 ≤ u.val → x.val.2 (u, s) = 0) := by
  have hmem_iff : x ∈ e6Subalgebra ↔
      x ∈ e7Subalgebra ∧ ⁅qGen 2, x⁆ = 0 ∧ ⁅qGen 3, x⁆ = 0 := by
    simp [e6Subalgebra, e7Subalgebra, centralizerSubalg, qGen, and_assoc]
  obtain ⟨hx7, h2, h3⟩ := hmem_iff.mp hx
  have ⟨h0, h1⟩ : ⁅qGen 0, x⁆ = 0 ∧ ⁅qGen 1, x⁆ = 0 := by
    simpa [e7Subalgebra, centralizerSubalg, qGen] using hx7
  obtain ⟨hb0, hs0⟩ := (lie_qGen_iff 0 x).mp h0
  obtain ⟨hb1, hs1⟩ := (lie_qGen_iff 1 x).mp h1
  obtain ⟨hb2, hs2⟩ := (lie_qGen_iff 2 x).mp h2
  obtain ⟨hb3, hs3⟩ := (lie_qGen_iff 3 x).mp h3
  obtain ⟨hbos7, _⟩ := (mem_e7Subalgebra_iff x).mp hx7
  have hspin : ∀ u : Fin 8, ∀ s : Fin 16, 2 ≤ u.val → x.val.2 (u, s) = 0 := by
    intro u₀ s hu₀
    have hs_r : ∀ r : Fin 4, ∀ v : Fin 8,
        ∑ u : Fin 8, (qOct8Int ⟨r.val, by omega⟩ v u : ℝ) * x.val.2 (u, s) = 0 := by
      intro r v; fin_cases r <;> dsimp only
      · exact hs0 v s
      · exact hs1 v s
      · exact hs2 v s
      · exact hs3 v s
    have hgram : ∑ r : Fin 4, ∑ v : Fin 8,
        (qOct8Int ⟨r.val, by omega⟩ v u₀ : ℝ) *
          ∑ u : Fin 8, (qOct8Int ⟨r.val, by omega⟩ v u : ℝ) * x.val.2 (u, s) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hs_r r v, mul_zero]
    rw [gram_sum_rearrange (fun r : Fin 4 ↦ qOct8Int ⟨r.val, by omega⟩)
      (fun u ↦ x.val.2 (u, s)) u₀] at hgram
    rw [Finset.sum_eq_single u₀] at hgram
    · rw [qGram_certs.2.2.2.2.1 u₀ u₀] at hgram
      have hpos : (0 : ℝ) < ((![0, 0, 32, 32, 64, 64, 32, 32] : Fin 8 → ℤ) u₀ : ℝ) := by
        have key : ∀ k : Fin 8, 2 ≤ k.val →
            (0 : ℤ) < (![0, 0, 32, 32, 64, 64, 32, 32] : Fin 8 → ℤ) k := by
          decide +kernel
        exact Int.cast_pos.mpr (key u₀ hu₀)
      simp only [↓reduceIte] at hgram
      exact (mul_eq_zero.mp hgram).resolve_left hpos.ne'
    · intro u _ hu; rw [qGram_certs.2.2.2.2.1 u₀ u]; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  refine ⟨fun μ ν hμ ↦ ?_, hspin⟩
  by_cases hν7 : 7 ≤ ν.val
  · have hm_r : ∀ r : Fin 4, ∀ a : Fin 7,
        ∑ k : Fin 7,
          (qMat7Int ⟨r.val, by omega⟩ a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ν = 0 := by
      intro r a
      rw [← comm_qGen_ge7 ⟨r.val, by omega⟩ x.val.1.1 a hν7]
      fin_cases r <;> dsimp only
      · change ((qGen 0).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 0).val.1.1) _ _ = 0
        rw [hb0]; rfl
      · change ((qGen 1).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 1).val.1.1) _ _ = 0
        rw [hb1]; rfl
      · change ((qGen 2).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 2).val.1.1) _ _ = 0
        rw [hb2]; rfl
      · change ((qGen 3).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 3).val.1.1) _ _ = 0
        rw [hb3]; rfl
    let m₀ : Fin 7 := ⟨μ.val, by omega⟩
    have hm_eq : (⟨m₀.val, by omega⟩ : Fin 16) = μ := Fin.ext rfl
    have hgram : ∑ r : Fin 4, ∑ a : Fin 7,
        (qMat7Int ⟨r.val, by omega⟩ a m₀ : ℝ) *
          ∑ k : Fin 7, (qMat7Int ⟨r.val, by omega⟩ a k : ℝ) *
            x.val.1.1 ⟨k.val, by omega⟩ ν = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hm_r r a, mul_zero]
    rw [gram_sum_rearrange (fun r : Fin 4 ↦ qMat7Int ⟨r.val, by omega⟩)
      (fun k ↦ x.val.1.1 ⟨k.val, by omega⟩ ν) m₀] at hgram
    rw [Finset.sum_eq_single m₀] at hgram
    · rw [qGram_certs.2.2.2.2.2.2.2.1 m₀ m₀] at hgram
      have hpos : (0 : ℝ) < ((![0, 2, 2, 4, 4, 2, 2] : Fin 7 → ℤ) m₀ : ℝ) := by
        have hm1 : 1 ≤ m₀.val := hμ.1
        have key : ∀ k : Fin 7, 1 ≤ k.val →
            (0 : ℤ) < (![0, 2, 2, 4, 4, 2, 2] : Fin 7 → ℤ) k := by
          decide +kernel
        exact Int.cast_pos.mpr (key m₀ hm1)
      simp only [↓reduceIte, hm_eq] at hgram
      have hx0 := (mul_eq_zero.mp hgram).resolve_left hpos.ne'
      have hj0 : j6Elem.val.1.1 μ ν = 0 := by
        have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 μ ν = 0 := by
          intro c d hc hd; rw [so16Elem_apply]
          have n1 : ¬ (μ = c ∧ ν = d) := by rintro ⟨_, hνd⟩; rw [hνd] at hν7; omega
          have n2 : ¬ (μ = d ∧ ν = c) := by rintro ⟨_, hνc⟩; rw [hνc] at hν7; omega
          simp [n1, n2]
        change (so16Elem 1 2).1 μ ν + (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν = 0
        rw [hn 1 2 (by decide) (by decide), hn 3 4 (by decide) (by decide),
          hn 5 6 (by decide) (by decide)]; ring
      rw [hx0, hj0, mul_zero]
    · intro k _ hk; rw [qGram_certs.2.2.2.2.2.2.2.1 m₀ k]; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  · have hsk : ∀ i j : Fin 16, x.val.1.1 j i = -x.val.1.1 i j := so16_skew_entry' x.val.1
    have hd0 : ∀ i : Fin 16, x.val.1.1 i i = 0 := so16_diag_zero' x.val.1
    have he2 : ∀ a b : Fin 7,
        ∑ k : Fin 7, ((qMat7Int 2 a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ⟨b.val, by omega⟩ -
          x.val.1.1 ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ * (qMat7Int 2 k b : ℝ)) = 0 := by
      intro a b; rw [← comm_qGen_entry 2 x.val.1.1 a b, hb2]; rfl
    have he3 : ∀ a b : Fin 7,
        ∑ k : Fin 7, ((qMat7Int 3 a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ⟨b.val, by omega⟩ -
          x.val.1.1 ⟨a.val, by omega⟩ ⟨k.val, by omega⟩ * (qMat7Int 3 k b : ℝ)) = 0 := by
      intro a b; rw [← comm_qGen_entry 3 x.val.1.1 a b, hb3]; rfl
    have z13 : x.val.1.1 1 3 = 0 := by
      have h := hbos7 3 1 ⟨by decide, by decide⟩; rw [hsk 1 3] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z14 : x.val.1.1 1 4 = 0 := by
      have h := hbos7 4 1 ⟨by decide, by decide⟩; rw [hsk 1 4] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z15 : x.val.1.1 1 5 = 0 := by
      have h := hbos7 5 1 ⟨by decide, by decide⟩; rw [hsk 1 5] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z16 : x.val.1.1 1 6 = 0 := by
      have h := hbos7 6 1 ⟨by decide, by decide⟩; rw [hsk 1 6] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z23 : x.val.1.1 2 3 = 0 := by
      have h := hbos7 3 2 ⟨by decide, by decide⟩; rw [hsk 2 3] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z24 : x.val.1.1 2 4 = 0 := by
      have h := hbos7 4 2 ⟨by decide, by decide⟩; rw [hsk 2 4] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z25 : x.val.1.1 2 5 = 0 := by
      have h := hbos7 5 2 ⟨by decide, by decide⟩; rw [hsk 2 5] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z26 : x.val.1.1 2 6 = 0 := by
      have h := hbos7 6 2 ⟨by decide, by decide⟩; rw [hsk 2 6] at h
      simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
    have z02 : x.val.1.1 0 2 = 0 := by
      have c := he2 0 1
      simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply] at c; norm_num at c; linarith
    have z01 : x.val.1.1 0 1 = 0 := by
      have c := he2 0 2
      simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply] at c; norm_num at c; linarith
    have z35 : x.val.1.1 3 5 = 0 := by
      have c := he3 1 5
      simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply] at c; norm_num at c; linarith
    have z36 : x.val.1.1 3 6 = 0 := by
      have c := he3 1 6
      simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply] at c; norm_num at c; linarith
    have eq34 : x.val.1.1 3 4 = x.val.1.1 1 2 := by
      have c := he3 1 4
      simp only [Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply] at c; norm_num [z24, hsk 2 4] at c; linarith
    by_cases hμ3 : 3 ≤ μ.val
    · rw [hbos7 μ ν ⟨hμ3, hμ.2⟩, eq34, z35, z36]
      have hj : r1Elem.val.1.1 μ ν = j6Elem.val.1.1 μ ν := by
        have hn12 : (so16Elem 1 2).1 μ ν = 0 := by
          rw [so16Elem_apply]
          have n1 : ¬ (μ = 1 ∧ ν = 2) := by rintro ⟨hμ1, _⟩; rw [hμ1] at hμ3; omega
          have n2 : ¬ (μ = 2 ∧ ν = 1) := by rintro ⟨hμ2, _⟩; rw [hμ2] at hμ3; omega
          simp [n1, n2]
        change (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν =
          (so16Elem 1 2).1 μ ν + (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν
        rw [hn12, zero_add]
      rw [hj]; ring
    · have hμ12 : μ = 1 ∨ μ = 2 := by
        have : μ.val = 1 ∨ μ.val = 2 := by omega
        rcases this with h | h <;> simp [Fin.ext_iff, h]
      have hν_cases : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 ∨ ν = 4 ∨ ν = 5 ∨ ν = 6 := by
        have : ν.val = 0 ∨ ν.val = 1 ∨ ν.val = 2 ∨ ν.val = 3 ∨
               ν.val = 4 ∨ ν.val = 5 ∨ ν.val = 6 := by omega
        rcases this with h | h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
      rcases hμ12 with rfl | rfl <;>
        rcases hν_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [j6Elem, e8BosElem, e8Compact_add_val, e8Compact_sub_val, Prod.fst_add,
           Prod.fst_sub, Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply,
           Matrix.sub_apply, so16Elem_apply]
         norm_num
         all_goals
           linarith [hsk 0 1, hsk 0 2, hsk 1 2, hd0 1, hd0 2, z01, z02, z13, z14, z15,
             z16, z23, z24, z25, z26])

/-- Exact coordinate equivalence for `x ∈ e6Subalgebra` (`78 = 1 + 45 + 32`). -/
private lemma mem_e6Subalgebra_iff (x : E8Compact) :
    x ∈ e6Subalgebra ↔
      (∀ μ ν : Fin 16, (1 ≤ μ.val ∧ μ.val ≤ 6) →
        x.val.1.1 μ ν = x.val.1.1 1 2 * j6Elem.val.1.1 μ ν) ∧
      (∀ u : Fin 8, ∀ s : Fin 16, 2 ≤ u.val → x.val.2 (u, s) = 0) := by
  refine ⟨mem_e6Subalgebra_only_if, ?_⟩
  have hmem_iff : x ∈ e6Subalgebra ↔
      x ∈ e7Subalgebra ∧ ⁅qGen 2, x⁆ = 0 ∧ ⁅qGen 3, x⁆ = 0 := by
    simp [e6Subalgebra, e7Subalgebra, centralizerSubalg, qGen, and_assoc]
  rintro ⟨hbos, hspin⟩
  have hx7 : x ∈ e7Subalgebra := by
    rw [mem_e7Subalgebra_iff]
    refine ⟨fun μ ν hμ ↦ ?_, fun u s hu ↦ hspin u s (by omega)⟩
    rw [hbos μ ν ⟨by omega, hμ.2⟩, hbos 3 4 ⟨by decide, by decide⟩,
        hbos 3 5 ⟨by decide, by decide⟩, hbos 3 6 ⟨by decide, by decide⟩]
    have hj34 : j6Elem.val.1.1 3 4 = 1 := by simp [j6Elem, e8BosElem]
    have hj35 : j6Elem.val.1.1 3 5 = 0 := by simp [j6Elem, e8BosElem]
    have hj36 : j6Elem.val.1.1 3 6 = 0 := by simp [j6Elem, e8BosElem]
    have hj_r1 : j6Elem.val.1.1 μ ν = r1Elem.val.1.1 μ ν := by
      have hn12 : (so16Elem 1 2).1 μ ν = 0 := by
        rw [so16Elem_apply]
        have n1 : ¬ (μ = 1 ∧ ν = 2) := by rintro ⟨rfl, _⟩; omega
        have n2 : ¬ (μ = 2 ∧ ν = 1) := by rintro ⟨rfl, _⟩; omega
        simp [n1, n2]
      change (so16Elem 1 2).1 μ ν + (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν =
        (so16Elem 3 4).1 μ ν - (so16Elem 5 6).1 μ ν
      rw [hn12, zero_add]
    rw [hj34, hj35, hj36, hj_r1]; ring
  have hsk : ∀ i j : Fin 16, x.val.1.1 j i = -x.val.1.1 i j := so16_skew_entry' x.val.1
  have hbos_symm : ∀ μ ν : Fin 16, (1 ≤ ν.val ∧ ν.val ≤ 6) →
      x.val.1.1 μ ν = x.val.1.1 1 2 * j6Elem.val.1.1 μ ν := by
    intro μ ν hν
    rw [← neg_neg (x.val.1.1 μ ν), ← hsk μ ν, hbos ν μ hν,
      so16_skew_entry' j6Elem.val.1 ν μ]; ring
  have check_r : ∀ r : Fin 2, ⁅qGen ⟨r.val + 2, by omega⟩, x⁆ = 0 := by
    intro r
    rw [lie_qGen_iff]
    refine ⟨?_, fun v s ↦ ?_⟩
    · ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
      have hq_supp : ∀ a b : Fin 16, ¬ (1 ≤ a.val ∧ a.val ≤ 6) →
          (qGen ⟨r.val + 2, by omega⟩).val.1.1 a b = 0 := by
        intro a b ha
        fin_cases r <;> dsimp only
        · change (so16Elem 1 2).1 a b - (so16Elem 3 4).1 a b = 0
          rw [so16Elem_apply, so16Elem_apply]
          have n1 : ¬ (a = 1 ∧ b = 2) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n2 : ¬ (a = 2 ∧ b = 1) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n3 : ¬ (a = 3 ∧ b = 4) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n4 : ¬ (a = 4 ∧ b = 3) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          simp [n1, n2, n3, n4]
        · change (so16Elem 1 3).1 a b + (so16Elem 2 4).1 a b = 0
          rw [so16Elem_apply, so16Elem_apply]
          have n1 : ¬ (a = 1 ∧ b = 3) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n2 : ¬ (a = 3 ∧ b = 1) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n3 : ¬ (a = 2 ∧ b = 4) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          have n4 : ¬ (a = 4 ∧ b = 2) := by rintro ⟨rfl, _⟩; exact ha ⟨by decide, by decide⟩
          simp [n1, n2, n3, n4]
      have hq_supp_r : ∀ a b : Fin 16, ¬ (1 ≤ b.val ∧ b.val ≤ 6) →
          (qGen ⟨r.val + 2, by omega⟩).val.1.1 a b = 0 := by
        intro a b hb
        rw [so16_skew_entry' (qGen ⟨r.val + 2, by omega⟩).val.1 b a, hq_supp b a hb, neg_zero]
      have hs1 : ∑ m : Fin 16, (qGen ⟨r.val + 2, by omega⟩).val.1.1 i m * x.val.1.1 m j =
          x.val.1.1 1 2 * ∑ m : Fin 16,
            (qGen ⟨r.val + 2, by omega⟩).val.1.1 i m * j6Elem.val.1.1 m j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : 1 ≤ m.val ∧ m.val ≤ 6
        · rw [hbos m j hm]; ring
        · rw [hq_supp_r i m hm]; ring
      have hs2 : ∑ m : Fin 16, x.val.1.1 i m * (qGen ⟨r.val + 2, by omega⟩).val.1.1 m j =
          x.val.1.1 1 2 * ∑ m : Fin 16,
            j6Elem.val.1.1 i m * (qGen ⟨r.val + 2, by omega⟩).val.1.1 m j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : 1 ≤ m.val ∧ m.val ≤ 6
        · rw [hbos_symm i m hm]; ring
        · rw [hq_supp m j hm]; ring
      rw [hs1, hs2]
      have hbr : ⁅qGen ⟨r.val + 2, by omega⟩, j6Elem⁆ = 0 := by
        fin_cases r <;>
          (dsimp [qGen, qE6_3, qE6_4, j6Elem]
           simp only [add_lie, sub_lie, lie_add, lie_sub, bracket_e8BosElem]
           norm_num [e8BosElem_diag, e8BosElem_swap 1 3, e8BosElem_swap 1 4,
             e8BosElem_swap 2 3, e8BosElem_swap 2 4])
      have h0 : ⁅qGen ⟨r.val + 2, by omega⟩, j6Elem⁆.val.1.1 i j = 0 := by rw [hbr]; rfl
      have hb0' : (e8SpinorBilin (qGen ⟨r.val + 2, by omega⟩).val.2 j6Elem.val.2).1 = 0 := by
        have hz : (qGen ⟨r.val + 2, by omega⟩).val.2 = 0 := by
          fin_cases r <;> dsimp [qGen, qE6_3, qE6_4, e8BosElem] <;>
            simp only [add_zero, sub_zero]
        rw [hz]; change (e8SpinorBilinLin 0 _).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
      change (((qGen ⟨r.val + 2, by omega⟩).val.1.1 * j6Elem.val.1.1 -
        j6Elem.val.1.1 * (qGen ⟨r.val + 2, by omega⟩).val.1.1) +
        (-1 : ℝ) • (e8SpinorBilin (qGen ⟨r.val + 2, by omega⟩).val.2 j6Elem.val.2).1) i j = 0
        at h0
      rw [hb0', smul_zero, add_zero, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply] at h0
      linear_combination (x.val.1.1 1 2) * h0
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u.val < 2
      · rw [qGram_certs.2.1 ⟨r.val + 2, by omega⟩ v u hu, Int.cast_zero, zero_mul]
      · rw [hspin u s (by omega), mul_zero]
  exact hmem_iff.mpr ⟨hx7, check_r 0, check_r 1⟩

/-- Exact coordinate equivalence for `x ∈ f4Subalgebra` (`52 = 36 + 16`). -/
private lemma mem_f4Subalgebra_iff (x : E8Compact) :
    x ∈ f4Subalgebra ↔
      (∀ μ ν : Fin 16, μ.val < 7 → x.val.1.1 μ ν = 0) ∧
      (∀ u : Fin 8, ∀ s : Fin 16, 1 ≤ u.val → x.val.2 (u, s) = 0) := by
  have hmem_iff : x ∈ f4Subalgebra ↔
      x ∈ e6Subalgebra ∧ ⁅qGen 4, x⁆ = 0 ∧ ⁅qGen 5, x⁆ = 0 := by
    simp [f4Subalgebra, e6Subalgebra, centralizerSubalg, qGen, and_assoc]
  constructor
  · intro hx
    obtain ⟨hx6, h4, h5⟩ := hmem_iff.mp hx
    have ⟨h0, h1, h2, h3⟩ :
        ⁅qGen 0, x⁆ = 0 ∧ ⁅qGen 1, x⁆ = 0 ∧ ⁅qGen 2, x⁆ = 0 ∧ ⁅qGen 3, x⁆ = 0 := by
      simpa [e6Subalgebra, centralizerSubalg, qGen, and_assoc] using hx6
    obtain ⟨hb0, hs0⟩ := (lie_qGen_iff 0 x).mp h0
    obtain ⟨hb1, hs1⟩ := (lie_qGen_iff 1 x).mp h1
    obtain ⟨hb2, hs2⟩ := (lie_qGen_iff 2 x).mp h2
    obtain ⟨hb3, hs3⟩ := (lie_qGen_iff 3 x).mp h3
    obtain ⟨hb4, hs4⟩ := (lie_qGen_iff 4 x).mp h4
    obtain ⟨hb5, hs5⟩ := (lie_qGen_iff 5 x).mp h5
    obtain ⟨hbos6, _⟩ := (mem_e6Subalgebra_iff x).mp hx6
    have hspin : ∀ u : Fin 8, ∀ s : Fin 16, 1 ≤ u.val → x.val.2 (u, s) = 0 := by
      intro u₀ s hu₀
      have hs_r : ∀ r : Fin 6, ∀ v : Fin 8,
          ∑ u : Fin 8, (qOct8Int r v u : ℝ) * x.val.2 (u, s) = 0 := by
        intro r v; fin_cases r <;> dsimp only
        · exact hs0 v s
        · exact hs1 v s
        · exact hs2 v s
        · exact hs3 v s
        · exact hs4 v s
        · exact hs5 v s
      have hgram : ∑ r : Fin 6, ∑ v : Fin 8,
          (qOct8Int r v u₀ : ℝ) *
            ∑ u : Fin 8, (qOct8Int r v u : ℝ) * x.val.2 (u, s) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        rw [hs_r r v, mul_zero]
      rw [gram_sum_rearrange qOct8Int (fun u ↦ x.val.2 (u, s)) u₀] at hgram
      rw [Finset.sum_eq_single u₀] at hgram
      · rw [qGram_certs.2.2.2.2.2.1 u₀ u₀] at hgram
        have hpos : (0 : ℝ) < ((![0, 32, 48, 48, 96, 64, 48, 48] : Fin 8 → ℤ) u₀ : ℝ) := by
          have key : ∀ k : Fin 8, 1 ≤ k.val →
              (0 : ℤ) < (![0, 32, 48, 48, 96, 64, 48, 48] : Fin 8 → ℤ) k := by
            decide +kernel
          exact Int.cast_pos.mpr (key u₀ hu₀)
        simp only [↓reduceIte] at hgram
        exact (mul_eq_zero.mp hgram).resolve_left hpos.ne'
      · intro u _ hu; rw [qGram_certs.2.2.2.2.2.1 u₀ u]; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    refine ⟨fun μ ν hμ ↦ ?_, hspin⟩
    by_cases hν7 : 7 ≤ ν.val
    · have hm_r : ∀ r : Fin 6, ∀ a : Fin 7,
          ∑ k : Fin 7, (qMat7Int r a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ν = 0 := by
        intro r a; rw [← comm_qGen_ge7 r x.val.1.1 a hν7]
        fin_cases r <;> dsimp only
        · change ((qGen 0).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 0).val.1.1) _ _ = 0
          rw [hb0]; rfl
        · change ((qGen 1).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 1).val.1.1) _ _ = 0
          rw [hb1]; rfl
        · change ((qGen 2).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 2).val.1.1) _ _ = 0
          rw [hb2]; rfl
        · change ((qGen 3).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 3).val.1.1) _ _ = 0
          rw [hb3]; rfl
        · change ((qGen 4).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 4).val.1.1) _ _ = 0
          rw [hb4]; rfl
        · change ((qGen 5).val.1.1 * x.val.1.1 - x.val.1.1 * (qGen 5).val.1.1) _ _ = 0
          rw [hb5]; rfl
      let m₀ : Fin 7 := ⟨μ.val, hμ⟩
      have hm_eq : (⟨m₀.val, by omega⟩ : Fin 16) = μ := Fin.ext rfl
      have hgram : ∑ r : Fin 6, ∑ a : Fin 7,
          (qMat7Int r a m₀ : ℝ) *
            ∑ k : Fin 7, (qMat7Int r a k : ℝ) * x.val.1.1 ⟨k.val, by omega⟩ ν = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hm_r r a, mul_zero]
      rw [gram_sum_rearrange qMat7Int (fun k ↦ x.val.1.1 ⟨k.val, by omega⟩ ν) m₀] at hgram
      rw [Finset.sum_eq_single m₀] at hgram
      · rw [qGram_certs.2.2.2.2.2.2.2.2 m₀ m₀] at hgram
        have hpos : (0 : ℝ) < ((![2, 3, 3, 6, 4, 3, 3] : Fin 7 → ℤ) m₀ : ℝ) := by
          have key : ∀ k : Fin 7, (0 : ℝ) < ((![2, 3, 3, 6, 4, 3, 3] : Fin 7 → ℤ) k : ℝ) := by
            intro k
            fin_cases k <;> norm_num
          exact key m₀
        simp only [↓reduceIte, hm_eq] at hgram
        exact (mul_eq_zero.mp hgram).resolve_left hpos.ne'
      · intro k _ hk; rw [qGram_certs.2.2.2.2.2.2.2.2 m₀ k]; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ m₀) h
    · have h12_z : x.val.1.1 1 2 = 0 := by
        have c := comm_qGen_entry 4 x.val.1.1 0 2
        rw [hb4] at c
        simp only [Matrix.zero_apply, Fin.sum_univ_seven, qMat7Int, qPairs, Matrix.add_apply,
          Matrix.smul_apply, Matrix.of_apply] at c
        norm_num at c; linarith
      by_cases hμ1 : 1 ≤ μ.val
      · rw [hbos6 μ ν ⟨hμ1, by omega⟩, h12_z, zero_mul]
      · have hμ0 : μ = 0 := Fin.ext (by omega)
        subst hμ0
        by_cases hν1 : 1 ≤ ν.val
        · rw [← neg_neg (x.val.1.1 0 ν), ← so16_skew_entry' x.val.1 0 ν,
              hbos6 ν 0 ⟨hν1, by omega⟩, h12_z, zero_mul, neg_zero]
        · have hν0 : ν = 0 := Fin.ext (by omega)
          subst hν0; exact so16_diag_zero' x.val.1 0
  · rintro ⟨hbos, hspin⟩
    have hbos_r : ∀ μ ν : Fin 16, ν.val < 7 → x.val.1.1 μ ν = 0 := fun μ ν hν ↦ by
      rw [← neg_neg (x.val.1.1 μ ν), ← so16_skew_entry' x.val.1 μ ν, hbos ν μ hν, neg_zero]
    have hall_r : ∀ r : Fin 6, ⁅qGen r, x⁆ = 0 := fun r ↦ by
      rw [lie_qGen_iff]
      refine ⟨?_, fun v s ↦ ?_⟩
      · ext i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
        have s1 : ∑ m : Fin 16, (qGen r).val.1.1 i m * x.val.1.1 m j = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hm : m.val < 7
          · rw [hbos m j hm, mul_zero]
          · rw [qGen_bos_eq r i m]; split_ifs <;> simp
        have s2 : ∑ m : Fin 16, x.val.1.1 i m * (qGen r).val.1.1 m j = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hm : m.val < 7
          · rw [hbos_r i m hm, zero_mul]
          · rw [qGen_bos_eq r m j]; simp [hm]
        rw [s1, s2, sub_self]
      · refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases hu : u.val = 0
        · have hu0 : u = 0 := Fin.ext hu
          rw [hu0, qGram_certs.2.2.1 r v, Int.cast_zero, zero_mul]
        · rw [hspin u s (by omega), mul_zero]
    have hmem : x ∈ f4Subalgebra ↔ ⁅qGen 0, x⁆ = 0 ∧ ⁅qGen 1, x⁆ = 0 ∧ ⁅qGen 2, x⁆ = 0 ∧
        ⁅qGen 3, x⁆ = 0 ∧ ⁅qGen 4, x⁆ = 0 ∧ ⁅qGen 5, x⁆ = 0 := by
      simp [f4Subalgebra, centralizerSubalg, qGen]
    exact hmem.mpr ⟨hall_r 0, hall_r 1, hall_r 2, hall_r 3, hall_r 4, hall_r 5⟩

-- Orthonormal `Module.Basis`es for `f4Subalgebra` (52), `e6Subalgebra` (78), `e7Subalgebra` (133):
private lemma subalg_ad_skew_of_orthonormal {S : LieSubalgebra ℝ E8Compact} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ S)
    (horth : ∀ i j : Fin d, e8Inner (b i).1 (b j).1 = if i = j then 1 else 0)
    (x : S) :
    (genAdMatR b x)ᵀ = -genAdMatR b x := by
  have hrepr : ∀ (z : S) (i : Fin d), b.repr z i = e8Inner (b i).1 z.1 := fun z i ↦ by
    have hz : z.1 = ∑ k : Fin d, (b.repr z k) • (b k).1 := by
      have h := congrArg Subtype.val (b.sum_repr z)
      have hcoe : ∀ (s : Finset (Fin d)) (f : Fin d → S),
          (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := fun s f ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hcoe] at h; exact h.symm
    conv_rhs => rw [hz]
    change _ = e8InnerBilin (b i).1 (∑ k : Fin d, (b.repr z k) • (b k).1)
    rw [map_sum]
    have heq_in : ∀ k : Fin d, e8InnerBilin (b i).1 (b k).1 = e8Inner (b i).1 (b k).1 :=
      fun _ ↦ rfl
    simp only [LinearMap.map_smul, smul_eq_mul, heq_in, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, genAdMatR, LinearMap.toMatrix_apply,
    LieAlgebra.ad_apply, hrepr]
  have hlie : ∀ u v : S, (⁅u, v⁆ : S).1 = ⁅u.1, v.1⁆ := fun _ _ ↦ rfl
  rw [hlie, hlie]
  have hsk := e8Compact_ad_skew x.1 (b i).1 (b j).1
  rw [e8Inner_symm (b j).1] at *
  linarith [e8Inner_symm ⁅x.1, (b i).1⁆ (b j).1]

private lemma linIndep_of_e8Inner_orthonormal {S : LieSubalgebra ℝ E8Compact}
    {ι : Type*} [Finite ι] [DecidableEq ι] (v : ι → S)
    (horth : ∀ i j : ι, e8Inner (v i).1 (v j).1 = if i = j then 1 else 0) :
    LinearIndependent ℝ v := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hcoe : (∑ i : ι, c i • v i).1 = ∑ i : ι, c i • (v i).1 := by
    have hs : ∀ (s : Finset ι) (f : ι → S), (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    exact hs Finset.univ _
  have h0 : e8InnerBilin (v k).1 (∑ i : ι, c i • v i).1 = 0 := by rw [hc]; simp
  rw [hcoe, map_sum] at h0
  have heq_in : ∀ i : ι, e8InnerBilin (v k).1 (v i).1 = e8Inner (v k).1 (v i).1 :=
    fun _ ↦ rfl
  simp only [LinearMap.map_smul, smul_eq_mul, heq_in, horth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
  exact h0

-- 1. `F_4` (`52 = 36 + 16`):
private abbrev F4Pair : Type := {p : Fin 16 × Fin 16 // 7 ≤ p.1.val ∧ p.1 < p.2}
private abbrev F4Idx : Type := F4Pair ⊕ Fin 16

private def f4RawVec : F4Idx → f4Subalgebra
  | Sum.inl p => ⟨e8BosElem p.1.1 p.1.2, (mem_f4Subalgebra_iff _).mpr ⟨fun μ ν hμ ↦ by
      change (so16Elem p.1.1 p.1.2).1 μ ν = 0; rw [so16Elem_apply]
      have n1 : ¬ (μ = p.1.1 ∧ ν = p.1.2) := by rintro ⟨rfl, _⟩; exact absurd p.2.1 (by omega)
      have n2 : ¬ (μ = p.1.2 ∧ ν = p.1.1) := by
        rintro ⟨rfl, _⟩; have := p.2.1; have : p.1.1.val < p.1.2.val := p.2.2; omega
      simp [n1, n2], fun _ _ _ ↦ rfl⟩⟩
  | Sum.inr s => ⟨e8SpinElem (0, s), (mem_f4Subalgebra_iff _).mpr ⟨fun _ _ _ ↦ rfl,
      fun u t hu ↦ by
        have hne : (u, t) ≠ ((0 : Fin 8), s) := fun h ↦ by
          have := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h; dsimp at this; omega
        exact Pi.single_eq_of_ne hne 1⟩⟩

private lemma f4RawVec_orthonormal (i j : F4Idx) :
    e8Inner (f4RawVec i).1 (f4RawVec j).1 = if i = j then 1 else 0 := by
  cases i with
  | inl p =>
    cases j with
    | inl q =>
      simp only [f4RawVec, Sum.inl.injEq, e8Inner_bosElem_left p.2.2]
      change (so16Elem q.1.1 q.1.2).1 p.1.1 p.1.2 = _
      rw [so16Elem_apply]
      by_cases hpq : p = q
      · subst hpq; have hne : ¬ (p.1.1 = p.1.2 ∧ p.1.2 = p.1.1) := fun h ↦ p.2.2.ne h.1
        simp [hne]
      · have n1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
          hpq (Subtype.ext (Prod.ext h1 h2))
        have n2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, h2⟩ ↦
          lt_asymm p.2.2 (by rw [h1, h2]; exact q.2.2)
        simp [hpq, n1, n2]
    | inr s =>
      simp [f4RawVec, e8Inner_bosElem_left p.2.2, e8SpinElem]
  | inr s =>
    cases j with
    | inl q =>
      rw [e8Inner_symm]; simp [f4RawVec, e8Inner_bosElem_left q.2.2, e8SpinElem]
    | inr t =>
      simp only [f4RawVec, Sum.inr.injEq, e8Inner_spinElem_left]
      by_cases hst : s = t
      · subst hst; simp [e8SpinElem]
      · simp [hst, e8SpinElem]

/-- Orthonormal `Module.Basis (Fin 52) ℝ f4Subalgebra`. -/
def f4Basis : Module.Basis (Fin 52) ℝ f4Subalgebra :=
  (Module.Basis.mk (linIndep_of_e8Inner_orthonormal f4RawVec f4RawVec_orthonormal) (by
    intro x _
    obtain ⟨hbos, hspin⟩ := (mem_f4Subalgebra_iff x.1).mp x.2
    have hx_eq : x = ∑ idx : F4Idx, e8Inner (f4RawVec idx).1 x.1 • f4RawVec idx := by
      apply Subtype.ext
      have hcoe : (∑ idx : F4Idx, e8Inner (f4RawVec idx).1 x.1 • f4RawVec idx).1 =
          ∑ idx : F4Idx, e8Inner (f4RawVec idx).1 x.1 • (f4RawVec idx).1 := by
        have hs : ∀ (s : Finset F4Idx) (f : F4Idx → f4Subalgebra),
            (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        exact hs Finset.univ _
      rw [hcoe, Fintype.sum_sum_type]
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext; ext i j
        have h1 : ∀ (s : Finset F4Pair) (f : F4Pair → E8Compact),
            (∑ p ∈ s, f p).val.1.1 i j = ∑ p ∈ s, (f p).val.1.1 i j := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        have h2 : ∀ (s : Finset (Fin 16)) (f : Fin 16 → E8Compact),
            (∑ p ∈ s, f p).val.1.1 i j = ∑ p ∈ s, (f p).val.1.1 i j := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        simp only [e8Compact_add_val, Prod.fst_add, Submodule.coe_add, Matrix.add_apply, h1, h2]
        have hsp0 : ∑ b : Fin 16,
            (e8Inner (f4RawVec (Sum.inr b)).1 x.1 • (f4RawVec (Sum.inr b)).1).val.1.1 i j = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [f4RawVec, e8SpinElem]
        rw [hsp0, add_zero]
        by_cases hi7 : 7 ≤ i.val ∧ 7 ≤ j.val
        · rcases lt_trichotomy i j with hij | rfl | hji
          · rw [Finset.sum_eq_single ⟨(i, j), hi7.1, hij⟩]
            · have hne : ¬ (i = j ∧ j = i) := fun h ↦ hij.ne h.1
              simp only [f4RawVec]
              rw [e8Inner_bosElem_left hij]
              simp [e8BosElem, hne]
            · intro p _ hp
              have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨c1, c2⟩ ↦
                hp (Subtype.ext (Prod.ext c1.symm c2.symm))
              have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨c1, c2⟩ ↦
                lt_asymm hij (by rw [c1, c2]; exact p.2.2)
              simp [f4RawVec, e8BosElem, n1, n2]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [so16_diag_zero' x.1.val.1 i]
            exact (Finset.sum_eq_zero fun p _ ↦ by
              have hne : p.1.1 ≠ p.1.2 := p.2.2.ne
              by_cases hc : i = p.1.1 <;> simp [f4RawVec, e8BosElem, hc, hne]).symm
          · rw [Finset.sum_eq_single ⟨(j, i), hi7.2, hji⟩]
            · have hne : ¬ (i = j ∧ j = i) := fun h ↦ hji.ne h.2
              simp only [f4RawVec]
              rw [e8Inner_bosElem_left hji]
              simp [e8BosElem, hne, so16_skew_entry' x.1.val.1 j i]
            · intro p _ hp
              have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨c1, c2⟩ ↦
                lt_asymm hji (by rw [c1, c2]; exact p.2.2)
              have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨c1, c2⟩ ↦
                hp (Subtype.ext (Prod.ext c2.symm c1.symm))
              simp [f4RawVec, e8BosElem, n1, n2]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have hz : x.1.val.1.1 i j = 0 := by
            by_cases hi : i.val < 7
            · exact hbos i j hi
            · have hj : j.val < 7 := by omega
              rw [← neg_neg (x.1.val.1.1 i j), ← so16_skew_entry' x.1.val.1 i j, hbos j i hj,
                neg_zero]
          rw [hz]
          refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
          have hp2 : 7 ≤ p.1.2.val := by have := p.2.1; have : p.1.1.val < p.1.2.val := p.2.2; omega
          have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨h1, h2⟩ ↦
            hi7 ⟨by rw [h1]; exact p.2.1, by rw [h2]; exact hp2⟩
          have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨h1, h2⟩ ↦
            hi7 ⟨by rw [h1]; exact hp2, by rw [h2]; exact p.2.1⟩
          simp [f4RawVec, e8BosElem, n1, n2]
      · ext ⟨u, s⟩
        have h1 : ∀ (st : Finset F4Pair) (f : F4Pair → E8Compact),
            (∑ p ∈ st, f p).val.2 (u, s) = ∑ p ∈ st, (f p).val.2 (u, s) := fun st f ↦ by
          classical
          induction st using Finset.induction_on with
          | empty => rfl
          | insert a st ha ih => simp [Finset.sum_insert ha, ih]
        have h2 : ∀ (st : Finset (Fin 16)) (f : Fin 16 → E8Compact),
            (∑ p ∈ st, f p).val.2 (u, s) = ∑ p ∈ st, (f p).val.2 (u, s) := fun st f ↦ by
          classical
          induction st using Finset.induction_on with
          | empty => rfl
          | insert a st ha ih => simp [Finset.sum_insert ha, ih]
        simp only [e8Compact_add_val, Prod.snd_add, Pi.add_apply, h1, h2]
        have hb0 : ∑ p : F4Pair,
            (e8Inner (f4RawVec (Sum.inl p)).1 x.1 • (f4RawVec (Sum.inl p)).1).val.2 (u, s) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by simp [f4RawVec, e8BosElem]
        rw [hb0, zero_add]
        by_cases hu0 : u.val = 0
        · have hu : u = 0 := Fin.ext hu0
          subst hu
          rw [Finset.sum_eq_single s]
          · simp only [f4RawVec]
            rw [e8Inner_spinElem_left]
            simp [e8SpinElem]
          · intro t _ hts
            have hne : ((0 : Fin 8), s) ≠ (0, t) := fun h ↦ hts (Prod.mk.inj h).2.symm
            simp [f4RawVec, e8SpinElem, Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ s) h
        · rw [hspin u s (by omega)]
          refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
          have hne : (u, s) ≠ (0, t) := fun h ↦ hu0 (congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h)
          simp [f4RawVec, e8SpinElem, Pi.single_eq_of_ne hne]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  )).reindex (Fintype.equivOfCardEq (by decide : Fintype.card F4Idx = 52))

private lemma f4Basis_ad_skew (x : f4Subalgebra) :
    (genAdMatR f4Basis x)ᵀ = -genAdMatR f4Basis x := by
  apply subalg_ad_skew_of_orthonormal f4Basis
  intro i j
  simp only [f4Basis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  rw [f4RawVec_orthonormal]
  simp

-- 2. `E_6` (`78 = 1 + 45 + 32`):
private abbrev E6Pair : Type :=
  {p : Fin 16 × Fin 16 // (p.1.val = 0 ∨ 7 ≤ p.1.val) ∧ (p.2.val = 0 ∨ 7 ≤ p.2.val) ∧ p.1 < p.2}
private abbrev E6Idx : Type := Unit ⊕ E6Pair ⊕ (Fin 2 × Fin 16)

private def e6RawVec : E6Idx → e6Subalgebra
  | Sum.inl () => ⟨(1 / Real.sqrt 3) • j6Elem,
      e6Subalgebra.smul_mem (1 / Real.sqrt 3) ((mem_e6Subalgebra_iff j6Elem).mpr
        ⟨fun μ ν _ ↦ by
          have h12 : j6Elem.val.1.1 1 2 = 1 := by simp [j6Elem, e8BosElem]
          rw [h12, one_mul], fun _ _ _ ↦ by simp [j6Elem, e8BosElem]⟩)⟩
  | Sum.inr (Sum.inl p) => ⟨e8BosElem p.1.1 p.1.2, (mem_e6Subalgebra_iff _).mpr ⟨fun μ ν hμ ↦ by
      have hp1 : ¬ (1 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
      have hp2 : ¬ (1 ≤ p.1.2.val ∧ p.1.2.val ≤ 6) := by rcases p.2.2.1 with h | h <;> omega
      have h12 : (so16Elem p.1.1 p.1.2).1 1 2 = 0 := by
        rw [so16Elem_apply]
        have n1 : ¬ ((1 : Fin 16) = p.1.1 ∧ (2 : Fin 16) = p.1.2) :=
          fun ⟨h, _⟩ ↦ hp1 (by rw [← h]; decide)
        have n2 : ¬ ((1 : Fin 16) = p.1.2 ∧ (2 : Fin 16) = p.1.1) :=
          fun ⟨h, _⟩ ↦ hp2 (by rw [← h]; decide)
        simp [n1, n2]
      have hμν : (so16Elem p.1.1 p.1.2).1 μ ν = 0 := by
        rw [so16Elem_apply]
        have n1 : ¬ (μ = p.1.1 ∧ ν = p.1.2) := fun ⟨h, _⟩ ↦ hp1 (h ▸ hμ)
        have n2 : ¬ (μ = p.1.2 ∧ ν = p.1.1) := fun ⟨h, _⟩ ↦ hp2 (h ▸ hμ)
        simp [n1, n2]
      change (so16Elem p.1.1 p.1.2).1 μ ν = (so16Elem p.1.1 p.1.2).1 1 2 * _
      rw [hμν, h12, zero_mul], fun _ _ _ ↦ rfl⟩⟩
  | Sum.inr (Sum.inr (u, s)) => ⟨e8SpinElem (⟨u.val, by omega⟩, s),
      (mem_e6Subalgebra_iff _).mpr ⟨fun _ _ _ ↦ by simp [e8SpinElem], fun v t hv ↦ by
        have hne : (v, t) ≠ ((⟨u.val, by omega⟩ : Fin 8), s) := fun h ↦ by
          have := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h; dsimp at this; omega
        exact Pi.single_eq_of_ne hne 1⟩⟩

private lemma e6RawVec_orthonormal (i j : E6Idx) :
    e8Inner (e6RawVec i).1 (e6RawVec j).1 = if i = j then 1 else 0 := by
  have hj6_norm : e8Inner j6Elem j6Elem = 3 := by
    have hlin : ∀ a b : E8Compact, e8Inner (a + b) j6Elem = e8Inner a j6Elem + e8Inner b j6Elem ∧
        e8Inner (a - b) j6Elem = e8Inner a j6Elem - e8Inner b j6Elem := fun a b ↦
      ⟨by change e8InnerBilin (a + b) j6Elem = _; rw [map_add]; rfl,
       by change e8InnerBilin (a - b) j6Elem = _; rw [map_sub]; rfl⟩
    change e8Inner (e8BosElem 1 2 + e8BosElem 3 4 - e8BosElem 5 6) j6Elem = 3
    rw [(hlin _ _).2, (hlin _ _).1,
      e8Inner_bosElem_left (by decide : (1 : Fin 16) < 2),
      e8Inner_bosElem_left (by decide : (3 : Fin 16) < 4),
      e8Inner_bosElem_left (by decide : (5 : Fin 16) < 6)]
    simp [j6Elem, e8BosElem]; norm_num
  have hs3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) * 3 = 1 := by
    have hp : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [hp.ne']; linarith
  have hj6_pair : ∀ p : E6Pair, e8Inner (e8BosElem p.1.1 p.1.2) j6Elem = 0 := fun p ↦ by
    rw [e8Inner_bosElem_left p.2.2.2]
    have hp1 : ¬ (1 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
    have hn : ∀ c d : Fin 16, 1 ≤ c.val ∧ c.val ≤ 6 → 1 ≤ d.val ∧ d.val ≤ 6 →
        (so16Elem c d).1 p.1.1 p.1.2 = 0 := fun c d hc hd ↦ by
      rw [so16Elem_apply]
      have n1 : ¬ (p.1.1 = c ∧ p.1.2 = d) := fun ⟨rfl, _⟩ ↦ hp1 hc
      have n2 : ¬ (p.1.1 = d ∧ p.1.2 = c) := fun ⟨rfl, _⟩ ↦ hp1 hd
      simp [n1, n2]
    change (so16Elem 1 2).1 p.1.1 p.1.2 + (so16Elem 3 4).1 p.1.1 p.1.2 -
      (so16Elem 5 6).1 p.1.1 p.1.2 = 0
    rw [hn 1 2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        hn 3 4 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        hn 5 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; ring
  cases i with
  | inl u =>
    cases u; cases j with
    | inl v =>
      cases v; simp only [e6RawVec, ↓reduceIte]
      change e8InnerBilin ((1 / Real.sqrt 3) • j6Elem) ((1 / Real.sqrt 3) • j6Elem) = 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change (1 / Real.sqrt 3) * ((1 / Real.sqrt 3) * e8Inner j6Elem j6Elem) = 1
      rw [hj6_norm]; linear_combination hs3
    | inr r =>
      cases r with
      | inl q =>
        rw [e8Inner_symm]; simp only [e6RawVec, reduceCtorEq, ↓reduceIte]
        change e8InnerBilin (e8BosElem q.1.1 q.1.2) ((1 / Real.sqrt 3) • j6Elem) = 0
        rw [LinearMap.map_smul, smul_eq_mul]; change _ * e8Inner _ _ = 0
        rw [hj6_pair q, mul_zero]
      | inr ks =>
        rw [e8Inner_symm]; simp [e6RawVec, e8Inner_spinElem_left, j6Elem, e8BosElem]
  | inr l =>
    cases l with
    | inl p =>
      cases j with
      | inl v =>
        cases v; simp only [e6RawVec, reduceCtorEq, ↓reduceIte]
        change e8InnerBilin (e8BosElem p.1.1 p.1.2) ((1 / Real.sqrt 3) • j6Elem) = 0
        rw [LinearMap.map_smul, smul_eq_mul]; change _ * e8Inner _ _ = 0
        rw [hj6_pair p, mul_zero]
      | inr r =>
        cases r with
        | inl q =>
          simp only [e6RawVec, Sum.inr.injEq, Sum.inl.injEq, e8Inner_bosElem_left p.2.2.2]
          change (so16Elem q.1.1 q.1.2).1 p.1.1 p.1.2 = _
          rw [so16Elem_apply]
          by_cases hpq : p = q
          · subst hpq; have hne : ¬ (p.1.1 = p.1.2 ∧ p.1.2 = p.1.1) := fun h ↦ p.2.2.2.ne h.1
            simp [hne]
          · have n1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨c1, c2⟩ ↦
              hpq (Subtype.ext (Prod.ext c1 c2))
            have n2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨c1, c2⟩ ↦
              lt_asymm p.2.2.2 (by rw [c1, c2]; exact q.2.2.2)
            simp [hpq, n1, n2]
        | inr ks =>
          simp [e6RawVec, e8Inner_bosElem_left p.2.2.2, e8SpinElem]
    | inr us =>
      cases j with
      | inl v =>
        cases v; simp [e6RawVec, e8Inner_spinElem_left, j6Elem, e8BosElem]
      | inr r =>
        cases r with
        | inl q =>
          rw [e8Inner_symm]
          simp [e6RawVec, e8Inner_bosElem_left q.2.2.2, e8SpinElem]
        | inr vt =>
          simp only [e6RawVec, Sum.inr.injEq, e8Inner_spinElem_left]
          by_cases huv : us = vt
          · subst huv; simp [e8SpinElem]
          · have hne : ((⟨us.1.val, by omega⟩ : Fin 8), us.2) ≠
                ((⟨vt.1.val, by omega⟩ : Fin 8), vt.2) := fun h ↦
              huv (Prod.ext (Fin.ext (congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h))
                (Prod.mk.inj h).2)
            simp [huv, e8SpinElem, Pi.single_eq_of_ne hne]

/-- Orthonormal `Module.Basis (Fin 78) ℝ e6Subalgebra`. -/
def e6Basis : Module.Basis (Fin 78) ℝ e6Subalgebra :=
  (Module.Basis.mk (linIndep_of_e8Inner_orthonormal e6RawVec e6RawVec_orthonormal) (by
    intro x _
    obtain ⟨hbos, hspin⟩ := (mem_e6Subalgebra_iff x.1).mp x.2
    have hbos_r : ∀ μ ν : Fin 16, (1 ≤ ν.val ∧ ν.val ≤ 6) →
        x.1.val.1.1 μ ν = x.1.val.1.1 1 2 * j6Elem.val.1.1 μ ν := fun μ ν hν ↦ by
      rw [← neg_neg (x.1.val.1.1 μ ν), ← so16_skew_entry' x.1.val.1 μ ν, hbos ν μ hν,
        so16_skew_entry' j6Elem.val.1 ν μ]; ring
    have hs3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) * 3 = 1 := by
      have hp : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      field_simp [hp.ne']; linarith
    have hj6_x : e8Inner j6Elem x.1 = 3 * x.1.val.1.1 1 2 := by
      have hlin : ∀ a b : E8Compact, e8Inner (a + b) x.1 = e8Inner a x.1 + e8Inner b x.1 ∧
          e8Inner (a - b) x.1 = e8Inner a x.1 - e8Inner b x.1 := fun a b ↦
        ⟨by change e8InnerBilin (a + b) x.1 = _; rw [map_add]; rfl,
         by change e8InnerBilin (a - b) x.1 = _; rw [map_sub]; rfl⟩
      change e8Inner (e8BosElem 1 2 + e8BosElem 3 4 - e8BosElem 5 6) x.1 = _
      rw [(hlin _ _).2, (hlin _ _).1,
        e8Inner_bosElem_left (by decide : (1 : Fin 16) < 2),
        e8Inner_bosElem_left (by decide : (3 : Fin 16) < 4),
        e8Inner_bosElem_left (by decide : (5 : Fin 16) < 6),
        hbos 3 4 ⟨by decide, by decide⟩, hbos 5 6 ⟨by decide, by decide⟩]
      simp [j6Elem, e8BosElem]; ring
    have hx_eq : x = ∑ idx : E6Idx, e8Inner (e6RawVec idx).1 x.1 • e6RawVec idx := by
      apply Subtype.ext
      have hcoe : (∑ idx : E6Idx, e8Inner (e6RawVec idx).1 x.1 • e6RawVec idx).1 =
          ∑ idx : E6Idx, e8Inner (e6RawVec idx).1 x.1 • (e6RawVec idx).1 := by
        have hs : ∀ (s : Finset E6Idx) (f : E6Idx → e6Subalgebra),
            (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        exact hs Finset.univ _
      rw [hcoe, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.univ_punit,
        Finset.sum_singleton]
      have hinl : e8Inner (e6RawVec (Sum.inl ())).1 x.1 • (e6RawVec (Sum.inl ())).1 =
          x.1.val.1.1 1 2 • j6Elem := by
        simp only [e6RawVec]
        have hin : e8Inner ((1 / Real.sqrt 3) • j6Elem) x.1 =
            (1 / Real.sqrt 3) * e8Inner j6Elem x.1 := by
          change e8InnerBilin ((1 / Real.sqrt 3) • j6Elem) x.1 = _
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl
        rw [hin, hj6_x, smul_smul]
        congr 1; linear_combination x.1.val.1.1 1 2 * hs3
      rw [hinl]
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext; ext i j
        have h1 : ∀ {α : Type} (s : Finset α) (f : α → E8Compact),
            (∑ p ∈ s, f p).val.1.1 i j = ∑ p ∈ s, (f p).val.1.1 i j := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        simp only [e8Compact_add_val, e8Compact_smul_val, Prod.fst_add, Prod.smul_fst,
          Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, h1]
        have hsp0 : ∑ us : Fin 2 × Fin 16,
            e8Inner (e6RawVec (Sum.inr (Sum.inr us))).1 x.1 *
              (e6RawVec (Sum.inr (Sum.inr us))).1.val.1.1 i j = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [e6RawVec, e8SpinElem]
        rw [hsp0, add_zero]
        by_cases hi16 : 1 ≤ i.val ∧ i.val ≤ 6
        · rw [hbos i j hi16]
          have hp0 : ∑ p : E6Pair,
              e8Inner (e6RawVec (Sum.inr (Sum.inl p))).1 x.1 *
                (e6RawVec (Sum.inr (Sum.inl p))).1.val.1.1 i j = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hp1 : ¬ (1 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
            have hp2 : ¬ (1 ≤ p.1.2.val ∧ p.1.2.val ≤ 6) := by rcases p.2.2.1 with h | h <;> omega
            have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨h, _⟩ ↦ hp1 (h ▸ hi16)
            have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨h, _⟩ ↦ hp2 (h ▸ hi16)
            simp [e6RawVec, e8BosElem, n1, n2]
          rw [hp0, add_zero]
        · by_cases hj16 : 1 ≤ j.val ∧ j.val ≤ 6
          · rw [hbos_r i j hj16]
            have hp0 : ∑ p : E6Pair,
                e8Inner (e6RawVec (Sum.inr (Sum.inl p))).1 x.1 *
                  (e6RawVec (Sum.inr (Sum.inl p))).1.val.1.1 i j = 0 := by
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              have hp1 : ¬ (1 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
              have hp2 : ¬ (1 ≤ p.1.2.val ∧ p.1.2.val ≤ 6) := by rcases p.2.2.1 with h | h <;> omega
              have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨_, h⟩ ↦ hp2 (h ▸ hj16)
              have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨_, h⟩ ↦ hp1 (h ▸ hj16)
              simp [e6RawVec, e8BosElem, n1, n2]
            rw [hp0, add_zero]
          · have hj6_0 : j6Elem.val.1.1 i j = 0 := by
              have hn : ∀ c d : Fin 16, 1 ≤ c.val ∧ c.val ≤ 6 → 1 ≤ d.val ∧ d.val ≤ 6 →
                  (so16Elem c d).1 i j = 0 := fun c d hc hd ↦ by
                rw [so16Elem_apply]
                have n1 : ¬ (i = c ∧ j = d) := fun ⟨rfl, _⟩ ↦ hi16 hc
                have n2 : ¬ (i = d ∧ j = c) := fun ⟨rfl, _⟩ ↦ hi16 hd
                simp [n1, n2]
              change (so16Elem 1 2).1 i j + (so16Elem 3 4).1 i j - (so16Elem 5 6).1 i j = 0
              rw [hn 1 2 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
                  hn 3 4 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
                  hn 5 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; ring
            rw [hj6_0, mul_zero, zero_add]
            have hi_ok : i.val = 0 ∨ 7 ≤ i.val := by omega
            have hj_ok : j.val = 0 ∨ 7 ≤ j.val := by omega
            rcases lt_trichotomy i j with hij | rfl | hji
            · rw [Finset.sum_eq_single ⟨(i, j), hi_ok, hj_ok, hij⟩]
              · have hne : ¬ (i = j ∧ j = i) := fun h ↦ hij.ne h.1
                simp only [e6RawVec]
                rw [e8Inner_bosElem_left hij]
                simp [e8BosElem, hne]
              · intro p _ hp
                have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨c1, c2⟩ ↦
                  hp (Subtype.ext (Prod.ext c1.symm c2.symm))
                have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨c1, c2⟩ ↦
                  lt_asymm hij (by rw [c1, c2]; exact p.2.2.2)
                simp [e6RawVec, e8BosElem, n1, n2]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [so16_diag_zero' x.1.val.1 i]
              exact (Finset.sum_eq_zero fun p _ ↦ by
                have hne : p.1.1 ≠ p.1.2 := p.2.2.2.ne
                by_cases hc : i = p.1.1 <;> simp [e6RawVec, e8BosElem, hc, hne]).symm
            · rw [Finset.sum_eq_single ⟨(j, i), hj_ok, hi_ok, hji⟩]
              · have hne : ¬ (i = j ∧ j = i) := fun h ↦ hji.ne h.2
                simp only [e6RawVec]
                rw [e8Inner_bosElem_left hji]
                simp [e8BosElem, hne, so16_skew_entry' x.1.val.1 j i]
              · intro p _ hp
                have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨c1, c2⟩ ↦
                  lt_asymm hji (by rw [c1, c2]; exact p.2.2.2)
                have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨c1, c2⟩ ↦
                  hp (Subtype.ext (Prod.ext c2.symm c1.symm))
                simp [e6RawVec, e8BosElem, n1, n2]
              · intro h; exact absurd (Finset.mem_univ _) h
      · ext ⟨u, s⟩
        have h1 : ∀ {α : Type} (st : Finset α) (f : α → E8Compact),
            (∑ p ∈ st, f p).val.2 (u, s) = ∑ p ∈ st, (f p).val.2 (u, s) := fun st f ↦ by
          classical
          induction st using Finset.induction_on with
          | empty => rfl
          | insert a st ha ih => simp [Finset.sum_insert ha, ih]
        simp only [e8Compact_add_val, e8Compact_smul_val, Prod.snd_add, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, h1]
        have hj6_s : j6Elem.val.2 (u, s) = 0 := by simp [j6Elem, e8BosElem]
        have hb0 : ∑ p : E6Pair,
            e8Inner (e6RawVec (Sum.inr (Sum.inl p))).1 x.1 •
              (e6RawVec (Sum.inr (Sum.inl p))).1.val.2 (u, s) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [e6RawVec, e8BosElem]
        rw [hj6_s, smul_zero, zero_add, hb0, zero_add]
        by_cases hu2 : u.val < 2
        · rw [Finset.sum_eq_single (⟨u.val, hu2⟩, s)]
          · simp only [e6RawVec]
            rw [e8Inner_spinElem_left]
            simp [e8SpinElem]
          · intro vt _ hvt
            have hne : (u, s) ≠ ((⟨vt.1.val, by omega⟩ : Fin 8), vt.2) := fun h ↦
              hvt (Prod.ext (Fin.ext (congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h).symm)
                (Prod.mk.inj h).2.symm)
            simp [e6RawVec, e8SpinElem, Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hspin u s (by omega)]
          refine (Finset.sum_eq_zero fun vt _ ↦ ?_).symm
          have hne : (u, s) ≠ ((⟨vt.1.val, by omega⟩ : Fin 8), vt.2) := fun h ↦ by
            have := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h; dsimp at this; omega
          simp [e6RawVec, e8SpinElem, Pi.single_eq_of_ne hne]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  )).reindex (Fintype.equivOfCardEq (by decide : Fintype.card E6Idx = 78))

private lemma e6Basis_ad_skew (x : e6Subalgebra) :
    (genAdMatR e6Basis x)ᵀ = -genAdMatR e6Basis x := by
  apply subalg_ad_skew_of_orthonormal e6Basis
  intro i j
  simp only [e6Basis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  rw [e6RawVec_orthonormal]
  simp

-- 3. `E_7` (`133 = 3 + 66 + 64`):
private abbrev E7Pair : Type :=
  {p : Fin 16 × Fin 16 // (p.1.val < 3 ∨ 7 ≤ p.1.val) ∧ (p.2.val < 3 ∨ 7 ≤ p.2.val) ∧ p.1 < p.2}
private abbrev E7Idx : Type := Fin 3 ⊕ E7Pair ⊕ (Fin 4 × Fin 16)

private def rElemFin3 : Fin 3 → E8Compact
  | ⟨0, _⟩ => r1Elem
  | ⟨1, _⟩ => r2Elem
  | ⟨2, _⟩ => r3Elem

private def e7RawVec : E7Idx → e7Subalgebra
  | Sum.inl t => ⟨(1 / Real.sqrt 2) • rElemFin3 t,
      e7Subalgebra.smul_mem (1 / Real.sqrt 2) ((mem_e7Subalgebra_iff _).mpr ⟨fun μ ν _ ↦ by
        fin_cases t <;> simp [rElemFin3, r1Elem, r2Elem, r3Elem, e8BosElem],
        fun _ _ _ ↦ by fin_cases t <;> simp [rElemFin3, r1Elem, r2Elem, r3Elem, e8BosElem]⟩)⟩
  | Sum.inr (Sum.inl p) => ⟨e8BosElem p.1.1 p.1.2, (mem_e7Subalgebra_iff _).mpr ⟨fun μ ν hμ ↦ by
      have hp1 : ¬ (3 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
      have hp2 : ¬ (3 ≤ p.1.2.val ∧ p.1.2.val ≤ 6) := by rcases p.2.2.1 with h | h <;> omega
      have hn : ∀ a b : Fin 16, 3 ≤ a.val ∧ a.val ≤ 6 → 3 ≤ b.val ∧ b.val ≤ 6 →
          (so16Elem p.1.1 p.1.2).1 a b = 0 := fun a b ha hb ↦ by
        rw [so16Elem_apply]
        have n1 : ¬ (a = p.1.1 ∧ b = p.1.2) := fun ⟨h, _⟩ ↦ hp1 (h ▸ ha)
        have n2 : ¬ (a = p.1.2 ∧ b = p.1.1) := fun ⟨h, _⟩ ↦ hp2 (h ▸ ha)
        simp [n1, n2]
      have hμν : (so16Elem p.1.1 p.1.2).1 μ ν = 0 := by
        rw [so16Elem_apply]
        have n1 : ¬ (μ = p.1.1 ∧ ν = p.1.2) := fun ⟨h, _⟩ ↦ hp1 (h ▸ hμ)
        have n2 : ¬ (μ = p.1.2 ∧ ν = p.1.1) := fun ⟨h, _⟩ ↦ hp2 (h ▸ hμ)
        simp [n1, n2]
      change (so16Elem p.1.1 p.1.2).1 μ ν =
        (so16Elem p.1.1 p.1.2).1 3 4 * _ + (so16Elem p.1.1 p.1.2).1 3 5 * _ +
        (so16Elem p.1.1 p.1.2).1 3 6 * _
      rw [hμν, hn 3 4 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
          hn 3 5 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
          hn 3 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩]; ring,
      fun _ _ _ ↦ rfl⟩⟩
  | Sum.inr (Sum.inr (u, s)) => ⟨e8SpinElem (⟨u.val, by omega⟩, s),
      (mem_e7Subalgebra_iff _).mpr ⟨fun _ _ _ ↦ by simp [e8SpinElem], fun v t hv ↦ by
        have hne : (v, t) ≠ ((⟨u.val, by omega⟩ : Fin 8), s) := fun h ↦ by
          have := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h; dsimp at this; omega
        exact Pi.single_eq_of_ne hne 1⟩⟩

private lemma e7RawVec_orthonormal (i j : E7Idx) :
    e8Inner (e7RawVec i).1 (e7RawVec j).1 = if i = j then 1 else 0 := by
  have hr_gram : ∀ a b : Fin 3, e8Inner (rElemFin3 a) (rElemFin3 b) = if a = b then 2 else 0 := by
    intro a b
    have hlin : ∀ (u v w : E8Compact),
        e8Inner (u + v) w = e8Inner u w + e8Inner v w ∧
        e8Inner (u - v) w = e8Inner u w - e8Inner v w := fun u v w ↦
      ⟨by change e8InnerBilin (u + v) w = _; rw [map_add]; rfl,
       by change e8InnerBilin (u - v) w = _; rw [map_sub]; rfl⟩
    fin_cases a <;> fin_cases b <;>
      (dsimp [rElemFin3, r1Elem, r2Elem, r3Elem]
       first | rw [(hlin _ _ _).1] | rw [(hlin _ _ _).2]
       repeat first
         | rw [e8Inner_bosElem_left (by decide : (3 : Fin 16) < 4)]
         | rw [e8Inner_bosElem_left (by decide : (5 : Fin 16) < 6)]
         | rw [e8Inner_bosElem_left (by decide : (3 : Fin 16) < 5)]
         | rw [e8Inner_bosElem_left (by decide : (4 : Fin 16) < 6)]
         | rw [e8Inner_bosElem_left (by decide : (3 : Fin 16) < 6)]
         | rw [e8Inner_bosElem_left (by decide : (4 : Fin 16) < 5)]
       simp [e8BosElem]; try norm_num)
  have hs2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2 = 1 := by
    have hp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [hp.ne']; linarith
  have hr_pair : ∀ (p : E7Pair) (t : Fin 3),
      e8Inner (e8BosElem p.1.1 p.1.2) (rElemFin3 t) = 0 := fun p t ↦ by
    rw [e8Inner_bosElem_left p.2.2.2]
    have hp1 : ¬ (3 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
    have hn : ∀ c d : Fin 16, 3 ≤ c.val ∧ c.val ≤ 6 → 3 ≤ d.val ∧ d.val ≤ 6 →
        (so16Elem c d).1 p.1.1 p.1.2 = 0 := fun c d hc hd ↦ by
      rw [so16Elem_apply]
      have n1 : ¬ (p.1.1 = c ∧ p.1.2 = d) := fun ⟨rfl, _⟩ ↦ hp1 hc
      have n2 : ¬ (p.1.1 = d ∧ p.1.2 = c) := fun ⟨rfl, _⟩ ↦ hp1 hd
      simp [n1, n2]
    fin_cases t
    · change (so16Elem 3 4).1 p.1.1 p.1.2 - (so16Elem 5 6).1 p.1.1 p.1.2 = 0
      rw [hn 3 4 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        hn 5 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, sub_self]
    · change (so16Elem 3 5).1 p.1.1 p.1.2 + (so16Elem 4 6).1 p.1.1 p.1.2 = 0
      rw [hn 3 5 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        hn 4 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, add_zero]
    · change (so16Elem 3 6).1 p.1.1 p.1.2 - (so16Elem 4 5).1 p.1.1 p.1.2 = 0
      rw [hn 3 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        hn 4 5 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, sub_self]
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      simp only [e7RawVec, Sum.inl.injEq]
      change e8InnerBilin ((1 / Real.sqrt 2) • rElemFin3 a) ((1 / Real.sqrt 2) • rElemFin3 b) = _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      change (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * e8Inner (rElemFin3 a) (rElemFin3 b)) = _
      rw [hr_gram a b]
      by_cases hab : a = b <;> simp [hab]
      linear_combination hs2
    | inr r =>
      cases r with
      | inl q =>
        rw [e8Inner_symm]; simp only [e7RawVec, reduceCtorEq, ↓reduceIte]
        change e8InnerBilin (e8BosElem q.1.1 q.1.2) ((1 / Real.sqrt 2) • rElemFin3 a) = 0
        rw [LinearMap.map_smul, smul_eq_mul]; change _ * e8Inner _ _ = 0
        rw [hr_pair q a, mul_zero]
      | inr ks =>
        rw [e8Inner_symm]; fin_cases a <;>
          simp [e7RawVec, e8Inner_spinElem_left, rElemFin3, r1Elem, r2Elem, r3Elem, e8BosElem]
  | inr l =>
    cases l with
    | inl p =>
      cases j with
      | inl b =>
        simp only [e7RawVec, reduceCtorEq, ↓reduceIte]
        change e8InnerBilin (e8BosElem p.1.1 p.1.2) ((1 / Real.sqrt 2) • rElemFin3 b) = 0
        rw [LinearMap.map_smul, smul_eq_mul]; change _ * e8Inner _ _ = 0
        rw [hr_pair p b, mul_zero]
      | inr r =>
        cases r with
        | inl q =>
          simp only [e7RawVec, Sum.inr.injEq, Sum.inl.injEq, e8Inner_bosElem_left p.2.2.2]
          change (so16Elem q.1.1 q.1.2).1 p.1.1 p.1.2 = _
          rw [so16Elem_apply]
          by_cases hpq : p = q
          · subst hpq; have hne : ¬ (p.1.1 = p.1.2 ∧ p.1.2 = p.1.1) := fun h ↦ p.2.2.2.ne h.1
            simp [hne]
          · have n1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨c1, c2⟩ ↦
              hpq (Subtype.ext (Prod.ext c1 c2))
            have n2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨c1, c2⟩ ↦
              lt_asymm p.2.2.2 (by rw [c1, c2]; exact q.2.2.2)
            simp [hpq, n1, n2]
        | inr ks =>
          simp [e7RawVec, e8Inner_bosElem_left p.2.2.2, e8SpinElem]
    | inr us =>
      cases j with
      | inl b =>
        fin_cases b <;>
          simp [e7RawVec, e8Inner_spinElem_left, rElemFin3, r1Elem, r2Elem, r3Elem, e8BosElem]
      | inr r =>
        cases r with
        | inl q =>
          rw [e8Inner_symm]
          simp [e7RawVec, e8Inner_bosElem_left q.2.2.2, e8SpinElem]
        | inr vt =>
          simp only [e7RawVec, Sum.inr.injEq, e8Inner_spinElem_left]
          by_cases huv : us = vt
          · subst huv; simp [e8SpinElem]
          · have hne : ((⟨us.1.val, by omega⟩ : Fin 8), us.2) ≠
                ((⟨vt.1.val, by omega⟩ : Fin 8), vt.2) := fun h ↦
              huv (Prod.ext (Fin.ext (congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h))
                (Prod.mk.inj h).2)
            simp [huv, e8SpinElem, Pi.single_eq_of_ne hne]

/-- Orthonormal `Module.Basis (Fin 133) ℝ e7Subalgebra`. -/
def e7Basis : Module.Basis (Fin 133) ℝ e7Subalgebra :=
  (Module.Basis.mk (linIndep_of_e8Inner_orthonormal e7RawVec e7RawVec_orthonormal) (by
    intro x _
    obtain ⟨hbos, hspin⟩ := (mem_e7Subalgebra_iff x.1).mp x.2
    have hbos_r : ∀ μ ν : Fin 16, (3 ≤ ν.val ∧ ν.val ≤ 6) →
        x.1.val.1.1 μ ν =
          x.1.val.1.1 3 4 * r1Elem.val.1.1 μ ν +
          x.1.val.1.1 3 5 * r2Elem.val.1.1 μ ν +
          x.1.val.1.1 3 6 * r3Elem.val.1.1 μ ν := fun μ ν hν ↦ by
      rw [← neg_neg (x.1.val.1.1 μ ν), ← so16_skew_entry' x.1.val.1 μ ν, hbos ν μ hν,
        so16_skew_entry' r1Elem.val.1 ν μ, so16_skew_entry' r2Elem.val.1 ν μ,
        so16_skew_entry' r3Elem.val.1 ν μ]; ring
    have hs2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2 = 1 := by
      have hp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [hp.ne']; linarith
    have hlin : ∀ (a b : E8Compact),
        e8Inner (a + b) x.1 = e8Inner a x.1 + e8Inner b x.1 ∧
        e8Inner (a - b) x.1 = e8Inner a x.1 - e8Inner b x.1 := fun a b ↦
      ⟨by change e8InnerBilin (a + b) x.1 = _; rw [map_add]; rfl,
       by change e8InnerBilin (a - b) x.1 = _; rw [map_sub]; rfl⟩
    have hr1_x : e8Inner r1Elem x.1 = 2 * x.1.val.1.1 3 4 := by
      change e8Inner (e8BosElem 3 4 - e8BosElem 5 6) x.1 = _
      rw [(hlin _ _).2, e8Inner_bosElem_left (by decide : (3 : Fin 16) < 4),
        e8Inner_bosElem_left (by decide : (5 : Fin 16) < 6), hbos 5 6 ⟨by decide, by decide⟩]
      simp [r1Elem, r2Elem, r3Elem, e8BosElem]; ring
    have hr2_x : e8Inner r2Elem x.1 = 2 * x.1.val.1.1 3 5 := by
      change e8Inner (e8BosElem 3 5 + e8BosElem 4 6) x.1 = _
      rw [(hlin _ _).1, e8Inner_bosElem_left (by decide : (3 : Fin 16) < 5),
        e8Inner_bosElem_left (by decide : (4 : Fin 16) < 6), hbos 4 6 ⟨by decide, by decide⟩]
      simp [r1Elem, r2Elem, r3Elem, e8BosElem]; ring
    have hr3_x : e8Inner r3Elem x.1 = 2 * x.1.val.1.1 3 6 := by
      change e8Inner (e8BosElem 3 6 - e8BosElem 4 5) x.1 = _
      rw [(hlin _ _).2, e8Inner_bosElem_left (by decide : (3 : Fin 16) < 6),
        e8Inner_bosElem_left (by decide : (4 : Fin 16) < 5), hbos 4 5 ⟨by decide, by decide⟩]
      simp [r1Elem, r2Elem, r3Elem, e8BosElem]; ring
    have hx_eq : x = ∑ idx : E7Idx, e8Inner (e7RawVec idx).1 x.1 • e7RawVec idx := by
      apply Subtype.ext
      have hcoe : (∑ idx : E7Idx, e8Inner (e7RawVec idx).1 x.1 • e7RawVec idx).1 =
          ∑ idx : E7Idx, e8Inner (e7RawVec idx).1 x.1 • (e7RawVec idx).1 := by
        have hs : ∀ (s : Finset E7Idx) (f : E7Idx → e7Subalgebra),
            (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        exact hs Finset.univ _
      rw [hcoe, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
      have hinl : ∀ (r : E8Compact) (c : ℝ), e8Inner r x.1 = 2 * c →
          e8Inner ((1 / Real.sqrt 2) • r) x.1 • ((1 / Real.sqrt 2) • r) = c • r := fun r c hr ↦ by
        have hin : e8Inner ((1 / Real.sqrt 2) • r) x.1 = (1 / Real.sqrt 2) * e8Inner r x.1 := by
          change e8InnerBilin ((1 / Real.sqrt 2) • r) x.1 = _
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl
        rw [hin, hr, smul_smul]; congr 1; linear_combination c * hs2
      have hinl0 : e8Inner (e7RawVec (Sum.inl 0)).1 x.1 • (e7RawVec (Sum.inl 0)).1 =
          x.1.val.1.1 3 4 • r1Elem := hinl r1Elem _ hr1_x
      have hinl1 : e8Inner (e7RawVec (Sum.inl 1)).1 x.1 • (e7RawVec (Sum.inl 1)).1 =
          x.1.val.1.1 3 5 • r2Elem := hinl r2Elem _ hr2_x
      have hinl2 : e8Inner (e7RawVec (Sum.inl 2)).1 x.1 • (e7RawVec (Sum.inl 2)).1 =
          x.1.val.1.1 3 6 • r3Elem := hinl r3Elem _ hr3_x
      rw [hinl0, hinl1, hinl2]
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext; ext i j
        have h1 : ∀ {α : Type} (s : Finset α) (f : α → E8Compact),
            (∑ p ∈ s, f p).val.1.1 i j = ∑ p ∈ s, (f p).val.1.1 i j := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        simp only [e8Compact_add_val, e8Compact_smul_val, Prod.fst_add, Prod.smul_fst,
          Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, h1]
        have hsp0 : ∑ us : Fin 4 × Fin 16,
            e8Inner (e7RawVec (Sum.inr (Sum.inr us))).1 x.1 *
              (e7RawVec (Sum.inr (Sum.inr us))).1.val.1.1 i j = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [e7RawVec, e8SpinElem]
        rw [hsp0, add_zero]
        by_cases hi36 : 3 ≤ i.val ∧ i.val ≤ 6
        · rw [hbos i j hi36]
          have hp0 : ∑ p : E7Pair,
              e8Inner (e7RawVec (Sum.inr (Sum.inl p))).1 x.1 *
                (e7RawVec (Sum.inr (Sum.inl p))).1.val.1.1 i j = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hp1 : ¬ (3 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
            have hp2 : ¬ (3 ≤ p.1.2.val ∧ p.1.2.val ≤ 6) := by rcases p.2.2.1 with h | h <;> omega
            have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨h, _⟩ ↦ hp1 (h ▸ hi36)
            have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨h, _⟩ ↦ hp2 (h ▸ hi36)
            simp [e7RawVec, e8BosElem, n1, n2]
          rw [hp0, add_zero]
        · by_cases hj36 : 3 ≤ j.val ∧ j.val ≤ 6
          · rw [hbos_r i j hj36]
            have hp0 : ∑ p : E7Pair,
                e8Inner (e7RawVec (Sum.inr (Sum.inl p))).1 x.1 *
                  (e7RawVec (Sum.inr (Sum.inl p))).1.val.1.1 i j = 0 := by
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              have hp1 : ¬ (3 ≤ p.1.1.val ∧ p.1.1.val ≤ 6) := by rcases p.2.1 with h | h <;> omega
              have hp2 : ¬ (3 ≤ p.1.2.val ∧ p.1.2.val ≤ 6) := by rcases p.2.2.1 with h | h <;> omega
              have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨_, h⟩ ↦ hp2 (h ▸ hj36)
              have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨_, h⟩ ↦ hp1 (h ▸ hj36)
              simp [e7RawVec, e8BosElem, n1, n2]
            rw [hp0, add_zero]
          · have hr0 : r1Elem.val.1.1 i j = 0 ∧ r2Elem.val.1.1 i j = 0 ∧
                r3Elem.val.1.1 i j = 0 := by
              have hn : ∀ c d : Fin 16, 3 ≤ c.val ∧ c.val ≤ 6 → 3 ≤ d.val ∧ d.val ≤ 6 →
                  (so16Elem c d).1 i j = 0 := fun c d hc hd ↦ by
                rw [so16Elem_apply]
                have n1 : ¬ (i = c ∧ j = d) := fun ⟨rfl, _⟩ ↦ hi36 hc
                have n2 : ¬ (i = d ∧ j = c) := fun ⟨rfl, _⟩ ↦ hi36 hd
                simp [n1, n2]
              refine ⟨?_, ?_, ?_⟩
              · change (so16Elem 3 4).1 i j - (so16Elem 5 6).1 i j = 0
                rw [hn 3 4 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
                  hn 5 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, sub_self]
              · change (so16Elem 3 5).1 i j + (so16Elem 4 6).1 i j = 0
                rw [hn 3 5 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
                  hn 4 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, add_zero]
              · change (so16Elem 3 6).1 i j - (so16Elem 4 5).1 i j = 0
                rw [hn 3 6 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
                  hn 4 5 ⟨by decide, by decide⟩ ⟨by decide, by decide⟩, sub_self]
            rw [hr0.1, hr0.2.1, hr0.2.2, mul_zero, mul_zero, mul_zero, add_zero, add_zero, zero_add]
            have hi_ok : i.val < 3 ∨ 7 ≤ i.val := by omega
            have hj_ok : j.val < 3 ∨ 7 ≤ j.val := by omega
            rcases lt_trichotomy i j with hij | rfl | hji
            · rw [Finset.sum_eq_single ⟨(i, j), hi_ok, hj_ok, hij⟩]
              · have hne : ¬ (i = j ∧ j = i) := fun h ↦ hij.ne h.1
                simp only [e7RawVec]
                rw [e8Inner_bosElem_left hij]
                simp [e8BosElem, hne]
              · intro p _ hp
                have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨c1, c2⟩ ↦
                  hp (Subtype.ext (Prod.ext c1.symm c2.symm))
                have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨c1, c2⟩ ↦
                  lt_asymm hij (by rw [c1, c2]; exact p.2.2.2)
                simp [e7RawVec, e8BosElem, n1, n2]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [so16_diag_zero' x.1.val.1 i]
              exact (Finset.sum_eq_zero fun p _ ↦ by
                have hne : p.1.1 ≠ p.1.2 := p.2.2.2.ne
                by_cases hc : i = p.1.1 <;> simp [e7RawVec, e8BosElem, hc, hne]).symm
            · rw [Finset.sum_eq_single ⟨(j, i), hj_ok, hi_ok, hji⟩]
              · have hne : ¬ (i = j ∧ j = i) := fun h ↦ hji.ne h.2
                simp only [e7RawVec]
                rw [e8Inner_bosElem_left hji]
                simp [e8BosElem, hne, so16_skew_entry' x.1.val.1 j i]
              · intro p _ hp
                have n1 : ¬ (i = p.1.1 ∧ j = p.1.2) := fun ⟨c1, c2⟩ ↦
                  lt_asymm hji (by rw [c1, c2]; exact p.2.2.2)
                have n2 : ¬ (i = p.1.2 ∧ j = p.1.1) := fun ⟨c1, c2⟩ ↦
                  hp (Subtype.ext (Prod.ext c2.symm c1.symm))
                simp [e7RawVec, e8BosElem, n1, n2]
              · intro h; exact absurd (Finset.mem_univ _) h
      · ext ⟨u, s⟩
        have h1 : ∀ {α : Type} (st : Finset α) (f : α → E8Compact),
            (∑ p ∈ st, f p).val.2 (u, s) = ∑ p ∈ st, (f p).val.2 (u, s) := fun st f ↦ by
          classical
          induction st using Finset.induction_on with
          | empty => rfl
          | insert a st ha ih => simp [Finset.sum_insert ha, ih]
        simp only [e8Compact_add_val, e8Compact_smul_val, Prod.snd_add, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, h1]
        have hr_s : r1Elem.val.2 (u, s) = 0 ∧ r2Elem.val.2 (u, s) = 0 ∧
            r3Elem.val.2 (u, s) = 0 := by simp [r1Elem, r2Elem, r3Elem, e8BosElem]
        have hb0 : ∑ p : E7Pair,
            e8Inner (e7RawVec (Sum.inr (Sum.inl p))).1 x.1 •
              (e7RawVec (Sum.inr (Sum.inl p))).1.val.2 (u, s) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp [e7RawVec, e8BosElem]
        rw [hr_s.1, hr_s.2.1, hr_s.2.2, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
          zero_add, hb0, zero_add]
        by_cases hu4 : u.val < 4
        · rw [Finset.sum_eq_single (⟨u.val, hu4⟩, s)]
          · simp only [e7RawVec]
            rw [e8Inner_spinElem_left]
            simp [e8SpinElem]
          · intro vt _ hvt
            have hne : (u, s) ≠ ((⟨vt.1.val, by omega⟩ : Fin 8), vt.2) := fun h ↦
              hvt (Prod.ext (Fin.ext (congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h).symm)
                (Prod.mk.inj h).2.symm)
            simp [e7RawVec, e8SpinElem, Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hspin u s (by omega)]
          refine (Finset.sum_eq_zero fun vt _ ↦ ?_).symm
          have hne : (u, s) ≠ ((⟨vt.1.val, by omega⟩ : Fin 8), vt.2) := fun h ↦ by
            have := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h; dsimp at this; omega
          simp [e7RawVec, e8SpinElem, Pi.single_eq_of_ne hne]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  )).reindex (Fintype.equivOfCardEq (by decide +kernel : Fintype.card E7Idx = 133))

private lemma e7Basis_ad_skew (x : e7Subalgebra) :
    (genAdMatR e7Basis x)ᵀ = -genAdMatR e7Basis x := by
  apply subalg_ad_skew_of_orthonormal e7Basis
  intro i j
  simp only [e7Basis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  rw [e7RawVec_orthonormal]
  simp

-- Shared `{7, 8, 9, 10, 11}` ideal simplicity engine on `F_4, E_6, E_7`:
private lemma ad4_add_ad2_J78 (x : E8Compact) :
    ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, x⁆⁆ + x⁆⁆ =
      ⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩ := by
  let ad78 : E8Compact →ₗ[ℝ] E8Compact := LieAlgebra.ad ℝ E8Compact (e8BosElem 7 8)
  let P : E8Compact →ₗ[ℝ] E8Compact :=
    ad78.comp (ad78.comp ((ad78.comp ad78) + LinearMap.id))
  change P x = ⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩
  have hsplit : x = ⟨(x.val.1, 0)⟩ + ⟨(0, x.val.2)⟩ := by
    apply E8Compact.ext; apply Prod.ext <;> simp
  have hP_so16 : P ⟨(x.val.1, 0)⟩ = 0 := by
    have helem : ∀ a b : Fin 16, P (e8BosElem a b) = 0 := fun a b ↦ by
      change ⁅e8BosElem 7 8, ⁅e8BosElem 7 8,
        ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, e8BosElem a b⁆⁆ + e8BosElem a b⁆⁆ = 0
      by_cases ha7 : a = 7
      · subst ha7
        by_cases hb7 : b = 7
        · subst hb7; simp [e8BosElem_diag]
        · by_cases hb8 : b = 8
          · subst hb8; simp [lie_self]
          · have h1 : ⁅e8BosElem 7 8, e8BosElem 7 b⁆ = -e8BosElem 8 b := by
              rw [bracket_e8BosElem]
              simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((8 : Fin 16) = 7) by decide]
            have h2 : ⁅e8BosElem 7 8, e8BosElem 8 b⁆ = e8BosElem 7 b := by
              rw [bracket_e8BosElem]
              simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((7 : Fin 16) = 8) by decide]
            rw [h1, lie_neg, h2, neg_add_cancel, lie_zero, lie_zero]
      · by_cases ha8 : a = 8
        · subst ha8
          by_cases hb7 : b = 7
          · subst hb7
            rw [e8BosElem_swap 7 8, lie_neg, lie_self, neg_zero, lie_zero, zero_add, lie_neg,
              lie_self, neg_zero, lie_zero]
          · by_cases hb8 : b = 8
            · subst hb8; simp [e8BosElem_diag]
            · have h1 : ⁅e8BosElem 7 8, e8BosElem 8 b⁆ = e8BosElem 7 b := by
                rw [bracket_e8BosElem]
                simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((7 : Fin 16) = 8) by decide]
              have h2 : ⁅e8BosElem 7 8, e8BosElem 7 b⁆ = -e8BosElem 8 b := by
                rw [bracket_e8BosElem]
                simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((8 : Fin 16) = 7) by decide]
              rw [h1, h2, neg_add_cancel, lie_zero, lie_zero]
        · by_cases hb7 : b = 7
          · subst hb7
            have h1 : ⁅e8BosElem 7 8, e8BosElem 7 a⁆ = -e8BosElem 8 a := by
              rw [bracket_e8BosElem]
              simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((8 : Fin 16) = 7) by decide]
            have h2 : ⁅e8BosElem 7 8, e8BosElem 8 a⁆ = e8BosElem 7 a := by
              rw [bracket_e8BosElem]
              simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((7 : Fin 16) = 8) by decide]
            rw [e8BosElem_swap 7 a, lie_neg, h1, neg_neg, h2, add_neg_cancel, lie_zero, lie_zero]
          · by_cases hb8 : b = 8
            · subst hb8
              have h1 : ⁅e8BosElem 7 8, e8BosElem 8 a⁆ = e8BosElem 7 a := by
                rw [bracket_e8BosElem]
                simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((7 : Fin 16) = 8) by decide]
              have h2 : ⁅e8BosElem 7 8, e8BosElem 7 a⁆ = -e8BosElem 8 a := by
                rw [bracket_e8BosElem]
                simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((8 : Fin 16) = 7) by decide]
              rw [e8BosElem_swap 8 a, lie_neg, h1, lie_neg, h2, neg_neg, add_neg_cancel, lie_zero,
                lie_zero]
            · have h0 : ⁅e8BosElem 7 8, e8BosElem a b⁆ = 0 := by
                rw [bracket_e8BosElem]; simp [Ne.symm ha7, Ne.symm ha8, Ne.symm hb7, Ne.symm hb8]
              rw [h0, lie_zero, zero_add, h0, lie_zero]
    rw [e8Compact_so16_half_sum x.val.1]
    simp [map_smul, map_sum, helem]
  have hP_spin : P ⟨(0, x.val.2)⟩ = ⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩ := by
    have had1 : ∀ u : (Fin 8 × Fin 16) → ℝ,
        ad78 ⟨(0, u)⟩ = ⟨(0, (e8SpinorGen 7 8).mulVec u)⟩ := fun u ↦ by
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext
        have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) u).1 = 0 := by
          change (e8SpinorBilinLin 0 u).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
        change ((so16Elem 7 8).1 * 0 - 0 * (so16Elem 7 8).1) + (-1 : ℝ) • (e8SpinorBilin 0 u).1 = 0
        rw [hb0]; simp
      · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
          change e8SpinorActLin 0 0 = 0; rw [map_zero]
        change e8SpinorAct (so16Elem 7 8).1 u - e8SpinorAct 0 0 = _
        rw [ha0, sub_zero, e8SpinorAct_so16Elem]
    have had2 : ∀ u : (Fin 8 × Fin 16) → ℝ,
        ad78 (ad78 ⟨(0, u)⟩) = ⟨(0, (-1 / 4 : ℝ) • u)⟩ := fun u ↦ by
      rw [had1, had1, Matrix.mulVec_mulVec,
        (e8_128_clifford_so16_comm_and_killing60 (by decide : (7 : Fin 16) ≠ 8)).2.2.2.2.2.1,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      norm_num
    change ad78 (ad78 (ad78 (ad78 ⟨(0, x.val.2)⟩) + ⟨(0, x.val.2)⟩)) = _
    rw [had2 x.val.2]
    have hsum : (⟨(0, (-1 / 4 : ℝ) • x.val.2)⟩ : E8Compact) + ⟨(0, x.val.2)⟩ =
        ⟨(0, (3 / 4 : ℝ) • x.val.2)⟩ := by
      apply E8Compact.ext; apply Prod.ext
      · simp
      · ext k; change (-1 / 4 : ℝ) * x.val.2 k + x.val.2 k = (3 / 4 : ℝ) * x.val.2 k; ring
    rw [hsum, had2 ((3 / 4 : ℝ) • x.val.2)]
    apply E8Compact.ext; apply Prod.ext; · rfl
    ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
  conv_lhs => rw [hsplit]
  rw [map_add, hP_so16, zero_add, hP_spin]

private lemma so16_proj_10_11 (M : so16Submodule) :
    ⁅e8BosElem 9 11, ⁅e8BosElem 8 10, ⁅e8BosElem 7 9,
      ⟨(M, 0)⟩ + ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, ⟨(M, 0)⟩⁆⁆⁆⁆⁆ =
      (M.1 7 8) • e8BosElem 10 11 := by
  let ad (i j : Fin 16) : E8Compact →ₗ[ℝ] E8Compact := LieAlgebra.ad ℝ E8Compact (e8BosElem i j)
  let Q : E8Compact →ₗ[ℝ] E8Compact :=
    (ad 9 11).comp ((ad 8 10).comp ((ad 7 9).comp (LinearMap.id + (ad 7 8).comp (ad 7 8))))
  change Q ⟨(M, 0)⟩ = (M.1 7 8) • e8BosElem 10 11
  have chain78 : ⁅e8BosElem 9 11, ⁅e8BosElem 8 10, ⁅e8BosElem 7 9, e8BosElem 7 8⁆⁆⁆ =
      e8BosElem 10 11 := by
    have s1 : ⁅e8BosElem 7 9, e8BosElem 7 8⁆ = e8BosElem 8 9 := by
      rw [bracket_e8BosElem]
      simp only [show ¬ ((9 : Fin 16) = 7) by decide,
        show ¬ ((9 : Fin 16) = 8) by decide, show ¬ ((7 : Fin 16) = 8) by decide,
        ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
      rw [e8BosElem_swap 8 9, neg_neg]
    have s2 : ⁅e8BosElem 8 10, e8BosElem 8 9⁆ = e8BosElem 9 10 := by
      rw [bracket_e8BosElem]
      simp only [show ¬ ((10 : Fin 16) = 8) by decide,
        show ¬ ((10 : Fin 16) = 9) by decide, show ¬ ((8 : Fin 16) = 9) by decide,
        ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
      rw [e8BosElem_swap 9 10, neg_neg]
    have s3 : ⁅e8BosElem 9 11, e8BosElem 9 10⁆ = e8BosElem 10 11 := by
      rw [bracket_e8BosElem]
      simp only [show ¬ ((11 : Fin 16) = 9) by decide,
        show ¬ ((11 : Fin 16) = 10) by decide, show ¬ ((9 : Fin 16) = 10) by decide,
        ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
      rw [e8BosElem_swap 10 11, neg_neg]
    rw [s1, s2, s3]
  have helem : ∀ a b : Fin 16, Q (e8BosElem a b) =
      (if a = 7 ∧ b = 8 then (1 : ℝ) else 0) • e8BosElem 10 11 -
      (if a = 8 ∧ b = 7 then (1 : ℝ) else 0) • e8BosElem 10 11 := fun a b ↦ by
    change ⁅e8BosElem 9 11, ⁅e8BosElem 8 10, ⁅e8BosElem 7 9,
      e8BosElem a b + ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, e8BosElem a b⁆⁆⁆⁆⁆ = _
    by_cases ha78 : a = 7 ∨ a = 8
    · by_cases hb78 : b = 7 ∨ b = 8
      · rcases ha78 with rfl | rfl <;> rcases hb78 with rfl | rfl
        · simp [e8BosElem_diag]
        · simp [lie_self, chain78]
        · simp only [show ¬ ((8 : Fin 16) = 7 ∧ (7 : Fin 16) = 8) by decide, and_self,
            ↓reduceIte, zero_smul, one_smul, zero_sub]
          rw [e8BosElem_swap 7 8, lie_neg, lie_self, neg_zero, lie_zero, add_zero,
            lie_neg, lie_neg, lie_neg, chain78]
        · simp [e8BosElem_diag]
      · push Not at hb78; rcases hb78 with ⟨hb7, hb8⟩
        have hf1 : ¬ (a = 7 ∧ b = 8) := fun h ↦ hb8 h.2
        have hf2 : ¬ (a = 8 ∧ b = 7) := fun h ↦ hb7 h.2
        simp only [hf1, hf2, ↓reduceIte, zero_smul, sub_zero]
        rcases ha78 with rfl | rfl
        · have h1 : ⁅e8BosElem 7 8, e8BosElem 7 b⁆ = -e8BosElem 8 b := by
            rw [bracket_e8BosElem]
            simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((8 : Fin 16) = 7) by decide]
          have h2 : ⁅e8BosElem 7 8, e8BosElem 8 b⁆ = e8BosElem 7 b := by
            rw [bracket_e8BosElem]
            simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((7 : Fin 16) = 8) by decide]
          rw [h1, lie_neg, h2, add_neg_cancel, lie_zero, lie_zero, lie_zero]
        · have h1 : ⁅e8BosElem 7 8, e8BosElem 8 b⁆ = e8BosElem 7 b := by
            rw [bracket_e8BosElem]
            simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((7 : Fin 16) = 8) by decide]
          have h2 : ⁅e8BosElem 7 8, e8BosElem 7 b⁆ = -e8BosElem 8 b := by
            rw [bracket_e8BosElem]
            simp [Ne.symm hb7, Ne.symm hb8, show ¬ ((8 : Fin 16) = 7) by decide]
          rw [h1, h2, add_neg_cancel, lie_zero, lie_zero, lie_zero]
    · push Not at ha78; rcases ha78 with ⟨ha7, ha8⟩
      have hf1 : ¬ (a = 7 ∧ b = 8) := fun h ↦ ha7 h.1
      have hf2 : ¬ (a = 8 ∧ b = 7) := fun h ↦ ha8 h.1
      simp only [hf1, hf2, ↓reduceIte, zero_smul, sub_zero]
      by_cases hb78 : b = 7 ∨ b = 8
      · rcases hb78 with rfl | rfl
        · have h1 : ⁅e8BosElem 7 8, e8BosElem 7 a⁆ = -e8BosElem 8 a := by
            rw [bracket_e8BosElem]
            simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((8 : Fin 16) = 7) by decide]
          have h2 : ⁅e8BosElem 7 8, e8BosElem 8 a⁆ = e8BosElem 7 a := by
            rw [bracket_e8BosElem]
            simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((7 : Fin 16) = 8) by decide]
          rw [e8BosElem_swap 7 a, lie_neg, h1, neg_neg, h2, neg_add_cancel, lie_zero, lie_zero,
            lie_zero]
        · have h1 : ⁅e8BosElem 7 8, e8BosElem 8 a⁆ = e8BosElem 7 a := by
            rw [bracket_e8BosElem]
            simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((7 : Fin 16) = 8) by decide]
          have h2 : ⁅e8BosElem 7 8, e8BosElem 7 a⁆ = -e8BosElem 8 a := by
            rw [bracket_e8BosElem]
            simp [Ne.symm ha7, Ne.symm ha8, show ¬ ((8 : Fin 16) = 7) by decide]
          rw [e8BosElem_swap 8 a, lie_neg, h1, lie_neg, h2, neg_neg, neg_add_cancel, lie_zero,
            lie_zero, lie_zero]
      · push Not at hb78; rcases hb78 with ⟨hb7, hb8⟩
        have h78_z : ⁅e8BosElem 7 8, e8BosElem a b⁆ = 0 := by
          rw [bracket_e8BosElem]; simp [Ne.symm ha7, Ne.symm ha8, Ne.symm hb7, Ne.symm hb8]
        rw [h78_z, lie_zero, add_zero]
        by_cases ha9 : a = 9
        · subst ha9
          by_cases hb9 : b = 9
          · subst hb9; simp [e8BosElem_diag]
          · have h79 : ⁅e8BosElem 7 9, e8BosElem 9 b⁆ = e8BosElem 7 b := by
              rw [bracket_e8BosElem]
              simp [Ne.symm hb7, Ne.symm hb9, show ¬ ((7 : Fin 16) = 9) by decide]
            rw [h79]
            by_cases hb10 : b = 10
            · subst hb10
              have h810 : ⁅e8BosElem 8 10, e8BosElem 7 10⁆ = -e8BosElem 8 7 := by
                rw [bracket_e8BosElem]
                simp [show ¬ ((10 : Fin 16) = 7) by decide, show ¬ ((8 : Fin 16) = 7) by decide,
                  show ¬ ((8 : Fin 16) = 10) by decide]
              have h911 : ⁅e8BosElem 9 11, e8BosElem 8 7⁆ = 0 := by
                rw [bracket_e8BosElem]; simp
              rw [h810, lie_neg, h911, neg_zero]
            · have h810 : ⁅e8BosElem 8 10, e8BosElem 7 b⁆ = 0 := by
                rw [bracket_e8BosElem]; simp [Ne.symm hb8, Ne.symm hb10]
              rw [h810, lie_zero]
        · by_cases hb9 : b = 9
          · subst hb9
            have h79 : ⁅e8BosElem 7 9, e8BosElem a 9⁆ = -e8BosElem 7 a := by
              rw [bracket_e8BosElem]; simp [Ne.symm ha9, Ne.symm ha7]
            rw [h79, lie_neg, lie_neg]
            by_cases ha10 : a = 10
            · subst ha10
              have h810 : ⁅e8BosElem 8 10, e8BosElem 7 10⁆ = -e8BosElem 8 7 := by
                rw [bracket_e8BosElem]
                simp [show ¬ ((10 : Fin 16) = 7) by decide, show ¬ ((8 : Fin 16) = 7) by decide,
                  show ¬ ((8 : Fin 16) = 10) by decide]
              have h911 : ⁅e8BosElem 9 11, e8BosElem 8 7⁆ = 0 := by
                rw [bracket_e8BosElem]; simp
              rw [h810, lie_neg, h911, neg_zero, neg_zero]
            · have h810 : ⁅e8BosElem 8 10, e8BosElem 7 a⁆ = 0 := by
                rw [bracket_e8BosElem]; simp [Ne.symm ha8, Ne.symm ha10]
              rw [h810, lie_zero, neg_zero]
          · have h79 : ⁅e8BosElem 7 9, e8BosElem a b⁆ = 0 := by
              rw [bracket_e8BosElem]; simp [Ne.symm ha7, Ne.symm ha9, Ne.symm hb7, Ne.symm hb9]
            rw [h79, lie_zero, lie_zero]
  rw [e8Compact_so16_half_sum M]
  simp only [map_smul, map_sum, helem, smul_sub, Finset.sum_sub_distrib, smul_smul]
  have p1 : (∑ a : Fin 16, ∑ b : Fin 16,
      (M.1 a b * if a = 7 ∧ b = 8 then (1 : ℝ) else 0) • e8BosElem 10 11) =
      (M.1 7 8) • e8BosElem 10 11 := by
    rw [Finset.sum_eq_single 7]
    · rw [Finset.sum_eq_single 8]; · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have p2 : (∑ a : Fin 16, ∑ b : Fin 16,
      (M.1 a b * if a = 8 ∧ b = 7 then (1 : ℝ) else 0) • e8BosElem 10 11) =
      -(M.1 7 8) • e8BosElem 10 11 := by
    rw [Finset.sum_eq_single 8]
    · rw [Finset.sum_eq_single 7]; · simp [so16_skew_entry' M 7 8]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [p1, p2]; module

-- Exact spinor bilinear brackets `[e_(0,0), e_(u,0)]` (`u = 1, 2, 3`) and faithfulness: the table
-- of the entries of `octPairInt` that the three brackets and the faithfulness of `e7` read.
-- An earlier private lemma, `octPair_spinor_certs`, stated the last row with the opposite signs
-- (`octPairInt 1 2 3 2 = 2`, `octPairInt 3 4 3 2 = -2`, `octPairInt 5 6 3 2 = 2`); the kernel
-- reports that proposition false, nothing used it any more, and it was deleted on 2026-11-22.
-- The row as `octPairInt` computes it is `-2`, `2`, `-2`.
private lemma octPair_spinor_entries :
    (∀ a b : Fin 7, octPairInt a b 0 1 =
      (if a = 1 ∧ b = 2 then 2 else if a = 2 ∧ b = 1 then -2 else 0) +
      (if a = 3 ∧ b = 4 then 2 else if a = 4 ∧ b = 3 then -2 else 0) +
      (if a = 5 ∧ b = 6 then -2 else if a = 6 ∧ b = 5 then 2 else 0)) ∧
    (∀ a b : Fin 7, octPairInt a b 0 2 =
      (if a = 0 ∧ b = 2 then -2 else if a = 2 ∧ b = 0 then 2 else 0) +
      (if a = 3 ∧ b = 5 then 2 else if a = 5 ∧ b = 3 then -2 else 0) +
      (if a = 4 ∧ b = 6 then 2 else if a = 6 ∧ b = 4 then -2 else 0)) ∧
    (∀ a b : Fin 7, octPairInt a b 0 3 =
      (if a = 0 ∧ b = 1 then 2 else if a = 1 ∧ b = 0 then -2 else 0) +
      (if a = 3 ∧ b = 6 then 2 else if a = 6 ∧ b = 3 then -2 else 0) +
      (if a = 4 ∧ b = 5 then -2 else if a = 5 ∧ b = 4 then 2 else 0)) ∧
    octPairInt 1 2 1 0 = -2 ∧ octPairInt 3 4 1 0 = -2 ∧ octPairInt 5 6 1 0 = 2 ∧
    octPairInt 0 2 2 0 = 2 ∧ octPairInt 3 5 2 0 = -2 ∧ octPairInt 4 6 2 0 = -2 ∧
    octPairInt 0 1 3 0 = -2 ∧ octPairInt 3 6 3 0 = -2 ∧ octPairInt 4 5 3 0 = 2 ∧
    octPairInt 0 2 3 1 = -2 ∧ octPairInt 3 5 3 1 = -2 ∧ octPairInt 4 6 3 1 = -2 ∧
    octPairInt 0 1 2 1 = -2 ∧ octPairInt 3 6 2 1 = 2 ∧ octPairInt 4 5 2 1 = -2 ∧
    octPairInt 1 2 3 2 = -2 ∧ octPairInt 3 4 3 2 = 2 ∧ octPairInt 5 6 3 2 = -2 := by
  decide +kernel

private lemma spin00_act_zero (k : Fin 8 × Fin 16) :
    e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (Pi.single k 1) = 0 := by
  change e8SpinorActLin 0 _ = 0; rw [map_zero, LinearMap.zero_apply]

private lemma spin00_bilin_entry (u : Fin 8) (a b : Fin 16) :
    (e8SpinorBilin (Pi.single ((0 : Fin 8), (0 : Fin 16)) (1 : ℝ))
      (Pi.single (u, (0 : Fin 16)) (1 : ℝ))).1 a b =
      e8SpinorGen a b (0, 0) (u, 0) := by
  simp [e8SpinorBilin, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, ite_mul,
    Finset.sum_ite_eq']

private lemma spin00_eval_gen (u : Fin 8) (hu : u = 1 ∨ u = 2 ∨ u = 3) (a b : Fin 16) :
    -e8SpinorGen a b (0, 0) (u, 0) =
      if ha : a.val < 7 then
        if hb : b.val < 7 then -(1 / 4 : ℝ) * (octPairInt ⟨a.val, ha⟩ ⟨b.val, hb⟩ 0 u : ℝ)
        else (if u.val = a.val + 1 ∧ b = 15 then (1 / 2 : ℝ) else 0)
      else
        if _hb : b.val < 7 then
          (if u.val = b.val + 1 ∧ a = 15 then -(1 / 2 : ℝ) else 0)
        else 0 := by
  have hu0 : (0 : Fin 8) ≠ u := by rcases hu with rfl | rfl | rfl <;> decide
  by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
  · simp only [ha, hb, ↓reduceDIte, e8SpinorGen_lt7_lt7 ha hb 0 u 0 0, ↓reduceIte, mul_one]; ring
  · have hb7 : 7 ≤ b.val := by omega
    simp only [ha, hb, ↓reduceDIte, e8SpinorGen_lt7_ge7 ha hb7 0 u 0 0]
    have hoct : octLeftInt ⟨a.val, ha⟩ 0 u = -octLeftInt ⟨a.val, ha⟩ u 0 :=
      octLeft_and_maj9_int_certs.1 ⟨a.val, ha⟩ u 0
    rw [hoct, octLeft_and_maj9_int_certs.2.1 ⟨a.val, ha⟩ u,
        octLeft_and_maj9_int_certs.2.2.2.2.2.2 ⟨b.val - 7, by omega⟩]
    have hb15 : (b.val - 7 = 8) ↔ b = 15 := by simp [Fin.ext_iff]; omega
    simp only [hb15]
    by_cases h1 : u.val = a.val + 1 <;> by_cases h2 : b = 15 <;> simp [h1, h2]
  · have ha7 : 7 ≤ a.val := by omega
    have hsw : e8SpinorGen a b = -e8SpinorGen b a := by
      unfold e8SpinorGen; ext r s; simp; ring
    rw [hsw, Matrix.neg_apply, neg_neg, e8SpinorGen_lt7_ge7 hb ha7 0 u 0 0]
    simp only [ha, hb, ↓reduceDIte]
    have hoct : octLeftInt ⟨b.val, hb⟩ 0 u = -octLeftInt ⟨b.val, hb⟩ u 0 :=
      octLeft_and_maj9_int_certs.1 ⟨b.val, hb⟩ u 0
    rw [hoct, octLeft_and_maj9_int_certs.2.1 ⟨b.val, hb⟩ u,
        octLeft_and_maj9_int_certs.2.2.2.2.2.2 ⟨a.val - 7, by omega⟩]
    have ha15 : (a.val - 7 = 8) ↔ a = 15 := by simp [Fin.ext_iff]; omega
    simp only [ha15]
    by_cases h1 : u.val = b.val + 1 <;> by_cases h2 : a = 15 <;> simp [h1, h2]
  · have ha7 : 7 ≤ a.val := by omega
    have hb7 : 7 ≤ b.val := by omega
    simp only [ha, hb, ↓reduceDIte, e8SpinorGen_ge7_ge7 ha7 hb7 0 u 0 0, hu0, ↓reduceIte,
      neg_zero]

-- `octPairInt a b 0 u` on the block `a, b < 7`, against twice the bosonic entries of the
-- three brackets below (kernel-checked):
private lemma spin00_lt7_cert :
    (∀ a b : Fin 16, (if ha : a.val < 7 then if hb : b.val < 7 then
      octPairInt ⟨a.val, ha⟩ ⟨b.val, hb⟩ 0 1 + 2 *
        (((if a = 0 ∧ b = 15 then 1 else 0) - (if a = 15 ∧ b = 0 then 1 else 0)) -
          (((if a = 1 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 1 then 1 else 0)) +
            ((if a = 3 ∧ b = 4 then 1 else 0) - (if a = 4 ∧ b = 3 then 1 else 0)) -
            ((if a = 5 ∧ b = 6 then 1 else 0) - (if a = 6 ∧ b = 5 then 1 else 0))))
      else 0 else 0 : ℤ) = 0) ∧
    (∀ a b : Fin 16, (if ha : a.val < 7 then if hb : b.val < 7 then
      octPairInt ⟨a.val, ha⟩ ⟨b.val, hb⟩ 0 2 + 2 *
        ((((if a = 0 ∧ b = 2 then 1 else 0) - (if a = 2 ∧ b = 0 then 1 else 0)) +
            ((if a = 1 ∧ b = 15 then 1 else 0) - (if a = 15 ∧ b = 1 then 1 else 0))) -
          (((if a = 3 ∧ b = 5 then 1 else 0) - (if a = 5 ∧ b = 3 then 1 else 0)) +
            ((if a = 4 ∧ b = 6 then 1 else 0) - (if a = 6 ∧ b = 4 then 1 else 0))))
      else 0 else 0 : ℤ) = 0) ∧
    (∀ a b : Fin 16, (if ha : a.val < 7 then if hb : b.val < 7 then
      octPairInt ⟨a.val, ha⟩ ⟨b.val, hb⟩ 0 3 + 2 *
        ((-((if a = 0 ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = 0 then 1 else 0)) +
            ((if a = 2 ∧ b = 15 then 1 else 0) - (if a = 15 ∧ b = 2 then 1 else 0))) -
          (((if a = 3 ∧ b = 6 then 1 else 0) - (if a = 6 ∧ b = 3 then 1 else 0)) -
            ((if a = 4 ∧ b = 5 then 1 else 0) - (if a = 5 ∧ b = 4 then 1 else 0))))
      else 0 else 0 : ℤ) = 0) := by
  decide +kernel

private lemma bracket_spinElem_00_10 :
    ⁅e8SpinElem (0, 0), e8SpinElem (1, 0)⁆ = (1 / 2 : ℝ) • (e8BosElem 0 15 - j6Elem) := by
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext; ext a b
    change ((((0 : Matrix (Fin 16) (Fin 16) ℝ) * 0 - 0 * 0) +
      (-1 : ℝ) • (e8SpinorBilin (Pi.single (0, 0) 1) (Pi.single (1, 0) 1)).1 :
        Matrix (Fin 16) (Fin 16) ℝ)) a b = _
    simp only [zero_mul, sub_self, zero_add, neg_one_smul, Matrix.neg_apply,
      spin00_bilin_entry 1 a b, spin00_eval_gen 1 (Or.inl rfl) a b]
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
    · have hX := spin00_lt7_cert.1 a b
      simp only [ha, hb, ↓reduceDIte] at hX
      have hXr := congrArg (Int.cast : ℤ → ℝ) hX
      push_cast at hXr
      simp only [ha, hb, ↓reduceDIte, j6Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul]
      linear_combination (-1 / 4 : ℝ) * hXr
    · simp only [ha, hb, ↓reduceDIte, j6Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hnb : ∀ k : ℕ, k < 7 → b.val ≠ k := fun k hk ↦ by omega
      by_cases ha0' : a.val = 0 <;> by_cases hb15 : b.val = 15 <;>
        simp [ha0', hb15, hnb 0 (by omega), hnb 1 (by omega), hnb 2 (by omega),
          hnb 3 (by omega), hnb 4 (by omega), hnb 5 (by omega), hnb 6 (by omega)]
    · simp only [ha, hb, ↓reduceDIte, j6Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hna : ∀ k : ℕ, k < 7 → a.val ≠ k := fun k hk ↦ by omega
      by_cases hb0' : b.val = 0 <;> by_cases ha15 : a.val = 15 <;>
        simp [hb0', ha15, hna 0 (by omega), hna 1 (by omega), hna 2 (by omega),
          hna 3 (by omega), hna 4 (by omega), hna 5 (by omega), hna 6 (by omega)]
    · simp only [ha, hb, ↓reduceDIte, j6Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hna : ∀ k : ℕ, k < 7 → a.val ≠ k := fun k hk ↦ by omega
      have hnb : ∀ k : ℕ, k < 7 → b.val ≠ k := fun k hk ↦ by omega
      simp [hna 0 (by omega), hnb 0 (by omega), hna 1 (by omega), hna 2 (by omega),
        hna 3 (by omega), hna 4 (by omega), hna 5 (by omega), hna 6 (by omega)]
  · change e8SpinorAct 0 (Pi.single ((1 : Fin 8), (0 : Fin 16)) (1 : ℝ)) -
      e8SpinorAct 0 (Pi.single ((0 : Fin 8), (0 : Fin 16)) (1 : ℝ)) = _
    rw [spin00_act_zero, spin00_act_zero, sub_self]
    simp [j6Elem, e8BosElem]

private lemma bracket_spinElem_00_20 :
    ⁅e8SpinElem (0, 0), e8SpinElem (2, 0)⁆ =
      (1 / 2 : ℝ) • (e8BosElem 0 2 + e8BosElem 1 15 - r2Elem) := by
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext; ext a b
    change ((((0 : Matrix (Fin 16) (Fin 16) ℝ) * 0 - 0 * 0) +
      (-1 : ℝ) • (e8SpinorBilin (Pi.single (0, 0) 1) (Pi.single (2, 0) 1)).1 :
        Matrix (Fin 16) (Fin 16) ℝ)) a b = _
    simp only [zero_mul, sub_self, zero_add, neg_one_smul, Matrix.neg_apply,
      spin00_bilin_entry 2 a b, spin00_eval_gen 2 (Or.inr (Or.inl rfl)) a b]
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
    · have hX := spin00_lt7_cert.2.1 a b
      simp only [ha, hb, ↓reduceDIte] at hX
      have hXr := congrArg (Int.cast : ℤ → ℝ) hX
      push_cast at hXr
      simp only [ha, hb, ↓reduceDIte, r2Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul]
      linear_combination (-1 / 4 : ℝ) * hXr
    · simp only [ha, hb, ↓reduceDIte, r2Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hnb : ∀ k : ℕ, k < 7 → b.val ≠ k := fun k hk ↦ by omega
      by_cases ha1 : a.val = 1 <;> by_cases hb15 : b.val = 15 <;>
        simp [ha1, hb15, hnb 0 (by omega), hnb 1 (by omega), hnb 2 (by omega),
          hnb 3 (by omega), hnb 4 (by omega), hnb 5 (by omega), hnb 6 (by omega)]
    · simp only [ha, hb, ↓reduceDIte, r2Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hna : ∀ k : ℕ, k < 7 → a.val ≠ k := fun k hk ↦ by omega
      by_cases hb1 : b.val = 1 <;> by_cases ha15 : a.val = 15 <;>
        simp [hb1, ha15, hna 0 (by omega), hna 1 (by omega), hna 2 (by omega),
          hna 3 (by omega), hna 4 (by omega), hna 5 (by omega), hna 6 (by omega)]
    · simp only [ha, hb, ↓reduceDIte, r2Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hna : ∀ k : ℕ, k < 7 → a.val ≠ k := fun k hk ↦ by omega
      have hnb : ∀ k : ℕ, k < 7 → b.val ≠ k := fun k hk ↦ by omega
      simp [hna 1 (by omega), hnb 1 (by omega), hna 0 (by omega), hna 2 (by omega),
        hna 3 (by omega), hna 4 (by omega), hna 5 (by omega), hna 6 (by omega)]
  · change e8SpinorAct 0 (Pi.single ((2 : Fin 8), (0 : Fin 16)) (1 : ℝ)) -
      e8SpinorAct 0 (Pi.single ((0 : Fin 8), (0 : Fin 16)) (1 : ℝ)) = _
    rw [spin00_act_zero, spin00_act_zero, sub_self]
    simp [r2Elem, e8BosElem]

private lemma bracket_spinElem_00_30 :
    ⁅e8SpinElem (0, 0), e8SpinElem (3, 0)⁆ =
      (1 / 2 : ℝ) • (-e8BosElem 0 1 + e8BosElem 2 15 - r3Elem) := by
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext; ext a b
    change ((((0 : Matrix (Fin 16) (Fin 16) ℝ) * 0 - 0 * 0) +
      (-1 : ℝ) • (e8SpinorBilin (Pi.single (0, 0) 1) (Pi.single (3, 0) 1)).1 :
        Matrix (Fin 16) (Fin 16) ℝ)) a b = _
    simp only [zero_mul, sub_self, zero_add, neg_one_smul, Matrix.neg_apply,
      spin00_bilin_entry 3 a b, spin00_eval_gen 3 (Or.inr (Or.inr rfl)) a b]
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
    · have hX := spin00_lt7_cert.2.2 a b
      simp only [ha, hb, ↓reduceDIte] at hX
      have hXr := congrArg (Int.cast : ℤ → ℝ) hX
      push_cast at hXr
      simp only [ha, hb, ↓reduceDIte, r3Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, e8Compact_neg_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Prod.fst_neg, Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add,
        Submodule.coe_neg, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.neg_apply, so16Elem_apply, smul_eq_mul]
      linear_combination (-1 / 4 : ℝ) * hXr
    · simp only [ha, hb, ↓reduceDIte, r3Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, e8Compact_neg_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Prod.fst_neg, Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add,
        Submodule.coe_neg, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.neg_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hnb : ∀ k : ℕ, k < 7 → b.val ≠ k := fun k hk ↦ by omega
      by_cases ha2 : a.val = 2 <;> by_cases hb15 : b.val = 15 <;>
        simp [ha2, hb15, hnb 0 (by omega), hnb 1 (by omega), hnb 2 (by omega),
          hnb 3 (by omega), hnb 4 (by omega), hnb 5 (by omega), hnb 6 (by omega)]
    · simp only [ha, hb, ↓reduceDIte, r3Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, e8Compact_neg_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Prod.fst_neg, Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add,
        Submodule.coe_neg, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.neg_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hna : ∀ k : ℕ, k < 7 → a.val ≠ k := fun k hk ↦ by omega
      by_cases hb2 : b.val = 2 <;> by_cases ha15 : a.val = 15 <;>
        simp [hb2, ha15, hna 0 (by omega), hna 1 (by omega), hna 2 (by omega),
          hna 3 (by omega), hna 4 (by omega), hna 5 (by omega), hna 6 (by omega)]
    · simp only [ha, hb, ↓reduceDIte, r3Elem, e8BosElem, e8Compact_smul_val, e8Compact_sub_val,
        e8Compact_add_val, e8Compact_neg_val, Prod.smul_fst, Prod.fst_sub, Prod.fst_add,
        Prod.fst_neg, Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_add,
        Submodule.coe_neg, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.neg_apply, so16Elem_apply, smul_eq_mul, Fin.ext_iff]
      have hna : ∀ k : ℕ, k < 7 → a.val ≠ k := fun k hk ↦ by omega
      have hnb : ∀ k : ℕ, k < 7 → b.val ≠ k := fun k hk ↦ by omega
      simp [hna 2 (by omega), hnb 2 (by omega), hna 0 (by omega), hna 1 (by omega),
        hna 3 (by omega), hna 4 (by omega), hna 5 (by omega), hna 6 (by omega)]
  · change e8SpinorAct 0 (Pi.single ((3 : Fin 8), (0 : Fin 16)) (1 : ℝ)) -
      e8SpinorAct 0 (Pi.single ((0 : Fin 8), (0 : Fin 16)) (1 : ℝ)) = _
    rw [spin00_act_zero, spin00_act_zero, sub_self]
    simp [r3Elem, e8BosElem]

private lemma bracket_spinElem_00_u0 :
    ⁅e8SpinElem (0, 0), e8SpinElem (1, 0)⁆ = (1 / 2 : ℝ) • (e8BosElem 0 15 - j6Elem) ∧
    ⁅e8SpinElem (0, 0), e8SpinElem (2, 0)⁆ =
      (1 / 2 : ℝ) • (e8BosElem 0 2 + e8BosElem 1 15 - r2Elem) ∧
    ⁅e8SpinElem (0, 0), e8SpinElem (3, 0)⁆ =
      (1 / 2 : ℝ) • (-e8BosElem 0 1 + e8BosElem 2 15 - r3Elem) :=
  ⟨bracket_spinElem_00_10, bracket_spinElem_00_20, bracket_spinElem_00_30⟩

private lemma e8SpinorAct_single_apply (M : Matrix (Fin 16) (Fin 16) ℝ)
    (u v : Fin 8) (s t : Fin 16) :
    e8SpinorAct M (Pi.single (u, s) 1) (v, t) =
      (1 / 2 : ℝ) * ∑ a : Fin 16, ∑ b : Fin 16, M a b * e8SpinorGen a b (v, t) (u, s) := by
  unfold e8SpinorAct Matrix.mulVec dotProduct
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul]

private lemma bos_kill_ge7 {A : so16Submodule}
    (h0 : ∀ s : Fin 16, e8SpinorAct A.1 (Pi.single (0, s) 1) = 0)
    {a b : Fin 16} (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) :
    A.1 a b = 0 := by
  let A7 : so16Submodule := ⟨Matrix.of fun i j ↦
    if 7 ≤ i.val ∧ 7 ≤ j.val then A.1 i j else 0, by
    change (Matrix.of fun i j : Fin 16 ↦ if 7 ≤ i.val ∧ 7 ≤ j.val then A.1 i j else 0)ᵀ = _
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases hij : 7 ≤ i.val ∧ 7 ≤ j.val
    · simp [hij, so16_skew_entry' A j i]
    · have hji : ¬ (7 ≤ j.val ∧ 7 ≤ i.val) := fun ⟨h1, h2⟩ ↦ hij ⟨h2, h1⟩
      simp [hij, hji]⟩
  have hA7_00 : ∀ s t : Fin 16,
      e8SpinorAct A7.1 (Pi.single (0, s) 1) (0, t) = 0 := fun s t ↦ by
    have hA_00 : e8SpinorAct A.1 (Pi.single (0, s) 1) (0, t) = 0 := by rw [h0 s]; rfl
    rw [e8SpinorAct_single_apply] at hA_00 ⊢
    suffices heq : (∑ i : Fin 16, ∑ j : Fin 16, A7.1 i j * e8SpinorGen i j (0, t) (0, s)) =
        ∑ i : Fin 16, ∑ j : Fin 16, A.1 i j * e8SpinorGen i j (0, t) (0, s) by
      rw [heq]; exact hA_00
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (if 7 ≤ i.val ∧ 7 ≤ j.val then A.1 i j else 0) * _ = _
    by_cases hij : 7 ≤ i.val ∧ 7 ≤ j.val
    · simp [hij]
    · simp only [hij, ↓reduceIte, zero_mul]
      have hg0 : e8SpinorGen i j (0, t) (0, s) = 0 := by
        by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
        · rw [e8SpinorGen_lt7_lt7 hi hj 0 0 t s, octLeft_and_maj9_int_certs.2.2.1]
          simp
        · rw [e8SpinorGen_lt7_ge7 hi (by omega) 0 0 t s, octLeft_and_maj9_int_certs.2.1]
          simp
        · have hsw : e8SpinorGen i j = -e8SpinorGen j i := by
            unfold e8SpinorGen; ext r q; simp; ring
          rw [hsw, Matrix.neg_apply, e8SpinorGen_lt7_ge7 hj (by omega) 0 0 t s,
            octLeft_and_maj9_int_certs.2.1]; simp
        · exact absurd ⟨by omega, by omega⟩ hij
      rw [hg0, mul_zero]
  let MA7 : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ :=
    (1 / 2 : ℝ) • ∑ i : Fin 16, ∑ j : Fin 16, A7.1 i j • e8SpinorGen i j
  have hMA7_zero : MA7 = 0 := by
    ext ⟨v, t⟩ ⟨u, s⟩
    have hact_eq : MA7 (v, t) (u, s) = e8SpinorAct A7.1 (Pi.single (u, s) 1) (v, t) := by
      rw [e8SpinorAct_single_apply]; simp [MA7, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [hact_eq, e8SpinorAct_single_apply]
    have hterm : ∀ i j : Fin 16, A7.1 i j * e8SpinorGen i j (v, t) (u, s) =
        if v = u then A7.1 i j * e8SpinorGen i j (0, t) (0, s) else 0 := fun i j ↦ by
      change (if 7 ≤ i.val ∧ 7 ≤ j.val then A.1 i j else 0) * _ =
        if v = u then (if 7 ≤ i.val ∧ 7 ≤ j.val then A.1 i j else 0) * _ else 0
      by_cases hij : 7 ≤ i.val ∧ 7 ≤ j.val
      · simp only [hij, and_self, ↓reduceIte, e8SpinorGen_ge7_ge7 hij.1 hij.2 v u t s]
        by_cases hvu : v = u <;> simp [hvu]
      · by_cases hvu : v = u <;> simp [hij, hvu]
    simp_rw [hterm]
    by_cases hvu : v = u
    · simp only [hvu, ↓reduceIte]
      have h00 := hA7_00 s t; rw [e8SpinorAct_single_apply] at h00; exact h00
    · simp [hvu]
  have htr0 : (MA7 * MA7).trace = 0 := by rw [hMA7_zero, mul_zero, Matrix.trace_zero]
  have htr_val : (MA7 * MA7).trace =
      -16 * ∑ c : Fin 16, ∑ d : Fin 16, A7.1 c d * A7.1 c d := by
    dsimp [MA7]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, e8SpinorGen_trace_mul, smul_eq_mul]
    have hpull : (∑ c : Fin 16, ∑ d : Fin 16, ∑ i : Fin 16, ∑ j : Fin 16,
        (1 / 2 : ℝ) * (A7.1 c d * (1 / 2) * (A7.1 i j * (-32 *
          ((if i = c ∧ j = d then (1 : ℝ) else 0) - (if i = d ∧ j = c then (1 : ℝ) else 0)))))) =
        (1 / 4 : ℝ) * ∑ c : Fin 16, ∑ d : Fin 16, ∑ i : Fin 16, ∑ j : Fin 16,
          A7.1 c d * (A7.1 i j * (-32 *
            ((if i = c ∧ j = d then (1 : ℝ) else 0) -
             (if i = d ∧ j = c then (1 : ℝ) else 0)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcd : ∀ c d : Fin 16,
        (∑ i : Fin 16, ∑ j : Fin 16,
          A7.1 c d * (A7.1 i j * (-32 * ((if i = c ∧ j = d then (1 : ℝ) else 0) -
            (if i = d ∧ j = c then (1 : ℝ) else 0))))) =
          -64 * (A7.1 c d * A7.1 c d) := fun c d ↦ by
      have hs : ∀ i j : Fin 16,
          A7.1 c d * (A7.1 i j * (-32 * ((if i = c ∧ j = d then (1 : ℝ) else 0) -
            (if i = d ∧ j = c then (1 : ℝ) else 0)))) =
          (if i = c ∧ j = d then -32 * (A7.1 i j * A7.1 c d) else 0) +
          (if i = d ∧ j = c then 32 * (A7.1 i j * A7.1 c d) else 0) := fun i j ↦ by
        split_ifs <;> ring
      simp_rw [hs, Finset.sum_add_distrib]
      have p1 : (∑ i : Fin 16, ∑ j : Fin 16,
          if i = c ∧ j = d then -32 * (A7.1 i j * A7.1 c d) else 0) =
          -32 * (A7.1 c d * A7.1 c d) := by
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single d]; · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have p2 : (∑ i : Fin 16, ∑ j : Fin 16,
          if i = d ∧ j = c then 32 * (A7.1 i j * A7.1 c d) else 0) =
          -32 * (A7.1 c d * A7.1 c d) := by
        rw [Finset.sum_eq_single d]
        · rw [Finset.sum_eq_single c]; · simp [so16_skew_entry' A7 c d]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [p1, p2]; ring
    rw [hpull]; simp_rw [hcd, ← Finset.mul_sum]; ring
  rw [htr_val] at htr0
  have hsum0 : ∑ c : Fin 16, ∑ d : Fin 16, A7.1 c d * A7.1 c d = 0 := by linarith
  have hrow0 : ∑ d : Fin 16, A7.1 a d * A7.1 a d = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp hsum0 a (Finset.mem_univ a)
  have hent0 : A7.1 a b * A7.1 a b = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp hrow0 b (Finset.mem_univ b)
  have hab0 := mul_self_eq_zero.mp hent0
  simpa [A7, ha, hb] using hab0

private lemma bos_kill_lt3_ge7 {A : so16Submodule}
    (hA : (⟨(A, 0)⟩ : E8Compact) ∈ e7Subalgebra)
    (h0 : ∀ s : Fin 16, e8SpinorAct A.1 (Pi.single (0, s) 1) = 0)
    {i₀ b₀ : Fin 16} (hi₀ : i₀.val < 3) (hb₀ : 7 ≤ b₀.val) :
    A.1 i₀ b₀ = 0 := by
  obtain ⟨hbos7, _⟩ := (mem_e7Subalgebra_iff ⟨(A, 0)⟩).mp hA
  have hge7 : ∀ a b : Fin 16, 7 ≤ a.val → 7 ≤ b.val → A.1 a b = 0 :=
    fun a b ha hb ↦ bos_kill_ge7 h0 ha hb
  have hmid_ge7 : ∀ a b : Fin 16, (3 ≤ a.val ∧ a.val ≤ 6) → 7 ≤ b.val → A.1 a b = 0 := by
    intro a b ha hb
    have hab := hbos7 a b ha
    change A.1 a b = _ at hab
    rw [hab]
    have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 a b = 0 := by
      intro c d hc hd; rw [so16Elem_apply]
      have n1 : ¬ (a = c ∧ b = d) := by rintro ⟨_, rfl⟩; omega
      have n2 : ¬ (a = d ∧ b = c) := by rintro ⟨_, rfl⟩; omega
      simp [n1, n2]
    have hr0 : r1Elem.val.1.1 a b = 0 ∧ r2Elem.val.1.1 a b = 0 ∧ r3Elem.val.1.1 a b = 0 :=
      ⟨by change (so16Elem 3 4).1 a b - (so16Elem 5 6).1 a b = 0
          rw [hn 3 4 (by decide) (by decide), hn 5 6 (by decide) (by decide)]; ring,
       by change (so16Elem 3 5).1 a b + (so16Elem 4 6).1 a b = 0
          rw [hn 3 5 (by decide) (by decide), hn 4 6 (by decide) (by decide)]; ring,
       by change (so16Elem 3 6).1 a b - (so16Elem 4 5).1 a b = 0
          rw [hn 3 6 (by decide) (by decide), hn 4 5 (by decide) (by decide)]; ring⟩
    rw [hr0.1, hr0.2.1, hr0.2.2]; ring
  let v₀ : Fin 8 := ⟨i₀.val + 1, by omega⟩
  let q₀ : Fin 9 := ⟨b₀.val - 7, by omega⟩
  -- For fixed `s, t`, simplify `e8SpinorAct A.1 (Pi.single (0, s) 1) (v₀, t) = 0`:
  let cDiag : ℝ := (1 / 8 : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7,
    A.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * (octPairInt a b v₀ 0 : ℝ)
  have hentry : ∀ s t : Fin 16,
      cDiag * (if t = s then 1 else 0) +
        (1 / 2 : ℝ) * ∑ p : Fin 9,
          A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ) = 0 := fun s t ↦ by
    have hst : e8SpinorAct A.1 (Pi.single (0, s) 1) (v₀, t) = 0 := by rw [h0 s]; rfl
    rw [e8SpinorAct_single_apply] at hst
    have split16 : ∀ f : Fin 16 → ℝ,
        (∑ m : Fin 16, f m) =
          (∑ u : Fin 7, f ⟨u.val, by omega⟩) + ∑ p : Fin 9, f ⟨p.val + 7, by omega⟩ := fun f ↦ by
      have h16 : (∑ m : Fin 16, f m) =
          ∑ k ∈ Finset.range 16, if hk : k < 16 then f ⟨k, hk⟩ else 0 :=
        Finset.sum_bij (fun (m : Fin 16) _ ↦ m.val) (fun m _ ↦ Finset.mem_range.mpr m.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
          (fun m _ ↦ by simp [m.isLt])
      have h7 : (∑ u : Fin 7, f ⟨u.val, by omega⟩) =
          ∑ k ∈ Finset.range 7, if hk : k < 16 then f ⟨k, hk⟩ else 0 :=
        Finset.sum_bij (fun (u : Fin 7) _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr u.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
          (fun u _ ↦ by split_ifs <;> first | rfl | omega)
      have h9 : (∑ p : Fin 9, f ⟨p.val + 7, by omega⟩) =
          ∑ j ∈ Finset.range 9, if hk : 7 + j < 16 then f ⟨7 + j, hk⟩ else 0 :=
        Finset.sum_bij (fun (p : Fin 9) _ ↦ p.val) (fun p _ ↦ Finset.mem_range.mpr p.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ ↦ by
            have hp : 7 + p.val < 16 := by omega
            simp only [hp, ↓reduceDIte]
            exact congrArg f (Fin.ext (by dsimp; omega)))
      rw [h16, h7, h9]
      exact Finset.sum_range_add (fun k ↦ if hk : k < 16 then f ⟨k, hk⟩ else 0) 7 9
    rw [split16] at hst
    simp_rw [split16] at hst
    have h_lt_lt : (∑ a : Fin 7, ∑ b : Fin 7,
        A.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
          e8SpinorGen ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (v₀, t) (0, s)) =
        2 * cDiag * (if t = s then 1 else 0) := by
      have hgen : ∀ a b : Fin 7,
          e8SpinorGen ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (v₀, t) (0, s) =
            (1 / 4 : ℝ) * (octPairInt a b v₀ 0 : ℝ) * (if t = s then 1 else 0) := fun a b ↦
        e8SpinorGen_lt7_lt7 (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) a.isLt b.isLt
          v₀ 0 t s
      simp_rw [hgen]
      dsimp only [cDiag]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have h_lt_ge : (∑ a : Fin 7, ∑ p : Fin 9,
        A.1 ⟨a.val, by omega⟩ ⟨p.val + 7, by omega⟩ *
          e8SpinorGen ⟨a.val, by omega⟩ ⟨p.val + 7, by omega⟩ (v₀, t) (0, s)) =
        (1 / 2 : ℝ) * ∑ p : Fin 9,
          A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ) := by
      rw [Finset.sum_eq_single ⟨i₀.val, by omega⟩]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hi_eq : (⟨(⟨i₀.val, by omega⟩ : Fin 7).val, by omega⟩ : Fin 16) = i₀ := Fin.ext rfl
        have hp7 : 7 ≤ (⟨p.val + 7, by omega⟩ : Fin 16).val := by dsimp; omega
        rw [hi_eq, e8SpinorGen_lt7_ge7 (by omega) hp7 v₀ 0 t s,
            octLeft_and_maj9_int_certs.2.1 ⟨i₀.val, by omega⟩ v₀]
        have hv : v₀.val = i₀.val + 1 := rfl
        simp [hv]; ring
      · intro a _ ha_ne
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hp7 : 7 ≤ (⟨p.val + 7, by omega⟩ : Fin 16).val := by dsimp; omega
        rw [e8SpinorGen_lt7_ge7 a.isLt hp7 v₀ 0 t s, octLeft_and_maj9_int_certs.2.1 a v₀]
        have hne : v₀.val ≠ a.val + 1 := fun h ↦ ha_ne (Fin.ext (by dsimp [v₀] at h ⊢; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h_ge_lt : (∑ p : Fin 9, ∑ b : Fin 7,
        A.1 ⟨p.val + 7, by omega⟩ ⟨b.val, by omega⟩ *
          e8SpinorGen ⟨p.val + 7, by omega⟩ ⟨b.val, by omega⟩ (v₀, t) (0, s)) =
        (1 / 2 : ℝ) * ∑ p : Fin 9,
          A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ) := by
      rw [Finset.sum_comm]
      have hswap : ∀ (b : Fin 7) (p : Fin 9),
          A.1 ⟨p.val + 7, by omega⟩ ⟨b.val, by omega⟩ *
            e8SpinorGen ⟨p.val + 7, by omega⟩ ⟨b.val, by omega⟩ (v₀, t) (0, s) =
          A.1 ⟨b.val, by omega⟩ ⟨p.val + 7, by omega⟩ *
            e8SpinorGen ⟨b.val, by omega⟩ ⟨p.val + 7, by omega⟩ (v₀, t) (0, s) := fun b p ↦ by
        have hskA := so16_skew_entry' A ⟨b.val, by omega⟩ ⟨p.val + 7, by omega⟩
        have hskG : e8SpinorGen ⟨p.val + 7, by omega⟩ ⟨b.val, by omega⟩ =
            -e8SpinorGen ⟨b.val, by omega⟩ ⟨p.val + 7, by omega⟩ := by
          unfold e8SpinorGen; ext r q; simp; ring
        rw [hskA, hskG, Matrix.neg_apply]; ring
      simp_rw [hswap]; exact h_lt_ge
    have h_ge_ge : (∑ p : Fin 9, ∑ q : Fin 9,
        A.1 ⟨p.val + 7, by omega⟩ ⟨q.val + 7, by omega⟩ *
          e8SpinorGen ⟨p.val + 7, by omega⟩ ⟨q.val + 7, by omega⟩ (v₀, t) (0, s)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [hge7 _ _ (by dsimp; omega) (by dsimp; omega), zero_mul]
    simp_rw [Finset.sum_add_distrib] at hst
    rw [h_lt_lt, h_lt_ge, h_ge_lt, h_ge_ge] at hst
    linarith
  -- Contract `hentry s t` against `maj9Int q₀ s t` over `s, t : Fin 16`:
  have hcontr : ∑ s : Fin 16, ∑ t : Fin 16,
      (maj9Int q₀ s t : ℝ) *
        (cDiag * (if t = s then 1 else 0) +
          (1 / 2 : ℝ) * ∑ p : Fin 9,
            A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by rw [hentry s t, mul_zero]
  have htr_diag : (∑ s : Fin 16, ∑ t : Fin 16,
      (maj9Int q₀ s t : ℝ) * (cDiag * (if t = s then 1 else 0))) = 0 := by
    have hs : ∀ s : Fin 16, (∑ t : Fin 16,
        (maj9Int q₀ s t : ℝ) * (cDiag * (if t = s then 1 else 0))) =
        cDiag * (maj9Int q₀ s s : ℝ) := fun s ↦ by
      rw [Finset.sum_eq_single s]; · simp; ring
      · intro t _ hts; simp [hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    simp_rw [hs, ← Finset.mul_sum]
    have htr0 := congrArg (Int.cast : ℤ → ℝ) (octLeft_and_maj9_int_certs.2.2.2.2.1 q₀)
    simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum, Int.cast_zero] at htr0
    rw [htr0, mul_zero]
  have htr_maj : (∑ s : Fin 16, ∑ t : Fin 16,
      (maj9Int q₀ s t : ℝ) * ((1 / 2 : ℝ) * ∑ p : Fin 9,
        A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ))) = 8 * A.1 i₀ b₀ := by
    have hpull : (∑ s : Fin 16, ∑ t : Fin 16,
        (maj9Int q₀ s t : ℝ) * ((1 / 2 : ℝ) * ∑ p : Fin 9,
          A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ))) =
        (1 / 2 : ℝ) * ∑ p : Fin 9, A.1 i₀ ⟨p.val + 7, by omega⟩ *
          ∑ s : Fin 16, ∑ t : Fin 16, (maj9Int q₀ s t : ℝ) * (maj9Int p t s : ℝ) := by
      calc (∑ s : Fin 16, ∑ t : Fin 16,
            (maj9Int q₀ s t : ℝ) * ((1 / 2 : ℝ) * ∑ p : Fin 9,
              A.1 i₀ ⟨p.val + 7, by omega⟩ * (maj9Int p t s : ℝ)))
          = ∑ s : Fin 16, ∑ p : Fin 9, ∑ t : Fin 16, (1 / 2 : ℝ) *
              (A.1 i₀ ⟨p.val + 7, by omega⟩ *
                ((maj9Int q₀ s t : ℝ) * (maj9Int p t s : ℝ))) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p : Fin 9, ∑ s : Fin 16, ∑ t : Fin 16, (1 / 2 : ℝ) *
              (A.1 i₀ ⟨p.val + 7, by omega⟩ *
                ((maj9Int q₀ s t : ℝ) * (maj9Int p t s : ℝ))) := Finset.sum_comm
        _ = _ := by simp_rw [Finset.mul_sum]
    have hp_orth : ∀ p : Fin 9,
        (∑ s : Fin 16, ∑ t : Fin 16, (maj9Int q₀ s t : ℝ) * (maj9Int p t s : ℝ)) =
          if q₀ = p then 16 else 0 := fun p ↦ by
      have h := congrArg (Int.cast : ℤ → ℝ) (octLeft_and_maj9_int_certs.2.2.2.2.2.1 q₀ p)
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using h
    rw [hpull]
    simp only [hp_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hq_eq : (⟨q₀.val + 7, by omega⟩ : Fin 16) = b₀ := Fin.ext (by dsimp [q₀]; omega)
    rw [hq_eq]; ring
  simp_rw [mul_add, Finset.sum_add_distrib] at hcontr
  rw [htr_diag, htr_maj] at hcontr
  linarith

-- Every entry with `7 ≤ a` or `7 ≤ b` of the bosonic part of `e7_bos_spinor_faithful` vanishes:
private lemma e7_bos_ge7_zero {A : so16Submodule}
    (hA : (⟨(A, 0)⟩ : E8Compact) ∈ e7Subalgebra)
    (hu0 : ∀ s : Fin 16, e8SpinorAct A.1 (Pi.single (0, s) 1) = 0)
    (a b : Fin 16) (hab : 7 ≤ a.val ∨ 7 ≤ b.val) : A.1 a b = 0 := by
  obtain ⟨hbos7, _⟩ := (mem_e7Subalgebra_iff ⟨(A, 0)⟩).mp hA
  have hsk : ∀ i j : Fin 16, A.1 j i = -A.1 i j := so16_skew_entry' A
  by_cases ha7 : 7 ≤ a.val <;> by_cases hb7 : 7 ≤ b.val
  · exact bos_kill_ge7 hu0 ha7 hb7
  · by_cases hb3 : b.val < 3
    · rw [hsk b a, bos_kill_lt3_ge7 hA hu0 hb3 ha7, neg_zero]
    · rw [hsk b a]; change -(⟨(A, 0)⟩ : E8Compact).val.1.1 b a = 0
      rw [hbos7 b a ⟨by omega, by omega⟩]
      have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 b a = 0 := by
        intro c d _ hd; rw [so16Elem_apply]
        have n1 : ¬ (b = c ∧ a = d) := by rintro ⟨_, rfl⟩; omega
        have n2 : ¬ (b = d ∧ a = c) := by rintro ⟨_, rfl⟩; omega
        simp [n1, n2]
      simp only [r1Elem, r2Elem, r3Elem, e8BosElem, e8Compact_add_val, e8Compact_sub_val,
        Prod.fst_add, Prod.fst_sub, Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply,
        Matrix.sub_apply]
      rw [hn 3 4 (by decide) (by decide), hn 5 6 (by decide) (by decide),
          hn 3 5 (by decide) (by decide), hn 4 6 (by decide) (by decide),
          hn 3 6 (by decide) (by decide), hn 4 5 (by decide) (by decide)]; ring
  · by_cases ha3 : a.val < 3
    · exact bos_kill_lt3_ge7 hA hu0 ha3 hb7
    · change (⟨(A, 0)⟩ : E8Compact).val.1.1 a b = 0
      rw [hbos7 a b ⟨by omega, by omega⟩]
      have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 a b = 0 := by
        intro c d _ hd; rw [so16Elem_apply]
        have n1 : ¬ (a = c ∧ b = d) := by rintro ⟨_, rfl⟩; omega
        have n2 : ¬ (a = d ∧ b = c) := by rintro ⟨_, rfl⟩; omega
        simp [n1, n2]
      simp only [r1Elem, r2Elem, r3Elem, e8BosElem, e8Compact_add_val, e8Compact_sub_val,
        Prod.fst_add, Prod.fst_sub, Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply,
        Matrix.sub_apply]
      rw [hn 3 4 (by decide) (by decide), hn 5 6 (by decide) (by decide),
          hn 3 5 (by decide) (by decide), hn 4 6 (by decide) (by decide),
          hn 3 6 (by decide) (by decide), hn 4 5 (by decide) (by decide)]; ring
  · exact absurd hab (by omega)

-- The `u < 3` spinor equations of `e7_bos_spinor_faithful` on the `< 7 × < 7` block:
private lemma e7_bos_act_uv {A : so16Submodule}
    (h0 : ∀ (u : Fin 8) (s : Fin 16), u.val < 3 →
      e8SpinorAct A.1 (Pi.single (u, s) 1) = 0)
    (h_ge7_any : ∀ a b : Fin 16, (7 ≤ a.val ∨ 7 ≤ b.val) → A.1 a b = 0)
    (u v : Fin 8) (hu : u.val < 3) :
    ∑ a : Fin 7, ∑ b : Fin 7,
      A.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * (octPairInt a b v u : ℝ) = 0 := by
  have huv : e8SpinorAct A.1 (Pi.single (u, 0) 1) (v, 0) = 0 := by rw [h0 u 0 hu]; rfl
  rw [e8SpinorAct_single_apply] at huv
  have hsub : (∑ a : Fin 16, ∑ b : Fin 16, A.1 a b * e8SpinorGen a b (v, 0) (u, 0)) =
      (1 / 4 : ℝ) * ∑ a : Fin 7, ∑ b : Fin 7,
        A.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * (octPairInt a b v u : ℝ) := by
    have sp16 : ∀ f : Fin 16 → ℝ, (∀ m : Fin 16, 7 ≤ m.val → f m = 0) →
        (∑ m : Fin 16, f m) = ∑ k : Fin 7, f ⟨k.val, by omega⟩ := fun f hf0 ↦ by
      rw [← Finset.sum_subset
        (s₁ := Finset.univ.image (fun k : Fin 7 ↦ (⟨k.val, by omega⟩ : Fin 16)))
        (Finset.subset_univ _)]
      · exact Finset.sum_image fun x _ y _ h ↦ Fin.ext (congrArg (fun z : Fin 16 ↦ z.val) h)
      · intro m _ hm
        apply hf0 m
        by_contra hlt; push Not at hlt
        exact hm (Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [sp16]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sp16 (fun b ↦ A.1 ⟨a.val, by omega⟩ b * e8SpinorGen ⟨a.val, by omega⟩ b (v, 0) (u, 0))
        (fun b hb ↦ mul_eq_zero_of_left (h_ge7_any _ b (Or.inr hb)) _)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hgen : e8SpinorGen ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (v, 0) (u, 0) =
          (1 / 4 : ℝ) * (octPairInt a b v u : ℝ) * (if (0 : Fin 16) = 0 then 1 else 0) :=
        e8SpinorGen_lt7_lt7 (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) a.isLt b.isLt
          v u 0 0
      rw [hgen, ite_eq_left rfl]; ring
    · intro a ha; exact Finset.sum_eq_zero fun b _ ↦ by rw [h_ge7_any a b (Or.inl ha), zero_mul]
  rw [hsub] at huv; linarith

-- The `< 7 × < 7` block of a skew `A` vanishes once the six coordinates and the relations
-- `e56`, `e46`, `e45`, `hm3` of `e7_bos_spinor_faithful` vanish:
private lemma e7_bos_lt7_zero {A : so16Submodule}
    (hsk : ∀ i j : Fin 16, A.1 j i = -A.1 i j) (hd0 : ∀ i : Fin 16, A.1 i i = 0)
    (a01 : A.1 0 1 = 0) (a02 : A.1 0 2 = 0) (a12 : A.1 1 2 = 0)
    (a34 : A.1 3 4 = 0) (a35 : A.1 3 5 = 0) (a36 : A.1 3 6 = 0)
    (e56 : A.1 5 6 = -A.1 3 4) (e46 : A.1 4 6 = A.1 3 5) (e45 : A.1 4 5 = -A.1 3 6)
    (hm3 : ∀ j : Fin 16, j.val < 3 →
      A.1 3 j = 0 ∧ A.1 4 j = 0 ∧ A.1 5 j = 0 ∧ A.1 6 j = 0)
    (i j : Fin 16) (hi : i.val < 7) (hj : j.val < 7) : A.1 i j = 0 := by
  have z0 := hm3 0 (by decide); have z1 := hm3 1 (by decide); have z2 := hm3 2 (by decide)
  have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
    have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
        j.val = 4 ∨ j.val = 5 ∨ j.val = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
  rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    linarith [hd0 0, hd0 1, hd0 2, hd0 3, hd0 4, hd0 5, hd0 6,
      z0.1, z0.2.1, z0.2.2.1, z0.2.2.2, z1.1, z1.2.1, z1.2.2.1, z1.2.2.2,
      z2.1, z2.2.1, z2.2.2.1, z2.2.2.2,
      hsk 0 1, hsk 0 2, hsk 1 2, hsk 0 3, hsk 0 4, hsk 0 5, hsk 0 6,
      hsk 1 3, hsk 1 4, hsk 1 5, hsk 1 6, hsk 2 3, hsk 2 4, hsk 2 5, hsk 2 6,
      hsk 3 4, hsk 3 5, hsk 3 6, hsk 4 5, hsk 4 6, hsk 5 6]

private lemma e7_bos_spinor_faithful {A : so16Submodule}
    (hA : (⟨(A, 0)⟩ : E8Compact) ∈ e7Subalgebra)
    (h0 : ∀ (u : Fin 8) (s : Fin 16), u.val < 3 →
      e8SpinorAct A.1 (Pi.single (u, s) 1) = 0) :
    A = 0 := by
  have hu0 : ∀ s : Fin 16, e8SpinorAct A.1 (Pi.single (0, s) 1) = 0 :=
    fun s ↦ h0 0 s (by decide)
  obtain ⟨hbos7, _⟩ := (mem_e7Subalgebra_iff ⟨(A, 0)⟩).mp hA
  have hsk : ∀ i j : Fin 16, A.1 j i = -A.1 i j := so16_skew_entry' A
  have hd0 : ∀ i : Fin 16, A.1 i i = 0 := so16_diag_zero' A
  -- Every entry with `7 ≤ a` or `7 ≤ b` vanishes:
  have h_ge7_any : ∀ a b : Fin 16, (7 ≤ a.val ∨ 7 ≤ b.val) → A.1 a b = 0 :=
    fun a b hab ↦ e7_bos_ge7_zero hA hu0 a b hab
  -- Now `A` is supported purely on `< 7 × < 7`, so for `u < 3`:
  have hact_uv : ∀ (u v : Fin 8), u.val < 3 →
      ∑ a : Fin 7, ∑ b : Fin 7,
        A.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ * (octPairInt a b v u : ℝ) = 0 :=
    fun u v hu ↦ e7_bos_act_uv h0 h_ge7_any u v hu
  -- Express `< 7 × < 7` entries of `A` in terms of `(A 0 1, A 0 2, A 1 2, A 3 4, A 3 5, A 3 6)`:
  have hm3 : ∀ j : Fin 16, j.val < 3 → A.1 3 j = 0 ∧ A.1 4 j = 0 ∧ A.1 5 j = 0 ∧ A.1 6 j = 0 := by
    intro j hj
    have h_rj : ∀ a b : Fin 16, 3 ≤ a.val → 3 ≤ b.val → (so16Elem a b).1 3 j = 0 ∧
        (so16Elem a b).1 4 j = 0 ∧ (so16Elem a b).1 5 j = 0 ∧ (so16Elem a b).1 6 j = 0 := by
      intro a b ha hb
      have hjb : j ≠ b := fun h ↦ by rw [h] at hj; omega
      have hja : j ≠ a := fun h ↦ by rw [h] at hj; omega
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hjb, hja]
    have e3 := hbos7 3 j ⟨by decide, by decide⟩
    have e4 := hbos7 4 j ⟨by decide, by decide⟩
    have e5 := hbos7 5 j ⟨by decide, by decide⟩
    have e6 := hbos7 6 j ⟨by decide, by decide⟩
    simp only [r1Elem, r2Elem, r3Elem, e8BosElem, e8Compact_add_val, e8Compact_sub_val,
      Prod.fst_add, Prod.fst_sub, Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply,
      Matrix.sub_apply] at e3 e4 e5 e6
    have r34 := h_rj 3 4 (by decide) (by decide); have r56 := h_rj 5 6 (by decide) (by decide)
    have r35 := h_rj 3 5 (by decide) (by decide); have r46 := h_rj 4 6 (by decide) (by decide)
    have r36 := h_rj 3 6 (by decide) (by decide); have r45 := h_rj 4 5 (by decide) (by decide)
    exact ⟨by change A.1 3 j = _ at e3; rw [r34.1, r56.1, r35.1, r46.1, r36.1, r45.1] at e3
              linarith,
           by change A.1 4 j = _ at e4
              rw [r34.2.1, r56.2.1, r35.2.1, r46.2.1, r36.2.1, r45.2.1] at e4; linarith,
           by change A.1 5 j = _ at e5
              rw [r34.2.2.1, r56.2.2.1, r35.2.2.1, r46.2.2.1, r36.2.2.1, r45.2.2.1] at e5; linarith,
           by change A.1 6 j = _ at e6
              rw [r34.2.2.2, r56.2.2.2, r35.2.2.2, r46.2.2.2, r36.2.2.2, r45.2.2.2] at e6; linarith⟩
  have e56 : A.1 5 6 = -A.1 3 4 := by
    have h := hbos7 5 6 ⟨by decide, by decide⟩
    simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
  have e46 : A.1 4 6 = A.1 3 5 := by
    have h := hbos7 4 6 ⟨by decide, by decide⟩
    simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
  have e45 : A.1 4 5 = -A.1 3 6 := by
    have h := hbos7 4 5 ⟨by decide, by decide⟩
    simp [r1Elem, r2Elem, r3Elem, e8BosElem] at h; linarith
  have z0 := hm3 0 (by decide); have z1 := hm3 1 (by decide); have z2 := hm3 2 (by decide)
  -- Evaluate the 6 linear equations on `(A 0 1, A 0 2, A 1 2, A 3 4, A 3 5, A 3 6)`:
  have q01 := hact_uv 0 1 (by decide)
  have q02 := hact_uv 0 2 (by decide)
  have q03 := hact_uv 0 3 (by decide)
  have q12 := hact_uv 1 2 (by decide)
  have q13 := hact_uv 1 3 (by decide)
  have q23 := hact_uv 2 3 (by decide)
  -- Compute the remaining `octPairInt` entries on `Fin 7` by `decide +kernel`:
  have hoct_table :
      (∀ u v : Fin 8, ∀ a : Fin 7, octPairInt a a v u = 0) ∧
      (∀ u v : Fin 8, ∀ a b : Fin 7, octPairInt b a v u = -octPairInt a b v u) ∧
      octPairInt 0 1 1 0 = 0 ∧ octPairInt 0 2 1 0 = 0 ∧ octPairInt 3 5 1 0 = 0 ∧
      octPairInt 4 6 1 0 = 0 ∧ octPairInt 3 6 1 0 = 0 ∧ octPairInt 4 5 1 0 = 0 ∧
      octPairInt 0 1 2 0 = 0 ∧ octPairInt 1 2 2 0 = 0 ∧ octPairInt 3 4 2 0 = 0 ∧
      octPairInt 5 6 2 0 = 0 ∧ octPairInt 3 6 2 0 = 0 ∧ octPairInt 4 5 2 0 = 0 ∧
      octPairInt 0 2 3 0 = 0 ∧ octPairInt 1 2 3 0 = 0 ∧ octPairInt 3 4 3 0 = 0 ∧
      octPairInt 5 6 3 0 = 0 ∧ octPairInt 3 5 3 0 = 0 ∧ octPairInt 4 6 3 0 = 0 ∧
      octPairInt 0 2 2 1 = 0 ∧ octPairInt 1 2 2 1 = 0 ∧ octPairInt 3 4 2 1 = 0 ∧
      octPairInt 5 6 2 1 = 0 ∧ octPairInt 3 5 2 1 = 0 ∧ octPairInt 4 6 2 1 = 0 ∧
      octPairInt 0 1 3 1 = 0 ∧ octPairInt 1 2 3 1 = 0 ∧ octPairInt 3 4 3 1 = 0 ∧
      octPairInt 5 6 3 1 = 0 ∧ octPairInt 3 6 3 1 = 0 ∧ octPairInt 4 5 3 1 = 0 ∧
      octPairInt 0 1 3 2 = 0 ∧ octPairInt 0 2 3 2 = 0 ∧ octPairInt 3 5 3 2 = 0 ∧
      octPairInt 4 6 3 2 = 0 ∧ octPairInt 3 6 3 2 = 0 ∧ octPairInt 4 5 3 2 = 0 := by
    decide +kernel
  simp only [Fin.sum_univ_seven] at q01 q02 q03 q12 q13 q23
  have f0 : (⟨(0 : Fin 7).val, by decide⟩ : Fin 16) = 0 := rfl
  have f1 : (⟨(1 : Fin 7).val, by decide⟩ : Fin 16) = 1 := rfl
  have f2 : (⟨(2 : Fin 7).val, by decide⟩ : Fin 16) = 2 := rfl
  have f3 : (⟨(3 : Fin 7).val, by decide⟩ : Fin 16) = 3 := rfl
  have f4 : (⟨(4 : Fin 7).val, by decide⟩ : Fin 16) = 4 := rfl
  have f5 : (⟨(5 : Fin 7).val, by decide⟩ : Fin 16) = 5 := rfl
  have f6 : (⟨(6 : Fin 7).val, by decide⟩ : Fin 16) = 6 := rfl
  simp only [f0, f1, f2, f3, f4, f5, f6] at q01 q02 q03 q12 q13 q23
  -- Simplify diagonal, skew-symmetric, and zero terms in `q01..q23`:
  have hsk_all :
      A.1 1 0 = -A.1 0 1 ∧ A.1 2 0 = -A.1 0 2 ∧ A.1 2 1 = -A.1 1 2 ∧
      A.1 4 3 = -A.1 3 4 ∧ A.1 6 5 = A.1 3 4 ∧
      A.1 5 3 = -A.1 3 5 ∧ A.1 6 4 = -A.1 3 5 ∧
      A.1 6 3 = -A.1 3 6 ∧ A.1 5 4 = A.1 3 6 ∧
      A.1 0 3 = 0 ∧ A.1 0 4 = 0 ∧ A.1 0 5 = 0 ∧ A.1 0 6 = 0 ∧
      A.1 1 3 = 0 ∧ A.1 1 4 = 0 ∧ A.1 1 5 = 0 ∧ A.1 1 6 = 0 ∧
      A.1 2 3 = 0 ∧ A.1 2 4 = 0 ∧ A.1 2 5 = 0 ∧ A.1 2 6 = 0 :=
    ⟨hsk 0 1, hsk 0 2, hsk 1 2, hsk 3 4, by rw [hsk 5 6, e56, neg_neg],
     hsk 3 5, by rw [hsk 4 6, e46], hsk 3 6, by rw [hsk 4 5, e45, neg_neg],
     by rw [hsk 3 0, z0.1, neg_zero], by rw [hsk 4 0, z0.2.1, neg_zero],
     by rw [hsk 5 0, z0.2.2.1, neg_zero], by rw [hsk 6 0, z0.2.2.2, neg_zero],
     by rw [hsk 3 1, z1.1, neg_zero], by rw [hsk 4 1, z1.2.1, neg_zero],
     by rw [hsk 5 1, z1.2.2.1, neg_zero], by rw [hsk 6 1, z1.2.2.2, neg_zero],
     by rw [hsk 3 2, z2.1, neg_zero], by rw [hsk 4 2, z2.2.1, neg_zero],
     by rw [hsk 5 2, z2.2.2.1, neg_zero], by rw [hsk 6 2, z2.2.2.2, neg_zero]⟩
  -- Rewrite upper-triangular octPairInt entries via `hoct_table` & `octPair_spinor_entries`:
  have o_sw := hoct_table.2.1
  have o_d := hoct_table.1
  simp only [o_d, Int.cast_zero, mul_zero, add_zero, zero_add,
    o_sw _ _ 0 1, o_sw _ _ 0 2, o_sw _ _ 1 2,
    o_sw _ _ 3 4, o_sw _ _ 3 5, o_sw _ _ 3 6, o_sw _ _ 4 5, o_sw _ _ 4 6, o_sw _ _ 5 6,
    octPair_spinor_entries.2.2.2, hoct_table.2.2,
    z0.1, z0.2.1, z0.2.2.1, z0.2.2.2, z1.1, z1.2.1, z1.2.2.1, z1.2.2.2,
    z2.1, z2.2.1, z2.2.2.1, z2.2.2.2,
    hsk_all.1, hsk_all.2.1, hsk_all.2.2.1, hsk_all.2.2.2.1, hsk_all.2.2.2.2.1,
    hsk_all.2.2.2.2.2.1, hsk_all.2.2.2.2.2.2.1, hsk_all.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.1, hsk_all.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.1, hsk_all.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.1, hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsk_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    e56, e46, e45, Int.cast_neg, Int.cast_ofNat, zero_mul] at q01 q02 q03 q12 q13 q23
  have a01_0 : A.1 0 1 = 0 := by linarith only [q01, q02, q03, q12, q13, q23]
  have a36_0 : A.1 3 6 = 0 := by linarith only [q01, q02, q03, q12, q13, q23]
  have a02_0 : A.1 0 2 = 0 := by linarith only [q01, q02, q03, q12, q13, q23]
  have a35_0 : A.1 3 5 = 0 := by linarith only [q01, q02, q03, q12, q13, q23]
  have a12_0 : A.1 1 2 = 0 := by linarith only [q01, q02, q03, q12, q13, q23]
  have a34_0 : A.1 3 4 = 0 := by linarith only [q01, q02, q03, q12, q13, q23]
  apply Subtype.ext; ext i j
  by_cases hge : 7 ≤ i.val ∨ 7 ≤ j.val
  · exact h_ge7_any i j hge
  · exact e7_bos_lt7_zero hsk hd0 a01_0 a02_0 a12_0 a34_0 a35_0 a36_0 e56 e46 e45 hm3 i j
      (by omega) (by omega)

private lemma e6_bos_spinor_faithful {A : so16Submodule}
    (hA : (⟨(A, 0)⟩ : E8Compact) ∈ e6Subalgebra)
    (h0 : ∀ s : Fin 16, e8SpinorAct A.1 (Pi.single (0, s) 1) = 0) :
    A = 0 := by
  have hA7 : (⟨(A, 0)⟩ : E8Compact) ∈ e7Subalgebra := e6Subalgebra_le_e7Subalgebra hA
  obtain ⟨hbos6, _⟩ := (mem_e6Subalgebra_iff ⟨(A, 0)⟩).mp hA
  have hsk : ∀ i j : Fin 16, A.1 j i = -A.1 i j := so16_skew_entry' A
  have hd0 : ∀ i : Fin 16, A.1 i i = 0 := so16_diag_zero' A
  have h_ge7_any : ∀ a b : Fin 16, (7 ≤ a.val ∨ 7 ≤ b.val) → A.1 a b = 0 := by
    intro a b hab
    by_cases ha7 : 7 ≤ a.val <;> by_cases hb7 : 7 ≤ b.val
    · exact bos_kill_ge7 h0 ha7 hb7
    · by_cases hb0 : b.val = 0
      · rw [hsk b a, bos_kill_lt3_ge7 hA7 h0 (by omega) ha7, neg_zero]
      · rw [hsk b a]; change -(⟨(A, 0)⟩ : E8Compact).val.1.1 b a = 0
        rw [hbos6 b a ⟨by omega, by omega⟩]
        have hj0 : j6Elem.val.1.1 b a = 0 := by
          have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 b a = 0 :=
            fun c d hc hd ↦ by
              rw [so16Elem_apply]
              have n1 : ¬ (b = c ∧ a = d) := by rintro ⟨_, rfl⟩; omega
              have n2 : ¬ (b = d ∧ a = c) := by rintro ⟨_, rfl⟩; omega
              simp [n1, n2]
          change (so16Elem 1 2).1 b a + (so16Elem 3 4).1 b a - (so16Elem 5 6).1 b a = 0
          rw [hn 1 2 (by decide) (by decide), hn 3 4 (by decide) (by decide),
            hn 5 6 (by decide) (by decide)]; ring
        rw [hj0]; ring
    · by_cases ha0 : a.val = 0
      · exact bos_kill_lt3_ge7 hA7 h0 (by omega) hb7
      · change (⟨(A, 0)⟩ : E8Compact).val.1.1 a b = 0
        rw [hbos6 a b ⟨by omega, by omega⟩]
        have hj0 : j6Elem.val.1.1 a b = 0 := by
          have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 a b = 0 :=
            fun c d _ _ ↦ by
              rw [so16Elem_apply]
              have n1 : ¬ (a = c ∧ b = d) := by rintro ⟨_, rfl⟩; omega
              have n2 : ¬ (a = d ∧ b = c) := by rintro ⟨_, rfl⟩; omega
              simp [n1, n2]
          change (so16Elem 1 2).1 a b + (so16Elem 3 4).1 a b - (so16Elem 5 6).1 a b = 0
          rw [hn 1 2 (by decide) (by decide), hn 3 4 (by decide) (by decide),
              hn 5 6 (by decide) (by decide)]; ring
        rw [hj0, mul_zero]
    · exact absurd hab (by omega)
  -- Now `A.1 = A.1 1 2 • j6Elem.val.1.1`:
  have hA_j6 : ∀ a b : Fin 16, A.1 a b = A.1 1 2 * j6Elem.val.1.1 a b := fun a b ↦ by
    by_cases hge : 7 ≤ a.val ∨ 7 ≤ b.val
    · rw [h_ge7_any a b hge]
      have hj0 : j6Elem.val.1.1 a b = 0 := by
        have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 a b = 0 :=
          fun c d _ _ ↦ by
            rw [so16Elem_apply]
            have n1 : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; omega
            have n2 : ¬ (a = d ∧ b = c) := by rintro ⟨rfl, rfl⟩; omega
            simp [n1, n2]
        change (so16Elem 1 2).1 a b + (so16Elem 3 4).1 a b - (so16Elem 5 6).1 a b = 0
        rw [hn 1 2 (by decide) (by decide), hn 3 4 (by decide) (by decide),
            hn 5 6 (by decide) (by decide)]; ring
      rw [hj0, mul_zero]
    · by_cases ha1 : 1 ≤ a.val
      · exact hbos6 a b ⟨ha1, by omega⟩
      · have ha0 : a = 0 := Fin.ext (by omega)
        subst ha0
        by_cases hb1 : 1 ≤ b.val
        · have h := hbos6 b 0 ⟨hb1, by omega⟩
          change A.1 b 0 = A.1 1 2 * j6Elem.val.1.1 b 0 at h
          rw [← neg_neg (A.1 0 b), ← hsk 0 b, h, so16_skew_entry' j6Elem.val.1 b 0]; ring
        · have hb0 : b = 0 := Fin.ext (by omega)
          subst hb0; simp [hd0 0, so16_diag_zero' j6Elem.val.1 0]
  have h10 : e8SpinorAct A.1 (Pi.single (0, 0) 1) (1, 0) = 0 := by rw [h0 0]; rfl
  rw [e8SpinorAct_single_apply] at h10
  have hsum_j6 : (∑ a : Fin 16, ∑ b : Fin 16, A.1 a b * e8SpinorGen a b (1, 0) (0, 0)) =
      A.1 1 2 * ∑ a : Fin 16, ∑ b : Fin 16,
        j6Elem.val.1.1 a b * e8SpinorGen a b (1, 0) (0, 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hA_j6 a b]; ring
  rw [hsum_j6] at h10
  have hval : (∑ a : Fin 16, ∑ b : Fin 16, j6Elem.val.1.1 a b * e8SpinorGen a b (1, 0) (0, 0)) =
      -3 := by
    have sp16 : ∀ f : Fin 16 → ℝ, (∀ m : Fin 16, 7 ≤ m.val → f m = 0) →
        (∑ m : Fin 16, f m) = ∑ k : Fin 7, f ⟨k.val, by omega⟩ := fun f hf0 ↦ by
      rw [← Finset.sum_subset
        (s₁ := Finset.univ.image (fun k : Fin 7 ↦ (⟨k.val, by omega⟩ : Fin 16)))
        (Finset.subset_univ _)]
      · exact Finset.sum_image fun x _ y _ h ↦ Fin.ext (congrArg (fun z : Fin 16 ↦ z.val) h)
      · intro m _ hm; apply hf0 m; by_contra hlt; push Not at hlt
        exact hm (Finset.mem_image.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hj_ge7 : ∀ a b : Fin 16, (7 ≤ a.val ∨ 7 ≤ b.val) → j6Elem.val.1.1 a b = 0 := by
      intro a b hab
      have hn : ∀ c d : Fin 16, c.val < 7 → d.val < 7 → (so16Elem c d).1 a b = 0 :=
        fun c d hc hd ↦ by
          rw [so16Elem_apply]
          have n1 : ¬ (a = c ∧ b = d) := by rintro ⟨rfl, rfl⟩; omega
          have n2 : ¬ (a = d ∧ b = c) := by rintro ⟨rfl, rfl⟩; omega
          simp [n1, n2]
      change (so16Elem 1 2).1 a b + (so16Elem 3 4).1 a b - (so16Elem 5 6).1 a b = 0
      rw [hn 1 2 (by decide) (by decide), hn 3 4 (by decide) (by decide),
          hn 5 6 (by decide) (by decide)]; ring
    rw [sp16 (fun a ↦ ∑ b : Fin 16, j6Elem.val.1.1 a b * e8SpinorGen a b (1, 0) (0, 0))
      (fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_left (hj_ge7 a b (Or.inl ha)) _)]
    have hinner : ∀ a : Fin 7, (∑ b : Fin 16, j6Elem.val.1.1 ⟨a.val, by omega⟩ b *
        e8SpinorGen ⟨a.val, by omega⟩ b (1, 0) (0, 0)) =
        ∑ b : Fin 7, j6Elem.val.1.1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ *
          e8SpinorGen ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (1, 0) (0, 0) := fun a ↦
      sp16 (fun b ↦ j6Elem.val.1.1 ⟨a.val, by omega⟩ b * e8SpinorGen ⟨a.val, by omega⟩ b (1, 0)
        (0, 0)) (fun b hb ↦ mul_eq_zero_of_left (hj_ge7 _ b (Or.inr hb)) _)
    simp_rw [hinner]
    have ht : ∀ a b : Fin 7,
        e8SpinorGen ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (1, 0) (0, 0) =
          (1 / 4 : ℝ) * (octPairInt a b 1 0 : ℝ) := fun a b ↦ by
      have h := e8SpinorGen_lt7_lt7 (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩) a.isLt
        b.isLt 1 0 0 0
      rw [ite_eq_left rfl, mul_one] at h
      exact h
    simp_rw [ht]
    have hsw : ∀ a b : Fin 7, octPairInt b a 1 0 = -octPairInt a b 1 0 := by decide +kernel
    simp only [Fin.sum_univ_seven, j6Elem, e8BosElem, e8Compact_add_val, e8Compact_sub_val,
      Prod.fst_add, Prod.fst_sub, Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply,
      Matrix.sub_apply, so16Elem_apply, Fin.isValue]
    norm_num [hsw 1 2, hsw 3 4, hsw 5 6, octPair_spinor_entries.2.2.2.1,
      octPair_spinor_entries.2.2.2.2.1, octPair_spinor_entries.2.2.2.2.2.1]
  rw [hval] at h10
  have h12_0 : A.1 1 2 = 0 := by linarith
  apply Subtype.ext; ext a b; rw [hA_j6 a b, h12_0, zero_mul]; rfl

-- Shared generation of `e8BosElem a b` (`7 ≤ a, b`) and spinors in `S ≥ f4Subalgebra`:
private lemma subalg_gen_ge7_and_spinors {S : LieSubalgebra ℝ E8Compact}
    (hf4 : f4Subalgebra ≤ S) (J : LieIdeal ℝ S)
    (h10_11 : (⟨e8BosElem 10 11, hf4 ((mem_f4Subalgebra_iff _).mpr ⟨fun μ ν hμ ↦ by
      change (so16Elem 10 11).1 μ ν = 0; rw [so16Elem_apply]
      have n1 : ¬ (μ = 10 ∧ ν = 11) := by rintro ⟨rfl, _⟩; omega
      have n2 : ¬ (μ = 11 ∧ ν = 10) := by rintro ⟨rfl, _⟩; omega
      simp [n1, n2], fun _ _ _ ↦ rfl⟩)⟩ : S) ∈ J) :
    (∀ (a b : Fin 16) (habS : e8BosElem a b ∈ S), 7 ≤ a.val → 7 ≤ b.val →
      (⟨e8BosElem a b, habS⟩ : S) ∈ J) ∧
    (∀ (χ : (Fin 8 × Fin 16) → ℝ) (hχS : (⟨(0, χ)⟩ : E8Compact) ∈ S),
      (⟨⟨(0, χ)⟩, hχS⟩ : S) ∈ J) := by
  have bos_f4 : ∀ a b : Fin 16, 7 ≤ a.val → 7 ≤ b.val → e8BosElem a b ∈ S := fun a b ha hb ↦
    hf4 ((mem_f4Subalgebra_iff _).mpr ⟨fun μ ν hμ ↦ by
      change (so16Elem a b).1 μ ν = 0; rw [so16Elem_apply]
      have n1 : ¬ (μ = a ∧ ν = b) := by rintro ⟨rfl, _⟩; omega
      have n2 : ¬ (μ = b ∧ ν = a) := by rintro ⟨rfl, _⟩; omega
      simp [n1, n2], fun _ _ _ ↦ rfl⟩)
  have hj10_all : ∀ (j : Fin 16) (hj7 : 7 ≤ j.val),
      (⟨e8BosElem 10 j, bos_f4 10 j (by decide) hj7⟩ : S) ∈ J := fun j hj7 ↦ by
    by_cases hj10 : j = 10
    · subst hj10
      have hz : (⟨e8BosElem 10 10, bos_f4 10 10 (by decide) (by decide)⟩ : S) = 0 :=
        Subtype.ext (e8BosElem_diag 10)
      rw [hz]; exact J.zero_mem
    · by_cases hj11 : j = 11
      · subst hj11; exact h10_11
      · have hbr : ⁅(⟨e8BosElem 11 j, bos_f4 11 j (by decide) hj7⟩ : S),
            ⟨e8BosElem 10 11, bos_f4 10 11 (by decide) (by decide)⟩⁆ ∈ J := J.lie_mem h10_11
        have heq : ⁅(⟨e8BosElem 11 j, bos_f4 11 j (by decide) hj7⟩ : S),
            ⟨e8BosElem 10 11, bos_f4 10 11 (by decide) (by decide)⟩⁆ =
            -(⟨e8BosElem 10 j, bos_f4 10 j (by decide) hj7⟩ : S) := by
          apply Subtype.ext
          change ⁅e8BosElem 11 j, e8BosElem 10 11⁆ = -e8BosElem 10 j
          rw [bracket_e8BosElem]
          simp [hj10, hj11, show ¬ ((11 : Fin 16) = 10) by decide, e8BosElem_swap 10 j]
        rw [heq] at hbr
        have hn := J.neg_mem hbr; rwa [neg_neg] at hn
  have hall_ge7 : ∀ (a b : Fin 16) (habS : e8BosElem a b ∈ S), 7 ≤ a.val → 7 ≤ b.val →
      (⟨e8BosElem a b, habS⟩ : S) ∈ J := fun a b habS ha7 hb7 ↦ by
    by_cases ha10 : a = 10
    · subst ha10; exact hj10_all b hb7
    · by_cases hb10 : b = 10
      · subst hb10
        have hsw : (⟨e8BosElem a 10, habS⟩ : S) =
            -(⟨e8BosElem 10 a, bos_f4 10 a (by decide) ha7⟩ : S) :=
          Subtype.ext (e8BosElem_swap 10 a)
        rw [hsw]; exact J.neg_mem (hj10_all a ha7)
      · by_cases hab : a = b
        · subst hab
          have hz : (⟨e8BosElem a a, habS⟩ : S) = 0 := Subtype.ext (e8BosElem_diag a)
          rw [hz]; exact J.zero_mem
        · have hbr : ⁅(⟨e8BosElem a 10, bos_f4 a 10 ha7 (by decide)⟩ : S),
              ⟨e8BosElem 10 b, bos_f4 10 b (by decide) hb7⟩⁆ ∈ J :=
            J.lie_mem (hj10_all b hb7)
          have heq : ⁅(⟨e8BosElem a 10, bos_f4 a 10 ha7 (by decide)⟩ : S),
              (⟨e8BosElem 10 b, bos_f4 10 b (by decide) hb7⟩ : S)⁆ =
              (⟨e8BosElem a b, habS⟩ : S) := by
            apply Subtype.ext
            change ⁅e8BosElem a 10, e8BosElem 10 b⁆ = e8BosElem a b
            rw [bracket_e8BosElem]; simp [ha10, Ne.symm hb10, hab]
          rwa [heq] at hbr
  refine ⟨hall_ge7, fun χ hχS ↦ ?_⟩
  have hj78 : (⟨e8BosElem 7 8, bos_f4 7 8 (by decide) (by decide)⟩ : S) ∈ J :=
    hall_ge7 7 8 _ (by decide) (by decide)
  have hact_mem : (⟨(0, (4 : ℝ) • (e8SpinorGen 7 8).mulVec χ)⟩ : E8Compact) ∈ S := by
    have hbrS := S.lie_mem (bos_f4 7 8 (by decide) (by decide)) hχS
    have hbr_eq : ⁅e8BosElem 7 8, (⟨(0, χ)⟩ : E8Compact)⁆ =
        ⟨(0, (e8SpinorGen 7 8).mulVec χ)⟩ := by
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext
        have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) χ).1 = 0 := by
          change (e8SpinorBilinLin 0 χ).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
        change ((so16Elem 7 8).1 * 0 - 0 * (so16Elem 7 8).1) + (-1 : ℝ) • (e8SpinorBilin 0 χ).1 = 0
        rw [hb0]; simp
      · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
          change e8SpinorActLin 0 0 = 0; rw [map_zero]
        change e8SpinorAct (so16Elem 7 8).1 χ - e8SpinorAct 0 0 = _
        rw [ha0, sub_zero, e8SpinorAct_so16Elem]
    rw [hbr_eq] at hbrS
    have h4 : (⟨(0, (4 : ℝ) • (e8SpinorGen 7 8).mulVec χ)⟩ : E8Compact) =
        (4 : ℝ) • (⟨(0, (e8SpinorGen 7 8).mulVec χ)⟩ : E8Compact) := by
      apply E8Compact.ext
      simp
    rw [h4]
    exact S.smul_mem 4 hbrS
  have hbr : ⁅(⟨⟨(0, (4 : ℝ) • (e8SpinorGen 7 8).mulVec χ)⟩, hact_mem⟩ : S),
      ⟨e8BosElem 7 8, bos_f4 7 8 (by decide) (by decide)⟩⁆ ∈ J := J.lie_mem hj78
  have heq : ⁅(⟨⟨(0, (4 : ℝ) • (e8SpinorGen 7 8).mulVec χ)⟩, hact_mem⟩ : S),
      (⟨e8BosElem 7 8, bos_f4 7 8 (by decide) (by decide)⟩ : S)⁆ =
      (⟨⟨(0, χ)⟩, hχS⟩ : S) := by
    apply Subtype.ext; apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      have hb0 : (e8SpinorBilin ((4 : ℝ) • (e8SpinorGen 7 8).mulVec χ) 0).1 = 0 := by
        change (e8SpinorBilinLin _ 0).1 = 0; rw [map_zero]; rfl
      change ((0 : Matrix (Fin 16) (Fin 16) ℝ) * (so16Elem 7 8).1 - (so16Elem 7 8).1 * 0) +
        (-1 : ℝ) • (e8SpinorBilin ((4 : ℝ) • (e8SpinorGen 7 8).mulVec χ) 0).1 = 0
      rw [hb0]; simp
    · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
        change e8SpinorActLin 0 0 = 0; rw [map_zero]
      change e8SpinorAct 0 0 -
        e8SpinorAct (so16Elem 7 8).1 ((4 : ℝ) • (e8SpinorGen 7 8).mulVec χ) = χ
      rw [ha0, zero_sub,
        show e8SpinorAct (so16Elem 7 8).1 ((4 : ℝ) • (e8SpinorGen 7 8).mulVec χ) =
          (4 : ℝ) • e8SpinorAct (so16Elem 7 8).1 ((e8SpinorGen 7 8).mulVec χ) by
          change e8SpinorActLin _ _ = _; rw [map_smul]; rfl,
        e8SpinorAct_so16Elem, Matrix.mulVec_mulVec,
        (e8_128_clifford_so16_comm_and_killing60 (by decide : (7 : Fin 16) ≠ 8)).2.2.2.2.2.1,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext k; simp
  rwa [heq] at hbr

-- Shared extraction of `e8BosElem 10 11 ∈ J` from any nonzero spinor `⟨(0, φ)⟩ ∈ J`:
private lemma subalg_spinor_to_10_11 {S : LieSubalgebra ℝ E8Compact}
    (hf4 : f4Subalgebra ≤ S) (J : LieIdeal ℝ S)
    {«φ» : (Fin 8 × Fin 16) → ℝ} (hφS : (⟨(0, «φ»)⟩ : E8Compact) ∈ S)
    (hφJ : (⟨⟨(0, «φ»)⟩, hφS⟩ : S) ∈ J) (hφ_ne : «φ» ≠ 0) :
    (⟨e8BosElem 10 11, hf4 ((mem_f4Subalgebra_iff _).mpr ⟨fun μ ν _ ↦ by
      change (so16Elem 10 11).1 μ ν = 0; rw [so16Elem_apply]
      have n1 : ¬ (μ = 10 ∧ ν = 11) := by rintro ⟨rfl, _⟩; omega
      have n2 : ¬ (μ = 11 ∧ ν = 10) := by rintro ⟨rfl, _⟩; omega
      simp [n1, n2], fun _ _ _ ↦ rfl⟩)⟩ : S) ∈ J := by
  have bos_f4 : ∀ a b : Fin 16, 7 ≤ a.val → 7 ≤ b.val → e8BosElem a b ∈ S := fun a b ha hb ↦
    hf4 ((mem_f4Subalgebra_iff _).mpr ⟨fun μ ν _ ↦ by
      change (so16Elem a b).1 μ ν = 0; rw [so16Elem_apply]
      have n1 : ¬ (μ = a ∧ ν = b) := by rintro ⟨rfl, _⟩; omega
      have n2 : ¬ (μ = b ∧ ν = a) := by rintro ⟨rfl, _⟩; omega
      simp [n1, n2], fun _ _ _ ↦ rfl⟩)
  have hactS : (⟨(0, (e8SpinorGen 7 8).mulVec «φ»)⟩ : E8Compact) ∈ S := by
    have hbr := S.lie_mem (bos_f4 7 8 (by decide) (by decide)) hφS
    have heq : ⁅e8BosElem 7 8, (⟨(0, «φ»)⟩ : E8Compact)⁆ =
        ⟨(0, (e8SpinorGen 7 8).mulVec «φ»)⟩ := by
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext
        have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) «φ»).1 = 0 := by
          change (e8SpinorBilinLin 0 «φ»).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
        change ((so16Elem 7 8).1 * 0 - 0 * (so16Elem 7 8).1) +
          (-1 : ℝ) • (e8SpinorBilin 0 «φ»).1 = 0
        rw [hb0]; simp
      · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
          change e8SpinorActLin 0 0 = 0; rw [map_zero]
        change e8SpinorAct (so16Elem 7 8).1 «φ» - e8SpinorAct 0 0 = _
        rw [ha0, sub_zero, e8SpinorAct_so16Elem]
    rwa [heq] at hbr
  let M : so16Submodule := e8SpinorBilin «φ» ((e8SpinorGen 7 8).mulVec «φ»)
  have hM_eq : ⁅(⟨(0, (e8SpinorGen 7 8).mulVec «φ»)⟩ : E8Compact), (⟨(0, «φ»)⟩ : E8Compact)⁆ =
      ⟨(M, 0)⟩ := by
    apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      have hsk := congrArg Subtype.val (e8SpinorBilin_skew «φ» ((e8SpinorGen 7 8).mulVec «φ»))
      change ((0 : Matrix (Fin 16) (Fin 16) ℝ) * 0 - 0 * 0) +
        (-1 : ℝ) • (e8SpinorBilin ((e8SpinorGen 7 8).mulVec «φ») «φ»).1 = M.1
      dsimp [M]; rw [hsk]; simp
    · have ha0 : ∀ u : (Fin 8 × Fin 16) → ℝ, e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) u = 0 :=
        fun u ↦ by change e8SpinorActLin 0 u = 0; rw [map_zero, LinearMap.zero_apply]
      change e8SpinorAct 0 «φ» - e8SpinorAct 0 ((e8SpinorGen 7 8).mulVec «φ») = 0
      rw [ha0, ha0, sub_self]
  have hMS : (⟨(M, 0)⟩ : E8Compact) ∈ S := hM_eq ▸ S.lie_mem hactS hφS
  have hMJ : (⟨⟨(M, 0)⟩, hMS⟩ : S) ∈ J := by
    have hbr : ⁅(⟨⟨(0, (e8SpinorGen 7 8).mulVec «φ»)⟩, hactS⟩ : S), ⟨⟨(0, «φ»)⟩, hφS⟩⁆ ∈ J :=
      J.lie_mem hφJ
    have heqS : ⁅(⟨⟨(0, (e8SpinorGen 7 8).mulVec «φ»)⟩, hactS⟩ : S),
        (⟨⟨(0, «φ»)⟩, hφS⟩ : S)⁆ = ⟨⟨(M, 0)⟩, hMS⟩ := Subtype.ext hM_eq
    rwa [heqS] at hbr
  have hM78_ne : M.1 7 8 ≠ 0 := by
    dsimp [M]
    simp only [e8SpinorBilin, Matrix.of_apply, Matrix.mulVec_mulVec,
      (e8_128_clifford_so16_comm_and_killing60 (by decide : (7 : Fin 16) ≠ 8)).2.2.2.2.2.1,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hpos : 0 < dotProduct «φ» «φ» := by
      have hne : (⟨(0, «φ»)⟩ : E8Compact) ≠ 0 := fun hz ↦
        hφ_ne (congrArg (fun u : E8Compact ↦ u.val.2) hz)
      have hp := e8Inner_pos_of_ne_zero hne
      unfold e8Inner at hp; simpa [Submodule.coe_zero] using hp
    linarith
  let j78 : S := ⟨e8BosElem 7 8, bos_f4 7 8 (by decide) (by decide)⟩
  let j79 : S := ⟨e8BosElem 7 9, bos_f4 7 9 (by decide) (by decide)⟩
  let j810 : S := ⟨e8BosElem 8 10, bos_f4 8 10 (by decide) (by decide)⟩
  let j911 : S := ⟨e8BosElem 9 11, bos_f4 9 11 (by decide) (by decide)⟩
  have hprojJ : ⁅j911, ⁅j810, ⁅j79, ⟨⟨(M, 0)⟩, hMS⟩ + ⁅j78, ⁅j78, ⟨⟨(M, 0)⟩, hMS⟩⁆⁆⁆⁆⁆ ∈ J :=
    J.lie_mem (J.lie_mem (J.lie_mem (J.add_mem hMJ (J.lie_mem (J.lie_mem hMJ)))))
  have hproj_eq :
      ⁅j911, ⁅j810, ⁅j79, (⟨⟨(M, 0)⟩, hMS⟩ : S) + ⁅j78, ⁅j78, (⟨⟨(M, 0)⟩, hMS⟩ : S)⁆⁆⁆⁆⁆ =
      (M.1 7 8) • (⟨e8BosElem 10 11, bos_f4 10 11 (by decide) (by decide)⟩ : S) :=
    Subtype.ext (so16_proj_10_11 M)
  rw [hproj_eq] at hprojJ
  have hsc := J.smul_mem (M.1 7 8)⁻¹ hprojJ
  rwa [smul_smul, inv_mul_cancel₀ hM78_ne, one_smul] at hsc

-- Shared splitting of `x ∈ J` into spinor and bosonic parts via `ad4_add_ad2_J78`:
private lemma subalg_split_ideal_mem {S : LieSubalgebra ℝ E8Compact}
    (hf4 : f4Subalgebra ≤ S) (J : LieIdeal ℝ S) {x : S} (hxJ : x ∈ J) :
    ∃ (hspS : (⟨(0, x.1.val.2)⟩ : E8Compact) ∈ S)
      (hsoS : (⟨(x.1.val.1, 0)⟩ : E8Compact) ∈ S),
      (⟨⟨(0, x.1.val.2)⟩, hspS⟩ : S) ∈ J ∧ (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : S) ∈ J := by
  have hj78S : e8BosElem 7 8 ∈ S := hf4 ((mem_f4Subalgebra_iff _).mpr ⟨fun μ ν _ ↦ by
    change (so16Elem 7 8).1 μ ν = 0; rw [so16Elem_apply]
    have n1 : ¬ (μ = 7 ∧ ν = 8) := by rintro ⟨rfl, _⟩; omega
    have n2 : ¬ (μ = 8 ∧ ν = 7) := by rintro ⟨rfl, _⟩; omega
    simp [n1, n2], fun _ _ _ ↦ rfl⟩)
  let j78 : S := ⟨e8BosElem 7 8, hj78S⟩
  have hPJ : ⁅j78, ⁅j78, ⁅j78, ⁅j78, x⁆⁆ + x⁆⁆ ∈ J :=
    J.lie_mem (J.lie_mem (J.add_mem (J.lie_mem (J.lie_mem hxJ)) hxJ))
  have hspJ := J.smul_mem (-16 / 3 : ℝ) hPJ
  have hsp_val : ((-16 / 3 : ℝ) • ⁅j78, ⁅j78, ⁅j78, ⁅j78, x⁆⁆ + x⁆⁆).1 = ⟨(0, x.1.val.2)⟩ := by
    change (-16 / 3 : ℝ) • ⁅e8BosElem 7 8,
      ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, ⁅e8BosElem 7 8, x.1⁆⁆ + x.1⁆⁆ = _
    rw [ad4_add_ad2_J78]
    apply E8Compact.ext; apply Prod.ext; · simp
    ext k; simp only [e8Compact_smul_val, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  have hspS : (⟨(0, x.1.val.2)⟩ : E8Compact) ∈ S :=
    hsp_val ▸ ((-16 / 3 : ℝ) • ⁅j78, ⁅j78, ⁅j78, ⁅j78, x⁆⁆ + x⁆⁆).2
  have hspJ' : (⟨⟨(0, x.1.val.2)⟩, hspS⟩ : S) ∈ J := by
    have heq : (⟨⟨(0, x.1.val.2)⟩, hspS⟩ : S) =
        (-16 / 3 : ℝ) • ⁅j78, ⁅j78, ⁅j78, ⁅j78, x⁆⁆ + x⁆⁆ := by
      apply Subtype.ext; exact hsp_val.symm
    rw [heq]; exact hspJ
  have hso_val : (x - ⟨⟨(0, x.1.val.2)⟩, hspS⟩).1 = ⟨(x.1.val.1, 0)⟩ := by
    change x.1 - ⟨(0, x.1.val.2)⟩ = _; apply E8Compact.ext; apply Prod.ext <;> simp
  have hsoS : (⟨(x.1.val.1, 0)⟩ : E8Compact) ∈ S := hso_val ▸ (x - ⟨⟨(0, x.1.val.2)⟩, hspS⟩).2
  have hsoJ' : (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : S) ∈ J := by
    have heq : (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : S) = x - ⟨⟨(0, x.1.val.2)⟩, hspS⟩ := by
      apply Subtype.ext; exact hso_val.symm
    rw [heq]; exact J.sub_mem hxJ hspJ'
  exact ⟨hspS, hsoS, hspJ', hsoJ'⟩

-- Ideal simplicity of `f4Subalgebra`, `e6Subalgebra`, `e7Subalgebra`:
private theorem f4Subalgebra_ideal_dichotomy (J : LieIdeal ℝ f4Subalgebra) :
    J = ⊥ ∨ J = ⊤ := by
  classical
  by_cases hbot : J = ⊥; · exact Or.inl hbot
  right
  have hex : ∃ x : f4Subalgebra, x ∈ J ∧ x ≠ 0 := by
    by_contra hall; push Not at hall; apply hbot; rw [eq_bot_iff]
    intro x hx; rw [LieSubmodule.mem_bot]; exact hall x hx
  obtain ⟨x, hxJ, hx_ne⟩ := hex
  obtain ⟨hspS, hsoS, hspJ, hsoJ⟩ := subalg_split_ideal_mem le_rfl J hxJ
  have hex_spin : ∃ («φ» : (Fin 8 × Fin 16) → ℝ) (hφS : (⟨(0, «φ»)⟩ : E8Compact) ∈ f4Subalgebra),
      (⟨⟨(0, «φ»)⟩, hφS⟩ : f4Subalgebra) ∈ J ∧ «φ» ≠ 0 := by
    by_cases hψ : x.1.val.2 ≠ 0
    · exact ⟨x.1.val.2, hspS, hspJ, hψ⟩
    · push Not at hψ
      have hA_ne : x.1.val.1 ≠ 0 := fun hA0 ↦
        hx_ne (Subtype.ext (E8Compact.ext (Prod.ext hA0 hψ)))
      have hex_s : ∃ s : Fin 16, e8SpinorAct x.1.val.1.1 (Pi.single (0, s) 1) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA_ne (e6_bos_spinor_faithful (f4Subalgebra_le_e6Subalgebra hsoS) hall)
      obtain ⟨s, hs_ne⟩ := hex_s
      let es : f4Subalgebra := f4RawVec (Sum.inr s)
      have hbrJ : -⁅es, ⟨⟨(x.1.val.1, 0)⟩, hsoS⟩⁆ ∈ J := J.neg_mem (J.lie_mem hsoJ)
      have hbr_val : (-⁅es, (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : f4Subalgebra)⁆).1 =
          ⟨(0, e8SpinorAct x.1.val.1.1 (Pi.single (0, s) 1))⟩ := by
        change -⁅e8SpinElem (0, s), (⟨(x.1.val.1, 0)⟩ : E8Compact)⁆ = _
        apply E8Compact.ext; apply Prod.ext
        · apply Subtype.ext
          have hb0 : (e8SpinorBilin (Pi.single ((0 : Fin 8), s) 1) 0).1 = 0 := by
            change (e8SpinorBilinLin _ 0).1 = 0; rw [map_zero]; rfl
          change -(((0 : Matrix (Fin 16) (Fin 16) ℝ) * x.1.val.1.1 - x.1.val.1.1 * 0) +
            (-1 : ℝ) • (e8SpinorBilin (Pi.single (0, s) 1) 0).1) = 0
          rw [hb0]; simp
        · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) 0 = 0 := by
            change e8SpinorActLin 0 0 = 0; rw [map_zero]
          change -(e8SpinorAct 0 0 - e8SpinorAct x.1.val.1.1 (Pi.single (0, s) 1)) = _
          rw [ha0, zero_sub, neg_neg]
      have hmemS := hbr_val ▸ (-⁅es, (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : f4Subalgebra)⁆).2
      refine ⟨_, hmemS, ?_, hs_ne⟩
      convert hbrJ using 1
      apply Subtype.ext; exact hbr_val.symm
  obtain ⟨«φ», hφS, hφJ, hφ_ne⟩ := hex_spin
  have h10_11 := subalg_spinor_to_10_11 le_rfl J hφS hφJ hφ_ne
  obtain ⟨hge7J, hspinJ⟩ := subalg_gen_ge7_and_spinors le_rfl J h10_11
  have hall : ∀ idx : F4Idx, f4RawVec idx ∈ J := by
    rintro (p | s)
    · have hp2 : 7 ≤ p.1.2.val := by have := p.2.1; have : p.1.1.val < p.1.2.val := p.2.2; omega
      exact hge7J p.1.1 p.1.2 (f4RawVec (Sum.inl p)).2 p.2.1 hp2
    · exact hspinJ _ (f4RawVec (Sum.inr s)).2
  rw [eq_top_iff]; intro y _
  have hy_eq : y = ∑ k : Fin 52, (f4Basis.repr y k) • f4Basis k := (f4Basis.sum_repr y).symm
  rw [hy_eq]
  refine J.sum_mem fun k _ ↦ J.smul_mem _ ?_
  simp only [f4Basis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hall _

private theorem e6Subalgebra_ideal_dichotomy (J : LieIdeal ℝ e6Subalgebra) :
    J = ⊥ ∨ J = ⊤ := by
  classical
  by_cases hbot : J = ⊥; · exact Or.inl hbot
  right
  have hex : ∃ x : e6Subalgebra, x ∈ J ∧ x ≠ 0 := by
    by_contra hall; push Not at hall; apply hbot; rw [eq_bot_iff]
    intro x hx; rw [LieSubmodule.mem_bot]; exact hall x hx
  obtain ⟨x, hxJ, hx_ne⟩ := hex
  obtain ⟨hspS, hsoS, hspJ, hsoJ⟩ :=
    subalg_split_ideal_mem f4Subalgebra_le_e6Subalgebra J hxJ
  have hex_spin : ∃ («φ» : (Fin 8 × Fin 16) → ℝ) (hφS : (⟨(0, «φ»)⟩ : E8Compact) ∈ e6Subalgebra),
      (⟨⟨(0, «φ»)⟩, hφS⟩ : e6Subalgebra) ∈ J ∧ «φ» ≠ 0 := by
    by_cases hψ : x.1.val.2 ≠ 0
    · exact ⟨x.1.val.2, hspS, hspJ, hψ⟩
    · push Not at hψ
      have hA_ne : x.1.val.1 ≠ 0 := fun hA0 ↦
        hx_ne (Subtype.ext (E8Compact.ext (Prod.ext hA0 hψ)))
      have hex_s : ∃ s : Fin 16, e8SpinorAct x.1.val.1.1 (Pi.single (0, s) 1) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA_ne (e6_bos_spinor_faithful hsoS hall)
      obtain ⟨s, hs_ne⟩ := hex_s
      let es : e6Subalgebra := ⟨(f4RawVec (Sum.inr s)).1,
        f4Subalgebra_le_e6Subalgebra (f4RawVec (Sum.inr s)).2⟩
      have hbrJ : -⁅es, ⟨⟨(x.1.val.1, 0)⟩, hsoS⟩⁆ ∈ J := J.neg_mem (J.lie_mem hsoJ)
      have hbr_val : (-⁅es, (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : e6Subalgebra)⁆).1 =
          ⟨(0, e8SpinorAct x.1.val.1.1 (Pi.single (0, s) 1))⟩ := by
        change -⁅e8SpinElem (0, s), (⟨(x.1.val.1, 0)⟩ : E8Compact)⁆ = _
        apply E8Compact.ext; apply Prod.ext
        · apply Subtype.ext
          have hb0 : (e8SpinorBilin (Pi.single ((0 : Fin 8), s) 1) 0).1 = 0 := by
            change (e8SpinorBilinLin _ 0).1 = 0; rw [map_zero]; rfl
          change -(((0 : Matrix (Fin 16) (Fin 16) ℝ) * x.1.val.1.1 - x.1.val.1.1 * 0) +
            (-1 : ℝ) • (e8SpinorBilin (Pi.single (0, s) 1) 0).1) = 0
          rw [hb0]; simp
        · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) 0 = 0 := by
            change e8SpinorActLin 0 0 = 0; rw [map_zero]
          change -(e8SpinorAct 0 0 - e8SpinorAct x.1.val.1.1 (Pi.single (0, s) 1)) = _
          rw [ha0, zero_sub, neg_neg]
      have hmemS := hbr_val ▸ (-⁅es, (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : e6Subalgebra)⁆).2
      refine ⟨_, hmemS, ?_, hs_ne⟩
      convert hbrJ using 1
      apply Subtype.ext; exact hbr_val.symm
  obtain ⟨«φ», hφS, hφJ, hφ_ne⟩ := hex_spin
  have h10_11 := subalg_spinor_to_10_11 f4Subalgebra_le_e6Subalgebra J hφS hφJ hφ_ne
  obtain ⟨hge7J, hspinJ⟩ := subalg_gen_ge7_and_spinors f4Subalgebra_le_e6Subalgebra J h10_11
  -- Generate `e8BosElem 0 b ∈ J` (`7 ≤ b`) via `[e8BosElem 0 10, e8BosElem 10 b]`:
  have h0_ge7 : ∀ (b : Fin 16) (hb7 : 7 ≤ b.val) (hbS : e8BosElem 0 b ∈ e6Subalgebra),
      (⟨e8BosElem 0 b, hbS⟩ : e6Subalgebra) ∈ J := fun b hb7 hbS ↦ by
    have h0_10S : e8BosElem 0 10 ∈ e6Subalgebra :=
      (e6RawVec (Sum.inr (Sum.inl ⟨(0, 10), Or.inl rfl, Or.inr (by decide), by decide⟩))).2
    by_cases hb10 : b = 10
    · subst hb10
      have h0_11S : e8BosElem 0 11 ∈ e6Subalgebra :=
        (e6RawVec (Sum.inr (Sum.inl ⟨(0, 11), Or.inl rfl, Or.inr (by decide), by decide⟩))).2
      have h11_10S : e8BosElem 11 10 ∈ e6Subalgebra :=
        f4Subalgebra_le_e6Subalgebra ((mem_f4Subalgebra_iff _).mpr
          ⟨fun μ ν _ ↦ by
            change (so16Elem 11 10).1 μ ν = 0; rw [so16Elem_apply]
            have n1 : ¬ (μ = 11 ∧ ν = 10) := by rintro ⟨rfl, _⟩; omega
            have n2 : ¬ (μ = 10 ∧ ν = 11) := by rintro ⟨rfl, _⟩; omega
            simp [n1, n2], fun _ _ _ ↦ rfl⟩)
      have hbr : ⁅(⟨e8BosElem 0 11, h0_11S⟩ : e6Subalgebra),
          (⟨e8BosElem 11 10, h11_10S⟩ : e6Subalgebra)⁆ ∈ J :=
        J.lie_mem (hge7J 11 10 _ (by decide) (by decide))
      have heq : ⁅(⟨e8BosElem 0 11, h0_11S⟩ : e6Subalgebra),
          (⟨e8BosElem 11 10, h11_10S⟩ : e6Subalgebra)⁆ = ⟨e8BosElem 0 10, hbS⟩ := by
        apply Subtype.ext; change ⁅e8BosElem 0 11, e8BosElem 11 10⁆ = e8BosElem 0 10
        rw [bracket_e8BosElem]; simp
      rwa [heq] at hbr
    · have h10bS : e8BosElem 10 b ∈ e6Subalgebra := f4Subalgebra_le_e6Subalgebra
        ((mem_f4Subalgebra_iff _).mpr ⟨fun μ ν _ ↦ by
          change (so16Elem 10 b).1 μ ν = 0; rw [so16Elem_apply]
          have n1 : ¬ (μ = 10 ∧ ν = b) := by rintro ⟨rfl, _⟩; omega
          have n2 : ¬ (μ = b ∧ ν = 10) := by rintro ⟨rfl, _⟩; omega
          simp [n1, n2], fun _ _ _ ↦ rfl⟩)
      have hbr : ⁅(⟨e8BosElem 0 10, h0_10S⟩ : e6Subalgebra), ⟨e8BosElem 10 b, h10bS⟩⁆ ∈ J :=
        J.lie_mem (hge7J 10 b h10bS (by decide) hb7)
      have heq : ⁅(⟨e8BosElem 0 10, h0_10S⟩ : e6Subalgebra),
          (⟨e8BosElem 10 b, h10bS⟩ : e6Subalgebra)⁆ = ⟨e8BosElem 0 b, hbS⟩ := by
        apply Subtype.ext; change ⁅e8BosElem 0 10, e8BosElem 10 b⁆ = e8BosElem 0 b
        rw [bracket_e8BosElem]; simp [Ne.symm hb10, show (0 : Fin 16) ≠ b by omega]
      rwa [heq] at hbr
  -- Generate `j6Elem ∈ J` via `e8BosElem 0 15 - 2 • ⁅e8SpinElem (0, 0), e8SpinElem (1, 0)⁆`:
  have hj6S : j6Elem ∈ e6Subalgebra := (mem_e6Subalgebra_iff _).mpr
    ⟨fun μ ν _ ↦ by simp [j6Elem, e8BosElem], fun _ _ _ ↦ by simp [j6Elem, e8BosElem]⟩
  have hj6J : (⟨j6Elem, hj6S⟩ : e6Subalgebra) ∈ J := by
    let e00 : e6Subalgebra := e6RawVec (Sum.inr (Sum.inr (0, 0)))
    let e10 : e6Subalgebra := e6RawVec (Sum.inr (Sum.inr (1, 0)))
    have h0_15S : e8BosElem 0 15 ∈ e6Subalgebra :=
      (e6RawVec (Sum.inr (Sum.inl ⟨(0, 15), Or.inl rfl, Or.inr (by decide), by decide⟩))).2
    have hcombJ : (⟨e8BosElem 0 15, h0_15S⟩ : e6Subalgebra) - (2 : ℝ) • ⁅e00, e10⁆ ∈ J :=
      J.sub_mem (h0_ge7 15 (by decide) h0_15S) (J.smul_mem 2 (J.lie_mem (hspinJ _ e10.2)))
    have heq : (⟨e8BosElem 0 15, h0_15S⟩ : e6Subalgebra) - (2 : ℝ) • ⁅e00, e10⁆ =
        ⟨j6Elem, hj6S⟩ := by
      apply Subtype.ext
      change e8BosElem 0 15 - (2 : ℝ) • ⁅e8SpinElem (0, 0), e8SpinElem (1, 0)⁆ = j6Elem
      rw [bracket_spinElem_00_u0.1]; module
    rwa [heq] at hcombJ
  have hall : ∀ idx : E6Idx, e6RawVec idx ∈ J := by
    rintro (⟨⟩ | p | us)
    · have he : e6RawVec (Sum.inl ()) =
          (1 / Real.sqrt 3) • (⟨j6Elem, hj6S⟩ : e6Subalgebra) := Subtype.ext rfl
      rw [he]; exact J.smul_mem _ hj6J
    · rcases p.2.1 with hp0 | hp7
      · have hp1 : p.1.1 = 0 := Fin.ext hp0
        have hp2 : 7 ≤ p.1.2.val := by
          rcases p.2.2.1 with h0 | h7; · exfalso; have := p.2.2.2; omega
          · exact h7
        have heq_p : (e6RawVec (Sum.inr (Sum.inl p))) =
            ⟨e8BosElem 0 p.1.2, hp1 ▸ (e6RawVec (Sum.inr (Sum.inl p))).2⟩ := by
          apply Subtype.ext; simp [e6RawVec, hp1]
        rw [heq_p]; exact h0_ge7 p.1.2 hp2 _
      · have hp2 : 7 ≤ p.1.2.val := by have : p.1.1.val < p.1.2.val := p.2.2.2; omega
        exact hge7J p.1.1 p.1.2 _ hp7 hp2
    · exact hspinJ _ (e6RawVec (Sum.inr (Sum.inr us))).2
  rw [eq_top_iff]; intro y _
  have hy_eq : y = ∑ k : Fin 78, (e6Basis.repr y k) • e6Basis k := (e6Basis.sum_repr y).symm
  rw [hy_eq]
  refine J.sum_mem fun k _ ↦ J.smul_mem _ ?_
  simp only [e6Basis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hall _

private theorem e7Subalgebra_ideal_dichotomy (J : LieIdeal ℝ e7Subalgebra) :
    J = ⊥ ∨ J = ⊤ := by
  classical
  by_cases hbot : J = ⊥; · exact Or.inl hbot
  right
  have hf4_e7 : f4Subalgebra ≤ e7Subalgebra :=
    f4Subalgebra_le_e6Subalgebra.trans e6Subalgebra_le_e7Subalgebra
  have hex : ∃ x : e7Subalgebra, x ∈ J ∧ x ≠ 0 := by
    by_contra hall; push Not at hall; apply hbot; rw [eq_bot_iff]
    intro x hx; rw [LieSubmodule.mem_bot]; exact hall x hx
  obtain ⟨x, hxJ, hx_ne⟩ := hex
  obtain ⟨hspS, hsoS, hspJ, hsoJ⟩ := subalg_split_ideal_mem hf4_e7 J hxJ
  have hex_spin : ∃ («φ» : (Fin 8 × Fin 16) → ℝ) (hφS : (⟨(0, «φ»)⟩ : E8Compact) ∈ e7Subalgebra),
      (⟨⟨(0, «φ»)⟩, hφS⟩ : e7Subalgebra) ∈ J ∧ «φ» ≠ 0 := by
    by_cases hψ : x.1.val.2 ≠ 0
    · exact ⟨x.1.val.2, hspS, hspJ, hψ⟩
    · push Not at hψ
      have hA_ne : x.1.val.1 ≠ 0 := fun hA0 ↦
        hx_ne (Subtype.ext (E8Compact.ext (Prod.ext hA0 hψ)))
      have hex_us : ∃ (u : Fin 8) (s : Fin 16),
          u.val < 3 ∧ e8SpinorAct x.1.val.1.1 (Pi.single (u, s) 1) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hA_ne (e7_bos_spinor_faithful hsoS (fun u s hu ↦ hall u s hu))
      obtain ⟨u, s, hu3, hus_ne⟩ := hex_us
      let eus : e7Subalgebra := e7RawVec (Sum.inr (Sum.inr (⟨u.val, by omega⟩, s)))
      have hbrJ : -⁅eus, ⟨⟨(x.1.val.1, 0)⟩, hsoS⟩⁆ ∈ J := J.neg_mem (J.lie_mem hsoJ)
      have hbr_val : (-⁅eus, (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : e7Subalgebra)⁆).1 =
          ⟨(0, e8SpinorAct x.1.val.1.1 (Pi.single (u, s) 1))⟩ := by
        change -⁅e8SpinElem (u, s), (⟨(x.1.val.1, 0)⟩ : E8Compact)⁆ = _
        apply E8Compact.ext; apply Prod.ext
        · apply Subtype.ext
          have hb0 : (e8SpinorBilin (Pi.single (u, s) 1) 0).1 = 0 := by
            change (e8SpinorBilinLin _ 0).1 = 0; rw [map_zero]; rfl
          change -(((0 : Matrix (Fin 16) (Fin 16) ℝ) * x.1.val.1.1 - x.1.val.1.1 * 0) +
            (-1 : ℝ) • (e8SpinorBilin (Pi.single (u, s) 1) 0).1) = 0
          rw [hb0]; simp
        · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) 0 = 0 := by
            change e8SpinorActLin 0 0 = 0; rw [map_zero]
          change -(e8SpinorAct 0 0 - e8SpinorAct x.1.val.1.1 (Pi.single (u, s) 1)) = _
          rw [ha0, zero_sub, neg_neg]
      have hmemS := hbr_val ▸ (-⁅eus, (⟨⟨(x.1.val.1, 0)⟩, hsoS⟩ : e7Subalgebra)⁆).2
      refine ⟨_, hmemS, ?_, hus_ne⟩
      convert hbrJ using 1
      apply Subtype.ext; exact hbr_val.symm
  obtain ⟨«φ», hφS, hφJ, hφ_ne⟩ := hex_spin
  have h10_11 := subalg_spinor_to_10_11 hf4_e7 J hφS hφJ hφ_ne
  obtain ⟨hge7J, hspinJ⟩ := subalg_gen_ge7_and_spinors hf4_e7 J h10_11
  have bos_e7 : ∀ a b : Fin 16, (a.val < 3 ∨ 7 ≤ a.val) → (b.val < 3 ∨ 7 ≤ b.val) →
      e8BosElem a b ∈ e7Subalgebra := fun a b ha hb ↦
    (mem_e7Subalgebra_iff _).mpr ⟨fun μ ν hμ ↦ by
      have ha' : ¬ (3 ≤ a.val ∧ a.val ≤ 6) := by rcases ha with h | h <;> omega
      have hb' : ¬ (3 ≤ b.val ∧ b.val ≤ 6) := by rcases hb with h | h <;> omega
      have hn : ∀ i j : Fin 16, 3 ≤ i.val ∧ i.val ≤ 6 → (so16Elem a b).1 i j = 0 :=
        fun i j hi ↦ by
          rw [so16Elem_apply]
          have n1 : ¬ (i = a ∧ j = b) := fun ⟨rfl, _⟩ ↦ ha' hi
          have n2 : ¬ (i = b ∧ j = a) := fun ⟨rfl, _⟩ ↦ hb' hi
          simp [n1, n2]
      change (so16Elem a b).1 μ ν =
        (so16Elem a b).1 3 4 * _ + (so16Elem a b).1 3 5 * _ + (so16Elem a b).1 3 6 * _
      rw [hn μ ν hμ, hn 3 4 ⟨by decide, by decide⟩, hn 3 5 ⟨by decide, by decide⟩,
          hn 3 6 ⟨by decide, by decide⟩]; ring, fun _ _ _ ↦ rfl⟩
  -- Generate `e8BosElem a b ∈ J` for `a < 3` and `7 ≤ b`:
  have hlt3_ge7 : ∀ (a b : Fin 16) (ha3 : a.val < 3) (hb7 : 7 ≤ b.val)
      (habS : e8BosElem a b ∈ e7Subalgebra), (⟨e8BosElem a b, habS⟩ : e7Subalgebra) ∈ J := by
    intro a b ha3 hb7 habS
    by_cases hb10 : b = 10
    · subst hb10
      have ha11S := bos_e7 a 11 (Or.inl ha3) (Or.inr (by decide))
      have h1110S := bos_e7 11 10 (Or.inr (by decide)) (Or.inr (by decide))
      have hbr : ⁅(⟨e8BosElem a 11, ha11S⟩ : e7Subalgebra),
          (⟨e8BosElem 11 10, h1110S⟩ : e7Subalgebra)⁆ ∈ J :=
        J.lie_mem (hge7J 11 10 _ (by decide) (by decide))
      have heq : ⁅(⟨e8BosElem a 11, ha11S⟩ : e7Subalgebra),
          (⟨e8BosElem 11 10, h1110S⟩ : e7Subalgebra)⁆ = ⟨e8BosElem a 10, habS⟩ := by
        apply Subtype.ext; change ⁅e8BosElem a 11, e8BosElem 11 10⁆ = e8BosElem a 10
        rw [bracket_e8BosElem]
        simp [show a ≠ 11 by omega, show a ≠ 10 by omega, show ¬ ((11 : Fin 16) = 10) by decide]
      rwa [heq] at hbr
    · have ha10S := bos_e7 a 10 (Or.inl ha3) (Or.inr (by decide))
      have h10bS := bos_e7 10 b (Or.inr (by decide)) (Or.inr hb7)
      have hbr : ⁅(⟨e8BosElem a 10, ha10S⟩ : e7Subalgebra),
          (⟨e8BosElem 10 b, h10bS⟩ : e7Subalgebra)⁆ ∈ J :=
        J.lie_mem (hge7J 10 b _ (by decide) hb7)
      have heq : ⁅(⟨e8BosElem a 10, ha10S⟩ : e7Subalgebra),
          (⟨e8BosElem 10 b, h10bS⟩ : e7Subalgebra)⁆ = ⟨e8BosElem a b, habS⟩ := by
        apply Subtype.ext; change ⁅e8BosElem a 10, e8BosElem 10 b⁆ = e8BosElem a b
        rw [bracket_e8BosElem]
        simp [Ne.symm hb10, show a ≠ 10 by omega, show a ≠ b by omega]
      rwa [heq] at hbr
  -- Generate `e8BosElem a b ∈ J` for `a < 3` and `b < 3`:
  have hlt3_lt3 : ∀ (a b : Fin 16) (ha3 : a.val < 3) (hb3 : b.val < 3) (hab : a < b)
      (habS : e8BosElem a b ∈ e7Subalgebra), (⟨e8BosElem a b, habS⟩ : e7Subalgebra) ∈ J := by
    intro a b ha3 hb3 hab habS
    have ha10S := bos_e7 a 10 (Or.inl ha3) (Or.inr (by decide))
    have h10bS := bos_e7 10 b (Or.inr (by decide)) (Or.inl hb3)
    have hbr : ⁅(⟨e8BosElem a 10, ha10S⟩ : e7Subalgebra),
        (⟨e8BosElem 10 b, h10bS⟩ : e7Subalgebra)⁆ ∈ J := by
      have hsw : (⟨e8BosElem 10 b, h10bS⟩ : e7Subalgebra) =
          -(⟨e8BosElem b 10, bos_e7 b 10 (Or.inl hb3) (Or.inr (by decide))⟩ : e7Subalgebra) :=
        Subtype.ext (e8BosElem_swap b 10)
      rw [hsw, lie_neg]; exact J.neg_mem (J.lie_mem (hlt3_ge7 b 10 hb3 (by decide) _))
    have heq : ⁅(⟨e8BosElem a 10, ha10S⟩ : e7Subalgebra),
        (⟨e8BosElem 10 b, h10bS⟩ : e7Subalgebra)⁆ = ⟨e8BosElem a b, habS⟩ := by
      apply Subtype.ext; change ⁅e8BosElem a 10, e8BosElem 10 b⁆ = e8BosElem a b
      rw [bracket_e8BosElem]
      simp [hab.ne, show a ≠ 10 by omega, show (10 : Fin 16) ≠ b by omega]
    rwa [heq] at hbr
  -- Generate `r1Elem, r2Elem, r3Elem ∈ J` via `bracket_spinElem_00_u0`:
  have hrS : ∀ t : Fin 3, rElemFin3 t ∈ e7Subalgebra := fun t ↦ (mem_e7Subalgebra_iff _).mpr
    ⟨fun μ ν _ ↦ by fin_cases t <;> simp [rElemFin3, r1Elem, r2Elem, r3Elem, e8BosElem],
     fun _ _ _ ↦ by fin_cases t <;> simp [rElemFin3, r1Elem, r2Elem, r3Elem, e8BosElem]⟩
  have hrJ : ∀ t : Fin 3, (⟨rElemFin3 t, hrS t⟩ : e7Subalgebra) ∈ J := fun t ↦ by
    let e00 : e7Subalgebra := e7RawVec (Sum.inr (Sum.inr (0, 0)))
    let e10 : e7Subalgebra := e7RawVec (Sum.inr (Sum.inr (1, 0)))
    let e20 : e7Subalgebra := e7RawVec (Sum.inr (Sum.inr (2, 0)))
    let e30 : e7Subalgebra := e7RawVec (Sum.inr (Sum.inr (3, 0)))
    fin_cases t
    · have h015S := bos_e7 0 15 (Or.inl (by decide)) (Or.inr (by decide))
      have h12S := bos_e7 1 2 (Or.inl (by decide)) (Or.inl (by decide))
      have hcombJ : (⟨e8BosElem 0 15, h015S⟩ : e7Subalgebra) -
          (⟨e8BosElem 1 2, h12S⟩ : e7Subalgebra) - (2 : ℝ) • ⁅e00, e10⁆ ∈ J :=
        J.sub_mem (J.sub_mem (hlt3_ge7 0 15 (by decide) (by decide) _)
          (hlt3_lt3 1 2 (by decide) (by decide) (by decide) _))
          (J.smul_mem 2 (J.lie_mem (hspinJ _ e10.2)))
      have heq : (⟨e8BosElem 0 15, h015S⟩ : e7Subalgebra) -
          (⟨e8BosElem 1 2, h12S⟩ : e7Subalgebra) - (2 : ℝ) • ⁅e00, e10⁆ =
            ⟨rElemFin3 0, hrS 0⟩ := by
        apply Subtype.ext
        change e8BosElem 0 15 - e8BosElem 1 2 -
          (2 : ℝ) • ⁅e8SpinElem (0, 0), e8SpinElem (1, 0)⁆ = r1Elem
        rw [bracket_spinElem_00_u0.1]; dsimp [j6Elem, r1Elem]; module
      rwa [heq] at hcombJ
    · have h02S := bos_e7 0 2 (Or.inl (by decide)) (Or.inl (by decide))
      have h115S := bos_e7 1 15 (Or.inl (by decide)) (Or.inr (by decide))
      have hcombJ : (⟨e8BosElem 0 2, h02S⟩ : e7Subalgebra) +
          (⟨e8BosElem 1 15, h115S⟩ : e7Subalgebra) - (2 : ℝ) • ⁅e00, e20⁆ ∈ J :=
        J.sub_mem (J.add_mem (hlt3_lt3 0 2 (by decide) (by decide) (by decide) _)
          (hlt3_ge7 1 15 (by decide) (by decide) _))
          (J.smul_mem 2 (J.lie_mem (hspinJ _ e20.2)))
      have heq : (⟨e8BosElem 0 2, h02S⟩ : e7Subalgebra) +
          (⟨e8BosElem 1 15, h115S⟩ : e7Subalgebra) - (2 : ℝ) • ⁅e00, e20⁆ =
            ⟨rElemFin3 1, hrS 1⟩ := by
        apply Subtype.ext
        change e8BosElem 0 2 + e8BosElem 1 15 -
          (2 : ℝ) • ⁅e8SpinElem (0, 0), e8SpinElem (2, 0)⁆ = r2Elem
        rw [bracket_spinElem_00_u0.2.1]; module
      rwa [heq] at hcombJ
    · have h01S := bos_e7 0 1 (Or.inl (by decide)) (Or.inl (by decide))
      have h215S := bos_e7 2 15 (Or.inl (by decide)) (Or.inr (by decide))
      have hcombJ : -(⟨e8BosElem 0 1, h01S⟩ : e7Subalgebra) +
          (⟨e8BosElem 2 15, h215S⟩ : e7Subalgebra) - (2 : ℝ) • ⁅e00, e30⁆ ∈ J :=
        J.sub_mem (J.add_mem (J.neg_mem (hlt3_lt3 0 1 (by decide) (by decide) (by decide) _))
          (hlt3_ge7 2 15 (by decide) (by decide) _))
          (J.smul_mem 2 (J.lie_mem (hspinJ _ e30.2)))
      have heq : -(⟨e8BosElem 0 1, h01S⟩ : e7Subalgebra) +
          (⟨e8BosElem 2 15, h215S⟩ : e7Subalgebra) - (2 : ℝ) • ⁅e00, e30⁆ =
            ⟨rElemFin3 2, hrS 2⟩ := by
        apply Subtype.ext
        change -e8BosElem 0 1 + e8BosElem 2 15 -
          (2 : ℝ) • ⁅e8SpinElem (0, 0), e8SpinElem (3, 0)⁆ = r3Elem
        rw [bracket_spinElem_00_u0.2.2]; module
      rwa [heq] at hcombJ
  have hall : ∀ idx : E7Idx, e7RawVec idx ∈ J := by
    rintro (t | p | us)
    · have he : e7RawVec (Sum.inl t) =
          (1 / Real.sqrt 2) • (⟨rElemFin3 t, hrS t⟩ : e7Subalgebra) := Subtype.ext rfl
      rw [he]; exact J.smul_mem _ (hrJ t)
    · rcases p.2.1 with hp3 | hp7
      · rcases p.2.2.1 with hq3 | hq7
        · exact hlt3_lt3 p.1.1 p.1.2 hp3 hq3 p.2.2.2 _
        · exact hlt3_ge7 p.1.1 p.1.2 hp3 hq7 _
      · have hq7 : 7 ≤ p.1.2.val := by have : p.1.1.val < p.1.2.val := p.2.2.2; omega
        exact hge7J p.1.1 p.1.2 _ hp7 hq7
    · exact hspinJ _ (e7RawVec (Sum.inr (Sum.inr us))).2
  rw [eq_top_iff]; intro y _
  have hy_eq : y = ∑ k : Fin 133, (e7Basis.repr y k) • e7Basis k := (e7Basis.sum_repr y).symm
  rw [hy_eq]
  refine J.sum_mem fun k _ ↦ J.smul_mem _ ?_
  simp only [e7Basis, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hall _

private lemma f4Subalgebra_nonabelian : ∃ x y : f4Subalgebra, ⁅x, y⁆ ≠ 0 :=
  nonabelian_of_two_le_and_simple f4Basis (by decide) f4Subalgebra_ideal_dichotomy

private lemma e6Subalgebra_nonabelian : ∃ x y : e6Subalgebra, ⁅x, y⁆ ≠ 0 :=
  nonabelian_of_two_le_and_simple e6Basis (by decide) e6Subalgebra_ideal_dichotomy

private lemma e7Subalgebra_nonabelian : ∃ x y : e7Subalgebra, ⁅x, y⁆ ≠ 0 :=
  nonabelian_of_two_le_and_simple e7Basis (by decide) e7Subalgebra_ideal_dichotomy

instance instIsSimpleLieAlgebraF4 : LieAlgebra.IsSimple ℝ f4Subalgebra where
  eq_bot_or_eq_top := f4Subalgebra_ideal_dichotomy
  non_abelian := fun hab ↦ by
    obtain ⟨x, y, hne⟩ := f4Subalgebra_nonabelian
    exact hne (hab.trivial x y)

instance instIsSimpleLieAlgebraE6 : LieAlgebra.IsSimple ℝ e6Subalgebra where
  eq_bot_or_eq_top := e6Subalgebra_ideal_dichotomy
  non_abelian := fun hab ↦ by
    obtain ⟨x, y, hne⟩ := e6Subalgebra_nonabelian
    exact hne (hab.trivial x y)

instance instIsSimpleLieAlgebraE7 : LieAlgebra.IsSimple ℝ e7Subalgebra where
  eq_bot_or_eq_top := e7Subalgebra_ideal_dichotomy
  non_abelian := fun hab ↦ by
    obtain ⟨x, y, hne⟩ := e7Subalgebra_nonabelian
    exact hne (hab.trivial x y)

/-- **AG3 (`F4CompactGroup`):** Compact connected centerless simple Lie group `F_4 ≤ U(52)`. -/
abbrev F4CompactGroup : Type := AdjointCompactGroup f4Basis

def f4IsCompactConnectedSimpleLieGroup : IsCompactConnectedSimpleLieGroup F4CompactGroup :=
  adjointIsCompactConnectedSimpleLieGroup f4Basis (by decide) (by decide)
    f4Basis_ad_skew f4Subalgebra_ideal_dichotomy f4Subalgebra_nonabelian
    CompactSimpleGaugeFamily.f4.toCentralQuotientDatum rfl

def f4FaithfulGaugeCarrier : FaithfulGaugeCarrier F4CompactGroup 52 :=
  adjointFaithfulGaugeCarrier f4Basis (by decide) (by decide)
    f4Basis_ad_skew f4Subalgebra_ideal_dichotomy f4Subalgebra_nonabelian
    CompactSimpleGaugeFamily.f4.toCentralQuotientDatum rfl

theorem f4CompactGroup_center_eq_bot : Subgroup.center F4CompactGroup = ⊥ :=
  adjointCompactGroup_center_eq_bot f4Basis f4Basis_ad_skew
    f4Subalgebra_ideal_dichotomy f4Subalgebra_nonabelian

theorem f4CompactGroup_normal_dichotomy
    (N : Subgroup F4CompactGroup) (hN : N.Normal) : N = ⊥ ∨ N = ⊤ :=
  adjointCompactGroup_normal_dichotomy f4Basis (by decide) (by decide)
    f4Basis_ad_skew f4Subalgebra_ideal_dichotomy f4Subalgebra_nonabelian N hN

/-- **AG3b (`f4_dim52_killingRatio_and_rate`):** `simpleLieDim = 52`, `killingRatio = 1`,
    `0 < afOneLoopStep13`, and `β ^ 416 * exp(-(β * δ))` even-box large-field suppression. -/
theorem f4_dim52_killingRatio_and_rate :
    simpleLieDim f4IsCompactConnectedSimpleLieGroup = 52 ∧
    killingRatio f4IsCompactConnectedSimpleLieGroup = 1 ∧
    0 < afOneLoopStep13 F4CompactGroup f4IsCompactConnectedSimpleLieGroup ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D F4CompactGroup f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ (52 : ℝ) -
              f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 416 * Real.exp (-(β * δ))) := by
  have hdim : simpleLieDim f4IsCompactConnectedSimpleLieGroup = 52 :=
    simpleLieDim_adjoint_eq f4Basis (by decide) (by decide)
      f4Basis_ad_skew f4Subalgebra_ideal_dichotomy f4Subalgebra_nonabelian
      CompactSimpleGaugeFamily.f4.toCentralQuotientDatum rfl
  have hkr : killingRatio f4IsCompactConnectedSimpleLieGroup = 1 :=
    killingRatio_adjoint_eq_one f4Basis (by decide) (by decide)
      f4Basis_ad_skew f4Subalgebra_ideal_dichotomy f4Subalgebra_nonabelian
      CompactSimpleGaugeFamily.f4.toCentralQuotientDatum rfl
  refine ⟨hdim, hkr, (afOneLoopStep13_pos F4CompactGroup f4IsCompactConnectedSimpleLieGroup).1, ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox f4IsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- **AG4 (`E6AdjointCompactGroup`):** Centerless simple Lie group `E_6^{ad} ≤ U(78)`
    (`|π_1| = 3`, `|Z| = 1`). -/
abbrev E6AdjointCompactGroup : Type := AdjointCompactGroup e6Basis

def e6AdIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E6AdjointCompactGroup :=
  adjointIsCompactConnectedSimpleLieGroup e6Basis (by decide) (by decide)
    e6Basis_ad_skew e6Subalgebra_ideal_dichotomy e6Subalgebra_nonabelian
    CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl

def e6AdFaithfulGaugeCarrier : FaithfulGaugeCarrier E6AdjointCompactGroup 78 :=
  adjointFaithfulGaugeCarrier e6Basis (by decide) (by decide)
    e6Basis_ad_skew e6Subalgebra_ideal_dichotomy e6Subalgebra_nonabelian
    CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl

theorem e6AdCompactGroup_center_eq_bot : Subgroup.center E6AdjointCompactGroup = ⊥ :=
  adjointCompactGroup_center_eq_bot e6Basis e6Basis_ad_skew
    e6Subalgebra_ideal_dichotomy e6Subalgebra_nonabelian

theorem e6AdCompactGroup_normal_dichotomy
    (N : Subgroup E6AdjointCompactGroup) (hN : N.Normal) : N = ⊥ ∨ N = ⊤ :=
  adjointCompactGroup_normal_dichotomy e6Basis (by decide) (by decide)
    e6Basis_ad_skew e6Subalgebra_ideal_dichotomy e6Subalgebra_nonabelian N hN

/-- **AG4b (`e6Ad_dim78_killingRatio_and_rate`):** `simpleLieDim = 78`, `killingRatio = 1`,
    `0 < afOneLoopStep13`, and `β ^ 624 * exp(-(β * δ))` even-box large-field suppression. -/
theorem e6Ad_dim78_killingRatio_and_rate :
    simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 78 ∧
    killingRatio e6AdIsCompactConnectedSimpleLieGroup = 1 ∧
    0 < afOneLoopStep13 E6AdjointCompactGroup e6AdIsCompactConnectedSimpleLieGroup ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D E6AdjointCompactGroup e6AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β N {U | δ ≤ (78 : ℝ) -
              e6AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 624 * Real.exp (-(β * δ))) := by
  have hdim : simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 78 :=
    simpleLieDim_adjoint_eq e6Basis (by decide) (by decide)
      e6Basis_ad_skew e6Subalgebra_ideal_dichotomy e6Subalgebra_nonabelian
      CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl
  have hkr : killingRatio e6AdIsCompactConnectedSimpleLieGroup = 1 :=
    killingRatio_adjoint_eq_one e6Basis (by decide) (by decide)
      e6Basis_ad_skew e6Subalgebra_ideal_dichotomy e6Subalgebra_nonabelian
      CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl
  refine ⟨hdim, hkr,
    (afOneLoopStep13_pos E6AdjointCompactGroup e6AdIsCompactConnectedSimpleLieGroup).1, ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e6AdIsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- **AG5 (`E7AdjointCompactGroup`):** Centerless simple Lie group `E_7^{ad} ≤ U(133)`
    (`|π_1| = 2`, `|Z| = 1`). -/
abbrev E7AdjointCompactGroup : Type := AdjointCompactGroup e7Basis

def e7AdIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E7AdjointCompactGroup :=
  adjointIsCompactConnectedSimpleLieGroup e7Basis (by decide) (by decide)
    e7Basis_ad_skew e7Subalgebra_ideal_dichotomy e7Subalgebra_nonabelian
    CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl

def e7AdFaithfulGaugeCarrier : FaithfulGaugeCarrier E7AdjointCompactGroup 133 :=
  adjointFaithfulGaugeCarrier e7Basis (by decide) (by decide)
    e7Basis_ad_skew e7Subalgebra_ideal_dichotomy e7Subalgebra_nonabelian
    CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl

theorem e7AdCompactGroup_center_eq_bot : Subgroup.center E7AdjointCompactGroup = ⊥ :=
  adjointCompactGroup_center_eq_bot e7Basis e7Basis_ad_skew
    e7Subalgebra_ideal_dichotomy e7Subalgebra_nonabelian

theorem e7AdCompactGroup_normal_dichotomy
    (N : Subgroup E7AdjointCompactGroup) (hN : N.Normal) : N = ⊥ ∨ N = ⊤ :=
  adjointCompactGroup_normal_dichotomy e7Basis (by decide) (by decide)
    e7Basis_ad_skew e7Subalgebra_ideal_dichotomy e7Subalgebra_nonabelian N hN

/-- **AG5b (`e7Ad_dim133_killingRatio_and_rate`):** `simpleLieDim = 133`, `killingRatio = 1`,
    `0 < afOneLoopStep13`, and `β ^ 1064 * exp(-(β * δ))` even-box large-field suppression. -/
theorem e7Ad_dim133_killingRatio_and_rate :
    simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 133 ∧
    killingRatio e7AdIsCompactConnectedSimpleLieGroup = 1 ∧
    0 < afOneLoopStep13 E7AdjointCompactGroup e7AdIsCompactConnectedSimpleLieGroup ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D E7AdjointCompactGroup e7AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β N {U | δ ≤ (133 : ℝ) -
              e7AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 1064 * Real.exp (-(β * δ))) := by
  have hdim : simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 133 :=
    simpleLieDim_adjoint_eq e7Basis (by decide) (by decide)
      e7Basis_ad_skew e7Subalgebra_ideal_dichotomy e7Subalgebra_nonabelian
      CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl
  have hkr : killingRatio e7AdIsCompactConnectedSimpleLieGroup = 1 :=
    killingRatio_adjoint_eq_one e7Basis (by decide) (by decide)
      e7Basis_ad_skew e7Subalgebra_ideal_dichotomy e7Subalgebra_nonabelian
      CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl
  refine ⟨hdim, hkr,
    (afOneLoopStep13_pos E7AdjointCompactGroup e7AdIsCompactConnectedSimpleLieGroup).1, ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e7AdIsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- Dedicated `d`-dimensional abelian Lie algebra wrapper (`⁅x, y⁆ = 0`). -/
@[ext]
structure AbelianLieAlg (d : ℕ) : Type where
  val : Fin d → ℝ

instance (d : ℕ) : Zero (AbelianLieAlg d) := ⟨⟨0⟩⟩
instance (d : ℕ) : Add (AbelianLieAlg d) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance (d : ℕ) : Neg (AbelianLieAlg d) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance (d : ℕ) : Sub (AbelianLieAlg d) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance (d : ℕ) : SMul ℕ (AbelianLieAlg d) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance (d : ℕ) : SMul ℤ (AbelianLieAlg d) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance (d : ℕ) : SMul ℝ (AbelianLieAlg d) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance (d : ℕ) : AddCommGroup (AbelianLieAlg d) where
  add_assoc a b c := AbelianLieAlg.ext (add_assoc a.val b.val c.val)
  zero_add a := AbelianLieAlg.ext (zero_add a.val)
  add_zero a := AbelianLieAlg.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := AbelianLieAlg.ext (zero_smul ℕ a.val)
  nsmul_succ n a := AbelianLieAlg.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := AbelianLieAlg.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := AbelianLieAlg.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := AbelianLieAlg.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := AbelianLieAlg.ext (neg_add_cancel a.val)
  add_comm a b := AbelianLieAlg.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := AbelianLieAlg.ext (sub_eq_add_neg a.val b.val)

instance (d : ℕ) : Module ℝ (AbelianLieAlg d) where
  one_smul a := AbelianLieAlg.ext (one_smul ℝ a.val)
  mul_smul r s a := AbelianLieAlg.ext (mul_smul r s a.val)
  smul_zero r := AbelianLieAlg.ext (smul_zero r)
  smul_add r a b := AbelianLieAlg.ext (smul_add r a.val b.val)
  add_smul r s a := AbelianLieAlg.ext (add_smul r s a.val)
  zero_smul a := AbelianLieAlg.ext (zero_smul ℝ a.val)

instance (d : ℕ) : Bracket (AbelianLieAlg d) (AbelianLieAlg d) := ⟨fun _ _ ↦ 0⟩

instance (d : ℕ) : LieRing (AbelianLieAlg d) where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

instance (d : ℕ) : LieAlgebra ℝ (AbelianLieAlg d) where
  lie_smul r _ _ := (smul_zero r).symm

/-- **AG5c (`abelian_lieAlgebra_refused`):** Two-sided control refusing abelian `ℝ^d`. -/
theorem abelian_lieAlgebra_refused (d : ℕ) :
    ¬ ∃ x y : AbelianLieAlg d, ⁅x, y⁆ ≠ 0 := by
  rintro ⟨_, _, hne⟩
  exact hne rfl

end

end Aperanton.AdjointCompactSimpleGroup4D
