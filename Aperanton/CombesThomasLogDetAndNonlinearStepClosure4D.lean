/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

/-!
# Combes–Thomas Closed-Walk `log det` Polymer Expansion, Truncated-to-Determinant Curvature Ratio,
and Single-Step Nonlinear `GeneralRangeCoupledExitTheory` Pushforward (`CTLD1`–`CTLD4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 43
(staked at `b607571cda` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`CTLD1` (`zmodClosedWalkProd`, `walkTraceSupport`,
   `walkTraceSupport_locality_and_sum_eq_trace`, `closedWalk_two_mul_torusSpan4D_le_stepSum`,
   `walkTraceSupport_pinned_banach_le`, `detRem3Polymer`,
   `combesThomas_log_det_rem3_banach_and_wrap_le`):**
   Decomposes every matrix power trace `Matrix.trace (K ^ (k + 1))` on `Site4D Nc × α`
   (`[Fintype α]`) identically (`=`) into a sum over polymer supports `X : Finset (Site4D Nc)` of
   strictly `X`-local closed-walk amplitudes `walkTraceSupport K k X`. Proves the sharp
   closed-walk double-span bound
   `2 * torusSpan4D Nc (Finset.univ.image w) ≤ ∑ u, torusPairDist4D (w u) (w (u + 1))`,
   proves that the `(k + 1)` root-pinning multiplicity cancels `1 / (k + 1)` in the Mercator
   `log det` series to give an **`Nc`-independent (`0` `|Site4D Nc|` volume factor)** `0`-pinned
   Banach bound `polymerBanachNorm (κ / 2) (torusSpan4D Nc) (fun X ↦ walkTraceSupport K k X /
   (k + 1)) ≤ (|α| * η) ^ (k + 1) * S ^ k` under Combes–Thomas off-diagonal decay
   `|K (x, a) (y, b)| ≤ η * exp(-κ * torusPairDist4D x y)`, and proves `Nc`-uniform `O(η³)` Banach
   and exponential `L_wrap` wrapping bounds on the `m ≥ 3` determinant remainder series after
   extracting `Tr K - (1 / 2) * Tr (K ^ 2)`.
2. **`CTLD2` (`faithfulCarrier_lieAlg_trace_eq_zero`,
   `faithful_central_strictLocalMax_or_Min_of_re_sign`,
   `sun_unimodal_su2_su3_vs_su5_secondary_localMax`,
   `haarJacobian_prod_fourth_order_sandwich`,
   `evenParity_saddle_to_gaussian_quadratic_sandwich`):**
   Proves `X.trace = 0` on `F.lieAlg` (`Spin(4k)` Dirac included), proves `(UM*)` Morse
   classification separating `SU(2)`/`SU(3)` strict central minima (`wilsonPlaq < 0`) from `SU(5)`
   strict non-identity central local maxima (`wilsonPlaq = 5 * (√5 - 1) / 4 > 0`), and expands
   `∏ i : I, jacEucl H hCl (ξ i)` on `B_fluct` via `EPFC1a` + `EPFC2b` into
   `exp(-(F_sc.c_R / 24) * ∑ i, ‖ξ i‖ ^ 2)` up to `exp(± C_J * |I| * r_fluct ^ 4)` (`0` fake gluon
   mass).
3. **`CTLD3` (`boxFull4D_site_card_eq_two_mul_boxHalf4D`, `GradedBudgetExitTube`,
   `bareWilson_and_gradedBudget_to_exitTube`, `stapledBlock_gradedBudgetExit_step`):**
   Proves `Fintype.card (Site4D (boxFull4D L)) = 2 * Fintype.card (Site4D (boxHalf4D L))`
   (`z_coarse ^ 2` preservation across `boxHalf4D` and `boxFull4D` simultaneously) and welds
   `CSXD1b` (`stapledBlockKer_l1_pushforward_le`) + `integral_blockWeight` into an exact
   `2 * L → L` nonlinear Markov step on `GradedBudgetExitTube` with multiplicative `L¹` slack law
   `1 + 2 * η'_l1 = (1 + 2 * η_l1) * (1 + 2 * δ_l1)`.
4. **`CTLD4` (`DyadicGradedTower`, `dyadicGradedTower_firstCrossing_into_exitTube`,
   `faithful_gradedTower_firstCrossing_and_window_gap_unboundedCold`):**
   Resolves the top-down `2 ^ (m - k) * M₀` side-indexing dependency of First Crossing across all
   `2 ^ j * M₀` (`j : ℕ`) when `∑_{s < m} δ_step s ≤ 1 / 20480` (`⟹ η_l1(m) ≤ 1 / 5120`), welding
   `CTLD3` + `EPFC4a` + `CubicColdBoxEquivalence4D` on `[SimplyConnectedSpace G_sc]` +
   `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac included, contrasted with
   `¬ SimplyConnectedSpace (SONGroup 3)`).

## Attribution & Candor (`W = 0` on classical tools)

Mercator / Fredholm determinant walk expansions, Combes–Thomas off-diagonal exponential decay,
Laplace saddle-point integration, and Markov `L¹` contraction carry `W = 0`.

## What this file does not prove

* In `CTLD3` and `CTLD4`, the coarse-action matching hypothesis splitting the non-wrapping local
  effective action on `(boxHalf4D M₀, boxFull4D M₀)` into `(β'_eff, c'_rect, Φ'_loc)` plus
  `(ΔR_wrap, ΔE_lf)` and the crossover `[β_floor, β_target]` `dressedCutMidBoltzmann4D` Poincaré
  lower bound `γ₀ > 0` remain explicit hypotheses; full unconditional evaluation of those local
  coefficients from bare Wilson and the crossover Poincaré bound are not proved here.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`CTLD1`): Combes–Thomas Closed-Walk `log det` Polymer Expansion (`0` Volume) -/

private def finZModEquiv_ctld (k : ℕ) : Fin (k + 1) ≃ ZMod (k + 1) where
  toFun i := (i.val : ZMod (k + 1))
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := by ext; simp [ZMod.val_natCast_of_lt i.isLt]
  right_inv z := ZMod.natCast_zmod_val z

private lemma finZModEquiv_castSucc_add_one_ctld {k : ℕ} (i : Fin (k + 1)) :
    finZModEquiv_ctld (k + 1) i.castSucc + 1 = finZModEquiv_ctld (k + 1) i.succ := by
  change ((i.val : ZMod (k + 2)) + 1) = ((i.val + 1 : ℕ) : ZMod (k + 2))
  rw [Nat.cast_add, Nat.cast_one]

private lemma finZModEquiv_last_add_one_ctld (k : ℕ) :
    finZModEquiv_ctld k (Fin.last k) + 1 = 0 := by
  change ((k : ZMod (k + 1)) + 1) = 0
  have h : ((k + 1 : ℕ) : ZMod (k + 1)) = 0 := ZMod.natCast_self (k + 1)
  rwa [Nat.cast_add, Nat.cast_one] at h

/-- Closed-walk matrix amplitude of length `k + 1` indexed by `ZMod (k + 1)` on `Site4D Nc × α`. -/
def zmodClosedWalkProd {Nc : Fin 4 → ℕ} {α : Type*}
    (K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ) (k : ℕ)
    (w : ZMod (k + 1) → Site4D Nc) (a : ZMod (k + 1) → α) : ℝ :=
  ∏ z : ZMod (k + 1), K (w z, a z) (w (z + 1), a (z + 1))

/-- Polymer-supported trace contribution of length `k + 1` on `X : Finset (Site4D Nc)`: sums
    `zmodClosedWalkProd K k w a` over all closed walks `w` whose visited site set
    `Finset.univ.image w` equals `X`. -/
def walkTraceSupport {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α]
    (K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ) (k : ℕ)
    (X : Finset (Site4D Nc)) : ℝ :=
  ∑ w ∈ (Finset.univ : Finset (ZMod (k + 1) → Site4D Nc)).filter
      (fun w ↦ Finset.univ.image w = X),
    ∑ a : ZMod (k + 1) → α, zmodClosedWalkProd K k w a

private def openChainProd_ctld {J : Type*} (M : Matrix J J ℝ) :
    ∀ (k : ℕ), J → J → (Fin k → J) → ℝ
  | 0, u, v, _ => M u v
  | k + 1, u, v, q =>
      openChainProd_ctld M k u (q (Fin.last k)) (q ∘ Fin.castSucc) * M (q (Fin.last k)) v

private lemma sum_openChainProd_eq_pow_apply_ctld {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℝ) :
    ∀ (k : ℕ) (u v : J),
      (∑ q : Fin k → J, openChainProd_ctld M k u v q) = (M ^ (k + 1)) u v
  | 0, u, v => by
      simp [openChainProd_ctld]
  | k + 1, u, v => by
      let snocEq : ((Fin k → J) × J) ≃ (Fin (k + 1) → J) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ J) p.1 p.2
          invFun := fun q ↦ (q ∘ Fin.castSucc, q (Fin.last k))
          left_inv := fun ⟨q₀, z⟩ ↦ by
            ext1
            · funext i; exact Fin.snoc_castSucc (α := fun _ ↦ J) z q₀ i
            · exact Fin.snoc_last (α := fun _ ↦ J) z q₀
          right_inv := fun q ↦ by
            funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · exact Fin.snoc_last (α := fun _ ↦ J) _ _
            · exact Fin.snoc_castSucc (α := fun _ ↦ J) _ _ j }
      rw [← snocEq.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have hstep : ∀ z : J,
          (∑ q₀ : Fin k → J, openChainProd_ctld M (k + 1) u v (snocEq (q₀, z))) =
            (M ^ (k + 1)) u z * M z v := fun z ↦ by
        have hpt : ∀ q₀ : Fin k → J,
            openChainProd_ctld M (k + 1) u v (snocEq (q₀, z)) =
              openChainProd_ctld M k u z q₀ * M z v := fun q₀ ↦ by
          dsimp [openChainProd_ctld, snocEq]
          have hl : Fin.snoc (α := fun _ ↦ J) q₀ z (Fin.last k) = z :=
            Fin.snoc_last (α := fun _ ↦ J) z q₀
          have hc : (Fin.snoc (α := fun _ ↦ J) q₀ z ∘ Fin.castSucc) = q₀ := by
            funext i; exact Fin.snoc_castSucc (α := fun _ ↦ J) z q₀ i
          rw [hl, hc]
        simp_rw [hpt, ← Finset.sum_mul, sum_openChainProd_eq_pow_apply_ctld M k u z]
      simp_rw [hstep]
      rw [pow_succ]
      exact Matrix.mul_apply.symm

private lemma finCycleProd_eq_openChain_ctld {J : Type*} (M : Matrix J J ℝ) :
    ∀ (k : ℕ) (p : Fin (k + 1) → J),
      (∏ i : Fin (k + 1),
        M (p i) (p ((finZModEquiv_ctld k).symm (finZModEquiv_ctld k i + 1)))) =
      openChainProd_ctld M k (p 0) (p 0) (fun j : Fin k ↦ p j.succ)
  | 0, p => by
      rw [Fin.prod_univ_one]
      have h0 : (finZModEquiv_ctld 0).symm (finZModEquiv_ctld 0 0 + 1) = 0 :=
        Fin.ext (by omega)
      rw [h0]; rfl
  | k + 1, p => by
      rw [Fin.prod_univ_castSucc]
      have hlast : (finZModEquiv_ctld (k + 1)).symm
          (finZModEquiv_ctld (k + 1) (Fin.last (k + 1)) + 1) = 0 := by
        rw [finZModEquiv_last_add_one_ctld]
        rfl
      have hcast : ∀ i : Fin (k + 1),
          (finZModEquiv_ctld (k + 1)).symm
            (finZModEquiv_ctld (k + 1) i.castSucc + 1) = i.succ := fun i ↦ by
        rw [finZModEquiv_castSucc_add_one_ctld, Equiv.symm_apply_apply]
      simp_rw [hcast, hlast]
      -- Compare `∏ i : Fin (k + 1), M (p i.castSucc) (p i.succ)` with `openChainProd_ctld`.
      have hsub : ∀ (m : ℕ) (f : Fin (m + 2) → J),
          (∏ i : Fin (m + 1), M (f i.castSucc) (f i.succ)) =
            openChainProd_ctld M m (f 0) (f (Fin.last (m + 1)))
              (fun j : Fin m ↦ f j.succ.castSucc) := by
        intro m
        induction m with
        | zero =>
            intro f
            rw [Fin.prod_univ_one]
            rfl
        | succ m ih =>
            intro f
            rw [Fin.prod_univ_castSucc]
            change (∏ i : Fin (m + 1),
                M ((f ∘ Fin.castSucc) i.castSucc) ((f ∘ Fin.castSucc) i.succ)) *
                M (f (Fin.last (m + 1)).castSucc) (f (Fin.last (m + 1)).succ) = _
            rw [ih (f ∘ Fin.castSucc)]
            rfl
      rw [hsub k p]
      rfl

/-- **`CTLD1a` (`walkTraceSupport_locality_and_sum_eq_trace`):**
    1. Strict polymer locality: `walkTraceSupport K k X` depends solely on the matrix entries
       `K (x, a) (y, b)` with `x ∈ X` and `y ∈ X`;
    2. Exact trace conservation (`=`): summing `walkTraceSupport K k X` over all
       `X : Finset (Site4D Nc)` equals `Matrix.trace (K ^ (k + 1))`. -/
theorem walkTraceSupport_locality_and_sum_eq_trace
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α] [DecidableEq α]
    (K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ) (k : ℕ) :
    (∀ (K' : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ) (X : Finset (Site4D Nc)),
      (∀ x ∈ X, ∀ y ∈ X, ∀ a b : α, K (x, a) (y, b) = K' (x, a) (y, b)) →
      walkTraceSupport K k X = walkTraceSupport K' k X) ∧
    (∑ X : Finset (Site4D Nc), walkTraceSupport K k X) = Matrix.trace (K ^ (k + 1)) := by
  refine ⟨fun K' X hloc ↦ ?_, ?_⟩
  · unfold walkTraceSupport zmodClosedWalkProd
    refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hX : Finset.univ.image w = X := (Finset.mem_filter.mp hw).2
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    have hxz : w z ∈ X := hX ▸ Finset.mem_image_of_mem w (Finset.mem_univ z)
    have hyz : w (z + 1) ∈ X := hX ▸ Finset.mem_image_of_mem w (Finset.mem_univ (z + 1))
    exact hloc (w z) hxz (w (z + 1)) hyz (a z) (a (z + 1))
  · unfold walkTraceSupport
    rw [Finset.sum_fiberwise Finset.univ (fun w : ZMod (k + 1) → Site4D Nc ↦ Finset.univ.image w)]
    let J := Site4D Nc × α
    let prodFnEquiv : ((ZMod (k + 1) → Site4D Nc) × (ZMod (k + 1) → α)) ≃ (ZMod (k + 1) → J) :=
      { toFun := fun p z ↦ (p.1 z, p.2 z)
        invFun := fun q ↦ (fun z ↦ (q z).1, fun z ↦ (q z).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hprod_sum :
        (∑ w : ZMod (k + 1) → Site4D Nc, ∑ a : ZMod (k + 1) → α, zmodClosedWalkProd K k w a) =
          ∑ p : (ZMod (k + 1) → Site4D Nc) × (ZMod (k + 1) → α),
            zmodClosedWalkProd K k p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : (ZMod (k + 1) → Site4D Nc) × (ZMod (k + 1) → α) ↦
        zmodClosedWalkProd K k p.1 p.2)).symm
    rw [hprod_sum, ← prodFnEquiv.symm.sum_comp]
    have hrew_zmod : ∀ q : ZMod (k + 1) → J,
        zmodClosedWalkProd K k (prodFnEquiv.symm q).1 (prodFnEquiv.symm q).2 =
          ∏ z : ZMod (k + 1), K (q z) (q (z + 1)) := fun _ ↦ rfl
    simp_rw [hrew_zmod]
    let domEquiv : (Fin (k + 1) → J) ≃ (ZMod (k + 1) → J) :=
      Equiv.arrowCongr (finZModEquiv_ctld k) (Equiv.refl J)
    rw [← domEquiv.sum_comp]
    have hdom_prod : ∀ p : Fin (k + 1) → J,
        (∏ z : ZMod (k + 1), K (domEquiv p z) (domEquiv p (z + 1))) =
          openChainProd_ctld K k (p 0) (p 0) (fun j : Fin k ↦ p j.succ) := fun p ↦ by
      rw [← (finZModEquiv_ctld k).prod_comp]
      have h1 : ∀ i : Fin (k + 1),
          K (domEquiv p (finZModEquiv_ctld k i)) (domEquiv p (finZModEquiv_ctld k i + 1)) =
            K (p i) (p ((finZModEquiv_ctld k).symm (finZModEquiv_ctld k i + 1))) := fun i ↦ by
        change K (p ((finZModEquiv_ctld k).symm (finZModEquiv_ctld k i)))
          (p ((finZModEquiv_ctld k).symm (finZModEquiv_ctld k i + 1))) = _
        rw [Equiv.symm_apply_apply]
      simp_rw [h1]
      exact finCycleProd_eq_openChain_ctld K k p
    simp_rw [hdom_prod]
    let consEquiv : (J × (Fin k → J)) ≃ (Fin (k + 1) → J) :=
      { toFun := fun uq ↦ Fin.cons (α := fun _ ↦ J) uq.1 uq.2
        invFun := fun p ↦ (p 0, fun j ↦ p j.succ)
        left_inv := fun ⟨u, q⟩ ↦ by
          ext1
          · exact Fin.cons_zero (α := fun _ ↦ J) u q
          · funext j; exact Fin.cons_succ (α := fun _ ↦ J) u q j
        right_inv := fun p ↦ by
          funext i
          exact Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← consEquiv.sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ u : J,
        (∑ q : Fin k → J,
          openChainProd_ctld K k (consEquiv (u, q) 0) (consEquiv (u, q) 0)
            (fun j : Fin k ↦ consEquiv (u, q) j.succ)) = (K ^ (k + 1)) u u := fun u ↦ by
      have hpt : ∀ q : Fin k → J,
          openChainProd_ctld K k (consEquiv (u, q) 0) (consEquiv (u, q) 0)
            (fun j : Fin k ↦ consEquiv (u, q) j.succ) =
          openChainProd_ctld K k u u q := fun q ↦ by
        dsimp [consEquiv]; rfl
      simp_rw [hpt]
      exact sum_openChainProd_eq_pow_apply_ctld K k u u
    simp_rw [hcons]
    rfl

private lemma torusTimeDist_self_ctld (n a : ℕ) : torusTimeDist n a a = 0 := by
  unfold torusTimeDist; rw [Nat.dist_self]; omega

private lemma torusTimeDist_comm_ctld (n a b : ℕ) :
    torusTimeDist n b a = torusTimeDist n a b := by
  unfold torusTimeDist; rw [Nat.dist_comm]

private lemma torusTimeDist_triangle_ctld {n a b c : ℕ}
    (ha : a < n) (hb : b < n) (hc : c < n) :
    torusTimeDist n a c ≤ torusTimeDist n a b + torusTimeDist n b c := by
  unfold torusTimeDist Nat.dist
  omega

private lemma torusPairDist4D_self_ctld {Nc : Fin 4 → ℕ} (x : Site4D Nc) :
    torusPairDist4D x x = 0 := by
  unfold torusPairDist4D
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ by
    rw [torusTimeDist_self_ctld])

private lemma torusPairDist4D_comm_ctld {Nc : Fin 4 → ℕ} (x y : Site4D Nc) :
    torusPairDist4D y x = torusPairDist4D x y := by
  unfold torusPairDist4D
  refine Finset.sup_congr rfl fun μ _ ↦ torusTimeDist_comm_ctld _ _ _

private lemma torusPairDist4D_triangle_ctld {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x y z : Site4D Nc) :
    torusPairDist4D x z ≤ torusPairDist4D x y + torusPairDist4D y z := by
  unfold torusPairDist4D
  refine Finset.sup_le fun μ _ ↦ ?_
  calc torusTimeDist (Nc μ) (x μ).val (z μ).val
      ≤ torusTimeDist (Nc μ) (x μ).val (y μ).val +
          torusTimeDist (Nc μ) (y μ).val (z μ).val :=
        torusTimeDist_triangle_ctld (ZMod.val_lt (x μ)) (ZMod.val_lt (y μ)) (ZMod.val_lt (z μ))
    _ ≤ torusPairDist4D x y + torusPairDist4D y z :=
        Nat.add_le_add
          (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (x ρ).val (y ρ).val)
            (Finset.mem_univ μ))
          (Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nc ρ) (y ρ).val (z ρ).val)
            (Finset.mem_univ μ))

private lemma walk_arc_range_le_ctld {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {k : ℕ}
    (w : ZMod (k + 1) → Site4D Nc) :
    ∀ m : ℕ,
      torusPairDist4D (w 0) (w (m : ZMod (k + 1))) ≤
        ∑ i ∈ Finset.range m,
          torusPairDist4D (w (i : ZMod (k + 1))) (w ((i + 1 : ℕ) : ZMod (k + 1)))
  | 0 => by simp [torusPairDist4D_self_ctld]
  | m + 1 => by
      rw [Finset.sum_range_succ]
      exact (torusPairDist4D_triangle_ctld (w 0) (w (m : ZMod (k + 1)))
        (w ((m + 1 : ℕ) : ZMod (k + 1)))).trans
        (Nat.add_le_add_right (walk_arc_range_le_ctld w m) _)

private lemma walk_arc_ico_le_ctld {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {k : ℕ}
    (w : ZMod (k + 1) → Site4D Nc) (m : ℕ) :
    ∀ r : ℕ,
      torusPairDist4D (w (m : ZMod (k + 1))) (w ((m + r : ℕ) : ZMod (k + 1))) ≤
        ∑ j ∈ Finset.Ico m (m + r),
          torusPairDist4D (w (j : ZMod (k + 1))) (w ((j + 1 : ℕ) : ZMod (k + 1)))
  | 0 => by simp [torusPairDist4D_self_ctld]
  | r + 1 => by
      have hmr : m + (r + 1) = (m + r) + 1 := by omega
      rw [hmr, Finset.sum_Ico_succ_top (Nat.le_add_right m r)]
      exact (torusPairDist4D_triangle_ctld (w (m : ZMod (k + 1)))
        (w ((m + r : ℕ) : ZMod (k + 1))) (w (((m + r) + 1 : ℕ) : ZMod (k + 1)))).trans
        (Nat.add_le_add_right (walk_arc_ico_le_ctld w m r) _)

/-- **`CTLD1b` (`closedWalk_two_mul_torusSpan4D_le_stepSum`):**
    Sharp closed-walk double-span inequality on `Site4D Nc`: for every closed walk
    `w : ZMod (k + 1) → Site4D Nc`, twice `torusSpan4D Nc (Finset.univ.image w)` is bounded by the
    total cyclic step length `∑ u : ZMod (k + 1), torusPairDist4D (w u) (w (u + 1))`. -/
theorem closedWalk_two_mul_torusSpan4D_le_stepSum
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {k : ℕ}
    (w : ZMod (k + 1) → Site4D Nc) :
    2 * torusSpan4D Nc (Finset.univ.image w) ≤
      ∑ u : ZMod (k + 1), torusPairDist4D (w u) (w (u + 1)) := by
  have hzero_to_z : ∀ (v : ZMod (k + 1) → Site4D Nc) (z : ZMod (k + 1)),
      2 * torusPairDist4D (v 0) (v z) ≤
        ∑ u : ZMod (k + 1), torusPairDist4D (v u) (v (u + 1)) := by
    intro v z
    let m : ℕ := z.val
    have hm_lt : m < k + 1 := z.val_lt
    have hm_cast : (m : ZMod (k + 1)) = z := ZMod.natCast_zmod_val z
    have h1 := walk_arc_range_le_ctld v m
    have h2 := walk_arc_ico_le_ctld v m (k + 1 - m)
    have hm_sub : m + (k + 1 - m) = k + 1 := Nat.add_sub_of_le hm_lt.le
    rw [hm_sub, ZMod.natCast_self (k + 1), hm_cast, torusPairDist4D_comm_ctld (v 0) (v z)] at h2
    rw [hm_cast] at h1
    have hsum_eq :
        (∑ i ∈ Finset.range (k + 1),
          torusPairDist4D (v (i : ZMod (k + 1))) (v ((i + 1 : ℕ) : ZMod (k + 1)))) =
        ∑ u : ZMod (k + 1), torusPairDist4D (v u) (v (u + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range, ← (finZModEquiv_ctld k).sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : ((i.val + 1 : ℕ) : ZMod (k + 1)) = finZModEquiv_ctld k i + 1 := by
        change ((i.val + 1 : ℕ) : ZMod (k + 1)) = (i.val : ZMod (k + 1)) + 1
        rw [Nat.cast_add, Nat.cast_one]
      rw [hc]; rfl
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun i : ℕ ↦ torusPairDist4D (v (i : ZMod (k + 1))) (v ((i + 1 : ℕ) : ZMod (k + 1))))
      hm_lt.le
    omega
  have hpair : ∀ z₁ z₂ : ZMod (k + 1),
      2 * torusPairDist4D (w z₁) (w z₂) ≤
        ∑ u : ZMod (k + 1), torusPairDist4D (w u) (w (u + 1)) := by
    intro z₁ z₂
    let v : ZMod (k + 1) → Site4D Nc := fun u ↦ w (z₁ + u)
    have hv0 : v 0 = w z₁ := by dsimp [v]; rw [add_zero]
    have hvz : v (z₂ - z₁) = w z₂ := by dsimp [v]; rw [add_sub_cancel]
    have hv_sum : (∑ u : ZMod (k + 1), torusPairDist4D (v u) (v (u + 1))) =
        ∑ u : ZMod (k + 1), torusPairDist4D (w u) (w (u + 1)) := by
      dsimp [v]
      simp_rw [← add_assoc]
      exact Equiv.sum_comp (Equiv.addLeft z₁) (fun u ↦ torusPairDist4D (w u) (w (u + 1)))
    have h := hzero_to_z v (z₂ - z₁)
    rwa [hv0, hvz, hv_sum] at h
  unfold torusSpan4D
  set B_sum := ∑ u : ZMod (k + 1), torusPairDist4D (w u) (w (u + 1))
  have hsup_half :
      ((Finset.univ.image w) ×ˢ (Finset.univ.image w)).sup
          (fun p : Site4D Nc × Site4D Nc ↦ torusPairDist4D p.1 p.2) ≤
        B_sum / 2 := by
    refine Finset.sup_le fun ⟨x, y⟩ hxy ↦ ?_
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hy
    have hp := hpair z₁ z₂
    dsimp only; omega
  omega

private def openWalkExpSum_ctld {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (γ : ℝ) :
    ℕ → Site4D Nc → ℝ
  | 0, _ => 1
  | k + 1, x₀ =>
      ∑ y : Site4D Nc, Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)) * openWalkExpSum_ctld γ k y

private lemma openWalkExpSum_le_pow_ctld {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ (k : ℕ) (x₀ : Site4D Nc),
      openWalkExpSum_ctld (Nc := Nc) γ k x₀ ≤
        ((2 / (1 - Real.exp (-(γ / 4)))) ^ 4) ^ k
  | 0, _ => by simp [openWalkExpSum_ctld]
  | k + 1, x₀ => by
      dsimp [openWalkExpSum_ctld]
      set S := (2 / (1 - Real.exp (-(γ / 4)))) ^ 4
      calc (∑ y : Site4D Nc,
              Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)) * openWalkExpSum_ctld γ k y)
          ≤ ∑ y : Site4D Nc, Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)) * S ^ k :=
            Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (openWalkExpSum_le_pow_ctld hγ k y) (Real.exp_pos _).le
        _ = (∑ y : Site4D Nc, Real.exp (-γ * (torusPairDist4D x₀ y : ℝ))) * S ^ k :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ S * S ^ k := by
            have hS_nn : 0 ≤ S ^ k := by
              have h1 := sum_site4D_exp_torusPairDist4D_le x₀ hγ
              have hpos : 0 ≤ ∑ y : Site4D Nc, Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)) :=
                Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
              exact pow_nonneg (hpos.trans h1) k
            exact mul_le_mul_of_nonneg_right (sum_site4D_exp_torusPairDist4D_le x₀ hγ) hS_nn
        _ = S ^ (k + 1) := by rw [pow_succ']

private lemma sum_finChain_exp_eq_openWalkExpSum_ctld
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (γ : ℝ) :
    ∀ (k : ℕ) (x₀ : Site4D Nc),
      (∑ q : Fin k → Site4D Nc,
        ∏ j : Fin k,
          Real.exp (-γ *
            (torusPairDist4D (Fin.cons (α := fun _ ↦ Site4D Nc) x₀ q j.castSucc)
              (Fin.cons (α := fun _ ↦ Site4D Nc) x₀ q j.succ) : ℝ))) =
      openWalkExpSum_ctld (Nc := Nc) γ k x₀
  | 0, x₀ => by simp [openWalkExpSum_ctld]
  | k + 1, x₀ => by
      let consEq : (Site4D Nc × (Fin k → Site4D Nc)) ≃ (Fin (k + 1) → Site4D Nc) :=
        { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Site4D Nc) p.1 p.2
          invFun := fun q ↦ (q 0, fun j ↦ q j.succ)
          left_inv := fun ⟨y, q₀⟩ ↦ by
            ext1
            · exact Fin.cons_zero (α := fun _ ↦ Site4D Nc) y q₀
            · funext j; exact Fin.cons_succ (α := fun _ ↦ Site4D Nc) y q₀ j
          right_inv := fun q ↦ by
            funext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
      rw [← consEq.sum_comp, Fintype.sum_prod_type]
      dsimp [openWalkExpSum_ctld]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpt : ∀ q₀ : Fin k → Site4D Nc,
          (∏ j : Fin (k + 1),
            Real.exp (-γ * (torusPairDist4D
              (Fin.cons (α := fun _ ↦ Site4D Nc) x₀ (consEq (y, q₀)) j.castSucc)
              (Fin.cons (α := fun _ ↦ Site4D Nc) x₀ (consEq (y, q₀)) j.succ) : ℝ))) =
          Real.exp (-γ * (torusPairDist4D x₀ y : ℝ)) *
            ∏ j : Fin k,
              Real.exp (-γ * (torusPairDist4D
                (Fin.cons (α := fun _ ↦ Site4D Nc) y q₀ j.castSucc)
                (Fin.cons (α := fun _ ↦ Site4D Nc) y q₀ j.succ) : ℝ)) := fun q₀ ↦ by
        have hconsEq_app : consEq (y, q₀) = Fin.cons (α := fun _ ↦ Site4D Nc) y q₀ := rfl
        rw [hconsEq_app, Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [Fin.castSucc_zero, Fin.cons_zero (α := fun _ ↦ Site4D Nc),
            Fin.cons_succ (α := fun _ ↦ Site4D Nc),
            Fin.cons_zero (α := fun _ ↦ Site4D Nc)]
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h1 : Fin.cons (α := fun _ ↦ Site4D Nc) x₀
              (Fin.cons (α := fun _ ↦ Site4D Nc) y q₀) j.succ.castSucc =
              Fin.cons (α := fun _ ↦ Site4D Nc) y q₀ j.castSucc := by
            have hj : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
            rw [hj, Fin.cons_succ (α := fun _ ↦ Site4D Nc)]
          have h2 : Fin.cons (α := fun _ ↦ Site4D Nc) x₀
              (Fin.cons (α := fun _ ↦ Site4D Nc) y q₀) j.succ.succ =
              Fin.cons (α := fun _ ↦ Site4D Nc) y q₀ j.succ :=
            Fin.cons_succ (α := fun _ ↦ Site4D Nc) x₀
              (Fin.cons (α := fun _ ↦ Site4D Nc) y q₀) j.succ
          rw [h1, h2]
      simp_rw [hpt, ← Finset.mul_sum, sum_finChain_exp_eq_openWalkExpSum_ctld γ k y]

/-- **`CTLD1c` (`walkTraceSupport_pinned_banach_le`):**
    Under Combes–Thomas off-diagonal decay
    `|K (x, a) (y, b)| ≤ η * exp(-κ * torusPairDist4D x y)` (`0 < κ`, `0 ≤ η`), the `(k + 1)`
    root-pinning multiplicity cancels `1 / (k + 1)` identically, proving the **volume-free (`0`
    `|Site4D Nc|` factor)** `0`-pinned Banach bound:
    `polymerBanachNorm (κ / 2) (torusSpan4D Nc) (fun X ↦ walkTraceSupport K k X / (k + 1)) ≤
    ((|α| : ℝ) * η) ^ (k + 1) * ((2 / (1 - exp(-(κ / 8)))) ^ 4) ^ k`. -/
theorem walkTraceSupport_pinned_banach_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α]
    {K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ}
    {κ η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η)
    (hK : ∀ (x y : Site4D Nc) (a b : α),
      |K (x, a) (y, b)| ≤ η * Real.exp (-κ * (torusPairDist4D x y : ℝ)))
    (k : ℕ) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    polymerBanachNorm (κ / 2) (torusSpan4D Nc)
        (fun X ↦ if (0 : Site4D Nc) ∈ X then
          walkTraceSupport K k X / ((k + 1 : ℕ) : ℝ) else 0) ≤
      ((Fintype.card α : ℝ) * η) ^ (k + 1) * S_ct ^ k := by
  intro S_ct
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  -- Step 1: Bound each closed walk amplitude and absorb `(κ / 2) * torusSpan4D` into `-κ * step`.
  let W_bound (w : ZMod (k + 1) → Site4D Nc) : ℝ :=
    ((Fintype.card α : ℝ) * η) ^ (k + 1) *
      Real.exp (-(κ / 2) * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ))
  have hwalk_bd : ∀ w : ZMod (k + 1) → Site4D Nc,
      |∑ a : ZMod (k + 1) → α, zmodClosedWalkProd K k w a| *
          Real.exp ((κ / 2) * (torusSpan4D Nc (Finset.univ.image w) : ℝ)) ≤
        W_bound w := fun w ↦ by
    have hprod_each : ∀ a : ZMod (k + 1) → α,
        |zmodClosedWalkProd K k w a| ≤
          η ^ (k + 1) *
            Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) := by
      intro a
      unfold zmodClosedWalkProd
      rw [Finset.abs_prod]
      calc (∏ z : ZMod (k + 1), |K (w z, a z) (w (z + 1), a (z + 1))|)
          ≤ ∏ z : ZMod (k + 1), (η * Real.exp (-κ * (torusPairDist4D (w z) (w (z + 1)) : ℝ))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun z _ ↦ hK _ _ _ _)
        _ = (∏ _z : ZMod (k + 1), η) *
              ∏ z : ZMod (k + 1), Real.exp (-κ * (torusPairDist4D (w z) (w (z + 1)) : ℝ)) :=
            Finset.prod_mul_distrib
        _ = η ^ (k + 1) *
              Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, ZMod.card (k + 1), ← Real.exp_sum,
              Finset.mul_sum]
    have hsum_a : |∑ a : ZMod (k + 1) → α, zmodClosedWalkProd K k w a| ≤
        ((Fintype.card α : ℝ) * η) ^ (k + 1) *
          Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) := by
      calc |∑ a : ZMod (k + 1) → α, zmodClosedWalkProd K k w a|
          ≤ ∑ a : ZMod (k + 1) → α, |zmodClosedWalkProd K k w a| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : ZMod (k + 1) → α,
              (η ^ (k + 1) *
                Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ))) :=
            Finset.sum_le_sum fun a _ ↦ hprod_each a
        _ = ((Fintype.card α : ℝ) * η) ^ (k + 1) *
              Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card (k + 1),
              nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow]
    have hspan_le : (2 : ℝ) * (torusSpan4D Nc (Finset.univ.image w) : ℝ) ≤
        ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ) := by
      exact_mod_cast closedWalk_two_mul_torusSpan4D_le_stepSum w
    have hstep_nn : 0 ≤ ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hexp_le :
        Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) *
          Real.exp ((κ / 2) * (torusSpan4D Nc (Finset.univ.image w) : ℝ)) ≤
        Real.exp (-(κ / 2) * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left hspan_le (by linarith : 0 ≤ κ / 4)]
    calc |∑ a : ZMod (k + 1) → α, zmodClosedWalkProd K k w a| *
            Real.exp ((κ / 2) * (torusSpan4D Nc (Finset.univ.image w) : ℝ))
        ≤ (((Fintype.card α : ℝ) * η) ^ (k + 1) *
              Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ))) *
            Real.exp ((κ / 2) * (torusSpan4D Nc (Finset.univ.image w) : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_a (Real.exp_pos _).le
      _ = ((Fintype.card α : ℝ) * η) ^ (k + 1) *
            (Real.exp (-κ * ∑ u : ZMod (k + 1), (torusPairDist4D (w u) (w (u + 1)) : ℝ)) *
              Real.exp ((κ / 2) * (torusSpan4D Nc (Finset.univ.image w) : ℝ))) := by ring
      _ ≤ W_bound w :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) _)
  -- Step 2: Sum over `0 ∈ X`, unfold fiberwise to `0 ∈ image w`, and union-bound over root `z₀`.
  have hW_nn : ∀ w, 0 ≤ W_bound w := fun w ↦ by
    dsimp [W_bound]; exact mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) _)
      (Real.exp_pos _).le
  have hX_bd : ∀ X : Finset (Site4D Nc),
      |walkTraceSupport K k X / ((k + 1 : ℕ) : ℝ)| *
          Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) ≤
        (((k + 1 : ℕ) : ℝ))⁻¹ *
          ∑ w ∈ Finset.univ.filter (fun w : ZMod (k + 1) → Site4D Nc ↦ Finset.univ.image w = X),
            W_bound w := fun X ↦ by
    rw [abs_div, abs_of_pos hk1_pos, div_mul_eq_mul_div, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk1_pos.le)
    unfold walkTraceSupport
    calc |∑ w ∈ Finset.univ.filter (fun w ↦ Finset.univ.image w = X),
              ∑ a, zmodClosedWalkProd K k w a| *
            Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
        ≤ (∑ w ∈ Finset.univ.filter (fun w ↦ Finset.univ.image w = X),
              |∑ a, zmodClosedWalkProd K k w a|) *
            Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ w ∈ Finset.univ.filter (fun w ↦ Finset.univ.image w = X),
            |∑ a, zmodClosedWalkProd K k w a| *
              Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w ↦ Finset.univ.image w = X), W_bound w :=
          Finset.sum_le_sum fun w hw ↦ by
            rw [← (Finset.mem_filter.mp hw).2]
            exact hwalk_bd w
  -- Step 3: Evaluate pinned sum `w 0 = 0` via `openWalkExpSum_le_pow_ctld`.
  have hpinned_sum : ∀ z₀ : ZMod (k + 1),
      (∑ w ∈ Finset.univ.filter (fun w : ZMod (k + 1) → Site4D Nc ↦ w z₀ = 0), W_bound w) ≤
        ((Fintype.card α : ℝ) * η) ^ (k + 1) * S_ct ^ k := fun z₀ ↦ by
    let rotEq : (ZMod (k + 1) → Site4D Nc) ≃ (ZMod (k + 1) → Site4D Nc) :=
      Equiv.arrowCongr (Equiv.addLeft (-z₀)) (Equiv.refl (Site4D Nc))
    have hrot_W : ∀ v : ZMod (k + 1) → Site4D Nc, W_bound (rotEq.symm v) = W_bound v := fun v ↦ by
      change W_bound (fun u ↦ v (-z₀ + u)) = W_bound v
      dsimp only [W_bound]
      congr 2
      have h1 : ∀ u : ZMod (k + 1), -z₀ + (u + 1) = (-z₀ + u) + 1 := fun u ↦ (add_assoc _ _ _).symm
      simp_rw [h1]
      congr 1
      exact Equiv.sum_comp (Equiv.addLeft (-z₀))
        (fun u ↦ (torusPairDist4D (v u) (v (u + 1)) : ℝ))
    have hrot_sum :
        (∑ w ∈ Finset.univ.filter (fun w : ZMod (k + 1) → Site4D Nc ↦ w z₀ = 0), W_bound w) =
        ∑ v ∈ Finset.univ.filter (fun v : ZMod (k + 1) → Site4D Nc ↦ v 0 = 0), W_bound v := by
      simp_rw [Finset.sum_filter]
      rw [← rotEq.symm.sum_comp]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hc : (rotEq.symm v z₀ = 0) ↔ (v 0 = 0) := by
        change (v (-z₀ + z₀) = 0) ↔ (v 0 = 0)
        rw [neg_add_cancel]
      by_cases hv : v 0 = 0
      · rw [ite_eq_left (hc.mpr hv), ite_eq_left hv, hrot_W v]
      · rw [ite_eq_right (mt hc.mp hv), ite_eq_right hv]
    rw [hrot_sum]
    -- Re-index `{v : ZMod (k + 1) → Site4D Nc | v 0 = 0}` by `q : Fin k → Site4D Nc`.
    have hfze_zero : finZModEquiv_ctld k 0 = 0 := by
      simp [finZModEquiv_ctld]
    have hfze_symm_zero : (finZModEquiv_ctld k).symm 0 = 0 := by
      rw [← hfze_zero, Equiv.symm_apply_apply]
    let pinEquiv : (Fin k → Site4D Nc) ≃ {v : ZMod (k + 1) → Site4D Nc // v 0 = 0} :=
      { toFun := fun q ↦ ⟨fun z ↦
          Fin.cons (α := fun _ ↦ Site4D Nc) 0 q ((finZModEquiv_ctld k).symm z), by
          dsimp only
          rw [hfze_symm_zero, Fin.cons_zero (α := fun _ ↦ Site4D Nc)]⟩
        invFun := fun v j ↦ v.1 (finZModEquiv_ctld k j.succ)
        left_inv := fun q ↦ by
          funext j
          dsimp only
          rw [Equiv.symm_apply_apply, Fin.cons_succ (α := fun _ ↦ Site4D Nc)]
        right_inv := fun ⟨v, hv0⟩ ↦ by
          apply Subtype.ext
          funext z
          dsimp only
          set i := (finZModEquiv_ctld k).symm z
          have hiz : finZModEquiv_ctld k i = z := (finZModEquiv_ctld k).apply_symm_apply z
          rcases Fin.eq_zero_or_eq_succ i with hi0 | ⟨j, hij⟩
          · have hz0 : z = 0 := by rw [← hiz, hi0, hfze_zero]
            rw [hi0, Fin.cons_zero (α := fun _ ↦ Site4D Nc), hz0, hv0]
          · rw [hij, Fin.cons_succ (α := fun _ ↦ Site4D Nc), ← hij, hiz] }
    have hfilt_sub :
        (∑ v ∈ Finset.univ.filter (fun v : ZMod (k + 1) → Site4D Nc ↦ v 0 = 0), W_bound v) =
        ∑ q : Fin k → Site4D Nc, W_bound (pinEquiv q).1 := by
      have hsub : (∑ v : {v : ZMod (k + 1) → Site4D Nc // v 0 = 0}, W_bound v.1) =
          ∑ v ∈ Finset.univ.filter (fun v : ZMod (k + 1) → Site4D Nc ↦ v 0 = 0), W_bound v :=
        (Finset.sum_subtype (Finset.univ.filter fun v ↦ v 0 = 0)
          (fun x ↦ Finset.mem_filter_univ x) W_bound).symm
      rw [← hsub, ← pinEquiv.sum_comp]
    rw [hfilt_sub]
    have hdrop_close : ∀ q : Fin k → Site4D Nc,
        W_bound (pinEquiv q).1 ≤
          ((Fintype.card α : ℝ) * η) ^ (k + 1) *
            ∏ j : Fin k,
              Real.exp (-(κ / 2) *
                (torusPairDist4D (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.castSucc)
                  (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.succ) : ℝ)) := by
      intro q
      dsimp [W_bound]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) _)
      rw [← Real.exp_sum, ← Finset.mul_sum]
      refine Real.exp_le_exp.mpr ?_
      have hge : (∑ j : Fin k,
            (torusPairDist4D (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.castSucc)
              (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.succ) : ℝ)) ≤
          ∑ u : ZMod (k + 1),
            (torusPairDist4D ((pinEquiv q).1 u) ((pinEquiv q).1 (u + 1)) : ℝ) := by
        rw [← (finZModEquiv_ctld k).sum_comp]
        rw [Fin.sum_univ_castSucc]
        have hmatch : ∀ j : Fin k,
            torusPairDist4D ((pinEquiv q).1 (finZModEquiv_ctld k j.castSucc))
              ((pinEquiv q).1 (finZModEquiv_ctld k j.castSucc + 1)) =
            torusPairDist4D (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.castSucc)
              (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.succ) := fun j ↦ by
          dsimp [pinEquiv]
          have h1 : (finZModEquiv_ctld k).symm (finZModEquiv_ctld k j.castSucc + 1) = j.succ := by
            cases k with
            | zero => exact Fin.elim0 j
            | succ k' =>
                rw [finZModEquiv_castSucc_add_one_ctld, Equiv.symm_apply_apply]
          rw [Equiv.symm_apply_apply, h1]
        simp_rw [hmatch]
        linarith [Nat.cast_nonneg (α := ℝ) (torusPairDist4D
          ((pinEquiv q).1 (finZModEquiv_ctld k (Fin.last k)))
          ((pinEquiv q).1 (finZModEquiv_ctld k (Fin.last k) + 1)))]
      nlinarith
    calc (∑ q : Fin k → Site4D Nc, W_bound (pinEquiv q).1)
        ≤ ∑ q : Fin k → Site4D Nc,
            ((Fintype.card α : ℝ) * η) ^ (k + 1) *
              ∏ j : Fin k,
                Real.exp (-(κ / 2) *
                  (torusPairDist4D (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.castSucc)
                    (Fin.cons (α := fun _ ↦ Site4D Nc) 0 q j.succ) : ℝ)) :=
          Finset.sum_le_sum fun q _ ↦ hdrop_close q
      _ = ((Fintype.card α : ℝ) * η) ^ (k + 1) *
            openWalkExpSum_ctld (Nc := Nc) (κ / 2) k 0 := by
          rw [← Finset.mul_sum, sum_finChain_exp_eq_openWalkExpSum_ctld (κ / 2) k 0]
      _ ≤ ((Fintype.card α : ℝ) * η) ^ (k + 1) * S_ct ^ k := by
          have h := openWalkExpSum_le_pow_ctld (Nc := Nc) (by linarith : 0 < κ / 2) k 0
          have heq8 : (κ / 2) / 4 = κ / 8 := by ring
          rw [heq8] at h
          exact mul_le_mul_of_nonneg_left h (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) _)
  -- Step 4: Combine fiberwise sum + root union bound and cancel `(k + 1)⁻¹ * (k + 1) = 1`.
  have hban_pin :
      polymerBanachNorm (κ / 2) (torusSpan4D Nc)
          (fun X ↦ if (0 : Site4D Nc) ∈ X then walkTraceSupport K k X / ((k + 1 : ℕ) : ℝ) else 0) =
        ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
          |walkTraceSupport K k X / ((k + 1 : ℕ) : ℝ)| *
            Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) := by
    unfold polymerBanachNorm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases h0 : (0 : Site4D Nc) ∈ X <;> simp [h0]
  rw [hban_pin]
  calc (∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
          |walkTraceSupport K k X / ((k + 1 : ℕ) : ℝ)| *
            Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)))
      ≤ ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
          (((k + 1 : ℕ) : ℝ))⁻¹ *
            ∑ w ∈ Finset.univ.filter (fun w ↦ Finset.univ.image w = X), W_bound w :=
        Finset.sum_le_sum fun X _ ↦ hX_bd X
    _ = (((k + 1 : ℕ) : ℝ))⁻¹ *
          ∑ w ∈ Finset.univ.filter
              (fun w : ZMod (k + 1) → Site4D Nc ↦ (0 : Site4D Nc) ∈ Finset.univ.image w),
            W_bound w := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_filter]
        have hpush : ∀ X : Finset (Site4D Nc),
            (if (0 : Site4D Nc) ∈ X then
              ∑ w : ZMod (k + 1) → Site4D Nc, (if Finset.univ.image w = X then W_bound w else 0)
            else 0) =
            ∑ w : ZMod (k + 1) → Site4D Nc,
              if (0 : Site4D Nc) ∈ X ∧ Finset.univ.image w = X then W_bound w else 0 := fun X ↦ by
          by_cases h0 : (0 : Site4D Nc) ∈ X <;> simp [h0]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single (Finset.univ.image w)]
        · simp
        · intro X _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ *
          ∑ z₀ : ZMod (k + 1),
            ∑ w ∈ Finset.univ.filter (fun w : ZMod (k + 1) → Site4D Nc ↦ w z₀ = 0),
              W_bound w := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk1_pos.le)
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases h0 : (0 : Site4D Nc) ∈ Finset.univ.image w
        · rw [ite_eq_left h0]
          obtain ⟨z₀, _, hz₀⟩ := Finset.mem_image.mp h0
          exact (by rw [ite_eq_left hz₀] : W_bound w ≤ if w z₀ = 0 then W_bound w else 0).trans
            (Finset.single_le_sum (f := fun z ↦ if w z = 0 then W_bound w else 0)
              (fun z _ ↦ by split_ifs <;> [exact hW_nn w; exact le_rfl])
              (Finset.mem_univ z₀))
        · rw [ite_eq_right h0]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hW_nn w; exact le_rfl]
    _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ *
          ∑ _z₀ : ZMod (k + 1), (((Fintype.card α : ℝ) * η) ^ (k + 1) * S_ct ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₀ _ ↦ hpinned_sum z₀)
          (inv_nonneg.mpr hk1_pos.le)
    _ = ((Fintype.card α : ℝ) * η) ^ (k + 1) * S_ct ^ k := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card (k + 1), nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hk1_pos.ne', one_mul]

/-- Truncated `m ≥ 3` Mercator `log det` remainder polymer activity on `X : Finset (Site4D Nc)`
    after extracting `Tr K - (1 / 2) * Tr (K ^ 2)`. -/
def detRem3Polymer {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α]
    (K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ) (N_ord : ℕ)
    (X : Finset (Site4D Nc)) : ℝ :=
  ∑ m ∈ Finset.range N_ord,
    ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * walkTraceSupport K (m + 2) X

/-- **`CTLD1d` (`combesThomas_log_det_rem3_banach_and_wrap_le`):**
    1. Exact Mercator remainder conservation (`=`): summing `detRem3Polymer K N_ord X` over all
       `X : Finset (Site4D Nc)` equals `∑ m ∈ Finset.range N_ord, ((-1)^(m+4)/(m+3)) * Tr(K^(m+3))`;
    2. **Volume-free (`Nc`- and `N_ord`-independent)** `0`-pinned Banach bound
       `polymerBanachNorm (κ / 2) (torusSpan4D Nc) (fun X ↦ if 0 ∈ X then detRem3Polymer ... else 0)
       ≤ ((|α| * η) ^ 3 * S_ct ^ 2) / (1 - |α| * η * S_ct)` whenever `|α| * η * S_ct < 1`;
    3. Exponential `L_wrap` torus-wrapping tail bound
       `|∑_{torusSpan4D X ≥ L_wrap} detRem3Polymer K N_ord X| ≤
       |Site4D Nc| * (((|α| * η) ^ 3 * S_ct ^ 2) / (1 - q)) * exp(-(κ / 2) * L_wrap)`. -/
theorem combesThomas_log_det_rem3_banach_and_wrap_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {α : Type*} [Fintype α] [DecidableEq α]
    {K : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ}
    {κ η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η)
    (hK : ∀ (x y : Site4D Nc) (a b : α),
      |K (x, a) (y, b)| ≤ η * Real.exp (-κ * (torusPairDist4D x y : ℝ)))
    (hq : (Fintype.card α : ℝ) * η * ((2 / (1 - Real.exp (-(κ / 8)))) ^ 4) < 1)
    (N_ord : ℕ) :
    let S_ct : ℝ := (2 / (1 - Real.exp (-(κ / 8)))) ^ 4
    let q : ℝ := (Fintype.card α : ℝ) * η * S_ct
    let B_rem3 : ℝ := ((Fintype.card α : ℝ) * η) ^ 3 * S_ct ^ 2 / (1 - q)
    ((∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) =
      ∑ m ∈ Finset.range N_ord,
        ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * Matrix.trace (K ^ (m + 3))) ∧
    polymerBanachNorm (κ / 2) (torusSpan4D Nc)
        (fun X ↦ if (0 : Site4D Nc) ∈ X then detRem3Polymer K N_ord X else 0) ≤ B_rem3 ∧
    (∀ L_wrap : ℕ,
      |∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
          detRem3Polymer K N_ord X| ≤
        (Fintype.card (Site4D Nc) : ℝ) * B_rem3 * Real.exp (-(κ / 2) * (L_wrap : ℝ))) := by
  intro S_ct q B_rem3
  have hS_nn : 0 ≤ S_ct := by
    have h1 := sum_site4D_exp_torusPairDist4D_le (0 : Site4D Nc) (by linarith : 0 < κ / 2)
    have hnn : 0 ≤ ∑ y : Site4D Nc, Real.exp (-(κ / 2) * (torusPairDist4D 0 y : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have heq8 : (κ / 2) / 4 = κ / 8 := by ring
    rw [heq8] at h1
    exact hnn.trans h1
  have hq_nn : 0 ≤ q := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) hS_nn
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq
  -- Part 1: Exact sum conservation.
  have hcons : (∑ X : Finset (Site4D Nc), detRem3Polymer K N_ord X) =
      ∑ m ∈ Finset.range N_ord,
        ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * Matrix.trace (K ^ (m + 3)) := by
    unfold detRem3Polymer
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, (walkTraceSupport_locality_and_sum_eq_trace K (m + 2)).2]
  have hpin_eq : ∀ f : Finset (Site4D Nc) → ℝ,
      polymerBanachNorm (κ / 2) (torusSpan4D Nc)
          (fun X ↦ if (0 : Site4D Nc) ∈ X then f X else 0) =
        ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
          |f X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) := fun f ↦ by
    unfold polymerBanachNorm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases h0 : (0 : Site4D Nc) ∈ X <;> simp [h0]
  -- Part 2: `0`-pinned Banach bound via `CTLD1c` + geometric series.
  have hban : polymerBanachNorm (κ / 2) (torusSpan4D Nc)
      (fun X ↦ if (0 : Site4D Nc) ∈ X then detRem3Polymer K N_ord X else 0) ≤ B_rem3 := by
    rw [hpin_eq]
    unfold detRem3Polymer
    calc (∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
            |∑ m ∈ Finset.range N_ord,
              ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * walkTraceSupport K (m + 2) X| *
              Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)))
        ≤ ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
            ∑ m ∈ Finset.range N_ord,
              |walkTraceSupport K (m + 2) X / ((m + 3 : ℕ) : ℝ)| *
                Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) := by
          refine Finset.sum_le_sum fun X _ ↦ ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            ← abs_div]
      _ = ∑ m ∈ Finset.range N_ord,
            polymerBanachNorm (κ / 2) (torusSpan4D Nc)
              (fun X ↦ if (0 : Site4D Nc) ∈ X then
                walkTraceSupport K (m + 2) X / ((m + 3 : ℕ) : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ (hpin_eq _).symm
      _ ≤ ∑ m ∈ Finset.range N_ord,
            (((Fintype.card α : ℝ) * η) ^ (m + 3) * S_ct ^ (m + 2)) :=
          Finset.sum_le_sum fun m _ ↦ walkTraceSupport_pinned_banach_le hκ hη hK (m + 2)
      _ = (((Fintype.card α : ℝ) * η) ^ 3 * S_ct ^ 2) * ∑ m ∈ Finset.range N_ord, q ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [q]; ring
      _ ≤ B_rem3 := by
          have hgeom := hasSum_geometric_of_lt_one hq_nn hq
          have hsum_le : (∑ m ∈ Finset.range N_ord, q ^ m) ≤ (1 - q)⁻¹ :=
            sum_le_hasSum (Finset.range N_ord) (fun _ _ ↦ pow_nonneg hq_nn _) hgeom
          calc (((Fintype.card α : ℝ) * η) ^ 3 * S_ct ^ 2) * ∑ m ∈ Finset.range N_ord, q ^ m
              ≤ (((Fintype.card α : ℝ) * η) ^ 3 * S_ct ^ 2) * (1 - q)⁻¹ :=
                mul_le_mul_of_nonneg_left hsum_le
                  (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) 3) (sq_nonneg S_ct))
            _ = B_rem3 := div_eq_mul_inv _ _ |>.symm
  -- Part 3: Wrapping tail bound by translation-pinning over `x₀ ∈ Site4D Nc`.
  refine ⟨hcons, hban, fun L_wrap ↦ ?_⟩
  -- For any shift `x₀ : Site4D Nc`, re-centering `K` by `x ↦ x₀ + x` gives the same Banach bound.
  have hshift_ban : ∀ x₀ : Site4D Nc,
      (∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ x₀ ∈ X),
        |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))) ≤ B_rem3 := by
    intro x₀
    let K_sh : Matrix (Site4D Nc × α) (Site4D Nc × α) ℝ :=
      fun p r ↦ K (x₀ + p.1, p.2) (x₀ + r.1, r.2)
    have hdist_sh : ∀ x y : Site4D Nc, torusPairDist4D (x₀ + x) (x₀ + y) = torusPairDist4D x y := by
      intro x y
      -- Note: use `torusPairDist4D` translation invariance via `sub_eq_iff_eq_add` on fibers,
      -- or bound directly by cyclic ZMod coordinate distance invariance!
      unfold torusPairDist4D
      refine Finset.sup_congr rfl fun μ _ ↦ ?_
      let n := Nc μ
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      have hvx := ZMod.val_lt (x μ); have hvy := ZMod.val_lt (y μ)
      have hvx0 := ZMod.val_lt (x₀ μ)
      have hadd_x : ((x₀ + x) μ).val = ((x₀ μ).val + (x μ).val) % n := ZMod.val_add (x₀ μ) (x μ)
      have hadd_y : ((x₀ + y) μ).val = ((x₀ μ).val + (y μ).val) % n := ZMod.val_add (x₀ μ) (y μ)
      rw [hadd_x, hadd_y]
      unfold torusTimeDist Nat.dist
      by_cases h1 : (x₀ μ).val + (x μ).val < n <;> by_cases h2 : (x₀ μ).val + (y μ).val < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
      · have hm2 : ((x₀ μ).val + (y μ).val) % n = (x₀ μ).val + (y μ).val - n := by
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ (x₀ μ).val + (y μ).val),
            Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt h1, hm2]; omega
      · have hm1 : ((x₀ μ).val + (x μ).val) % n = (x₀ μ).val + (x μ).val - n := by
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ (x₀ μ).val + (x μ).val),
            Nat.mod_eq_of_lt (by omega)]
        rw [hm1, Nat.mod_eq_of_lt h2]; omega
      · have hm1 : ((x₀ μ).val + (x μ).val) % n = (x₀ μ).val + (x μ).val - n := by
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ (x₀ μ).val + (x μ).val),
            Nat.mod_eq_of_lt (by omega)]
        have hm2 : ((x₀ μ).val + (y μ).val) % n = (x₀ μ).val + (y μ).val - n := by
          rw [Nat.mod_eq_sub_mod (by omega : n ≤ (x₀ μ).val + (y μ).val),
            Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]; omega
    have hK_sh : ∀ (x y : Site4D Nc) (a b : α),
        |K_sh (x, a) (y, b)| ≤ η * Real.exp (-κ * (torusPairDist4D x y : ℝ)) := fun x y a b ↦ by
      dsimp [K_sh]; rw [← hdist_sh x y]; exact hK _ _ _ _
    -- Apply `hban`-proof to `K_sh` and shift `X ↦ X.image (x₀ + ·)`.
    let shSet : Finset (Site4D Nc) ≃ Finset (Site4D Nc) :=
      { toFun := fun Y ↦ Y.image (x₀ + ·)
        invFun := fun X ↦ X.image (-x₀ + ·)
        left_inv := fun Y ↦ by
          ext y; simp
        right_inv := fun X ↦ by
          ext x; simp [← add_assoc] }
    have hwalk_sh : ∀ (k' : ℕ) (Y : Finset (Site4D Nc)),
        walkTraceSupport K_sh k' Y = walkTraceSupport K k' (shSet Y) := fun k' Y ↦ by
      unfold walkTraceSupport
      simp_rw [Finset.sum_filter]
      let shW : (ZMod (k' + 1) → Site4D Nc) ≃ (ZMod (k' + 1) → Site4D Nc) :=
        Equiv.arrowCongr (Equiv.refl _) (Equiv.addLeft x₀)
      symm
      rw [← shW.sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hshW_app : ∀ (a : ZMod (k' + 1)), shW w a = x₀ + w a := fun _ ↦ rfl
      have himg : (Finset.univ.image (shW w) = shSet Y) ↔ (Finset.univ.image w = Y) := by
        constructor
        · intro h
          have h' := congrArg shSet.symm h
          rw [Equiv.symm_apply_apply] at h'
          rw [← h']
          ext y
          simp only [shSet, Equiv.coe_fn_symm_mk, Finset.mem_image, Finset.mem_univ, true_and,
            hshW_app]
          constructor
          · rintro ⟨a, ha⟩; exact ⟨x₀ + w a, ⟨a, rfl⟩, by rw [← ha, neg_add_cancel_left]⟩
          · rintro ⟨_, ⟨a, rfl⟩, hya⟩; exact ⟨a, by rw [← hya, neg_add_cancel_left]⟩
        · rintro rfl
          ext x
          simp only [shSet, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_univ, true_and, hshW_app]
          constructor
          · rintro ⟨a, ha⟩; exact ⟨w a, ⟨a, rfl⟩, ha⟩
          · rintro ⟨_, ⟨a, rfl⟩, hxa⟩; exact ⟨a, hxa⟩
      by_cases hw : Finset.univ.image w = Y
      · rw [ite_eq_left (himg.mpr hw), ite_eq_left hw]; rfl
      · rw [ite_eq_right (mt himg.mp hw), ite_eq_right hw]
    have hrem_sh : ∀ Y : Finset (Site4D Nc),
        detRem3Polymer K_sh N_ord Y = detRem3Polymer K N_ord (shSet Y) := fun Y ↦ by
      unfold detRem3Polymer; simp_rw [hwalk_sh]
    have hspan_sh : ∀ Y : Finset (Site4D Nc),
        torusSpan4D Nc (shSet Y) = torusSpan4D Nc Y := fun Y ↦ by
      unfold torusSpan4D
      apply le_antisymm
      · refine Finset.sup_le fun ⟨u, v⟩ huv ↦ ?_
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        rw [hdist_sh x y]
        exact Finset.le_sup (b := (x, y))
          (f := fun p : Site4D Nc × Site4D Nc ↦ torusPairDist4D p.1 p.2)
          (Finset.mem_product.mpr ⟨hx, hy⟩)
      · refine Finset.sup_le fun ⟨x, y⟩ hxy ↦ ?_
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        rw [← hdist_sh x y]
        exact Finset.le_sup (f := fun p : Site4D Nc × Site4D Nc ↦ torusPairDist4D p.1 p.2)
          (b := (x₀ + x, x₀ + y))
          (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩)
    -- Re-index `X` via `shSet`.
    have hsum_eq :
        (∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ x₀ ∈ X),
          |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))) =
        polymerBanachNorm (κ / 2) (torusSpan4D Nc)
          (fun X ↦ if (0 : Site4D Nc) ∈ X then detRem3Polymer K_sh N_ord X else 0) := by
      rw [hpin_eq]
      simp_rw [Finset.sum_filter]
      rw [← shSet.sum_comp]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hmem : (x₀ ∈ shSet Y) ↔ ((0 : Site4D Nc) ∈ Y) := by
        simp [shSet]
      by_cases h0 : (0 : Site4D Nc) ∈ Y
      · rw [ite_eq_left (hmem.mpr h0), ite_eq_left h0, hrem_sh Y, hspan_sh Y]
      · rw [ite_eq_right (mt hmem.mp h0), ite_eq_right h0]
    rw [hsum_eq]
    -- Apply Part 2 to `K_sh`.
    rw [hpin_eq]
    unfold detRem3Polymer
    calc (∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
            |∑ m ∈ Finset.range N_ord,
              ((-1 : ℝ) ^ (m + 4) / ((m + 3 : ℕ) : ℝ)) * walkTraceSupport K_sh (m + 2) X| *
              Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)))
        ≤ ∑ m ∈ Finset.range N_ord,
            polymerBanachNorm (κ / 2) (torusSpan4D Nc)
              (fun X ↦ if (0 : Site4D Nc) ∈ X then
                walkTraceSupport K_sh (m + 2) X / ((m + 3 : ℕ) : ℝ) else 0) := by
          have h1 : (∑ m ∈ Finset.range N_ord,
              polymerBanachNorm (κ / 2) (torusSpan4D Nc)
                (fun X ↦ if (0 : Site4D Nc) ∈ X then
                  walkTraceSupport K_sh (m + 2) X / ((m + 3 : ℕ) : ℝ) else 0)) =
              ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ (0 : Site4D Nc) ∈ X),
                ∑ m ∈ Finset.range N_ord,
                  |walkTraceSupport K_sh (m + 2) X / ((m + 3 : ℕ) : ℝ)| *
                    Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) := by
            simp_rw [hpin_eq]; rw [Finset.sum_comm]
          rw [h1]
          refine Finset.sum_le_sum fun X _ ↦ ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            ← abs_div]
      _ ≤ ∑ m ∈ Finset.range N_ord,
            (((Fintype.card α : ℝ) * η) ^ (m + 3) * S_ct ^ (m + 2)) :=
          Finset.sum_le_sum fun m _ ↦ walkTraceSupport_pinned_banach_le hκ hη hK_sh (m + 2)
      _ = (((Fintype.card α : ℝ) * η) ^ 3 * S_ct ^ 2) * ∑ m ∈ Finset.range N_ord, q ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by dsimp [q]; ring
      _ ≤ B_rem3 := by
          have hgeom := hasSum_geometric_of_lt_one hq_nn hq
          have hsum_le := sum_le_hasSum (Finset.range N_ord) (fun _ _ ↦ pow_nonneg hq_nn _) hgeom
          exact (mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) 3)
              (sq_nonneg S_ct))).trans_eq (div_eq_mul_inv _ _).symm
  -- Empty polymer `∅` has `walkTraceSupport K k' ∅ = 0` (`Finset.univ.image w` is nonempty!).
  have hempty_zero : detRem3Polymer K N_ord ∅ = 0 := by
    unfold detRem3Polymer walkTraceSupport
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hf0 : Finset.univ.filter
        (fun w : ZMod (m + 3) → Site4D Nc ↦ Finset.univ.image w = ∅) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun w _ h ↦ ?_
      exact Finset.notMem_empty (w 0) (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ 0))
    rw [hf0, Finset.sum_empty, mul_zero]
  calc |∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
          detRem3Polymer K N_ord X|
      ≤ ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
          |detRem3Polymer K N_ord X| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
          ((∑ x₀ : Site4D Nc, if x₀ ∈ X then
            |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) else 0) *
            Real.exp (-(κ / 2) * (L_wrap : ℝ))) := by
        refine Finset.sum_le_sum fun X hX ↦ ?_
        by_cases hX_emp : X = ∅
        · subst hX_emp; rw [hempty_zero, abs_zero]; simp
        · obtain ⟨x₁, hx₁⟩ := Finset.nonempty_iff_ne_empty.mpr hX_emp
          have hLw : (L_wrap : ℝ) ≤ (torusSpan4D Nc X : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hX).2
          have hexp_one : 1 ≤ Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) *
              Real.exp (-(κ / 2) * (L_wrap : ℝ)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          have h1 : |detRem3Polymer K N_ord X| ≤
              (|detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))) *
                Real.exp (-(κ / 2) * (L_wrap : ℝ)) := by
            simpa only [mul_assoc] using
              le_mul_of_one_le_right (abs_nonneg _) hexp_one
          have h2 : |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) ≤
              ∑ x₀ : Site4D Nc, if x₀ ∈ X then
                |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
              else 0 := by
            calc |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
                = (if x₁ ∈ X then
                    |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
                  else 0) := (ite_eq_left hx₁).symm
              _ ≤ ∑ x₀ : Site4D Nc, if x₀ ∈ X then
                    |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
                  else 0 := Finset.single_le_sum
                  (f := fun x₀ : Site4D Nc ↦ if x₀ ∈ X then
                    |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
                  else 0)
                  (fun _ _ ↦ by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le;
                    exact le_rfl])
                  (Finset.mem_univ x₁)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    _ ≤ (∑ x₀ : Site4D Nc,
          ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ x₀ ∈ X),
            |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))) *
          Real.exp (-(κ / 2) * (L_wrap : ℝ)) := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc (∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc X),
                ∑ x₀ : Site4D Nc, if x₀ ∈ X then
                  |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
                else 0)
            ≤ ∑ X : Finset (Site4D Nc),
                ∑ x₀ : Site4D Nc, if x₀ ∈ X then
                  |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ))
                else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun X ↦ Finset.sum_nonneg fun _ _ ↦ by
                split_ifs <;> [exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le; exact le_rfl]
          _ = ∑ x₀ : Site4D Nc,
                ∑ X ∈ Finset.univ.filter (fun X : Finset (Site4D Nc) ↦ x₀ ∈ X),
                  |detRem3Polymer K N_ord X| * Real.exp ((κ / 2) * (torusSpan4D Nc X : ℝ)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x₀ _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ (∑ _x₀ : Site4D Nc, B_rem3) * Real.exp (-(κ / 2) * (L_wrap : ℝ)) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x₀ _ ↦ hshift_ban x₀) (Real.exp_pos _).le
    _ = (Fintype.card (Site4D Nc) : ℝ) * B_rem3 * Real.exp (-(κ / 2) * (L_wrap : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Section 2 (`CTLD2`): `(UM*)` Unimodal vs Secondary-Well Theorem & Jacobian Saddle Sandwich -/

section CTLD2
open Aperanton.SUNCompactSimpleLieGroup4D

/-- **`CTLD2a-1` (`faithfulCarrier_lieAlg_trace_eq_zero`):**
    Every element `X ∈ F.lieAlg` of an arbitrary `F : FaithfulGaugeCarrier G d` (`Spin(4k)`
    reducible Dirac included) has `X.trace = 0` (proved via Riesz representation on
    `(F.lieAlg, frobInner)` + ad-invariance + `F.lieAlg_center_eq_bot`). -/
theorem faithfulCarrier_lieAlg_trace_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ F.lieAlg) :
    X.trace = 0 := by
  obtain ⟨e, _, hspan⟩ := exists_frobOrthonormal_basis F.lieAlg
  let Z_tr : F.lieAlg := ∑ i, ((e i).1.trace).im • e i
  have hZ_val : Z_tr.1 = ∑ i, ((e i).1.trace).im • (e i).1 := by
    dsimp [Z_tr]
    have hcoe : ∀ s : Finset (Fin (Module.finrank ℝ F.lieAlg)),
        ((∑ i ∈ s, ((e i).1.trace).im • e i : F.lieAlg) : Matrix (Fin d) (Fin d) ℂ) =
          ∑ i ∈ s, ((e i).1.trace).im • (e i).1 := fun s ↦ by
      classical
      refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
      rw [Finset.sum_insert hat, Finset.sum_insert hat, Submodule.coe_add,
        Submodule.coe_smul_of_tower, ih]
    exact hcoe Finset.univ
  have hriesz : ∀ W : F.lieAlg, frobInner Z_tr.1 W.1 = (W.1.trace).im := fun W ↦ by
    have hW_lin : W.1 = ∑ i, frobInner (e i).1 W.1 • (e i).1 := hspan W
    have htr_im : (W.1.trace).im = ∑ i, frobInner (e i).1 W.1 * ((e i).1.trace).im := by
      conv_lhs => rw [hW_lin]
      rw [Matrix.trace_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    rw [htr_im, hZ_val]
    unfold frobInner
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_real_smul, Algebra.smul_mul_assoc, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  have had_orth : ∀ A ∈ F.lieAlg, ∀ B ∈ F.lieAlg,
      frobInner (Z_tr.1 * A - A * Z_tr.1) B = 0 := fun A hA B hB ↦ by
    have hZ_sk : Z_tr.1ᴴ = -Z_tr.1 := F.hLie_skew Z_tr.1 Z_tr.2
    have hA_sk : Aᴴ = -A := F.hLie_skew A hA
    have had_eq : frobInner (Z_tr.1 * A - A * Z_tr.1) B =
        frobInner Z_tr.1 (A * B - B * A) := by
      unfold frobInner
      have hconj : (Z_tr.1 * A - A * Z_tr.1)ᴴ = A * Z_tr.1 - Z_tr.1 * A := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hZ_sk, hA_sk, neg_mul_neg, neg_mul_neg]
      rw [hconj, hZ_sk]
      congr 1
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_neg, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.trace_mul_comm A (Z_tr.1 * B), Matrix.mul_assoc Z_tr.1 B A]
      ring
    rw [had_eq, hriesz ⟨A * B - B * A, F.hLie_brack A hA B hB⟩,
      Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self, Complex.zero_im]
  have hZ_comm : ∀ A ∈ F.lieAlg, Z_tr.1 * A = A * Z_tr.1 := fun A hA ↦ by
    have hmem : Z_tr.1 * A - A * Z_tr.1 ∈ F.lieAlg := F.hLie_brack Z_tr.1 Z_tr.2 A hA
    have h0 := had_orth A hA (Z_tr.1 * A - A * Z_tr.1) hmem
    rw [frobInner_self_eq_frobNorm_sq] at h0
    exact sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hZ0 : Z_tr.1 = 0 := F.lieAlg_center_eq_bot Z_tr.2 hZ_comm
  have him0 : (X.trace).im = 0 := by
    have h := hriesz ⟨X, hX⟩
    rw [hZ0] at h
    unfold frobInner at h
    simpa using h.symm
  have hre0 : (X.trace).re = 0 := by
    have hsk : Xᴴ = -X := F.hLie_skew X hX
    have htr_conj : star X.trace = -X.trace := by
      have h1 : (Xᴴ).trace = star X.trace := by
        simp [Matrix.trace, Matrix.diag]
      rw [← h1, hsk, Matrix.trace_neg]
    have hre := congrArg Complex.re htr_conj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  exact Complex.ext hre0 him0

private lemma norm_trace_le_dim_mul_frobNorm_ctld {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M.trace‖ ≤ (d : ℝ) * frobNorm M := by
  have hdiag : ∀ i : Fin d, ‖M i i‖ ≤ frobNorm M := fun i ↦ by
    have hsq : ‖M i i‖ ^ 2 ≤ frobNorm M ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
      have hterm : ∀ r s : Fin d,
          (M r s).re * (M r s).re + (M r s).im * (M r s).im = ‖M r s‖ ^ 2 := fun r s ↦ by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      have h1 : ‖M i i‖ ^ 2 ≤ ∑ j : Fin d, ‖M i j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖M i j‖) (Finset.mem_univ i)
      exact h1.trans (Finset.single_le_sum (f := fun r ↦ ∑ j : Fin d, ‖M r j‖ ^ 2)
        (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    nlinarith [norm_nonneg (M i i), frobNorm_nonneg M]
  calc ‖M.trace‖ = ‖∑ i : Fin d, M i i‖ := rfl
    _ ≤ ∑ i : Fin d, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, frobNorm M := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (d : ℝ) * frobNorm M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`CTLD2a-2` (`faithful_central_strictLocalMax_or_Min_of_re_sign`):**
    Morse-theoretic classification of scalar central elements (`Reading Log §56.2 G10` `(UM*)`):
    for any `F : FaithfulGaugeCarrier G d` (`[IsTopologicalGroup G] [CompactSpace G] [T2Space G]`)
    and `z : G` with `F.rep.ρ z = ζ • 1` (`‖ζ‖ = 1`):
    1. If `0 < ζ.re`, `z` is a **strict topological local maximum** of `F.wilsonPlaq` (`∃ U_nbhd,
       IsOpen U_nbhd ∧ z ∈ U_nbhd ∧ ∀ g ∈ U_nbhd, g ≠ z → F.wilsonPlaq g < F.wilsonPlaq z`);
    2. If `ζ.re < 0`, `z` is a **strict topological local minimum** of `F.wilsonPlaq` (`∃ U_nbhd,
       IsOpen U_nbhd ∧ z ∈ U_nbhd ∧ ∀ g ∈ U_nbhd, g ≠ z → F.wilsonPlaq z < F.wilsonPlaq g`). -/
theorem faithful_central_strictLocalMax_or_Min_of_re_sign
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (z : G) {ζ : ℂ} (hζ_norm : ‖ζ‖ = 1)
    (hz_rho : F.rep.ρ z = ζ • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (0 < ζ.re →
      ∃ U_nbhd : Set G, IsOpen U_nbhd ∧ z ∈ U_nbhd ∧
        ∀ g ∈ U_nbhd, g ≠ z → F.wilsonPlaq g < F.wilsonPlaq z) ∧
    (ζ.re < 0 →
      ∃ U_nbhd : Set G, IsOpen U_nbhd ∧ z ∈ U_nbhd ∧
        ∀ g ∈ U_nbhd, g ≠ z → F.wilsonPlaq z < F.wilsonPlaq g) := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  have hr_chart_pos : 0 < haarChartRadius H hCl := haarChartRadius_pos H hCl
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  -- Helper: quadratic expansion of `F.wilsonPlaq (z * expElemFaithful F X.1 X.2) - F.wilsonPlaq z`.
  have hquad_diff : ∀ X : F.lieAlg, frobNorm X.1 ≤ 1 →
      |F.wilsonPlaq (z * expElemFaithful F X.1 X.2) - F.wilsonPlaq z +
          (ζ.re / 2) * frobNorm X.1 ^ 2| ≤
        (2 / 3 : ℝ) * (d : ℝ) * frobNorm X.1 ^ 3 := by
    intro X hX1
    set R₃ := NormedSpace.exp X.1 - expTaylorPoly 3 X.1
    have hR₃_fn : frobNorm R₃ ≤ (2 / 3 : ℝ) * frobNorm X.1 ^ 3 := by
      have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) X.1
      have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
      rw [hf3] at h
      have hexp4 : Real.exp (frobNorm X.1) ≤ 4 :=
        (Real.exp_le_exp.mpr hX1).trans (by linarith [Real.exp_one_lt_d9])
      calc frobNorm R₃ ≤ (1 / 6 : ℝ) * frobNorm X.1 ^ 3 * Real.exp (frobNorm X.1) := h
        _ ≤ (1 / 6 : ℝ) * frobNorm X.1 ^ 3 * 4 :=
            mul_le_mul_of_nonneg_left hexp4
              (mul_nonneg (by norm_num) (pow_nonneg (frobNorm_nonneg X.1) 3))
        _ = (2 / 3 : ℝ) * frobNorm X.1 ^ 3 := by ring
    have hexp_split : NormedSpace.exp X.1 - 1 = X.1 + (1 / 2 : ℝ) • X.1 ^ 2 + R₃ := by
      dsimp [R₃]; rw [expTaylorPoly_three]; abel
    have htr_X : X.1.trace = 0 := faithfulCarrier_lieAlg_trace_eq_zero F X.2
    have htr_X2 : (X.1 ^ 2).trace = -((frobNorm X.1 ^ 2 : ℝ) : ℂ) := by
      have hsk : X.1ᴴ = -X.1 := F.hLie_skew X.1 X.2
      have hsq : X.1 ^ 2 = -(X.1ᴴ * X.1) := by rw [sq, hsk, Matrix.neg_mul, neg_neg]
      rw [hsq, Matrix.trace_neg]
      congr 1
      have hre : ((X.1ᴴ * X.1).trace).re = frobNorm X.1 ^ 2 := by
        rw [← frobInner_self_eq_frobNorm_sq]; rfl
      have him : ((X.1ᴴ * X.1).trace).im = 0 := by
        have hself : (X.1ᴴ * X.1)ᴴ = X.1ᴴ * X.1 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hst : star (X.1ᴴ * X.1).trace = (X.1ᴴ * X.1).trace := by
          calc star (X.1ᴴ * X.1).trace = ((X.1ᴴ * X.1)ᴴ).trace := by
                simp [Matrix.trace, Matrix.diag]
            _ = (X.1ᴴ * X.1).trace := by rw [hself]
        have hi := congrArg Complex.im hst
        simp only [Complex.star_def, Complex.conj_im] at hi
        linarith
      exact Complex.ext hre him
    have hdiff_eq :
        F.wilsonPlaq (z * expElemFaithful F X.1 X.2) - F.wilsonPlaq z +
          (ζ.re / 2) * frobNorm X.1 ^ 2 =
        (ζ * R₃.trace).re := by
      change (F.rep.ρ (z * expElemFaithful F X.1 X.2)).trace.re - (F.rep.ρ z).trace.re + _ = _
      rw [F.rep.ρ_mul, rep_expElemFaithful, hz_rho, Algebra.smul_mul_assoc, Matrix.one_mul,
        ← Complex.sub_re, ← Matrix.trace_sub, ← smul_sub, Matrix.trace_smul, smul_eq_mul,
        hexp_split, Matrix.trace_add, Matrix.trace_add, htr_X, zero_add, Matrix.trace_smul,
        htr_X2, Complex.real_smul, mul_add, Complex.add_re]
      have h1 : (ζ * (((1 / 2 : ℝ) : ℂ) * -((frobNorm X.1 ^ 2 : ℝ) : ℂ))).re =
          -(ζ.re / 2) * frobNorm X.1 ^ 2 := by
        have hc : (((1 / 2 : ℝ) : ℂ) * -((frobNorm X.1 ^ 2 : ℝ) : ℂ)) =
            ((-((1 / 2 : ℝ) * frobNorm X.1 ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, mul_comm ζ _, Complex.re_ofReal_mul]
        ring
      linarith
    rw [hdiff_eq]
    calc |(ζ * R₃.trace).re| ≤ ‖ζ * R₃.trace‖ := Complex.abs_re_le_norm _
      _ = ‖ζ‖ * ‖R₃.trace‖ := norm_mul ζ R₃.trace
      _ = ‖R₃.trace‖ := by rw [hζ_norm, one_mul]
      _ ≤ (d : ℝ) * frobNorm R₃ := norm_trace_le_dim_mul_frobNorm_ctld R₃
      _ ≤ (d : ℝ) * ((2 / 3 : ℝ) * frobNorm X.1 ^ 3) :=
          mul_le_mul_of_nonneg_left hR₃_fn hd_pos.le
      _ = (2 / 3 : ℝ) * (d : ℝ) * frobNorm X.1 ^ 3 := by ring
  -- Helper constructing the open `expBall` neighborhood of `z` at radius `r_loc`.
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · let r_loc : ℝ := min (min 1 (haarChartRadius H hCl)) (ζ.re / (4 * (d : ℝ)))
    have hr_pos : 0 < r_loc :=
      lt_min (lt_min one_pos hr_chart_pos) (div_pos hpos (by positivity))
    have hr_chart : r_loc ≤ haarChartRadius H hCl :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hr_one : r_loc ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hr_zeta : r_loc ≤ ζ.re / (4 * (d : ℝ)) := min_le_right _ _
    let U_nbhd : Set G := {g : G | faithfulOnto F (z⁻¹ * g) ∈ expBall H hCl r_loc}
    have hU_open : IsOpen U_nbhd :=
      (isOpen_expBall H hCl hr_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul continuous_id))
    have hz_mem : z ∈ U_nbhd := by
      change faithfulOnto F (z⁻¹ * z) ∈ expBall H hCl r_loc
      rw [inv_mul_cancel]
      refine ⟨0, ?_, ?_⟩
      · change frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) < r_loc
        rwa [frobNorm_zero]
      · apply Subtype.ext; apply Subtype.ext
        change NormedSpace.exp (0 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ 1
        rw [NormedSpace.exp_zero, F.rep.ρ_one]
    refine ⟨U_nbhd, hU_open, hz_mem, fun g hg hne ↦ ?_⟩
    obtain ⟨v, hv_lt, hv_eq⟩ := hg
    let u := (chartToLie H hCl).symm v
    let X : F.lieAlg := chartToFaithfulLie F u
    have hu_exp : expEucl H hCl u = faithfulOnto F (z⁻¹ * g) := by
      unfold expEucl; rw [(chartToLie H hCl).apply_symm_apply]; exact hv_eq
    have hg_eq : g = z * expElemFaithful F X.1 X.2 := by
      have h1 : z⁻¹ * g = (faithfulHomeomorph F).symm (faithfulOnto F (z⁻¹ * g)) :=
        ((faithfulHomeomorph F).symm_apply_apply (z⁻¹ * g)).symm
      rw [← hu_exp, faithfulHomeomorph_symm_expEucl_eq_expElemFaithful F u] at h1
      exact eq_mul_of_inv_mul_eq h1
    have hX_norm : frobNorm X.1 = frobNorm v.1 := by
      change frobNorm (chartToLie H hCl u).1 = frobNorm v.1
      rw [(chartToLie H hCl).apply_symm_apply]
    have hX_ne0 : frobNorm X.1 ≠ 0 := by
      intro h0
      have hX0 : X.1 = 0 := frobNorm_eq_zero.mp h0
      apply hne
      rw [hg_eq]
      apply F.faithful
      rw [F.rep.ρ_mul, rep_expElemFaithful, hX0, NormedSpace.exp_zero, Matrix.mul_one]
    have hX_pos : 0 < frobNorm X.1 := lt_of_le_of_ne (frobNorm_nonneg X.1) hX_ne0.symm
    have hX_lt : frobNorm X.1 < r_loc := by rw [hX_norm]; exact hv_lt
    have hq := (abs_le.mp (hquad_diff X (hX_lt.le.trans hr_one))).2
    rw [hg_eq]
    have hcub_lt : (2 / 3 : ℝ) * (d : ℝ) * frobNorm X.1 ^ 3 <
        (ζ.re / 2) * frobNorm X.1 ^ 2 := by
      have h1 : frobNorm X.1 < ζ.re / (4 * (d : ℝ)) := lt_of_lt_of_le hX_lt hr_zeta
      have h2 : 4 * (d : ℝ) * frobNorm X.1 < ζ.re := by
        have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mp h1
        linarith
      have hsq_pos : 0 < frobNorm X.1 ^ 2 := sq_pos_of_pos hX_pos
      nlinarith
    linarith
  · let r_loc : ℝ := min (min 1 (haarChartRadius H hCl)) ((-ζ.re) / (4 * (d : ℝ)))
    have hr_pos : 0 < r_loc :=
      lt_min (lt_min one_pos hr_chart_pos) (div_pos (neg_pos.mpr hneg) (by positivity))
    have hr_chart : r_loc ≤ haarChartRadius H hCl :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hr_one : r_loc ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hr_zeta : r_loc ≤ (-ζ.re) / (4 * (d : ℝ)) := min_le_right _ _
    let U_nbhd : Set G := {g : G | faithfulOnto F (z⁻¹ * g) ∈ expBall H hCl r_loc}
    have hU_open : IsOpen U_nbhd :=
      (isOpen_expBall H hCl hr_chart).preimage
        ((continuous_faithfulOnto F).comp (continuous_const.mul continuous_id))
    have hz_mem : z ∈ U_nbhd := by
      change faithfulOnto F (z⁻¹ * z) ∈ expBall H hCl r_loc
      rw [inv_mul_cancel]
      refine ⟨0, ?_, ?_⟩
      · change frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) < r_loc
        rwa [frobNorm_zero]
      · apply Subtype.ext; apply Subtype.ext
        change NormedSpace.exp (0 : Matrix (Fin d) (Fin d) ℂ) = F.rep.ρ 1
        rw [NormedSpace.exp_zero, F.rep.ρ_one]
    refine ⟨U_nbhd, hU_open, hz_mem, fun g hg hne ↦ ?_⟩
    obtain ⟨v, hv_lt, hv_eq⟩ := hg
    let u := (chartToLie H hCl).symm v
    let X : F.lieAlg := chartToFaithfulLie F u
    have hu_exp : expEucl H hCl u = faithfulOnto F (z⁻¹ * g) := by
      unfold expEucl; rw [(chartToLie H hCl).apply_symm_apply]; exact hv_eq
    have hg_eq : g = z * expElemFaithful F X.1 X.2 := by
      have h1 : z⁻¹ * g = (faithfulHomeomorph F).symm (faithfulOnto F (z⁻¹ * g)) :=
        ((faithfulHomeomorph F).symm_apply_apply (z⁻¹ * g)).symm
      rw [← hu_exp, faithfulHomeomorph_symm_expEucl_eq_expElemFaithful F u] at h1
      exact eq_mul_of_inv_mul_eq h1
    have hX_norm : frobNorm X.1 = frobNorm v.1 := by
      change frobNorm (chartToLie H hCl u).1 = frobNorm v.1
      rw [(chartToLie H hCl).apply_symm_apply]
    have hX_ne0 : frobNorm X.1 ≠ 0 := by
      intro h0
      have hX0 : X.1 = 0 := frobNorm_eq_zero.mp h0
      apply hne
      rw [hg_eq]
      apply F.faithful
      rw [F.rep.ρ_mul, rep_expElemFaithful, hX0, NormedSpace.exp_zero, Matrix.mul_one]
    have hX_pos : 0 < frobNorm X.1 := lt_of_le_of_ne (frobNorm_nonneg X.1) hX_ne0.symm
    have hX_lt : frobNorm X.1 < r_loc := by rw [hX_norm]; exact hv_lt
    have hq := (abs_le.mp (hquad_diff X (hX_lt.le.trans hr_one))).1
    rw [hg_eq]
    have hcub_lt : (2 / 3 : ℝ) * (d : ℝ) * frobNorm X.1 ^ 3 <
        ((-ζ.re) / 2) * frobNorm X.1 ^ 2 := by
      have h1 : frobNorm X.1 < (-ζ.re) / (4 * (d : ℝ)) := lt_of_lt_of_le hX_lt hr_zeta
      have h2 : 4 * (d : ℝ) * frobNorm X.1 < -ζ.re := by
        have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))).mp h1
        linarith
      have hsq_pos : 0 < frobNorm X.1 ^ 2 := sq_pos_of_pos hX_pos
      nlinarith
    linarith

/-- **`CTLD2a-3` (`sun_unimodal_su2_su3_vs_su5_secondary_localMax`):**
    Two-sided formalization of `Reading Log §56.2 G10` (`(UM*)` Unimodal vs Bulk-Transition
    Secondary Wells):
    1. **`SU(2)` (`SUNGroup 2`) & `SU(3)` (`SUNGroup 3`) Unimodality:** `z = 1` is the **unique**
       central element that can be a local maximum of `wilsonPlaq` — every `z ∈ Subgroup.center`
       with `z ≠ 1` is a **strict topological local minimum** (`wilsonPlaq z < wilsonPlaq g` on a
       punctured neighborhood);
    2. **`SU(5)` (`SUNGroup 5`) Secondary Local Maxima (`N ≥ 5` Bulk-Transition Foil):** there exist
       two distinct non-identity central elements `z₁ ≠ z₂` in `Subgroup.center (SUNGroup 5)`
       (`z₁ ≠ 1`, `z₂ ≠ 1`) with `0 < wilsonPlaq z₁ = wilsonPlaq z₂ = 5 * (√5 - 1) / 4`, **both**
       of which are **strict topological local maxima** of `wilsonPlaq` on `SUNGroup 5`. -/
theorem sun_unimodal_su2_su3_vs_su5_secondary_localMax :
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let F₃ := sunFaithfulGaugeCarrier 3 (by norm_num)
    let F₅ := sunFaithfulGaugeCarrier 5 (by norm_num)
    (∀ z ∈ Subgroup.center (SUNGroup 2), z ≠ 1 →
      F₂.wilsonPlaq z < 0 ∧
      ∃ U_nbhd : Set (SUNGroup 2), IsOpen U_nbhd ∧ z ∈ U_nbhd ∧
        ∀ g ∈ U_nbhd, g ≠ z → F₂.wilsonPlaq z < F₂.wilsonPlaq g) ∧
    (∀ z ∈ Subgroup.center (SUNGroup 3), z ≠ 1 →
      F₃.wilsonPlaq z < 0 ∧
      ∃ U_nbhd : Set (SUNGroup 3), IsOpen U_nbhd ∧ z ∈ U_nbhd ∧
        ∀ g ∈ U_nbhd, g ≠ z → F₃.wilsonPlaq z < F₃.wilsonPlaq g) ∧
    (∃ z₁ z₂ : SUNGroup 5,
      z₁ ∈ Subgroup.center (SUNGroup 5) ∧
      z₂ ∈ Subgroup.center (SUNGroup 5) ∧
      z₁ ≠ 1 ∧ z₂ ≠ 1 ∧ z₁ ≠ z₂ ∧
      F₅.wilsonPlaq z₁ = 5 * (Real.sqrt 5 - 1) / 4 ∧
      F₅.wilsonPlaq z₂ = 5 * (Real.sqrt 5 - 1) / 4 ∧
      0 < F₅.wilsonPlaq z₁ ∧
      (∃ U₁ : Set (SUNGroup 5), IsOpen U₁ ∧ z₁ ∈ U₁ ∧
        ∀ g ∈ U₁, g ≠ z₁ → F₅.wilsonPlaq g < F₅.wilsonPlaq z₁) ∧
      (∃ U₂ : Set (SUNGroup 5), IsOpen U₂ ∧ z₂ ∈ U₂ ∧
        ∀ g ∈ U₂, g ≠ z₂ → F₅.wilsonPlaq g < F₅.wilsonPlaq z₂)) := by
  intro F₂ F₃ F₅
  refine ⟨fun z hz hne ↦ ?_, fun z hz hne ↦ ?_, ?_⟩
  · -- Part 1: `SUNGroup 2`.
    obtain ⟨ζ, hζ2, hζ_norm, hmat⟩ := (sun_mem_center_iff le_rfl z).mp hz
    have hζ_m1 : ζ = -1 := by
      have hsub : (ζ - 1) * (ζ + 1) = 0 := by linear_combination hζ2
      rcases mul_eq_zero.mp hsub with h1 | hm1
      · exfalso; apply hne; apply sun_ext
        rw [hmat, sub_eq_zero.mp h1, one_smul]; rfl
      · linear_combination hm1
    have hre_neg : ζ.re < 0 := by rw [hζ_m1]; norm_num
    have hwp : F₂.wilsonPlaq z = -2 := by
      change (z.1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = -2
      rw [hmat, hζ_m1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      norm_num
    exact ⟨by linarith, (faithful_central_strictLocalMax_or_Min_of_re_sign F₂ z hζ_norm hmat).2
      hre_neg⟩
  · -- Part 2: `SUNGroup 3`.
    obtain ⟨ζ, hζ3, hζ_norm, hmat⟩ := (sun_mem_center_iff (by norm_num) z).mp hz
    have hnsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hζ_norm
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, one_pow] at h
    have hre3 : ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2 = 1 := by
      have h := congrArg Complex.re hζ3
      have hexp : (ζ ^ 3).re = ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2 := by
        calc (ζ ^ 3).re = ((ζ * ζ) * ζ).re := by congr 1; ring
          _ = ζ.re ^ 3 - 3 * ζ.re * ζ.im ^ 2 := by
              simp only [Complex.mul_re, Complex.mul_im]; ring
      rwa [hexp, Complex.one_re] at h
    have hfac : (ζ.re - 1) * (2 * ζ.re + 1) ^ 2 = 0 := by
      nlinarith [hnsq, hre3]
    have hre_val : ζ.re = -1 / 2 := by
      rcases mul_eq_zero.mp hfac with hr1 | hr_half
      · exfalso
        have hre1 : ζ.re = 1 := sub_eq_zero.mp hr1
        have him0 : ζ.im = 0 := sq_eq_zero_iff.mp (by nlinarith [hnsq, hre1])
        have hζ1 : ζ = 1 := Complex.ext hre1 him0
        apply hne; apply sun_ext
        rw [hmat, hζ1, one_smul]; rfl
      · linarith [sq_eq_zero_iff.mp hr_half]
    have hre_neg : ζ.re < 0 := by linarith
    have hwp : F₃.wilsonPlaq z = -3 / 2 := by
      change (z.1.1 : Matrix (Fin 3) (Fin 3) ℂ).trace.re = -3 / 2
      rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have htr : (ζ * ((3 : ℕ) : ℂ)).re = 3 * ζ.re := by simp [mul_comm]
      rw [htr, hre_val]; ring
    exact ⟨by linarith, (faithful_central_strictLocalMax_or_Min_of_re_sign F₃ z hζ_norm hmat).2
      hre_neg⟩
  · -- Part 3: `SUNGroup 5` fifth roots of unity `ζ₅, star ζ₅` with `c₅ = (√5 - 1) / 4 > 0`.
    let c₅ : ℝ := (Real.sqrt 5 - 1) / 4
    have hrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
      have h : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hrt5_lt3 : Real.sqrt 5 < 3 := by
      have h : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hc₅_pos : 0 < c₅ := by dsimp [c₅]; linarith
    have hc₅_lt_half : c₅ < 1 / 2 := by dsimp [c₅]; linarith
    have h1_sub_pos : 0 < 1 - c₅ ^ 2 := by nlinarith
    let s₅ : ℝ := Real.sqrt (1 - c₅ ^ 2)
    have hs₅_pos : 0 < s₅ := Real.sqrt_pos.mpr h1_sub_pos
    have hs₅_sq : s₅ ^ 2 = 1 - c₅ ^ 2 := Real.sq_sqrt h1_sub_pos.le
    have hc₅_quad : 4 * c₅ ^ 2 + 2 * c₅ - 1 = 0 := by
      dsimp [c₅]; nlinarith [hrt5_sq]
    let ζ₅ : ℂ := (c₅ : ℂ) + (s₅ : ℂ) * Complex.I
    have hζ₅_nsq : Complex.normSq ζ₅ = 1 := by
      dsimp [ζ₅]
      rw [Complex.normSq_add_mul_I]
      linarith [hs₅_sq]
    have hζ₅_norm : ‖ζ₅‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg ζ₅), ← Complex.normSq_eq_norm_sq, hζ₅_nsq, Real.sqrt_one]
    have hζ₅_pow5 : ζ₅ ^ 5 = 1 := by
      have hre5 : (ζ₅ ^ 5).re = 1 := by
        have hexp : (ζ₅ ^ 5).re =
            c₅ ^ 5 - 10 * c₅ ^ 3 * s₅ ^ 2 + 5 * c₅ * (s₅ ^ 2) ^ 2 := by
          dsimp [ζ₅]
          calc (((c₅ : ℂ) + (s₅ : ℂ) * Complex.I) ^ 5).re
              = ((((c₅ : ℂ) + (s₅ : ℂ) * Complex.I) * ((c₅ : ℂ) + (s₅ : ℂ) * Complex.I)) *
                  (((c₅ : ℂ) + (s₅ : ℂ) * Complex.I) * ((c₅ : ℂ) + (s₅ : ℂ) * Complex.I)) *
                  ((c₅ : ℂ) + (s₅ : ℂ) * Complex.I)).re := by congr 1; ring
            _ = c₅ ^ 5 - 10 * c₅ ^ 3 * s₅ ^ 2 + 5 * c₅ * (s₅ ^ 2) ^ 2 := by
                simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
                ring
        rw [hexp, hs₅_sq]
        have hpoly : c₅ ^ 5 - 10 * c₅ ^ 3 * (1 - c₅ ^ 2) + 5 * c₅ * (1 - c₅ ^ 2) ^ 2 =
            1 + (c₅ - 1) * (4 * c₅ ^ 2 + 2 * c₅ - 1) ^ 2 := by ring
        rw [hpoly, hc₅_quad]; ring
      have hnsq5 : Complex.normSq (ζ₅ ^ 5) = 1 := by
        rw [map_pow, hζ₅_nsq, one_pow]
      rw [Complex.normSq_apply, ← sq, ← sq, hre5, one_pow] at hnsq5
      have him5 : (ζ₅ ^ 5).im = 0 := sq_eq_zero_iff.mp (by linarith)
      exact Complex.ext hre5 him5
    have hζ₅_mul_star : ζ₅ * star ζ₅ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hζ₅_nsq, Complex.ofReal_one]
    have hstar_mul_ζ₅ : star ζ₅ * ζ₅ = 1 := by rw [mul_comm]; exact hζ₅_mul_star
    have hstar_norm : ‖star ζ₅‖ = 1 := by rw [norm_star]; exact hζ₅_norm
    have hstar_pow5 : (star ζ₅) ^ 5 = 1 := by rw [← star_pow, hζ₅_pow5, star_one]
    let Z₁_mat : Matrix (Fin 5) (Fin 5) ℂ := ζ₅ • 1
    let Z₂_mat : Matrix (Fin 5) (Fin 5) ℂ := star ζ₅ • 1
    have hZ₁_u : Z₁_mat ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
      rw [Unitary.mem_iff]
      simp only [Z₁_mat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        hstar_mul_ζ₅, hζ₅_mul_star, one_smul, and_self]
    have hZ₂_u : Z₂_mat ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
      rw [Unitary.mem_iff]
      simp only [Z₂_mat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        star_star, hζ₅_mul_star, hstar_mul_ζ₅, one_smul, and_self]
    have hZ₁_det : Z₁_mat.det = 1 := by
      dsimp [Z₁_mat]; rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hζ₅_pow5]
    have hZ₂_det : Z₂_mat.det = 1 := by
      dsimp [Z₂_mat]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.star_def,
        hstar_pow5]
    let z₁ : SUNGroup 5 := ⟨⟨Z₁_mat, hZ₁_u⟩, hZ₁_det⟩
    let z₂ : SUNGroup 5 := ⟨⟨Z₂_mat, hZ₂_u⟩, hZ₂_det⟩
    have hz₁_cen : z₁ ∈ Subgroup.center (SUNGroup 5) :=
      (sun_mem_center_iff (by norm_num) z₁).mpr ⟨ζ₅, hζ₅_pow5, hζ₅_norm, rfl⟩
    have hz₂_cen : z₂ ∈ Subgroup.center (SUNGroup 5) :=
      (sun_mem_center_iff (by norm_num) z₂).mpr ⟨star ζ₅, hstar_pow5, hstar_norm, rfl⟩
    have hζ_im : ζ₅.im = s₅ := by
      dsimp [ζ₅]; simp
    have hstar_im : (star ζ₅).im = -s₅ := by
      rw [Complex.star_def, Complex.conj_im, hζ_im]
    have hz₁_ne1 : z₁ ≠ 1 := by
      intro h
      have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup 5 ↦ g.1.1) h) 0) 0
      have hsc : ζ₅ = 1 := by simpa [z₁, Z₁_mat] using h00
      have hi := congrArg Complex.im hsc
      rw [hζ_im, Complex.one_im] at hi
      linarith
    have hz₂_ne1 : z₂ ≠ 1 := by
      intro h
      have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup 5 ↦ g.1.1) h) 0) 0
      have hsc : star ζ₅ = 1 := by simpa [z₂, Z₂_mat] using h00
      have hi := congrArg Complex.im hsc
      rw [hstar_im, Complex.one_im] at hi
      linarith
    have hz₁_ne_z₂ : z₁ ≠ z₂ := by
      intro h
      have h00 := congrFun (congrFun (congrArg (fun g : SUNGroup 5 ↦ g.1.1) h) 0) 0
      have hsc : ζ₅ = star ζ₅ := by simpa [z₁, z₂, Z₁_mat, Z₂_mat] using h00
      have hi := congrArg Complex.im hsc
      rw [hζ_im, hstar_im] at hi
      linarith
    have hζ_re : ζ₅.re = c₅ := by dsimp [ζ₅]; simp
    have hstar_re : (star ζ₅).re = c₅ := by rw [Complex.star_def, Complex.conj_re, hζ_re]
    have hwp₁ : F₅.wilsonPlaq z₁ = 5 * (Real.sqrt 5 - 1) / 4 := by
      change (z₁.1.1 : Matrix (Fin 5) (Fin 5) ℂ).trace.re = _
      dsimp [z₁, Z₁_mat]
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have htr : (ζ₅ * ((5 : ℕ) : ℂ)).re = 5 * ζ₅.re := by simp [mul_comm]
      rw [htr, hζ_re]; dsimp [c₅]; ring
    have hwp₂ : F₅.wilsonPlaq z₂ = 5 * (Real.sqrt 5 - 1) / 4 := by
      change (z₂.1.1 : Matrix (Fin 5) (Fin 5) ℂ).trace.re = _
      dsimp [z₂, Z₂_mat]
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← Complex.star_def]
      have htr : (star ζ₅ * ((5 : ℕ) : ℂ)).re = 5 * (star ζ₅).re := by simp [mul_comm]
      rw [htr, hstar_re]; dsimp [c₅]; ring
    refine ⟨z₁, z₂, hz₁_cen, hz₂_cen, hz₁_ne1, hz₂_ne1, hz₁_ne_z₂, hwp₁, hwp₂,
      by rw [hwp₁]; linarith,
      (faithful_central_strictLocalMax_or_Min_of_re_sign F₅ z₁ hζ₅_norm rfl).1
        (by rw [hζ_re]; exact hc₅_pos),
      (faithful_central_strictLocalMax_or_Min_of_re_sign F₅ z₂ hstar_norm rfl).1
        (by rw [hstar_re]; exact hc₅_pos)⟩

/-- **`CTLD2b-1` (`haarJacobian_prod_fourth_order_sandwich`):**
    On any finite index type `[Fintype I]` and `F_sc : FaithfulGaugeCarrier G_sc d_sc` covered onto
    `carrierRange L` via `π`, expands the non-tree Jacobian product `∏ i : I, jacEucl H hCl (ξ i)`
    on `B_fluct = {ξ | ∀ i, ‖ξ i‖ < r_fluct}` (`r_fluct ≤ r_J`) into the pure background-independent
    Gaussian curvature factor `exp(-(F_sc.c_R / 24) * ∑ i, ‖ξ i‖ ^ 2)` up to two-sided 4th-order
    error `exp(± C_J * |I| * r_fluct ^ 4)` (`0` coarse-background dependence, `0` fake mass). -/
theorem haarJacobian_prod_fourth_order_sandwich
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {I : Type*} [Fintype I]
    {r_J C_J r_fluct : ℝ}
    (_hrf_nn : 0 ≤ r_fluct) (hrf_J : r_fluct ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F_sc) (isClosed_faithfulRange F_sc),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F_sc.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (ξ : I → EuclideanSpace ℝ
      (Fin (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc))))
    (hξ : ∀ i : I, ‖ξ i‖ ≤ r_fluct) :
    let H := faithfulRange F_sc
    let hCl := isClosed_faithfulRange F_sc
    let E_jac4 : ℝ := C_J * (Fintype.card I : ℝ) * r_fluct ^ 4
    Real.exp (-E_jac4) * Real.exp (-(F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) ≤
      (∏ i : I, jacEucl H hCl (ξ i)) ∧
    (∏ i : I, jacEucl H hCl (ξ i)) ≤
      Real.exp E_jac4 * Real.exp (-(F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) := by
  intro H hCl E_jac4
  have hpos_i : ∀ i : I, 0 < jacEucl H hCl (ξ i) := fun i ↦ by
    unfold jacEucl
    refine haarExpJacobian_pos ?_
    rw [frobNorm_chartToLie]
    exact (hξ i).trans (hrf_J.trans (hrJ_10.trans (by norm_num)))
  have hprod_eq : (∏ i : I, jacEucl H hCl (ξ i)) =
      Real.exp (∑ i : I, Real.log (jacEucl H hCl (ξ i))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hpos_i i)).symm
  have hsum_diff :
      |(∑ i : I, Real.log (jacEucl H hCl (ξ i))) + (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2| ≤
        E_jac4 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc |∑ i : I, (Real.log (jacEucl H hCl (ξ i)) + (F_sc.c_R / 24) * ‖ξ i‖ ^ 2)|
        ≤ ∑ i : I, |Real.log (jacEucl H hCl (ξ i)) + (F_sc.c_R / 24) * ‖ξ i‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, (C_J * r_fluct ^ 4) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          unfold jacEucl
          have hfn : frobNorm (chartToLie H hCl (ξ i)).1 = ‖ξ i‖ :=
            frobNorm_chartToLie H hCl (ξ i)
          have h1 := hlog_J (chartToLie H hCl (ξ i)) (by rw [hfn]; exact (hξ i).trans hrf_J)
          rw [hfn] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ i) 4) hCJ)
      _ = E_jac4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [E_jac4]; ring
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hsum_diff
  rw [hprod_eq, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- **`CTLD2b-2` (`evenParity_saddle_to_gaussian_quadratic_sandwich`):**
    Welds `EPFC2b` (`faithful_evenParity_quartic_saddle_integral_sandwich`) + `CTLD2b-1`
    (`haarJacobian_prod_fourth_order_sandwich`): bounds the curved `nonTreeHaar4D G_sc Nc Nf`
    plaquette-Boltzmann saddle integral around `W_bg` two-sidedly against the pure Gaussian-shifted
    quadratic integral
    `∫ ξ in B_fluct, exp(-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i, ‖ξ i‖ ^ 2) ∂volume`
    with pure 4th-order + squared-odd error (`C_quart + E_jac4` below,
    `C_quart + E_jac4 + (β * B_odd)^2 / 2` above). -/
theorem evenParity_saddle_to_gaussian_quadratic_sandwich
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G_sc)
    {β r_bg r_fluct r_J C_J B_odd : ℝ}
    (hβ : 0 < β) (hr_bg0 : 0 ≤ r_bg) (hr_bg : r_bg ≤ 1 / 20)
    (hrf_pos : 0 < r_fluct) (hrf_20 : r_fluct ≤ 1 / 20)
    (hrf_chart : r_fluct ≤ haarChartRadius (faithfulRange F_sc) (isClosed_faithfulRange F_sc))
    (hrf_J : r_fluct ≤ r_J) (hrJ_10 : r_J ≤ 1 / 10) (hCJ : 0 ≤ C_J)
    (hlog_J : ∀ X : lieTangent (faithfulRange F_sc) (isClosed_faithfulRange F_sc),
      frobNorm X.1 ≤ r_J →
      |Real.log (haarExpJacobian X) + (F_sc.c_R / 24) * frobNorm X.1 ^ 2| ≤
        C_J * frobNorm X.1 ^ 4)
    (hbg : ∀ e : Link4D Nf, frobNorm (F_sc.rep.ρ (extendTreeOne W_bg e) - 1) ≤ r_bg)
    (hB_odd0 : 0 ≤ B_odd)
    (hodd_bd : ∀ ξ : (Site4D Nc × CellNonTreeIdx) →
        EuclideanSpace ℝ
          (Fin (lieDimSubgroup (faithfulRange F_sc) (isClosed_faithfulRange F_sc))),
      (∀ i, ‖ξ i‖ < r_fluct) →
      let Y := treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))
      let U_bg := extendTreeOne W_bg
      let U_pos : Link4D Nf → G_sc := fun e ↦ U_bg e * expElemFaithful F_sc (Y e).1 (Y e).2
      let U_neg : Link4D Nf → G_sc := fun e ↦ U_bg e * expElemFaithful F_sc (-(Y e)).1 (-(Y e)).2
      |(1 / 2 : ℝ) *
        ((∑ p : Plaquette4D Nf,
            ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U_pos p))) -
          (∑ p : Plaquette4D Nf,
            ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U_neg p))))| ≤
        B_odd) :
    let H := faithfulRange F_sc
    let hCl := isClosed_faithfulRange F_sc
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let I := Site4D Nc × CellNonTreeIdx
    let U_bg : Link4D Nf → G_sc := extendTreeOne W_bg
    let S_bg : ℝ :=
      ∑ p : Plaquette4D Nf, ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U_bg p))
    let C_quart : ℝ := β * 640 * (Fintype.card (Plaquette4D Nf) : ℝ) *
      (r_bg * r_fluct ^ 3 + r_fluct ^ 4)
    let E_jac4 : ℝ := C_J * (Fintype.card I : ℝ) * r_fluct ^ 4
    let B_fluct : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_fluct }
    let Q_quart : (I → E) → ℝ := fun ξ ↦
      let Y := treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))
      ∑ p : Plaquette4D Nf,
        (plaqQuarticOrbitalQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
            (fun k ↦ (plaqParallelTransportFluct F_sc U_bg Y p k).1) +
          plaqParamagneticSpinQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
            (fun k ↦ (plaqParallelTransportFluct F_sc U_bg Y p k).1))
    let I_gauss_curv : ℝ := ∫ ξ in B_fluct,
      Real.exp (-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) ∂volume
    let S_ball : Set (NonTreeLink4D Nc Nf → G_sc) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
          faithfulOnto F_sc ((W_bg w)⁻¹ * W w) ∈ expBall H hCl r_fluct }
    (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-β * S_bg - C_quart - E_jac4) * I_gauss_curv ≤
      (∫ W in S_ball,
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G_sc Nc Nf)) ∧
    (∫ W in S_ball,
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G_sc Nc Nf)) ≤
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-β * S_bg + C_quart + E_jac4 + (β * B_odd) ^ 2 / 2) * I_gauss_curv := by
  intro H hCl E I U_bg S_bg C_quart E_jac4 B_fluct Q_quart I_gauss_curv S_ball
  obtain ⟨hsand_lo, hsand_hi⟩ := faithful_evenParity_quartic_saddle_integral_sandwich F_sc hNf
    W_bg hβ hr_bg0 hr_bg hrf_pos hrf_20 hrf_chart hbg hB_odd0 hodd_bd
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r_fluct) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  -- Continuity & integrability of both integrands on `B_fluct`.
  have hchart_cont : Continuous (fun v : E ↦ (chartToFaithfulLie F_sc v).1) :=
    (continuous_subtype_val : Continuous fun x : lieTangent H hCl ↦ x.1).comp
      (chartToLie H hCl).continuous
  have hY_cont : ∀ e : Link4D Nf, Continuous (fun ξ : I → E ↦
      (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i)) e).1) := fun e ↦ by
    unfold treeZeroLieEmbed extendTreeZero
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, Function.comp_apply]
      exact hchart_cont.comp (continuous_apply ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  have hYt_cont : ∀ (p : Plaquette4D Nf) (k : Fin 4),
      Continuous (fun ξ : I → E ↦
        (plaqParallelTransportFluct F_sc U_bg
          (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))) p k).1) :=
    fun p k ↦ by
      fin_cases k <;>
        (dsimp [plaqParallelTransportFluct, faithfulAdjointConj];
         exact ((continuous_const.mul (hY_cont _)).mul continuous_const))
  have hQ_cont : Continuous Q_quart := by
    dsimp [Q_quart]
    refine continuous_finsetSum _ fun p _ ↦ ?_
    have hc0 := hYt_cont p 0; have hc1 := hYt_cont p 1
    have hc2 := hYt_cont p 2; have hc3 := hYt_cont p 3
    have hC1 := ((hc0.add hc1).sub hc2).sub hc3
    have horb : Continuous (fun ξ : I → E ↦
        plaqQuarticOrbitalQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
          (fun k ↦ (plaqParallelTransportFluct F_sc U_bg
            (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))) p k).1)) := by
      unfold plaqQuarticOrbitalQuad
      exact (continuous_const.mul ((continuous_frobNorm.comp hC1).pow 2)).add
        (continuous_const.mul (continuous_frobInner_pair continuous_const (hC1.pow 2)))
    have hbch : Continuous (fun ξ : I → E ↦
        bchPlaqComm4 (fun k ↦ (plaqParallelTransportFluct F_sc U_bg
          (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))) p k).1)) := by
      unfold bchPlaqComm4 lieBrack
      exact (((((hc0.mul hc1).sub (hc1.mul hc0)).add ((hc2.mul hc3).sub (hc3.mul hc2))).sub
        (((hc0.add hc1).mul (hc2.add hc3)).sub ((hc2.add hc3).mul (hc0.add hc1))))).const_smul
          (1 / 2 : ℝ)
    have hpara : Continuous (fun ξ : I → E ↦
        plaqParamagneticSpinQuad (F_sc.rep.ρ (plaquetteHolonomy4D U_bg p))
          (fun k ↦ (plaqParallelTransportFluct F_sc U_bg
            (treeZeroLieEmbed F_sc hNf (fun i ↦ chartToFaithfulLie F_sc (ξ i))) p k).1)) := by
      unfold plaqParamagneticSpinQuad
      exact continuous_const.mul (continuous_frobInner_pair continuous_const hbch)
    exact horb.add hpara
  let B_cl : Set (I → E) := Set.univ.pi (fun _ : I ↦ Metric.closedBall (0 : E) r_fluct)
  have hcomp_cl : IsCompact B_cl := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 r_fluct
  have hsub_cl : B_fluct ⊆ B_cl := fun ξ hξ i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hξ i).le
  let f_jac : (I → E) → ℝ := fun ξ ↦
    Real.exp (-β * Q_quart ξ) * (∏ i : I, jacEucl H hCl (ξ i))
  let f_gcurv : (I → E) → ℝ := fun ξ ↦
    Real.exp (-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2)
  have hjac_cont : Continuous f_jac :=
    (Real.continuous_exp.comp (continuous_const.mul hQ_cont)).mul
      (continuous_finsetProd _ fun i _ ↦
        (continuous_jacEucl H hCl).comp
          (continuous_apply i :
            Continuous fun ξ : I → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) ↦ ξ i))
  have hgcurv_cont : Continuous f_gcurv :=
    Real.continuous_exp.comp
      ((continuous_const.mul hQ_cont).sub
        (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          ((continuous_norm : Continuous (norm : E → ℝ)).comp (continuous_apply i)).pow 2)))
  have hint_jac : IntegrableOn f_jac B_fluct volume :=
    (hjac_cont.continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  have hint_gcurv : IntegrableOn f_gcurv B_fluct volume :=
    (hgcurv_cont.continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  have hI_lo : Real.exp (-E_jac4) * I_gauss_curv ≤ ∫ ξ in B_fluct, f_jac ξ ∂volume := by
    have hm := setIntegral_mono_on (hint_gcurv.const_mul (Real.exp (-E_jac4))) hint_jac hBf_meas
      fun ξ hξ ↦ by
        obtain ⟨hj_lo, _⟩ := haarJacobian_prod_fourth_order_sandwich F_sc hrf_pos.le hrf_J
          hrJ_10 hCJ hlog_J ξ (fun i ↦ (hξ i).le)
        have h1 := mul_le_mul_of_nonneg_left hj_lo (Real.exp_pos (-β * Q_quart ξ)).le
        dsimp [f_jac, f_gcurv]
        calc Real.exp (-E_jac4) *
              Real.exp (-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2)
            = Real.exp (-β * Q_quart ξ) *
                (Real.exp (-E_jac4) * Real.exp (-(F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2)) := by
              have hsp : Real.exp (-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) =
                  Real.exp (-β * Q_quart ξ) *
                    Real.exp (-(F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hsp]; ring
          _ ≤ Real.exp (-β * Q_quart ξ) * (∏ i : I, jacEucl H hCl (ξ i)) := h1
    rwa [MeasureTheory.integral_const_mul] at hm
  have hI_hi : (∫ ξ in B_fluct, f_jac ξ ∂volume) ≤ Real.exp E_jac4 * I_gauss_curv := by
    have hm := setIntegral_mono_on hint_jac (hint_gcurv.const_mul (Real.exp E_jac4)) hBf_meas
      fun ξ hξ ↦ by
        obtain ⟨_, hj_hi⟩ := haarJacobian_prod_fourth_order_sandwich F_sc hrf_pos.le hrf_J
          hrJ_10 hCJ hlog_J ξ (fun i ↦ (hξ i).le)
        have h1 := mul_le_mul_of_nonneg_left hj_hi (Real.exp_pos (-β * Q_quart ξ)).le
        dsimp [f_jac, f_gcurv]
        calc Real.exp (-β * Q_quart ξ) * (∏ i : I, jacEucl H hCl (ξ i))
            ≤ Real.exp (-β * Q_quart ξ) *
                (Real.exp E_jac4 * Real.exp (-(F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2)) := h1
          _ = Real.exp E_jac4 *
                Real.exp (-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) := by
              have hsp : Real.exp (-β * Q_quart ξ - (F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) =
                  Real.exp (-β * Q_quart ξ) *
                    Real.exp (-(F_sc.c_R / 24) * ∑ i : I, ‖ξ i‖ ^ 2) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hsp]; ring
    rwa [MeasureTheory.integral_const_mul] at hm
  have hc_nn : 0 ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    pow_nonneg (haarChartConst_pos H hCl).le _
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hsand_lo
    have hm := mul_le_mul_of_nonneg_left hI_lo
      (mul_nonneg hc_nn (Real.exp_pos (-β * S_bg - C_quart)).le)
    refine le_trans (le_of_eq ?_) hm
    have hexp_lo : Real.exp (-β * S_bg - C_quart - E_jac4) =
        Real.exp (-β * S_bg - C_quart) * Real.exp (-E_jac4) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    rw [hexp_lo]; ring
  · refine le_trans hsand_hi ?_
    have hm := mul_le_mul_of_nonneg_left hI_hi
      (mul_nonneg hc_nn (Real.exp_pos (-β * S_bg + C_quart + (β * B_odd) ^ 2 / 2)).le)
    refine le_trans hm (le_of_eq ?_)
    have hexp_hi : Real.exp (-β * S_bg + C_quart + (β * B_odd) ^ 2 / 2) * Real.exp E_jac4 =
        Real.exp (-β * S_bg + C_quart + E_jac4 + (β * B_odd) ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_hi]; ring

end CTLD2

/-! ## Section 3 (`CTLD3`): Weakened-Interface `GradedBudgetExitTube` & Exact `2 * L → L` Step -/

section CTLD3

local instance instNeZeroTwoMul_ctld (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMul_ctld (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

local instance instNeZeroBoxHalf_ctld (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_ctld (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`CTLD3a-1` (`boxFull4D_site_card_eq_two_mul_boxHalf4D`):**
    Exact half-vs-full coarse-cell count `|Site4D (boxFull4D L)| = 2 * |Site4D (boxHalf4D L)|`,
    guaranteeing that any per-cell scalar normalization `z_cell > 0` preserves `(z_half) ^ 2`
    between `boxHalf4D L` and `boxFull4D L` with zero bulk free-energy mismatch. -/
theorem boxFull4D_site_card_eq_two_mul_boxHalf4D (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxFull4D L)) = 2 * Fintype.card (Site4D (boxHalf4D L)) ∧
    ∀ (z_fine z_cell : ℝ),
      (z_fine * z_cell ^ (Fintype.card (Site4D (boxHalf4D L)))) ^ 2 =
        z_fine ^ 2 * z_cell ^ (Fintype.card (Site4D (boxFull4D L))) := by
  have hcard : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Fintype.card (Site4D N) = N 0 * N 1 * N 2 * N 3 := by
    intro N _
    unfold Site4D
    rw [Fintype.card_pi, Fin.prod_univ_four, ZMod.card, ZMod.card, ZMod.card, ZMod.card]
  have hh := hcard (boxHalf4D L)
  have hf := hcard (boxFull4D L)
  have h2 : Fintype.card (Site4D (boxFull4D L)) = 2 * Fintype.card (Site4D (boxHalf4D L)) := by
    rw [hf, hh]
    dsimp [boxFull4D, boxHalf4D]
    ring
  refine ⟨h2, fun z_fine z_cell ↦ ?_⟩
  rw [h2, mul_pow, ← pow_mul, Nat.mul_comm 2 _]

private lemma blockTheory_blockAlong_eq_append_ctld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ) :
    ∀ (as : List ℝ) (W : GradedBridgeReduction4D.SideTheory G),
      GradedBridgeReduction4D.blockTheory G hs a₀
        (GradedBridgeReduction4D.blockAlong G hs as W) =
      GradedBridgeReduction4D.blockAlong G hs (as ++ [a₀]) W
  | [], _ => rfl
  | a :: rest, W =>
      blockTheory_blockAlong_eq_append_ctld hs a₀ rest
        (GradedBridgeReduction4D.blockTheory G hs a W)

/-- **`CTLD3a-2` (`GradedBudgetExitTube`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) weakened-interface
    slack tube tracking explicit wrapping slack `η_wrap` and `linkHaar4D` `L¹` slack `η_l1` across
    blocking steps (`η_wrap = 0, η_l1 = 0` at `m = 0` bare Wilson; embeds into
    `InGeneralRangeCoupledExitTube` whenever `η_wrap ≤ 1 / 2560` and `η_l1 ≤ 1 / 5120`). -/
structure GradedBudgetExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ) {L : ℕ} [NeZero L]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L) : Prop where
  hr₀ : 2 ≤ r₀
  hBΦ_nn : 0 ≤ B_Φ
  hηw_nn : 0 ≤ η_wrap
  hηl1_nn : 0 ≤ η_l1
  hβ_lo : β_lo ≤ T.β_eff
  hβ_hi : T.β_eff ≤ β_hi
  hrect_bd : |T.c_rect| ≤ C_rect
  hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ B_Φ
  hRw_h_bd : ∀ U : Link4D (boxHalf4D L) → G, |T.R_wrap_h U| ≤ η_wrap
  hRw_f_bd : ∀ V : Link4D (boxFull4D L) → G, |T.R_wrap_f V| ≤ 2 * η_wrap
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
    η_l1 *
      (T.z_half * dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxHalf4D L)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
    (2 * η_l1) * (T.z_half ^ 2 *
      dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxFull4D L)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))

/-- **`CTLD3a-3` (`bareWilson_and_gradedBudget_to_exitTube`):**
    1. Unconditional `m = 0` (`η_wrap = 0, η_l1 = 0`) bare-Wilson witness in `GradedBudgetExitTube`
       at every side `L` (`[NeZero L]`);
    2. Embedding of `GradedBudgetExitTube` into `InGeneralRangeCoupledExitTube` whenever
       `η_wrap ≤ 1 / 2560` and `η_l1 ≤ 1 / 5120`. -/
theorem bareWilson_and_gradedBudget_to_exitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (r₀ : ℕ) (hr₀ : 2 ≤ r₀) :
    (∀ (L : ℕ) [NeZero L] {B_Φ β_lo β_hi C_rect β_bare : ℝ},
      0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_bare → β_lo ≤ β_bare → β_bare ≤ β_hi →
      ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L,
        T.sideTheory = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare ∧
        T.β_bare = β_bare ∧
        T.sharpnesses = [] ∧
        T.β_eff = β_bare ∧
        T.c_rect = 0 ∧
        T.Φ_loc = (fun _ ↦ 0) ∧
        GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect 0 0 T) ∧
    (∀ (L : ℕ) [NeZero L] {B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ}
      (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L),
      GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 T →
      η_wrap ≤ 1 / 2560 → η_l1 ≤ 1 / 5120 →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect T) := by
  refine ⟨fun L _ {B_Φ β_lo β_hi C_rect β_bare} hBΦ hC_rect hβ_nn hβ_lo hβ_hi ↦ ?_,
    fun L _ {B_Φ β_lo β_hi C_rect η_wrap η_l1} T hgr hηw hηl1 ↦ ?_⟩
  · have hp0 : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
        localPatchAction4D (N := N) (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U = 0 := fun U ↦ by
      unfold localPatchAction4D; simp
    have hb0 : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
        dressedBoltzmann4D F.wilsonPlaq β_bare 0
          (fun U' ↦ localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U' + 0) U =
          wilsonBoltzmann4D F.wilsonPlaq β_bare U := fun U ↦ by
      unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only; rw [hp0 U]; simp
    let T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L :=
      { sideTheory := GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare
        β_eff := β_bare
        c_rect := 0
        Φ_loc := fun _ ↦ 0
        hΦ_cont := continuous_const
        hΦ_gi := fun _ _ ↦ rfl
        β_bare := β_bare
        hβ_bare := hβ_nn
        sharpnesses := []
        hsharp_pos := fun _ hm ↦ False.elim (List.not_mem_nil hm)
        hpush := rfl
        z_half := 1
        hz_half_pos := one_pos
        R_wrap_h := fun _ ↦ 0
        R_wrap_f := fun _ ↦ 0
        E_lf_h := fun _ ↦ 0
        E_lf_f := fun _ ↦ 0
        hR_h_cont := continuous_const
        hR_f_cont := continuous_const
        hE_h_cont := continuous_const
        hE_f_cont := continuous_const
        hdensity_half := fun U ↦ by rw [one_mul, add_zero, hb0 U]; rfl
        hdensity_full := fun V ↦ by rw [one_pow, one_mul, add_zero, hb0 V]; rfl }
    refine ⟨T, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact
      { hr₀ := hr₀
        hBΦ_nn := hBΦ
        hηw_nn := le_rfl
        hηl1_nn := le_rfl
        hβ_lo := hβ_lo
        hβ_hi := hβ_hi
        hrect_bd := by simpa [T] using hC_rect
        hΦ_bd := fun _ ↦ by simpa [T] using hBΦ
        hRw_h_bd := fun _ ↦ by simp [T]
        hRw_f_bd := fun _ ↦ by simp [T]
        hElf_h_l1 := by simp [T]
        hElf_f_l1 := by simp [T] }
  · have hZh_nn : 0 ≤ T.z_half * dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxHalf4D L)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U') := by
      refine mul_nonneg T.hz_half_pos.le ?_
      unfold dressedPartition4D
      exact integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hZf_nn : 0 ≤ T.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect
        (boxFull4D L) (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V') := by
      refine mul_nonneg (pow_nonneg T.hz_half_pos.le 2) ?_
      unfold dressedPartition4D
      exact integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    exact
      { hr₀ := hgr.hr₀
        hBΦ_nn := hgr.hBΦ_nn
        hβ_lo := hgr.hβ_lo
        hβ_hi := hgr.hβ_hi
        hrect_bd := hgr.hrect_bd
        hΦ_bd := hgr.hΦ_bd
        hRw_h_bd := fun U ↦ (hgr.hRw_h_bd U).trans hηw
        hRw_f_bd := fun V ↦ (hgr.hRw_f_bd V).trans (by linarith)
        hElf_h_l1 := hgr.hElf_h_l1.trans (mul_le_mul_of_nonneg_right hηl1 hZh_nn)
        hElf_f_l1 := hgr.hElf_f_l1.trans (mul_le_mul_of_nonneg_right (by linarith) hZf_nn) }

/-- **`CTLD3b` (`stapledBlock_gradedBudgetExit_step`):**
    Exact single-step nonlinear Markov pushforward from `2 * L` to `L` (`0 < a₀`): welds
    `CSXD1b` (`stapledBlockKer_l1_pushforward_le`), `integral_blockWeight`, and
    `boxFull4D_site_card_eq_two_mul_boxHalf4D` so that `T_fine` in `GradedBudgetExitTube` at side
    `2 * L` pushes under `blockTheory G F.continuous_wilsonPlaq a₀` to `T_coarse` at side `L` with
    exact multiplicative `L¹` slack composition `η'_l1 = η_l1 + δ_l1 + 2 * η_l1 * δ_l1`
    (`1 + 2 * η'_l1 = (1 + 2 * η_l1) * (1 + 2 * δ_l1)`). -/
theorem stapledBlock_gradedBudgetExit_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ L : ℕ) [NeZero L]
    {a₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ}
    (ha₀ : 0 < a₀)
    (T_fine : GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 * L))
    (htube_f : GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 T_fine)
    {z_cell β'_eff c'_rect η'_wrap δ_l1 : ℝ}
    (hz_cell : 0 < z_cell) (hη'_w_nn : 0 ≤ η'_wrap) (hδ_l1_nn : 0 ≤ δ_l1)
    (hβ'_lo : β_lo ≤ β'_eff) (hβ'_hi : β'_eff ≤ β_hi) (hc'_bd : |c'_rect| ≤ C_rect)
    (Φ'_loc : (PatchLinkIdx r₀ → G) → ℝ)
    (hΦ'_cont : Continuous Φ'_loc) (hΦ'_gi : IsPatchGaugeInvariant Φ'_loc)
    (hΦ'_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ'_loc p| ≤ B_Φ)
    (R'_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ)
    (R'_wrap_f : (Link4D (boxFull4D L) → G) → ℝ)
    (ΔE_h : (Link4D (boxHalf4D L) → G) → ℝ)
    (ΔE_f : (Link4D (boxFull4D L) → G) → ℝ)
    (hR'_h_cont : Continuous R'_wrap_h) (hR'_f_cont : Continuous R'_wrap_f)
    (hΔE_h_cont : Continuous ΔE_h) (hΔE_f_cont : Continuous ΔE_f)
    (hR'_h_bd : ∀ U : Link4D (boxHalf4D L) → G, |R'_wrap_h U| ≤ η'_wrap)
    (hR'_f_bd : ∀ V : Link4D (boxFull4D L) → G, |R'_wrap_f V| ≤ 2 * η'_wrap)
    (hpush_h : ∀ U : Link4D (boxHalf4D L) → G,
      (∫ Uf : Link4D (boxHalf4D (2 * L)) → G,
          stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) F.wilsonPlaq a₀ Uf U *
            dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
              (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf') Uf
          ∂(linkHaar4D G (boxHalf4D (2 * L)))) =
        z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
          dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
            (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U') U + ΔE_h U)
    (hpush_f : ∀ V : Link4D (boxFull4D L) → G,
      (∫ Vf : Link4D (boxFull4D (2 * L)) → G,
          stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) F.wilsonPlaq a₀ Vf V *
            dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
              (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf') Vf
          ∂(linkHaar4D G (boxFull4D (2 * L)))) =
        z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
          dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
            (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V') V + ΔE_f V)
    (hΔE_h_l1 : ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
      δ_l1 * (z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D L)
          (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U')))
    (hΔE_f_l1 : ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
      (2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D L)
          (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V'))) :
    let η'_l1 : ℝ := η_l1 + δ_l1 + 2 * η_l1 * δ_l1
    (1 + 2 * η'_l1 = (1 + 2 * η_l1) * (1 + 2 * δ_l1)) ∧
    ∃ T_coarse : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L,
      T_coarse.sideTheory =
        GradedBridgeReduction4D.blockTheory G F.continuous_wilsonPlaq a₀ T_fine.sideTheory ∧
      T_coarse.β_bare = T_fine.β_bare ∧
      T_coarse.sharpnesses = T_fine.sharpnesses ++ [a₀] ∧
      T_coarse.β_eff = β'_eff ∧
      T_coarse.c_rect = c'_rect ∧
      T_coarse.Φ_loc = Φ'_loc ∧
      GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η'_wrap η'_l1 T_coarse := by
  intro η'_l1
  have hmult_id : 1 + 2 * η'_l1 = (1 + 2 * η_l1) * (1 + 2 * δ_l1) := by dsimp [η'_l1]; ring
  refine ⟨hmult_id, ?_⟩
  let hs := F.continuous_wilsonPlaq
  let B_fh := dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
    (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf')
  let B_ff := dressedBoltzmann4D F.wilsonPlaq T_fine.β_eff T_fine.c_rect
    (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf')
  let B_ch := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
    (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U')
  let B_cf := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
    (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V')
  have hBfh_cont : Continuous B_fh :=
    (continuous_wilsonBoltzmann4D G hs T_fine.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D T_fine.hΦ_cont).add T_fine.hR_h_cont)))
  have hBff_cont : Continuous B_ff :=
    (continuous_wilsonBoltzmann4D G hs T_fine.β_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D T_fine.hΦ_cont).add T_fine.hR_f_cont)))
  have hBch_cont : Continuous B_ch :=
    (continuous_wilsonBoltzmann4D G hs β'_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D hΦ'_cont).add hR'_h_cont)))
  have hBcf_cont : Continuous B_cf :=
    (continuous_wilsonBoltzmann4D G hs β'_eff).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
          ((continuous_localPatchAction4D hΦ'_cont).add hR'_f_cont)))
  obtain ⟨hKEh_cont, _, hKEh_l1⟩ := stapledBlockKer_l1_pushforward_le G
    (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀ T_fine.hE_h_cont
  obtain ⟨hKEf_cont, _, hKEf_l1⟩ := stapledBlockKer_l1_pushforward_le G
    (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀ T_fine.hE_f_cont
  let z_coarse : ℝ := T_fine.z_half * z_cell ^ (Fintype.card (Site4D (boxHalf4D L)))
  have hzc_pos : 0 < z_coarse := mul_pos T_fine.hz_half_pos (pow_pos hz_cell _)
  have hzc_sq : z_coarse ^ 2 =
      T_fine.z_half ^ 2 * z_cell ^ (Fintype.card (Site4D (boxFull4D L))) :=
    (boxFull4D_site_card_eq_two_mul_boxHalf4D L).2 T_fine.z_half z_cell
  let E'_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
    T_fine.z_half * ΔE_h U +
      ∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) F.wilsonPlaq a₀ Uf U *
        T_fine.E_lf_h Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))
  let E'_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
    T_fine.z_half ^ 2 * ΔE_f V +
      ∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) F.wilsonPlaq a₀ Vf V *
        T_fine.E_lf_f Vf ∂(linkHaar4D G (boxFull4D (2 * L)))
  let T_coarse : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L :=
    { sideTheory := GradedBridgeReduction4D.blockTheory G hs a₀ T_fine.sideTheory
      β_eff := β'_eff
      c_rect := c'_rect
      Φ_loc := Φ'_loc
      hΦ_cont := hΦ'_cont
      hΦ_gi := hΦ'_gi
      β_bare := T_fine.β_bare
      hβ_bare := T_fine.hβ_bare
      sharpnesses := T_fine.sharpnesses ++ [a₀]
      hsharp_pos := fun a ha ↦ by
        rcases List.mem_append.mp ha with h1 | h2
        · exact T_fine.hsharp_pos a h1
        · rwa [List.mem_singleton.mp h2]
      hpush := by
        rw [T_fine.hpush, blockTheory_blockAlong_eq_append_ctld hs a₀]
      z_half := z_coarse
      hz_half_pos := hzc_pos
      R_wrap_h := R'_wrap_h
      R_wrap_f := R'_wrap_f
      E_lf_h := E'_h
      E_lf_f := E'_f
      hR_h_cont := hR'_h_cont
      hR_f_cont := hR'_f_cont
      hE_h_cont := (continuous_const.mul hΔE_h_cont).add hKEh_cont
      hE_f_cont := (continuous_const.mul hΔE_f_cont).add hKEf_cont
      hdensity_half := fun U ↦ by
        change (∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U *
            (T_fine.sideTheory (2 * L)).half Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))) = _
        have hpt : ∀ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U *
            (T_fine.sideTheory (2 * L)).half Uf =
            T_fine.z_half * (stapledBlockKer G F.wilsonPlaq a₀ Uf U * B_fh Uf) +
              stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_fine.E_lf_h Uf := fun Uf ↦ by
          rw [T_fine.hdensity_half Uf]; dsimp [B_fh]; ring
        simp_rw [hpt]
        have hK_left := continuous_stapledBlockKer_left G
          (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀ U
        have hi1 : Integrable
            (fun Uf ↦ T_fine.z_half * (stapledBlockKer G F.wilsonPlaq a₀ Uf U * B_fh Uf))
            (linkHaar4D G (boxHalf4D (2 * L))) :=
          integrable_continuous_linkHaar4D G (continuous_const.mul (hK_left.mul hBfh_cont))
        have hi2 : Integrable
            (fun Uf ↦ stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_fine.E_lf_h Uf)
            (linkHaar4D G (boxHalf4D (2 * L))) :=
          integrable_continuous_linkHaar4D G (hK_left.mul T_fine.hE_h_cont)
        rw [integral_add hi1 hi2, integral_const_mul, hpush_h U]
        dsimp [z_coarse, E'_h]; ring
      hdensity_full := fun V ↦ by
        change (∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V *
            (T_fine.sideTheory (2 * L)).full Vf ∂(linkHaar4D G (boxFull4D (2 * L)))) = _
        have hpt : ∀ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V *
            (T_fine.sideTheory (2 * L)).full Vf =
            T_fine.z_half ^ 2 * (stapledBlockKer G F.wilsonPlaq a₀ Vf V * B_ff Vf) +
              stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_fine.E_lf_f Vf := fun Vf ↦ by
          rw [T_fine.hdensity_full Vf]; dsimp [B_ff]; ring
        simp_rw [hpt]
        have hK_left := continuous_stapledBlockKer_left G
          (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀ V
        have hi1 : Integrable
            (fun Vf ↦ T_fine.z_half ^ 2 * (stapledBlockKer G F.wilsonPlaq a₀ Vf V * B_ff Vf))
            (linkHaar4D G (boxFull4D (2 * L))) :=
          integrable_continuous_linkHaar4D G (continuous_const.mul (hK_left.mul hBff_cont))
        have hi2 : Integrable
            (fun Vf ↦ stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_fine.E_lf_f Vf)
            (linkHaar4D G (boxFull4D (2 * L))) :=
          integrable_continuous_linkHaar4D G (hK_left.mul T_fine.hE_f_cont)
        rw [integral_add hi1 hi2, integral_const_mul, hpush_f V]
        dsimp [E'_f]; rw [hzc_sq]; ring }
  -- Bound `Z_fh` and `Z_ff` in terms of `Z_ch` and `Z_cf` by Markov conservation.
  set Z_fh := dressedPartition4D G F.wilsonPlaq T_fine.β_eff T_fine.c_rect (boxHalf4D (2 * L))
    (fun Uf' ↦ localPatchAction4D T_fine.Φ_loc Uf' + T_fine.R_wrap_h Uf')
  set Z_ff := dressedPartition4D G F.wilsonPlaq T_fine.β_eff T_fine.c_rect (boxFull4D (2 * L))
    (fun Vf' ↦ localPatchAction4D T_fine.Φ_loc Vf' + T_fine.R_wrap_f Vf')
  set Z_ch := dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D L)
    (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_wrap_h U')
  set Z_cf := dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D L)
    (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_wrap_f V')
  have hZfh_le : Z_fh ≤
      (1 + δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * Z_ch) := by
    have hmark := (GradedBridgeReduction4D.integral_blockWeight G
      (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
      (continuous_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀)
      (integral_stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a₀)
      hBfh_cont).symm
    change Z_fh = _ at hmark
    dsimp only [B_fh] at hmark
    rw [hmark]
    simp_rw [hpush_h]
    have hi1 : Integrable
        (fun U ↦ z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * B_ch U)
        (linkHaar4D G (boxHalf4D L)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul hBch_cont)
    have hi2 : Integrable ΔE_h (linkHaar4D G (boxHalf4D L)) :=
      integrable_continuous_linkHaar4D G hΔE_h_cont
    rw [integral_add hi1 hi2, integral_const_mul]
    change z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * Z_ch +
      (∫ U, ΔE_h U ∂(linkHaar4D G (boxHalf4D L))) ≤ _
    have h1 : (∫ U, ΔE_h U ∂(linkHaar4D G (boxHalf4D L))) ≤
        ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) :=
      (le_abs_self _).trans abs_integral_le_integral_abs
    linarith [h1.trans hΔE_h_l1]
  have hZff_le : Z_ff ≤
      (1 + 2 * δ_l1) * (z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * Z_cf) := by
    have hmark := (GradedBridgeReduction4D.integral_blockWeight G
      (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
      (continuous_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀)
      (integral_stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a₀)
      hBff_cont).symm
    change Z_ff = _ at hmark
    dsimp only [B_ff] at hmark
    rw [hmark]
    simp_rw [hpush_f]
    have hi1 : Integrable
        (fun V ↦ z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * B_cf V)
        (linkHaar4D G (boxFull4D L)) :=
      integrable_continuous_linkHaar4D G (continuous_const.mul hBcf_cont)
    have hi2 : Integrable ΔE_f (linkHaar4D G (boxFull4D L)) :=
      integrable_continuous_linkHaar4D G hΔE_f_cont
    rw [integral_add hi1 hi2, integral_const_mul]
    change z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * Z_cf +
      (∫ V, ΔE_f V ∂(linkHaar4D G (boxFull4D L))) ≤ _
    have h1 : (∫ V, ΔE_f V ∂(linkHaar4D G (boxFull4D L))) ≤
        ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) :=
      (le_abs_self _).trans abs_integral_le_integral_abs
    linarith [h1.trans hΔE_f_l1]
  have hZch_nn : 0 ≤ Z_ch :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hZcf_nn : 0 ≤ Z_cf :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨T_coarse, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact
    { hr₀ := htube_f.hr₀
      hBΦ_nn := htube_f.hBΦ_nn
      hηw_nn := hη'_w_nn
      hηl1_nn := by dsimp [η'_l1]; nlinarith [htube_f.hηl1_nn, hδ_l1_nn]
      hβ_lo := hβ'_lo
      hβ_hi := hβ'_hi
      hrect_bd := hc'_bd
      hΦ_bd := hΦ'_bd
      hRw_h_bd := hR'_h_bd
      hRw_f_bd := hR'_f_bd
      hElf_h_l1 := by
        dsimp only [T_coarse, E'_h]
        let g1 : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦ |T_fine.z_half * ΔE_h U|
        let g2 : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
          |∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_fine.E_lf_h Uf
            ∂(linkHaar4D G (boxHalf4D (2 * L)))|
        have hg1_int : Integrable g1 (linkHaar4D G (boxHalf4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_abs.comp (continuous_const.mul hΔE_h_cont))
        have hg2_int : Integrable g2 (linkHaar4D G (boxHalf4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_abs.comp hKEh_cont)
        have hsum_int : Integrable (fun U ↦ |T_fine.z_half * ΔE_h U +
              ∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_fine.E_lf_h Uf
                ∂(linkHaar4D G (boxHalf4D (2 * L)))|) (linkHaar4D G (boxHalf4D L)) :=
          integrable_continuous_linkHaar4D G
            (continuous_abs.comp ((continuous_const.mul hΔE_h_cont).add hKEh_cont))
        have htri : (∫ U, |T_fine.z_half * ΔE_h U +
              ∫ Uf, stapledBlockKer G F.wilsonPlaq a₀ Uf U * T_fine.E_lf_h Uf
                ∂(linkHaar4D G (boxHalf4D (2 * L)))| ∂(linkHaar4D G (boxHalf4D L))) ≤
            (∫ U, g1 U ∂(linkHaar4D G (boxHalf4D L))) +
              (∫ U, g2 U ∂(linkHaar4D G (boxHalf4D L))) :=
          (integral_mono hsum_int (hg1_int.add hg2_int)
            fun U ↦ abs_add_le _ _).trans_eq (integral_add hg1_int hg2_int)
        have hg1 : (∫ U, g1 U ∂(linkHaar4D G (boxHalf4D L))) ≤ δ_l1 * (z_coarse * Z_ch) := by
          have h1 : ∀ U, g1 U = T_fine.z_half * |ΔE_h U| := fun U ↦ by
            dsimp [g1]; rw [abs_mul, abs_of_pos T_fine.hz_half_pos]
          simp_rw [h1]
          rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left hΔE_h_l1 T_fine.hz_half_pos.le).trans_eq
            (by dsimp [z_coarse]; ring)
        have hg2 : (∫ U, g2 U ∂(linkHaar4D G (boxHalf4D L))) ≤
            η_l1 * (1 + δ_l1) * (z_coarse * Z_ch) := by
          refine hKEh_l1.trans (htube_f.hElf_h_l1.trans ?_)
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hZfh_le T_fine.hz_half_pos.le) htube_f.hηl1_nn
          exact hm.trans_eq (by dsimp [z_coarse]; ring)
        change _ ≤ η'_l1 * (z_coarse * Z_ch)
        calc _ ≤ (∫ U, g1 U ∂(linkHaar4D G (boxHalf4D L))) +
                (∫ U, g2 U ∂(linkHaar4D G (boxHalf4D L))) := htri
          _ ≤ δ_l1 * (z_coarse * Z_ch) + η_l1 * (1 + δ_l1) * (z_coarse * Z_ch) :=
              add_le_add hg1 hg2
          _ ≤ η'_l1 * (z_coarse * Z_ch) := by
              have hnn : 0 ≤ (η_l1 * δ_l1) * (z_coarse * Z_ch) :=
                mul_nonneg (mul_nonneg htube_f.hηl1_nn hδ_l1_nn) (mul_nonneg hzc_pos.le hZch_nn)
              dsimp [η'_l1]; linarith
      hElf_f_l1 := by
        dsimp only [T_coarse, E'_f]
        let g1 : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦ |T_fine.z_half ^ 2 * ΔE_f V|
        let g2 : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
          |∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_fine.E_lf_f Vf
            ∂(linkHaar4D G (boxFull4D (2 * L)))|
        have hg1_int : Integrable g1 (linkHaar4D G (boxFull4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_abs.comp (continuous_const.mul hΔE_f_cont))
        have hg2_int : Integrable g2 (linkHaar4D G (boxFull4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_abs.comp hKEf_cont)
        have hsum_int : Integrable (fun V ↦ |T_fine.z_half ^ 2 * ΔE_f V +
              ∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_fine.E_lf_f Vf
                ∂(linkHaar4D G (boxFull4D (2 * L)))|) (linkHaar4D G (boxFull4D L)) :=
          integrable_continuous_linkHaar4D G
            (continuous_abs.comp ((continuous_const.mul hΔE_f_cont).add hKEf_cont))
        have htri : (∫ V, |T_fine.z_half ^ 2 * ΔE_f V +
              ∫ Vf, stapledBlockKer G F.wilsonPlaq a₀ Vf V * T_fine.E_lf_f Vf
                ∂(linkHaar4D G (boxFull4D (2 * L)))| ∂(linkHaar4D G (boxFull4D L))) ≤
            (∫ V, g1 V ∂(linkHaar4D G (boxFull4D L))) +
              (∫ V, g2 V ∂(linkHaar4D G (boxFull4D L))) :=
          (integral_mono hsum_int (hg1_int.add hg2_int)
            fun V ↦ abs_add_le _ _).trans_eq (integral_add hg1_int hg2_int)
        have hg1 : (∫ V, g1 V ∂(linkHaar4D G (boxFull4D L))) ≤
            (2 * δ_l1) * (z_coarse ^ 2 * Z_cf) := by
          have h1 : ∀ V, g1 V = T_fine.z_half ^ 2 * |ΔE_f V| := fun V ↦ by
            dsimp [g1]; rw [abs_mul, abs_of_pos (pow_pos T_fine.hz_half_pos 2)]
          simp_rw [h1]
          rw [integral_const_mul]
          exact (mul_le_mul_of_nonneg_left hΔE_f_l1 (pow_nonneg T_fine.hz_half_pos.le 2)).trans_eq
            (by rw [hzc_sq]; ring)
        have hg2 : (∫ V, g2 V ∂(linkHaar4D G (boxFull4D L))) ≤
            (2 * η_l1) * (1 + 2 * δ_l1) * (z_coarse ^ 2 * Z_cf) := by
          refine hKEf_l1.trans (htube_f.hElf_f_l1.trans ?_)
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hZff_le (pow_nonneg T_fine.hz_half_pos.le 2))
            (by linarith [htube_f.hηl1_nn] : 0 ≤ 2 * η_l1)
          exact hm.trans_eq (by rw [hzc_sq]; ring)
        change _ ≤ (2 * η'_l1) * (z_coarse ^ 2 * Z_cf)
        calc _ ≤ (∫ V, g1 V ∂(linkHaar4D G (boxFull4D L))) +
                (∫ V, g2 V ∂(linkHaar4D G (boxFull4D L))) := htri
          _ ≤ (2 * δ_l1) * (z_coarse ^ 2 * Z_cf) +
                (2 * η_l1) * (1 + 2 * δ_l1) * (z_coarse ^ 2 * Z_cf) :=
              add_le_add hg1 hg2
          _ = (2 * η'_l1) * (z_coarse ^ 2 * Z_cf) := by dsimp [η'_l1]; ring }

end CTLD3

/-! ## Section 4 (`CTLD4`): Dyadic-Uniform First Crossing & Nonlinear Step Weld -/

section CTLD4

local instance instNeZeroTwoPowMul_ctld4 (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

/-- Dyadic-uniform graded witness at step `k`: carries common local `(β_eff, c_rect, Φ_loc,
    sharpnesses)` across all dyadic sides `2 ^ j * M₀` (`j : ℕ`), resolving the top-down
    `2 ^ (m - k) * M₀` side-indexing dependency of First Crossing (`Reading Log §54.8(1)`): step
    `k → k + 1` shifts `j + 1 ↦ j`, and at the stopping step `m` the `j = 0` slice evaluates
    directly at `M₀`. -/
structure DyadicGradedTower
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_Φ β_lo β_hi C_rect η_wrap η_l1 : ℝ) (M₀ : ℕ) [NeZero M₀] where
  β_bare : ℝ
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx r₀ → G) → ℝ
  sharpnesses : List ℝ
  level : ∀ j : ℕ, GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 ^ j * M₀)
  hbare_eq : ∀ j : ℕ, (level j).β_bare = β_bare
  hsharp_eq : ∀ j : ℕ, (level j).sharpnesses = sharpnesses
  heff_eq : ∀ j : ℕ, (level j).β_eff = β_eff
  hrect_eq : ∀ j : ℕ, (level j).c_rect = c_rect
  hΦ_eq : ∀ j : ℕ, (level j).Φ_loc = Φ_loc
  htube : ∀ j : ℕ, GradedBudgetExitTube G F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 (level j)

private lemma mul_l1_prod_bound_ctld {η δ : ℝ} (hη : 0 ≤ η) (_hδ : 0 ≤ δ) :
    1 + 2 * (η + δ + 2 * η * δ) ≤ Real.exp (2 * δ) * (1 + 2 * η) := by
  have h1 : 1 + 2 * (η + δ + 2 * η * δ) = (1 + 2 * δ) * (1 + 2 * η) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * δ)]) (by positivity)

private lemma exp_sub_one_le_two_mul_ctld {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hmul : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiv : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr hmul
  have hfrac : 1 / (1 - u) - 1 ≤ 2 * u := by
    have heq : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **`CTLD4a` (`dyadicGradedTower_firstCrossing_into_exitTube`):**
    Resolves `Reading Log §54.8(1)` + `#181` Section 2 (`G9` weakened-interface step closure):
    starting from bare Wilson `β_bare > β_target` (`η_wrap = 0, η_l1 = 0`), if every hot
    `DyadicGradedTower` (`β_target < W.β_eff`) steps downward via `CTLD3b` (`2 ^ (j + 1) * M₀ =
    2 * (2 ^ j * M₀) → 2 ^ j * M₀`) with `c_lo ≤ W.β_eff - W'.β_eff ≤ c_hi ≤ β_target - β_floor`,
    uniform wrapping ceiling `η'_wrap ≤ 1 / 2560`, and `L¹` increment `δ_l1` whose accumulated sum
    across the `m ≤ ⌊(β_bare - β_target) / c_lo⌋ + 1` crossing steps satisfies
    `∑_{s < m} δ_s ≤ 1 / 20480` (`⟹ η_l1(m) ≤ 1 / 5120`), then evaluating `j = 0` at the first
    crossing step `m` produces a `GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀` inside
    `InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect`! -/
theorem dyadicGradedTower_firstCrossing_into_exitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target β_bare c_lo c_hi : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hhot : β_target < β_bare)
    (δ_step : ℕ → ℝ) (hδ_nn : ∀ k : ℕ, 0 ≤ δ_step k)
    (hδ_sum : (∑ k ∈ Finset.range (Nat.floor ((β_bare - β_target) / c_lo) + 1), δ_step k) ≤
      1 / 20480)
    (hstep_tower : ∀ (k : ℕ) {η_w η_l1 : ℝ},
      η_w ≤ 1 / 2560 →
      (W : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀) →
      W.β_bare = β_bare →
      W.sharpnesses.length = k →
      β_target < W.β_eff →
      ∃ (η'_w : ℝ) (W' : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect
          η'_w (η_l1 + δ_step k + 2 * η_l1 * δ_step k) M₀),
        η'_w ≤ 1 / 2560 ∧
        W'.β_bare = β_bare ∧
        W'.sharpnesses.length = k + 1 ∧
        c_lo ≤ W.β_eff - W'.β_eff ∧
        W.β_eff - W'.β_eff ≤ c_hi) :
    ∃ (m : ℕ) (T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      T_m.β_bare = β_bare ∧
      T_m.sharpnesses.length = m ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m := by
  have hβ_nn : 0 ≤ β_bare := by linarith
  have hfl_le_bare : β_floor ≤ β_bare := by linarith
  -- Construct `m = 0` bare-Wilson `DyadicGradedTower` across all `j : ℕ`.
  have hbase_all := fun j : ℕ ↦ (bareWilson_and_gradedBudget_to_exitTube G F r₀ hr₀).1
    (2 ^ j * M₀) hBΦ hC_rect hβ_nn hfl_le_bare le_rfl
  let W₀ : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect 0 0 M₀ :=
    { β_bare := β_bare
      β_eff := β_bare
      c_rect := 0
      Φ_loc := fun _ ↦ 0
      sharpnesses := []
      level := fun j ↦ (hbase_all j).choose
      hbare_eq := fun j ↦ (hbase_all j).choose_spec.2.1
      hsharp_eq := fun j ↦ (hbase_all j).choose_spec.2.2.1
      heff_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.1
      hrect_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.1
      hΦ_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.2.1
      htube := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.2.2 }
  -- Track accumulated multiplicative `L¹` slack `1 + 2 * η_l1 ≤ exp(2 * ∑_{s < k} δ_step s)`.
  let P : ℕ → ℝ → Prop := fun k β ↦
    ∃ (η_w η_l1 : ℝ)
      (W : DyadicGradedTower G d F r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀),
      η_w ≤ 1 / 2560 ∧
      1 + 2 * η_l1 ≤ Real.exp (2 * ∑ s ∈ Finset.range k, δ_step s) ∧
      W.β_bare = β_bare ∧
      W.sharpnesses.length = k ∧
      W.β_eff = β
  have hP0 : P 0 β_bare :=
    ⟨0, 0, W₀, by norm_num, by simp, rfl, rfl, rfl⟩
  have hP_step : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi := by
    rintro k β ⟨η_w, η_l1, W, hηw_le, hηl1_exp, hWb, hWlen, rfl⟩ hgt
    obtain ⟨η'_w, W', hη'w_le, hW'b, hW'len, hlo, hhi⟩ :=
      hstep_tower k hηw_le W hWb hWlen hgt
    have hη_nn : 0 ≤ η_l1 := (W.htube 0).hηl1_nn
    have hnew_exp :
        1 + 2 * (η_l1 + δ_step k + 2 * η_l1 * δ_step k) ≤
          Real.exp (2 * ∑ s ∈ Finset.range (k + 1), δ_step s) := by
      calc 1 + 2 * (η_l1 + δ_step k + 2 * η_l1 * δ_step k)
          ≤ Real.exp (2 * δ_step k) * (1 + 2 * η_l1) :=
            mul_l1_prod_bound_ctld hη_nn (hδ_nn k)
        _ ≤ Real.exp (2 * δ_step k) * Real.exp (2 * ∑ s ∈ Finset.range k, δ_step s) :=
            mul_le_mul_of_nonneg_left hηl1_exp (Real.exp_pos _).le
        _ = Real.exp (2 * ∑ s ∈ Finset.range (k + 1), δ_step s) := by
            rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
    exact ⟨W'.β_eff, ⟨η'_w, η_l1 + δ_step k + 2 * η_l1 * δ_step k, W',
      hη'w_le, hnew_exp, hW'b, hW'len, rfl⟩, hlo, hhi⟩
  obtain ⟨m, hm_le, β_m, ⟨η_w, η_l1, W_m, hηw_le, hηl1_exp, hWmb, hWmlen, hWmeff⟩,
      hge_fl, hle_t⟩ :=
    (first_crossing_from_top_into_window P hc_lo hcle hwin hhot hP0 hP_step).1
  -- Bound `η_l1 ≤ 1 / 5120` from `m ≤ N_max` and `∑_{s < N_max} δ_step s ≤ 1 / 20480`.
  have hsum_m_le : (∑ s ∈ Finset.range m, δ_step s) ≤ 1 / 20480 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le)
      (fun s _ _ ↦ hδ_nn s)).trans hδ_sum
  have hsum_m_nn : 0 ≤ ∑ s ∈ Finset.range m, δ_step s :=
    Finset.sum_nonneg fun s _ ↦ hδ_nn s
  have hηl1_le : η_l1 ≤ 1 / 5120 := by
    have h1 : Real.exp (2 * ∑ s ∈ Finset.range m, δ_step s) - 1 ≤
        2 * (2 * ∑ s ∈ Finset.range m, δ_step s) :=
      exp_sub_one_le_two_mul_ctld (by positivity) (by linarith)
    linarith [hηl1_exp, h1, hsum_m_le]
  -- Extract the `j = 0` (`2 ^ 0 * M₀ = M₀`) witness!
  let T₀ : GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 ^ 0 * M₀) := W_m.level 0
  have hT₀_gr : GradedBudgetExitTube G F r₀ B_Φ β_floor β_target C_rect η_w η_l1 T₀ :=
    { hr₀ := (W_m.htube 0).hr₀
      hBΦ_nn := (W_m.htube 0).hBΦ_nn
      hηw_nn := (W_m.htube 0).hηw_nn
      hηl1_nn := (W_m.htube 0).hηl1_nn
      hβ_lo := (W_m.heff_eq 0).symm ▸ (hWmeff ▸ hge_fl)
      hβ_hi := (W_m.heff_eq 0).symm ▸ (hWmeff ▸ hle_t)
      hrect_bd := (W_m.htube 0).hrect_bd
      hΦ_bd := (W_m.htube 0).hΦ_bd
      hRw_h_bd := (W_m.htube 0).hRw_h_bd
      hRw_f_bd := (W_m.htube 0).hRw_f_bd
      hElf_h_l1 := (W_m.htube 0).hElf_h_l1
      hElf_f_l1 := (W_m.htube 0).hElf_f_l1 }
  have hT₀_exit : InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T₀ :=
    (bareWilson_and_gradedBudget_to_exitTube G F r₀ hr₀).2 (2 ^ 0 * M₀) T₀ hT₀_gr hηw_le hηl1_le
  have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
  -- Cast `2 ^ 0 * M₀ = M₀` cleanly by `Eq.rec` / `subst`-helper on `L = M₀`.
  have hcast_witness : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
      (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L),
      T.β_bare = β_bare →
      T.sharpnesses.length = m →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T →
      ∃ T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        T_m.β_bare = β_bare ∧
        T_m.sharpnesses.length = m ∧
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m := by
    intro L _ hL T hb hlen hex
    subst hL
    exact ⟨T, hb, hlen, hex⟩
  obtain ⟨T_m, hTmb, hTmlen, hTm_exit⟩ := hcast_witness hpow0 T₀
    ((W_m.hbare_eq 0).trans hWmb)
    (by rw [W_m.hsharp_eq 0, hWmlen])
    hT₀_exit
  exact ⟨m, T_m, hm_le, hTmb, hTmlen, hTm_exit⟩

/-- **`CTLD4b` (`faithful_gradedTower_firstCrossing_and_window_gap_unboundedCold`):**
    Full `[SimplyConnectedSpace G_sc]` + `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac
    included, contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`) Layer-1 synthesis welding
    `CTLD4a` (`dyadicGradedTower_firstCrossing_into_exitTube`) + `EPFC4a` +
    `CubicColdBoxEquivalence4D` with zero fixed-cap bottleneck across `m` steps, zero 2-loop
    schedule, and zero IVT continuity hypothesis. -/
theorem faithful_gradedTower_firstCrossing_and_window_gap_unboundedCold
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hstep_hot : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∃ δ_step : ℕ → ℝ,
        (∀ k : ℕ, 0 ≤ δ_step k) ∧
        (∑ k ∈ Finset.range (Nat.floor ((β_bare - β_target) / c_lo) + 1), δ_step k) ≤
          1 / 20480 ∧
        ∀ (k : ℕ) {η_w η_l1 : ℝ},
          η_w ≤ 1 / 2560 →
          (W : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ β_floor β_bare C_rect η_w η_l1 M₀) →
          W.β_bare = β_bare →
          W.sharpnesses.length = k →
          β_target < W.β_eff →
          ∃ (η'_w : ℝ) (W' : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ β_floor β_bare C_rect
              η'_w (η_l1 + δ_step k + 2 * η_l1 * δ_step k) M₀),
            η'_w ≤ 1 / 2560 ∧
            W'.β_bare = β_bare ∧
            W'.sharpnesses.length = k + 1 ∧
            c_lo ≤ W.β_eff - W'.β_eff ∧
            W.β_eff - W'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G_sc) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
        (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hsc : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  have hevery_hot : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120 := by
    intro β_bare hhot N_min
    let M₀ : ℕ := max M_min (N_min + 1)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
    have hM_ge_min : M_min ≤ M₀ := le_max_left _ _
    have h3r_M₀ : 3 * r₀ + 1 ≤ M₀ := h3r_min.trans hM_ge_min
    have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM_ge_min
    obtain ⟨δ_step, hδ_nn, hδ_sum, hstep_tower⟩ := hstep_hot M₀ h3r_M₀ hhot
    obtain ⟨m, T_m, _, hTm_bare, hTm_len, hTm_tube⟩ :=
      dyadicGradedTower_firstCrossing_into_exitTube G_sc F_sc r₀ M₀ hr₀ hBΦ hC_rect
        hfloor_nn hc_lo hcle hwin hhot δ_step hδ_nn hδ_sum hstep_tower
    have hβeff_abs : |T_m.β_eff| ≤ β_target :=
      abs_le.mpr ⟨by linarith [hTm_tube.hβ_lo], hTm_tube.hβ_hi⟩
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM_ge_min hβeff_abs hTm_tube.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h8r_M₀ hTm_tube.hβ_lo hTm_tube.hβ_hi
      hTm_tube.hrect_bd T_m.hΦ_cont T_m.hΦ_gi hTm_tube.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ T_m hTm_tube hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    let N : ℕ := 2 ^ m * M₀
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge_M₀ : M₀ ≤ N := by
      dsimp [N]
      calc M₀ = 1 * M₀ := (one_mul M₀).symm
        _ ≤ 2 ^ m * M₀ := Nat.mul_le_mul_right M₀ h2m_pos
    have hN_ge_Nmin : N_min ≤ N :=
      (Nat.le_succ N_min).trans ((le_max_right M_min (N_min + 1)).trans hN_ge_M₀)
    have hN_pos : 0 < N := lt_of_lt_of_le hM₀_pos hN_ge_M₀
    have hβ_nn : 0 ≤ β_bare := by linarith
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTm_bare, hTm_len]
    have hswap_le : swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 := htd_eq ▸ htd_cold
    have hcub_le := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      hβ_nn hN_pos hswap_le).1
    exact ⟨N, hN_ge_Nmin, hN_pos, hswap_le, hcub_le⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro β_min
    let β_bare : ℝ := max β_min (β_target + 1)
    have hhot : β_target < β_bare := lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
    obtain ⟨N, _, hN_pos, hswap, _⟩ := hevery_hot hhot 1
    exact ⟨β_bare, le_max_left _ _, N, hN_pos, hswap⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hsc, hnot_so3, hevery_hot, hunb_swap, hunb_cub⟩

end CTLD4

end

end Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
