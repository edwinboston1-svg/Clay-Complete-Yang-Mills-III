/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.SUNCompactSimpleLieGroup4D
import Aperanton.WilsonTimeSymmetries4D

/-!
# Concrete Nonlinear 1-Step `L = 3 K_line` Block Integral Directly on
  `linkHaar4D G N × linkHaar4D G M`: Global Markov & Partition Conservation, Lifted Coarse Gauge
  Invariance, Concrete `Ω_sf(ε)` Small/Large-Field Split & Coupling-Free Tail Bound, and
  Non-Perturbative Saddle Log-Ratio Effective-Action Sandwich (`UNB §100`, `KLNL1`–`KLNL4`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 100
(`82b67e5bbc`), directly answering Swarm Dispatch `#381` Item 2 ("nonlinear 1-step `L = 3 K_line`
`linkHaar4D` integral contraction") on concrete 4D periodic Haar product measures
`linkHaar4D G N × linkHaar4D G M` (`N μ = 3 * M μ`).

## Main Results (`12` Staked Declarations)
1. **`KLNL1`** (`coarseBlockOf3Site4D`, `liftBlockGauge3Site4D`, `raw3LinkLineProd4D`,
   `klineGlobalBlockKer4D`, `klineBlockedEffBoltzmann4D`,
   `klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D`):
   Concrete periodic `ZMod (3 M)` block projection & lifted fine gauge map, concrete straight
   3-link transport `raw3LinkLineProd4D`, global 4D blocking density `klineGlobalBlockKer4D` over
   ALL `4 ∏ M μ` coarse links, and concrete blocked effective Boltzmann weight
   `klineBlockedEffBoltzmann4D` on `linkHaar4D G N`, proving: exact periodic wrap-around gauge
   telescoping, strict positivity, exact global Markov normalization `∫ V, K_global U V dV = 1`,
   exact partition conservation `∫ V, Z_eff(V) dV = wilsonPartition4D G s β N`, and exact global
   coarse gauge invariance `Z_eff(gaugeTransform4D g_c V) = Z_eff(V)`.
2. **`KLNL2`** (`klineSmallFieldEvent4D`, `klineSmallFieldEffBoltzmann4D`,
   `klineLargeFieldEffBoltzmann4D`, `klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D`):
   Concrete closed measurable small-field event `Ω_sf(ε)` on `Link4D N → G`, exact `setIntegral`
   split `Z_eff = Z_eff^{sf} + Z_eff^{lf}`, exact coarse-average identity for `Z_eff^{lf}`, and
   concrete Markov/union coupling-free large-field tail bound directly on `linkHaar4D G N`.
3. **`KLNL3`** (`klineNonlinearSaddleLogRatio_sandwich_linkHaar4D`):
   Exact non-perturbative two-sided effective-action sandwich
   `Real.log Z_gauss^{sf} - η_sf ≤ Real.log (Z_eff(V)) ≤
     Real.log Z_gauss^{sf} + η_sf + Z_eff^{lf} / Z_eff^{sf}`
   directly on `linkHaar4D G N` with zero free remainder fields.
4. **`KLNL4`** (`klnl_su2_su3_u1_nonlinear_l3_kline_linkHaar_weld_4D`):
   Simultaneous `4D SU(2)` (`SUNGroup 2`), `#P1 4D SU(3)` (`SUNGroup 3`), and `4D U(1)` (`Circle`)
   instantiation directly on `linkHaar4D G N × linkHaar4D G M`.

## Candor (`Law 51`)
`W = 0` on classical Fubini/product-Haar integration, periodic `ZMod (3 M)` block-lifted gauge
covariance, Markov union bounds, and monotone log-ratio inequalities. Constructing the explicit
small-field curved-saddle Gaussian reference density `W_gauss` with quantitative `η_sf = O(g^3)`,
closing the multi-step `m → ∞` continuum limit, and `(UNB)`, `52.8(2)`, `52.8(3)`, and
`CLAY_STATEMENT_4D` remain `OPEN`. **`(UNB)` is not proved.
The four-dimensional continuum Yang–Mills mass gap is not proved.**

## What this file does not prove
* No bound of `klineBlockedEffBoltzmann4D` against a Wilson weight at another coupling: the
  comparison of two couplings (the content of a renormalisation step) is not in this file.
* `klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D` takes the one-plaquette
  exponential moment bound `hmom` as a hypothesis.
* `klineNonlinearSaddleLogRatio_sandwich_linkHaar4D` takes the reference density `W_gauss`, its
  positivity `hW_pos` and `hZg_pos`, and the remainder bound `hrem` as hypotheses; no such
  density is constructed here.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NonlinearL3KLineLinkHaarBlockStep4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.WilsonTimeSymmetries4D
open MeasureTheory Set Filter

noncomputable section

/-! ## Section 1 (`KLNL1`): Exact Global 4D `L = 3 K_line` Integral on `linkHaar4D` -/

/-- Coarse `L = 3` block index `x ↦ ⌊x / 3⌋` mapping fine sites `Site4D N` to coarse sites
    `Site4D M` when `N μ = 3 * M μ`. -/
def coarseBlockOf3Site4D {N M : Fin 4 → ℕ} (x : Site4D N) : Site4D M :=
  fun μ ↦ (((x μ).val / 3 : ℕ) : ZMod (M μ))

/-- Piecewise-constant lift of a coarse gauge transformation `g_c : Site4D M → G` to all fine
    sites `Site4D N` inside each `3^4` block. -/
def liftBlockGauge3Site4D {N M : Fin 4 → ℕ} {G : Type*} (g_c : Site4D M → G) : Site4D N → G :=
  fun x ↦ g_c (coarseBlockOf3Site4D x)

/-- Concrete straight 3-link parallel-transport product
    `U(3 X, μ) * U(3 X + e_μ, μ) * U(3 X + 2 e_μ, μ)` on the fine 4D torus `Site4D N`. -/
def raw3LinkLineProd4D {N M : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (b : Link4D M) : G :=
  let x0 : Site4D N := fun ν ↦ ((3 * (b.1 ν).val : ℕ) : ZMod (N ν))
  let x1 : Site4D N := shiftSite4D x0 b.2
  let x2 : Site4D N := shiftSite4D x1 b.2
  U (x0, b.2) * U (x1, b.2) * U (x2, b.2)

private lemma fine_mul3_div3 {m n : ℕ} [NeZero m] (hnm : n = 3 * m) (a : ZMod m)
    {r : ℕ} (hr : r < 3) :
    ((((3 * a.val + r : ℕ) : ZMod n).val / 3 : ℕ) : ZMod m) = a := by
  have ha : a.val < m := ZMod.val_lt a
  have hlt : 3 * a.val + r < n := by omega
  have : NeZero n := ⟨by have := NeZero.ne m; omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv : (3 * a.val + r) / 3 = a.val := by omega
  rw [hdiv, ZMod.natCast_zmod_val]

private lemma fine_mul3_add3_div3 {m n : ℕ} [NeZero m] (hnm : n = 3 * m) (a : ZMod m) :
    ((((3 * a.val + 3 : ℕ) : ZMod n).val / 3 : ℕ) : ZMod m) = a + 1 := by
  have ha : a.val < m := ZMod.val_lt a
  have : NeZero n := ⟨by have := NeZero.ne m; omega⟩
  by_cases hlast : a.val + 1 < m
  · have hlt : 3 * a.val + 3 < n := by omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hdiv : (3 * a.val + 3) / 3 = a.val + 1 := by omega
    rw [hdiv, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  · have hlast_eq : a.val + 1 = m := by omega
    have h3m : 3 * a.val + 3 = n := by omega
    rw [h3m, ZMod.natCast_self, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
    have hm0 : ((a.val + 1 : ℕ) : ZMod m) = 0 := by rw [hlast_eq, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hm0
    exact hm0.symm

private lemma raw3LinkLineProd4D_liftedGauge {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (hNM : ∀ μ, N μ = 3 * M μ) {G : Type*} [Group G]
    (g_c : Site4D M → G) (U : Link4D N → G) (b : Link4D M) :
    raw3LinkLineProd4D (gaugeTransform4D (liftBlockGauge3Site4D (N := N) g_c) U) b =
      g_c b.1 * raw3LinkLineProd4D U b * (g_c (shiftSite4D b.1 b.2))⁻¹ := by
  rcases b with ⟨X, μ⟩
  set x0 : Site4D N := fun ν ↦ ((3 * (X ν).val : ℕ) : ZMod (N ν))
  set x1 : Site4D N := shiftSite4D x0 μ
  set x2 : Site4D N := shiftSite4D x1 μ
  set x3 : Site4D N := shiftSite4D x2 μ
  have hx0_blk : coarseBlockOf3Site4D (M := M) x0 = X := by
    ext ν
    unfold coarseBlockOf3Site4D
    have h0 := fine_mul3_div3 (hNM ν) (X ν) (r := 0) (by omega)
    rwa [add_zero] at h0
  have hx3_blk : coarseBlockOf3Site4D (M := M) x3 = shiftSite4D X μ := by
    ext ν
    unfold coarseBlockOf3Site4D shiftSite4D
    by_cases hν : ν = μ
    · subst hν
      simp only [x3, x2, x1, shiftSite4D, Function.update_self]
      have h3 : x0 ν + 1 + 1 + 1 = ((3 * (X ν).val + 3 : ℕ) : ZMod (N ν)) := by
        dsimp only [x0]; push_cast; ring
      rw [h3]
      exact fine_mul3_add3_div3 (hNM ν) (X ν)
    · simp only [x3, x2, x1, shiftSite4D, Function.update_of_ne hν]
      have h0 := fine_mul3_div3 (hNM ν) (X ν) (r := 0) (by omega)
      rwa [add_zero] at h0
  unfold raw3LinkLineProd4D gaugeTransform4D liftBlockGauge3Site4D
  change (g_c (coarseBlockOf3Site4D x0) * U (x0, μ) * (g_c (coarseBlockOf3Site4D x1))⁻¹) *
      (g_c (coarseBlockOf3Site4D x1) * U (x1, μ) * (g_c (coarseBlockOf3Site4D x2))⁻¹) *
      (g_c (coarseBlockOf3Site4D x2) * U (x2, μ) * (g_c (coarseBlockOf3Site4D x3))⁻¹) =
    g_c X * (U (x0, μ) * U (x1, μ) * U (x2, μ)) * (g_c (shiftSite4D X μ))⁻¹
  rw [hx0_blk, hx3_blk]
  group

/-- Global 4D `L = 3 K_line` product blocking density on `Link4D N → G` × `Link4D M → G`:
    `K_global(V | U) = ∏_{b ∈ Link4D M} exp(a s(V(b)⁻¹ raw3LinkLineProd4D U b)) / Z(a)`. -/
def klineGlobalBlockKer4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    (s : G → ℝ) (a : ℝ) (U : Link4D N → G) (V : Link4D M → G) : ℝ :=
  ∏ b : Link4D M,
    Real.exp (a * s ((V b)⁻¹ * raw3LinkLineProd4D U b)) /
      (∫ v : G, Real.exp (a * s v) ∂(probHaar G))

/-- Concrete blocked coarse effective Boltzmann weight directly from `linkHaar4D G N`:
    `Z_eff(V) = ∫_{Link4D N → G} wilsonBoltzmann4D s β U * klineGlobalBlockKer4D G s a U V dU`. -/
def klineBlockedEffBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (s : G → ℝ) (β a : ℝ) (V : Link4D M → G) : ℝ :=
  ∫ U : Link4D N → G,
    wilsonBoltzmann4D s β U * klineGlobalBlockKer4D G s a U V ∂(linkHaar4D G N)

private lemma klineZ_pos_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    0 < ∫ v : G, Real.exp (a * s v) ∂(probHaar G) := by
  have hexp_cont : Continuous (fun v : G ↦ Real.exp (a * s v)) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  obtain ⟨g₀, _, hg₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hexp_cont.continuousOn
  have hpos_min : 0 < Real.exp (a * s g₀) := Real.exp_pos _
  have hint : Integrable (fun v : G ↦ Real.exp (a * s v)) (probHaar G) :=
    hexp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_le := integral_mono (integrable_const (Real.exp (a * s g₀))) hint
    (fun v ↦ hg₀ (Set.mem_univ v))
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le hpos_min hint_le

private lemma continuous_raw3LinkLineProd4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N M : Fin 4 → ℕ} (b : Link4D M) :
    Continuous (fun U : Link4D N → G ↦ raw3LinkLineProd4D U b) := by
  unfold raw3LinkLineProd4D
  set x0 : Site4D N := fun ν ↦ ((3 * (b.1 ν).val : ℕ) : ZMod (N ν))
  set x1 : Site4D N := shiftSite4D x0 b.2
  set x2 : Site4D N := shiftSite4D x1 b.2
  exact ((continuous_apply (x0, b.2)).mul (continuous_apply (x1, b.2))).mul
    (continuous_apply (x2, b.2))

private lemma continuous_klineGlobalBlockKer4D_prod
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    Continuous (fun p : (Link4D N → G) × (Link4D M → G) ↦
      klineGlobalBlockKer4D G s a p.1 p.2) := by
  unfold klineGlobalBlockKer4D
  refine continuous_finsetProd Finset.univ fun b _ ↦ ?_
  have harg : Continuous (fun p : (Link4D N → G) × (Link4D M → G) ↦
      (p.2 b)⁻¹ * raw3LinkLineProd4D p.1 b) :=
    ((continuous_apply b).comp continuous_snd).inv.mul
      ((continuous_raw3LinkLineProd4D G b).comp continuous_fst)
  exact (Real.continuous_exp.comp (continuous_const.mul (hs.comp harg))).div_const _

private lemma klineGlobalBlockKer4D_markov_aux
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_inv : ∀ u : G, s u⁻¹ = s u) (a : ℝ)
    (U : Link4D N → G) :
    ∫ V : Link4D M → G, klineGlobalBlockKer4D G s a U V ∂(linkHaar4D G M) = 1 := by
  have hZ_pos := klineZ_pos_aux G hs a
  let e : Link4D M ≃ Fin (Fintype.card (Link4D M)) := Fintype.equivFin (Link4D M)
  let f : Link4D M → G → ℝ := fun b v ↦
    Real.exp (a * s (v⁻¹ * raw3LinkLineProd4D U b)) /
      (∫ u : G, Real.exp (a * s u) ∂(probHaar G))
  have hf_cont : ∀ b : Link4D M, Continuous (f b) := fun b ↦
    (Real.continuous_exp.comp (continuous_const.mul
      (hs.comp (continuous_inv.mul continuous_const)))).div_const _
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ G) e.symm)
      (Measure.pi fun _ : Fin (Fintype.card (Link4D M)) ↦ probHaar G) (linkHaar4D G M) := by
    unfold linkHaar4D
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D M ↦ probHaar G) e.symm
  have hchg :
      (∫ V : Link4D M → G, klineGlobalBlockKer4D G s a U V ∂(linkHaar4D G M)) =
      ∫ x : Fin (Fintype.card (Link4D M)) → G,
        (∏ i : Fin (Fintype.card (Link4D M)), f (e.symm i) (x i))
          ∂(Measure.pi fun _ : Fin (Fintype.card (Link4D M)) ↦ probHaar G) := by
    rw [← hmp.integral_comp' (g := fun V : Link4D M → G ↦ klineGlobalBlockKer4D G s a U V)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    unfold klineGlobalBlockKer4D
    refine Fintype.prod_equiv e
      (fun b : Link4D M ↦
        Real.exp (a * s ((MeasurableEquiv.piCongrLeft (fun _ : Link4D M ↦ G) e.symm x b)⁻¹ *
          raw3LinkLineProd4D U b)) / (∫ v : G, Real.exp (a * s v) ∂(probHaar G)))
      (fun i : Fin (Fintype.card (Link4D M)) ↦ f (e.symm i) (x i)) fun b ↦ ?_
    have hpi : MeasurableEquiv.piCongrLeft (fun _ : Link4D M ↦ G) e.symm x b = x (e b) := by
      change Equiv.piCongrLeft (fun _ : Link4D M ↦ G) e.symm x b = x (e b)
      conv_lhs => rw [← e.symm_apply_apply b]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Link4D M ↦ G) e.symm x (e b)
    dsimp only [f]
    rw [hpi, e.symm_apply_apply]
  rw [hchg, integral_fin_pi_prod (probHaar G) (Fintype.card (Link4D M))
      (fun i ↦ f (e.symm i)) (fun i ↦ hf_cont (e.symm i))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  dsimp only [f]
  set γ : G := raw3LinkLineProd4D U (e.symm i)
  have hflip : ∀ v : G, s (v⁻¹ * γ) = s (γ⁻¹ * v) := fun v ↦ by
    rw [← hs_inv (v⁻¹ * γ), mul_inv_rev, inv_inv]
  simp_rw [hflip, integral_div]
  have hshift := integral_mul_left_eq_self (μ := probHaar G) (fun v : G ↦ Real.exp (a * s v)) γ⁻¹
  rw [hshift, div_self hZ_pos.ne']

/-- **`KLNL1` (`klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D`):**
    Exact global 4D `L = 3 K_line` block-step identities directly on
    `linkHaar4D G N × linkHaar4D G M` (`N μ = 3 * M μ`):
    1. Exact periodic wrap-around telescoping gauge equivariance of `raw3LinkLineProd4D`;
    2. Strict positivity `0 < klineGlobalBlockKer4D` and `0 < klineBlockedEffBoltzmann4D`;
    3. Exact global Markov normalization `∫ V, K_global(V | U) ∂(linkHaar4D G M) = 1`;
    4. Exact partition conservation `∫ V, Z_eff(V) ∂(linkHaar4D G M) = wilsonPartition4D G s β N`;
    5. Exact global coarse gauge invariance `Z_eff(gaugeTransform4D g_c V) = Z_eff(V)`. -/
theorem klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hNM : ∀ μ, N μ = 3 * M μ)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β a : ℝ) (g_c : Site4D M → G) (U : Link4D N → G) (V : Link4D M → G) :
    (∀ b : Link4D M,
      raw3LinkLineProd4D (gaugeTransform4D (liftBlockGauge3Site4D (N := N) g_c) U) b =
        g_c b.1 * raw3LinkLineProd4D U b * (g_c (shiftSite4D b.1 b.2))⁻¹) ∧
    0 < klineGlobalBlockKer4D G s a U V ∧
    0 < klineBlockedEffBoltzmann4D G (N := N) s β a V ∧
    (∫ V' : Link4D M → G, klineGlobalBlockKer4D G s a U V' ∂(linkHaar4D G M) = 1) ∧
    (∫ V' : Link4D M → G, klineBlockedEffBoltzmann4D G (N := N) s β a V' ∂(linkHaar4D G M) =
      wilsonPartition4D G s β N) ∧
    klineBlockedEffBoltzmann4D G (N := N) s β a (gaugeTransform4D g_c V) =
      klineBlockedEffBoltzmann4D G (N := N) s β a V := by
  have hZ_pos := klineZ_pos_aux G hs a
  have hker_pos : ∀ (U' : Link4D N → G) (V' : Link4D M → G),
      0 < klineGlobalBlockKer4D G s a U' V' := fun U' V' ↦
    Finset.prod_pos fun _ _ ↦ div_pos (Real.exp_pos _) hZ_pos
  have hprod_cont : Continuous (fun p : (Link4D N → G) × (Link4D M → G) ↦
      wilsonBoltzmann4D s β p.1 * klineGlobalBlockKer4D G s a p.1 p.2) :=
    ((continuous_wilsonBoltzmann4D G (N := N) hs β).comp continuous_fst).mul
      (continuous_klineGlobalBlockKer4D_prod G hs a)
  have hboltz_pos : 0 < klineBlockedEffBoltzmann4D G (N := N) s β a V := by
    have hcontU : Continuous (fun U' : Link4D N → G ↦
        wilsonBoltzmann4D s β U' * klineGlobalBlockKer4D G s a U' V) :=
      hprod_cont.comp (continuous_id.prodMk continuous_const)
    obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcontU.continuousOn
    have hmin_pos : 0 < wilsonBoltzmann4D s β U₀ * klineGlobalBlockKer4D G s a U₀ V :=
      mul_pos (wilsonBoltzmann4D_pos (N := N) s β U₀) (hker_pos U₀ V)
    have hint := integrable_continuous_linkHaar4D G hcontU
    have hle := integral_mono (integrable_const _) hint (fun U' ↦ hU₀ (Set.mem_univ U'))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le hmin_pos hle
  have hpart :
      (∫ V' : Link4D M → G, klineBlockedEffBoltzmann4D G (N := N) s β a V' ∂(linkHaar4D G M)) =
        wilsonPartition4D G s β N := by
    have hprod_int : Integrable (fun p : (Link4D M → G) × (Link4D N → G) ↦
        wilsonBoltzmann4D s β p.2 * klineGlobalBlockKer4D G s a p.2 p.1)
        ((linkHaar4D G M).prod (linkHaar4D G N)) :=
      (hprod_cont.comp continuous_swap).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold klineBlockedEffBoltzmann4D wilsonPartition4D
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U' ↦ ?_)
    dsimp only
    rw [integral_const_mul, klineGlobalBlockKer4D_markov_aux G hs hs_inv a U', mul_one]
  have hgauge :
      klineBlockedEffBoltzmann4D G (N := N) s β a (gaugeTransform4D g_c V) =
        klineBlockedEffBoltzmann4D G (N := N) s β a V := by
    unfold klineBlockedEffBoltzmann4D
    set g_f : Site4D N → G := liftBlockGauge3Site4D (N := N) g_c
    set me := (gaugeHomeomorph4D G (N := N) g_f).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
      measurePreserving_gaugeTransform4D G g_f
    rw [← hmp.integral_comp' (g := fun U' : Link4D N → G ↦
        wilsonBoltzmann4D s β U' * klineGlobalBlockKer4D G s a U' (gaugeTransform4D g_c V))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U' ↦ ?_)
    have hW : wilsonBoltzmann4D s β (gaugeTransform4D g_f U') = wilsonBoltzmann4D s β U' :=
      wilsonBoltzmann4D_gauge_invariant s hs_conj β g_f U'
    have hK : klineGlobalBlockKer4D G s a (gaugeTransform4D g_f U') (gaugeTransform4D g_c V) =
        klineGlobalBlockKer4D G s a U' V := by
      unfold klineGlobalBlockKer4D
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      congr 1
      have harg : (gaugeTransform4D g_c V b)⁻¹ *
          raw3LinkLineProd4D (gaugeTransform4D g_f U') b =
          g_c (shiftSite4D b.1 b.2) * ((V b)⁻¹ * raw3LinkLineProd4D U' b) *
            (g_c (shiftSite4D b.1 b.2))⁻¹ := by
        rw [raw3LinkLineProd4D_liftedGauge hNM g_c U' b]
        unfold gaugeTransform4D
        group
      rw [harg, hs_conj]
    change wilsonBoltzmann4D s β (gaugeTransform4D g_f U') *
        klineGlobalBlockKer4D G s a (gaugeTransform4D g_f U') (gaugeTransform4D g_c V) =
      wilsonBoltzmann4D s β U' * klineGlobalBlockKer4D G s a U' V
    rw [hW, hK]
  exact ⟨raw3LinkLineProd4D_liftedGauge hNM g_c U, hker_pos U V, hboltz_pos,
    klineGlobalBlockKer4D_markov_aux G hs hs_inv a U, hpart, hgauge⟩

/-! ## Section 2 (`KLNL2`): Concrete `Ω_sf(ε)` Small/Large-Field Split & Coupling-Free Tail Bound -/

/-- Concrete closed measurable small-field event on `Link4D N → G`:
    every fine plaquette `p` has character deficit `(d : ℝ) - charPlaq G R (U_p) ≤ ε`. -/
def klineSmallFieldEvent4D
    (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} (ε : ℝ) : Set (Link4D N → G) :=
  { U : Link4D N → G | ∀ p : Plaquette4D N, (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ ε }

/-- Concrete small-field contribution `Z_eff^{sf}(V)` restricted to `klineSmallFieldEvent4D`. -/
def klineSmallFieldEffBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → G) : ℝ :=
  ∫ U in klineSmallFieldEvent4D G R ε,
    wilsonBoltzmann4D (charPlaq G R) β U *
      klineGlobalBlockKer4D G (charPlaq G R) a U V ∂(linkHaar4D G N)

/-- Concrete large-field contribution `Z_eff^{lf}(V)` restricted to `(klineSmallFieldEvent4D)ᶜ`. -/
def klineLargeFieldEffBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → G) : ℝ :=
  ∫ U in (klineSmallFieldEvent4D G R ε)ᶜ,
    wilsonBoltzmann4D (charPlaq G R) β U *
      klineGlobalBlockKer4D G (charPlaq G R) a U V ∂(linkHaar4D G N)

private lemma isClosed_klineSmallFieldEvent4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (ε : ℝ) :
    IsClosed (klineSmallFieldEvent4D G R (N := N) ε) := by
  have heq : klineSmallFieldEvent4D G R (N := N) ε =
      ⋂ p : Plaquette4D N,
        { U : Link4D N → G | (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ ε } := by
    ext U; simp [klineSmallFieldEvent4D]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_le ?_ continuous_const
  exact continuous_const.sub ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p))

private lemma measurable_plaquetteHolonomy4D_klnl
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Measurable (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) := by
  let x := p.1; let μ := p.2.1.1; let ν := p.2.1.2
  exact (((measurable_pi_apply (x, μ)).mul (measurable_pi_apply (shiftSite4D x μ, ν))).mul
    (measurable_pi_apply (shiftSite4D x ν, μ)).inv).mul (measurable_pi_apply (x, ν)).inv

private lemma measurableSet_klineSmallFieldEvent4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ε : ℝ) :
    MeasurableSet (klineSmallFieldEvent4D G R (N := N) ε) := by
  have heq : klineSmallFieldEvent4D G R (N := N) ε =
      ⋂ p ∈ (Finset.univ : Finset (Plaquette4D N)),
        { U : Link4D N → G | (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) ≤ ε } := by
    ext U; simp [klineSmallFieldEvent4D]
  rw [heq]
  refine Finset.measurableSet_biInter Finset.univ fun p _ ↦ measurableSet_le ?_ measurable_const
  exact measurable_const.sub
    ((continuous_charPlaq G R).measurable.comp (measurable_plaquetteHolonomy4D_klnl G p))

private lemma klineGlobalBlockKer4D_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D N → G) (V : Link4D M → G) :
    0 < klineGlobalBlockKer4D G s a U V :=
  Finset.prod_pos fun _ _ ↦ div_pos (Real.exp_pos _) (klineZ_pos_aux G hs a)

private lemma integrable_klineBlockedIntegrand4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) (V : Link4D M → G) :
    Integrable (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * klineGlobalBlockKer4D G s a U V) (linkHaar4D G N) :=
  integrable_continuous_linkHaar4D G
    ((continuous_wilsonBoltzmann4D G (N := N) hs β).mul
      ((continuous_klineGlobalBlockKer4D_prod G hs a).comp (continuous_id.prodMk continuous_const)))

private lemma integrable_klineBlockedIntegrand4D_prod
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) :
    Integrable (fun q : (Link4D M → G) × (Link4D N → G) ↦
      wilsonBoltzmann4D s β q.2 * klineGlobalBlockKer4D G s a q.2 q.1)
      ((linkHaar4D G M).prod (linkHaar4D G N)) := by
  have hcont : Continuous (fun p : (Link4D N → G) × (Link4D M → G) ↦
      wilsonBoltzmann4D s β p.1 * klineGlobalBlockKer4D G s a p.1 p.2) :=
    ((continuous_wilsonBoltzmann4D G (N := N) hs β).comp continuous_fst).mul
      (continuous_klineGlobalBlockKer4D_prod G hs a)
  exact (hcont.comp continuous_swap).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_klinePlaqExpTerm4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β ε θ : ℝ) (p : Plaquette4D N) :
    Integrable (fun U : Link4D N → G ↦ Real.exp (-(θ * ε)) *
      (wilsonBoltzmann4D (charPlaq G R) β U *
        Real.exp (θ * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))))
      (linkHaar4D G N) :=
  integrable_continuous_linkHaar4D G
    (continuous_const.mul ((continuous_wilsonBoltzmann4D G (N := N) (continuous_charPlaq G R) β).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p)))))))

private lemma klineBlockedEffBoltzmann4D_def
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (s : G → ℝ) (β a : ℝ) (V : Link4D M → G) :
    klineBlockedEffBoltzmann4D G (N := N) s β a V =
      ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * klineGlobalBlockKer4D G s a U V ∂(linkHaar4D G N) := rfl

private lemma klineSmallFieldEffBoltzmann4D_def
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → G) :
    klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V =
      ∫ U in klineSmallFieldEvent4D G R ε,
        wilsonBoltzmann4D (charPlaq G R) β U *
          klineGlobalBlockKer4D G (charPlaq G R) a U V ∂(linkHaar4D G N) := rfl

private lemma klineLargeFieldEffBoltzmann4D_def
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → G) :
    klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V =
      ∫ U in (klineSmallFieldEvent4D G R ε)ᶜ,
        wilsonBoltzmann4D (charPlaq G R) β U *
          klineGlobalBlockKer4D G (charPlaq G R) a U V ∂(linkHaar4D G N) := rfl

private lemma ymExpect4D_def
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N F =
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N := rfl

private lemma exists_plaq_gt_of_not_klineSmallFieldEvent4D
    (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {N : Fin 4 → ℕ} {ε : ℝ} {U : Link4D N → G}
    (hU : U ∈ (klineSmallFieldEvent4D G R (N := N) ε)ᶜ) :
    ∃ p : Plaquette4D N, ε < (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p) := by
  by_contra hno
  apply hU
  intro p
  by_contra hgt
  exact hno ⟨p, lt_of_not_ge hgt⟩

private lemma abstract_smallLarge_split_and_fubini_tail
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set Ω} (hS : MeasurableSet S)
    (W : Ω → ℝ) (K : Ω → Ω' → ℝ)
    (Z_tot Z_sf Z_lf : Ω' → ℝ)
    (hZ_tot : ∀ y : Ω', Z_tot y = ∫ x : Ω, W x * K x y ∂μ)
    (hZ_sf : ∀ y : Ω', Z_sf y = ∫ x in S, W x * K x y ∂μ)
    (hZ_lf : ∀ y : Ω', Z_lf y = ∫ x in Sᶜ, W x * K x y ∂μ)
    (hW_int : Integrable W μ)
    (hWK_int_y : ∀ y : Ω', Integrable (fun x ↦ W x * K x y) μ)
    (hWK_prod : Integrable (fun q : Ω' × Ω ↦ W q.2 * K q.2 q.1) (ν.prod μ))
    (hW_nn : ∀ x, 0 ≤ W x) (hK_nn : ∀ x y, 0 ≤ K x y)
    (hK_markov : ∀ x : Ω, ∫ y : Ω', K x y ∂ν = 1)
    {Z : ℝ} (hZ_pos : 0 < Z)
    {ε θ K_lf : ℝ} (hθ : 0 ≤ θ)
    (g : ι → Ω → ℝ)
    (hex : ∀ x ∈ Sᶜ, ∃ i : ι, ε < g i x)
    (hterm_int : ∀ i : ι,
      Integrable (fun x ↦ Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i x))) μ)
    (hmom : ∀ i : ι, (∫ x : Ω, W x * Real.exp (θ * g i x) ∂μ) / Z ≤ K_lf)
    (y : Ω') :
    Z_tot y = Z_sf y + Z_lf y ∧
    0 ≤ Z_sf y ∧
    0 ≤ Z_lf y ∧
    (∫ y' : Ω', Z_lf y' ∂ν = ∫ x in Sᶜ, W x ∂μ) ∧
    ((∫ y' : Ω', Z_lf y' ∂ν) / Z ≤
      (Fintype.card ι : ℝ) * K_lf * Real.exp (-(θ * ε))) := by
  have hsplit : Z_tot y = Z_sf y + Z_lf y := by
    rw [hZ_tot y, hZ_sf y, hZ_lf y]
    exact (MeasureTheory.integral_add_compl hS (hWK_int_y y)).symm
  have hsf_nn : 0 ≤ Z_sf y := by
    rw [hZ_sf y]
    exact MeasureTheory.setIntegral_nonneg hS fun x _ ↦ mul_nonneg (hW_nn x) (hK_nn x y)
  have hlf_nn : 0 ≤ Z_lf y := by
    rw [hZ_lf y]
    exact MeasureTheory.setIntegral_nonneg hS.compl fun x _ ↦ mul_nonneg (hW_nn x) (hK_nn x y)
  have hlf_avg : (∫ y' : Ω', Z_lf y' ∂ν) = ∫ x in Sᶜ, W x ∂μ := by
    have heq_lf : (fun y' : Ω' ↦ Z_lf y') =
        fun y' ↦ ∫ x : Ω, (Sᶜ).indicator (fun x' ↦ W x' * K x' y') x ∂μ := by
      funext y'
      rw [hZ_lf y', MeasureTheory.integral_indicator hS.compl]
    rw [heq_lf, ← MeasureTheory.integral_indicator hS.compl]
    have hprod_ind : Integrable
        (fun q : Ω' × Ω ↦ (Sᶜ).indicator (fun x' ↦ W x' * K x' q.1) q.2) (ν.prod μ) := by
      have heq : (fun q : Ω' × Ω ↦ (Sᶜ).indicator (fun x' ↦ W x' * K x' q.1) q.2) =
          ((Set.univ : Set Ω') ×ˢ Sᶜ).indicator (fun q : Ω' × Ω ↦ W q.2 * K q.2 q.1) := by
        funext ⟨y', x'⟩
        by_cases hx : x' ∈ Sᶜ
        · have hmem : (y', x') ∈ (Set.univ : Set Ω') ×ˢ Sᶜ := ⟨Set.mem_univ y', hx⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx h.2)]
      rw [heq]
      exact hWK_prod.indicator (MeasurableSet.univ.prod hS.compl)
    rw [MeasureTheory.integral_integral_swap hprod_ind]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Sᶜ
    · have hpt : (fun y' : Ω' ↦ (Sᶜ).indicator (fun x' ↦ W x' * K x' y') x) =
          fun y' ↦ W x * K x y' := by
        funext y'; exact Set.indicator_of_mem hx _
      rw [hpt, integral_const_mul, hK_markov x, mul_one, Set.indicator_of_mem hx]
    · have hpt : (fun y' : Ω' ↦ (Sᶜ).indicator (fun x' ↦ W x' * K x' y') x) = fun _ ↦ 0 := by
        funext y'; exact Set.indicator_of_notMem hx _
      rw [hpt, integral_zero, Set.indicator_of_notMem hx]
  have htail : (∫ y' : Ω', Z_lf y' ∂ν) / Z ≤
      (Fintype.card ι : ℝ) * K_lf * Real.exp (-(θ * ε)) := by
    rw [hlf_avg]
    have hsum_int : Integrable
        (fun x : Ω ↦ ∑ i : ι, Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i x))) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
    have hpt : ∀ x ∈ Sᶜ,
        W x ≤ ∑ i : ι, Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i x)) := by
      intro x hx
      obtain ⟨i₀, hi₀⟩ := hex x hx
      have h1 : 1 ≤ Real.exp (-(θ * ε)) * Real.exp (θ * g i₀ x) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have h2 : W x ≤ Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i₀ x)) := by
        calc W x = 1 * W x := (one_mul _).symm
          _ ≤ (Real.exp (-(θ * ε)) * Real.exp (θ * g i₀ x)) * W x :=
              mul_le_mul_of_nonneg_right h1 (hW_nn x)
          _ = Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i₀ x)) := by ring
      exact h2.trans (Finset.single_le_sum
        (f := fun i : ι ↦ Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i x)))
        (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (hW_nn x) (Real.exp_pos _).le))
        (Finset.mem_univ i₀))
    have hset_le : (∫ x in Sᶜ, W x ∂μ) ≤
        ∫ x : Ω, (∑ i : ι, Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i x))) ∂μ := by
      have h1 := MeasureTheory.setIntegral_mono_on hW_int.integrableOn
        hsum_int.integrableOn hS.compl hpt
      have h2 := setIntegral_le_integral (s := Sᶜ) hsum_int (Filter.Eventually.of_forall fun x ↦
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (hW_nn x) (Real.exp_pos _).le))
      exact h1.trans h2
    calc (∫ x in Sᶜ, W x ∂μ) / Z
        ≤ (∫ x : Ω, (∑ i : ι, Real.exp (-(θ * ε)) * (W x * Real.exp (θ * g i x))) ∂μ) / Z :=
          div_le_div_of_nonneg_right hset_le hZ_pos.le
      _ = ∑ i : ι, Real.exp (-(θ * ε)) * ((∫ x : Ω, W x * Real.exp (θ * g i x) ∂μ) / Z) := by
          rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm_int i), Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, mul_div_assoc]
      _ ≤ ∑ _i : ι, Real.exp (-(θ * ε)) * K_lf :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmom i) (Real.exp_pos _).le
      _ = (Fintype.card ι : ℝ) * K_lf * Real.exp (-(θ * ε)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact ⟨hsplit, hsf_nn, hlf_nn, hlf_avg, htail⟩

/-- **`KLNL2` (`klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D`):**
    Concrete non-perturbative small-field / large-field split and coupling-free Markov/union tail
    bound directly on `linkHaar4D G N × linkHaar4D G M`:
    1. `IsClosed` & `MeasurableSet` of `klineSmallFieldEvent4D G R ε`;
    2. Exact split `Z_eff(V) = Z_eff^{sf}(V) + Z_eff^{lf}(V)` with `0 ≤ Z_eff^{sf}(V)` and
       `0 ≤ Z_eff^{lf}(V)`;
    3. Exact coarse-average identity:
       `∫ V, Z_eff^{lf}(V) ∂(linkHaar4D G M) = ∫ U in Ω_sf(ε)ᶜ, wilsonBoltzmann4D ... U dU`;
    4. From any single-plaquette exponential moment bound
       `∀ p, ymExpect4D ... (exp(θ (d - charPlaq U_p))) ≤ K_lf` (`0 ≤ θ`), proves directly on
       `linkHaar4D G N`:
       `(∫ V, Z_eff^{lf}(V) dV) / wilsonPartition4D ≤ |Plaquette4D N| * K_lf * exp(-(θ * ε))`. -/
theorem klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) {θ K_lf : ℝ} (hθ : 0 ≤ θ)
    (hmom : ∀ p : Plaquette4D N,
      ymExpect4D G (charPlaq G R) β N
        (fun U ↦ Real.exp (θ * ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)))) ≤ K_lf)
    (V : Link4D M → G) :
    IsClosed (klineSmallFieldEvent4D G R (N := N) ε) ∧
    MeasurableSet (klineSmallFieldEvent4D G R (N := N) ε) ∧
    klineBlockedEffBoltzmann4D G (N := N) (charPlaq G R) β a V =
      klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V +
        klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V ∧
    0 ≤ klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V ∧
    0 ≤ klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V ∧
    (∫ V' : Link4D M → G, klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V' ∂(linkHaar4D G M) =
      ∫ U in (klineSmallFieldEvent4D G R (N := N) ε)ᶜ,
        wilsonBoltzmann4D (charPlaq G R) β U ∂(linkHaar4D G N)) ∧
    ((∫ V' : Link4D M → G, klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V' ∂(linkHaar4D G M)) /
        wilsonPartition4D G (charPlaq G R) β N ≤
      (Fintype.card (Plaquette4D N) : ℝ) * K_lf * Real.exp (-(θ * ε))) :=
  ⟨isClosed_klineSmallFieldEvent4D G R (N := N) ε,
    measurableSet_klineSmallFieldEvent4D G R (N := N) ε,
    abstract_smallLarge_split_and_fubini_tail (linkHaar4D G N) (linkHaar4D G M)
      (measurableSet_klineSmallFieldEvent4D G R (N := N) ε)
      (wilsonBoltzmann4D (N := N) (charPlaq G R) β)
      (klineGlobalBlockKer4D G (N := N) (M := M) (charPlaq G R) a)
      (klineBlockedEffBoltzmann4D G (N := N) (M := M) (charPlaq G R) β a)
      (klineSmallFieldEffBoltzmann4D G R (N := N) (M := M) β a ε)
      (klineLargeFieldEffBoltzmann4D G R (N := N) (M := M) β a ε)
      (klineBlockedEffBoltzmann4D_def G (N := N) (M := M) (charPlaq G R) β a)
      (klineSmallFieldEffBoltzmann4D_def G R (N := N) (M := M) β a ε)
      (klineLargeFieldEffBoltzmann4D_def G R (N := N) (M := M) β a ε)
      (integrable_continuous_linkHaar4D G
        (continuous_wilsonBoltzmann4D G (N := N) (continuous_charPlaq G R) β))
      (fun V' ↦ integrable_klineBlockedIntegrand4D G (continuous_charPlaq G R) β a V')
      (integrable_klineBlockedIntegrand4D_prod G (continuous_charPlaq G R) β a)
      (fun U' ↦ (wilsonBoltzmann4D_pos (N := N) (charPlaq G R) β U').le)
      (fun U' V' ↦ (klineGlobalBlockKer4D_pos G (continuous_charPlaq G R) a U' V').le)
      (fun U' ↦ klineGlobalBlockKer4D_markov_aux G (continuous_charPlaq G R)
        (charPlaq_inv G R) a U')
      (wilsonPartition4D_pos G (continuous_charPlaq G R) β N) hθ
      (fun p U ↦ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))
      (fun _U hU ↦ exists_plaq_gt_of_not_klineSmallFieldEvent4D G R hU)
      (fun p ↦ integrable_klinePlaqExpTerm4D G R β ε θ p)
      (fun p ↦ (ymExpect4D_def G (charPlaq G R) β N _).symm.trans_le (hmom p)) V⟩

/-! ## Section 3 (`KLNL3`): Exact Nonlinear Saddle Log-Ratio Effective-Action Sandwich -/

private lemma abstract_saddle_logRatio_sandwich
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set Ω} (hS : MeasurableSet S)
    (F W_g : Ω → ℝ)
    (Z_tot Z_sf Z_lf Z_g : ℝ)
    (hZ_tot : Z_tot = ∫ x, F x ∂μ)
    (hZ_sf : Z_sf = ∫ x in S, F x ∂μ)
    (hZ_lf : Z_lf = ∫ x in Sᶜ, F x ∂μ)
    (hZ_g : Z_g = ∫ x in S, W_g x ∂μ)
    (hF_int : Integrable F μ) (hW_int : Integrable W_g μ)
    (hF_nn : ∀ x, 0 ≤ F x)
    (hF_pos_S : ∀ x ∈ S, 0 < F x)
    (hW_pos_S : ∀ x ∈ S, 0 < W_g x)
    (hZg_pos : 0 < Z_g)
    {η_sf : ℝ}
    (hrem : ∀ x ∈ S, |Real.log (F x / W_g x)| ≤ η_sf) :
    0 < Z_sf ∧
    |Real.log (Z_sf / Z_g)| ≤ η_sf ∧
    Real.log Z_g - η_sf ≤ Real.log Z_tot ∧
    Real.log Z_tot ≤ Real.log Z_g + η_sf + Z_lf / Z_sf := by
  subst hZ_tot hZ_sf hZ_lf hZ_g
  have hpt : ∀ x ∈ S,
      Real.exp (-η_sf) * W_g x ≤ F x ∧ F x ≤ Real.exp η_sf * W_g x := by
    intro x hx
    have hw : 0 < W_g x := hW_pos_S x hx
    have hrat : 0 < F x / W_g x := div_pos (hF_pos_S x hx) hw
    have hle := abs_le.mp (hrem x hx)
    have h1 := Real.exp_le_exp.mpr hle.1
    have h2 := Real.exp_le_exp.mpr hle.2
    rw [Real.exp_log hrat] at h1 h2
    exact ⟨(le_div_iff₀ hw).mp h1, (div_le_iff₀ hw).mp h2⟩
  have hsf_lb : Real.exp (-η_sf) * (∫ x in S, W_g x ∂μ) ≤ ∫ x in S, F x ∂μ := by
    have h1 := MeasureTheory.setIntegral_mono_on (hW_int.const_mul (Real.exp (-η_sf))).integrableOn
      hF_int.integrableOn hS (fun x hx ↦ (hpt x hx).1)
    rwa [MeasureTheory.integral_const_mul] at h1
  have hsf_ub : (∫ x in S, F x ∂μ) ≤ Real.exp η_sf * (∫ x in S, W_g x ∂μ) := by
    have h1 := MeasureTheory.setIntegral_mono_on hF_int.integrableOn
      (hW_int.const_mul (Real.exp η_sf)).integrableOn hS (fun x hx ↦ (hpt x hx).2)
    rwa [MeasureTheory.integral_const_mul] at h1
  have hsf_pos : 0 < ∫ x in S, F x ∂μ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZg_pos) hsf_lb
  have hlog_ratio : |Real.log ((∫ x in S, F x ∂μ) / (∫ x in S, W_g x ∂μ))| ≤ η_sf := by
    rw [abs_le]
    have h1 : Real.exp (-η_sf) ≤ (∫ x in S, F x ∂μ) / (∫ x in S, W_g x ∂μ) :=
      (le_div_iff₀ hZg_pos).mpr hsf_lb
    have h2 : (∫ x in S, F x ∂μ) / (∫ x in S, W_g x ∂μ) ≤ Real.exp η_sf :=
      (div_le_iff₀ hZg_pos).mpr hsf_ub
    constructor
    · have hl := Real.log_le_log (Real.exp_pos (-η_sf)) h1
      rwa [Real.log_exp] at hl
    · have hu := Real.log_le_log (div_pos hsf_pos hZg_pos) h2
      rwa [Real.log_exp] at hu
  have hsplit : (∫ x, F x ∂μ) = (∫ x in S, F x ∂μ) + (∫ x in Sᶜ, F x ∂μ) :=
    (MeasureTheory.integral_add_compl hS hF_int).symm
  have hlf_nn : 0 ≤ ∫ x in Sᶜ, F x ∂μ :=
    MeasureTheory.setIntegral_nonneg hS.compl fun x _ ↦ hF_nn x
  have hlog_sub : |Real.log (∫ x in S, F x ∂μ) - Real.log (∫ x in S, W_g x ∂μ)| ≤ η_sf := by
    rw [← Real.log_div hsf_pos.ne' hZg_pos.ne']
    exact hlog_ratio
  have hlog_bounds := abs_le.mp hlog_sub
  have htot_lb : Real.log (∫ x in S, W_g x ∂μ) - η_sf ≤ Real.log (∫ x, F x ∂μ) := by
    have hle : (∫ x in S, F x ∂μ) ≤ ∫ x, F x ∂μ := by linarith
    have hlog_le := Real.log_le_log hsf_pos hle
    linarith [hlog_bounds.1]
  have htot_ub : Real.log (∫ x, F x ∂μ) ≤
      Real.log (∫ x in S, W_g x ∂μ) + η_sf + (∫ x in Sᶜ, F x ∂μ) / (∫ x in S, F x ∂μ) := by
    have hfac : (∫ x, F x ∂μ) =
        (∫ x in S, F x ∂μ) * (1 + (∫ x in Sᶜ, F x ∂μ) / (∫ x in S, F x ∂μ)) := by
      rw [hsplit]
      field_simp [hsf_pos.ne']
    have h1_pos : 0 < 1 + (∫ x in Sᶜ, F x ∂μ) / (∫ x in S, F x ∂μ) := by
      have : 0 ≤ (∫ x in Sᶜ, F x ∂μ) / (∫ x in S, F x ∂μ) := div_nonneg hlf_nn hsf_pos.le
      linarith
    rw [hfac, Real.log_mul hsf_pos.ne' h1_pos.ne']
    have hlog1 := Real.log_le_sub_one_of_pos h1_pos
    linarith [hlog_bounds.2]
  exact ⟨hsf_pos, hlog_ratio, htot_lb, htot_ub⟩

/-- **`KLNL3` (`klineNonlinearSaddleLogRatio_sandwich_linkHaar4D`):**
    **Exact Non-Perturbative Nonlinear 1-Step Effective-Action Sandwich Directly on
    `linkHaar4D G N` (Zero Free Remainder Fields):**
    For ANY coarse configuration `V : Link4D M → G` and positive continuous small-field reference
    density `W_gauss : (Link4D N → G) → ℝ` (`Z_gauss^{sf} := ∫ U in Ω_sf(ε), W_gauss U dU > 0`),
    whenever the exact nonlinear remainder on `Ω_sf(ε)` satisfies
    `|Real.log (wilsonBoltzmann4D ... U * klineGlobalBlockKer4D ... U V / W_gauss U)| ≤ η_sf`:
    1. `0 < Z_eff^{sf}(V)` and `|Real.log (Z_eff^{sf}(V) / Z_gauss^{sf})| ≤ η_sf`;
    2. Exact two-sided non-perturbative effective-action sandwich:
       `Real.log Z_gauss^{sf} - η_sf ≤ Real.log (klineBlockedEffBoltzmann4D ... V) ≤
         Real.log Z_gauss^{sf} + η_sf + Z_eff^{lf}(V) / Z_eff^{sf}(V)`. -/
theorem klineNonlinearSaddleLogRatio_sandwich_linkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (β a ε : ℝ) (V : Link4D M → G)
    (W_gauss : (Link4D N → G) → ℝ) (hW_cont : Continuous W_gauss)
    (hW_pos : ∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε, 0 < W_gauss U)
    (hZg_pos : 0 < ∫ U in klineSmallFieldEvent4D G R (N := N) ε, W_gauss U ∂(linkHaar4D G N))
    {η_sf : ℝ}
    (hrem : ∀ U ∈ klineSmallFieldEvent4D G R (N := N) ε,
      |Real.log ((wilsonBoltzmann4D (charPlaq G R) β U *
        klineGlobalBlockKer4D G (charPlaq G R) a U V) / W_gauss U)| ≤ η_sf) :
    let Z_g := ∫ U in klineSmallFieldEvent4D G R (N := N) ε, W_gauss U ∂(linkHaar4D G N)
    0 < klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V ∧
    |Real.log (klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V / Z_g)| ≤ η_sf ∧
    Real.log Z_g - η_sf ≤
      Real.log (klineBlockedEffBoltzmann4D G (N := N) (charPlaq G R) β a V) ∧
    Real.log (klineBlockedEffBoltzmann4D G (N := N) (charPlaq G R) β a V) ≤
      Real.log Z_g + η_sf +
        klineLargeFieldEffBoltzmann4D G R (N := N) β a ε V /
          klineSmallFieldEffBoltzmann4D G R (N := N) β a ε V :=
  abstract_saddle_logRatio_sandwich (linkHaar4D G N)
    (measurableSet_klineSmallFieldEvent4D G R (N := N) ε)
    (fun U ↦ wilsonBoltzmann4D (charPlaq G R) β U * klineGlobalBlockKer4D G (charPlaq G R) a U V)
    W_gauss
    (klineBlockedEffBoltzmann4D G (N := N) (M := M) (charPlaq G R) β a V)
    (klineSmallFieldEffBoltzmann4D G R (N := N) (M := M) β a ε V)
    (klineLargeFieldEffBoltzmann4D G R (N := N) (M := M) β a ε V)
    (∫ U in klineSmallFieldEvent4D G R (N := N) ε, W_gauss U ∂(linkHaar4D G N))
    (klineBlockedEffBoltzmann4D_def G (N := N) (M := M) (charPlaq G R) β a V)
    (klineSmallFieldEffBoltzmann4D_def G R (N := N) (M := M) β a ε V)
    (klineLargeFieldEffBoltzmann4D_def G R (N := N) (M := M) β a ε V)
    rfl
    (integrable_klineBlockedIntegrand4D G (continuous_charPlaq G R) β a V)
    (integrable_continuous_linkHaar4D G hW_cont)
    (fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos (N := N) (charPlaq G R) β U).le
      (klineGlobalBlockKer4D_pos G (continuous_charPlaq G R) a U V).le)
    (fun U _ ↦ mul_pos (wilsonBoltzmann4D_pos (N := N) (charPlaq G R) β U)
      (klineGlobalBlockKer4D_pos G (continuous_charPlaq G R) a U V))
    hW_pos hZg_pos hrem

/-! ## Section 4 (`KLNL4`): Simultaneous `4D SU(2)` / `#P1 4D SU(3)` / `4D U(1)` Weld -/

private def klnlCircleFundRep : ContUnitaryRep Circle 1 where
  ρ u := Matrix.of fun _ _ ↦ (u : ℂ)
  ρ_one := by ext i j; fin_cases i; fin_cases j; simp
  ρ_mul g h := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  ρ_unitary g := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖(g : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp g.2
    rw [hnorm]
    norm_num
  ρ_cont _ _ := continuous_subtype_val

/-- **`KLNL4` (`klnl_su2_su3_u1_nonlinear_l3_kline_linkHaar_weld_4D`):**
    Simultaneous concrete `linkHaar4D G N × linkHaar4D G M` (`N μ = 3 * M μ`) weld of
    `KLNL1`–`KLNL3` across ALL THREE compact gauge groups:
    1. **`4D SU(2)`** (`SUNGroup 2`, `sunFundRep 2`),
    2. **`#P1 4D SU(3)`** (`SUNGroup 3`, `sunFundRep 3`),
    3. **`4D U(1)`** (`Circle`, `klnlCircleFundRep`, `charPlaq = fun u ↦ (u : ℂ).re`),
    delivering exact partition conservation, exact global coarse gauge invariance, and concrete
    `Ω_sf(ε)` small/large-field tail bounds directly on `linkHaar4D G N`. -/
theorem klnl_su2_su3_u1_nonlinear_l3_kline_linkHaar_weld_4D
    {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)]
    (hNM : ∀ μ, N μ = 3 * M μ)
    (β a ε : ℝ) {θ K2 K3 K1 : ℝ} (hθ : 0 ≤ θ)
    (g2 : Site4D M → SUNGroup 2) (U2 : Link4D N → SUNGroup 2) (V2 : Link4D M → SUNGroup 2)
    (hm2 : ∀ p : Plaquette4D N, ymExpect4D (SUNGroup 2)
      (charPlaq (SUNGroup 2) (sunFundRep 2)) β N
      (fun U ↦ Real.exp (θ * ((2 : ℝ) -
        charPlaq (SUNGroup 2) (sunFundRep 2) (plaquetteHolonomy4D U p)))) ≤ K2)
    (g3 : Site4D M → SUNGroup 3) (U3 : Link4D N → SUNGroup 3) (V3 : Link4D M → SUNGroup 3)
    (hm3 : ∀ p : Plaquette4D N, ymExpect4D (SUNGroup 3)
      (charPlaq (SUNGroup 3) (sunFundRep 3)) β N
      (fun U ↦ Real.exp (θ * ((3 : ℝ) -
        charPlaq (SUNGroup 3) (sunFundRep 3) (plaquetteHolonomy4D U p)))) ≤ K3)
    (g1 : Site4D M → Circle) (U1 : Link4D N → Circle) (V1 : Link4D M → Circle)
    (hm1 : ∀ p : Plaquette4D N, ymExpect4D Circle
      (fun u : Circle ↦ (u : ℂ).re) β N
      (fun U ↦ Real.exp (θ * ((1 : ℝ) - ((plaquetteHolonomy4D U p : Circle) : ℂ).re))) ≤ K1) :
    ((∫ V' : Link4D M → SUNGroup 2,
        klineBlockedEffBoltzmann4D (SUNGroup 2) (N := N)
          (charPlaq (SUNGroup 2) (sunFundRep 2)) β a V'
          ∂(linkHaar4D (SUNGroup 2) M) =
        wilsonPartition4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β N) ∧
      klineBlockedEffBoltzmann4D (SUNGroup 2) (N := N)
        (charPlaq (SUNGroup 2) (sunFundRep 2)) β a (gaugeTransform4D g2 V2) =
      klineBlockedEffBoltzmann4D (SUNGroup 2) (N := N)
        (charPlaq (SUNGroup 2) (sunFundRep 2)) β a V2 ∧
      (∫ V' : Link4D M → SUNGroup 2,
        klineLargeFieldEffBoltzmann4D (SUNGroup 2) (sunFundRep 2) (N := N) β a ε V'
          ∂(linkHaar4D (SUNGroup 2) M)) /
        wilsonPartition4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β N ≤
        (Fintype.card (Plaquette4D N) : ℝ) * K2 * Real.exp (-(θ * ε))) ∧
    ((∫ V' : Link4D M → SUNGroup 3,
        klineBlockedEffBoltzmann4D (SUNGroup 3) (N := N)
          (charPlaq (SUNGroup 3) (sunFundRep 3)) β a V'
          ∂(linkHaar4D (SUNGroup 3) M) =
        wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N) ∧
      klineBlockedEffBoltzmann4D (SUNGroup 3) (N := N)
        (charPlaq (SUNGroup 3) (sunFundRep 3)) β a (gaugeTransform4D g3 V3) =
      klineBlockedEffBoltzmann4D (SUNGroup 3) (N := N)
        (charPlaq (SUNGroup 3) (sunFundRep 3)) β a V3 ∧
      (∫ V' : Link4D M → SUNGroup 3,
        klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3) (N := N) β a ε V'
          ∂(linkHaar4D (SUNGroup 3) M)) /
        wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β N ≤
        (Fintype.card (Plaquette4D N) : ℝ) * K3 * Real.exp (-(θ * ε))) ∧
    ((∫ V' : Link4D M → Circle,
        klineBlockedEffBoltzmann4D Circle (N := N) (fun u : Circle ↦ (u : ℂ).re) β a V'
          ∂(linkHaar4D Circle M) =
        wilsonPartition4D Circle (fun u : Circle ↦ (u : ℂ).re) β N) ∧
      klineBlockedEffBoltzmann4D Circle (N := N) (fun u : Circle ↦ (u : ℂ).re) β a
        (gaugeTransform4D g1 V1) =
      klineBlockedEffBoltzmann4D Circle (N := N) (fun u : Circle ↦ (u : ℂ).re) β a V1 ∧
      (∫ U in { U : Link4D N → Circle |
          ∀ p : Plaquette4D N, (1 : ℝ) - ((plaquetteHolonomy4D U p : Circle) : ℂ).re ≤ ε }ᶜ,
        wilsonBoltzmann4D (fun u : Circle ↦ (u : ℂ).re) β U ∂(linkHaar4D Circle N)) /
        wilsonPartition4D Circle (fun u : Circle ↦ (u : ℂ).re) β N ≤
        (Fintype.card (Plaquette4D N) : ℝ) * K1 * Real.exp (-(θ * ε))) := by
  have hu1_char : charPlaq Circle klnlCircleFundRep = fun u : Circle ↦ (u : ℂ).re := by
    funext u
    simp [charPlaq, ContUnitaryRep.char, Matrix.trace, klnlCircleFundRep]
  have h1_2 := klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D (SUNGroup 2) hNM
    (continuous_charPlaq (SUNGroup 2) (sunFundRep 2))
    (charPlaq_conj (SUNGroup 2) (sunFundRep 2))
    (charPlaq_inv (SUNGroup 2) (sunFundRep 2)) β a g2 U2 V2
  have hm2' : ∀ p : Plaquette4D N, ymExpect4D (SUNGroup 2)
      (charPlaq (SUNGroup 2) (sunFundRep 2)) β N
      (fun U ↦ Real.exp (θ * (((2 : ℕ) : ℝ) -
        charPlaq (SUNGroup 2) (sunFundRep 2) (plaquetteHolonomy4D U p)))) ≤ K2 := fun p ↦ by
    simp only [Nat.cast_ofNat]
    exact hm2 p
  have h2_2 := klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D (SUNGroup 2)
    (sunFundRep 2) β a ε hθ hm2' V2
  have h1_3 := klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D (SUNGroup 3) hNM
    (continuous_charPlaq (SUNGroup 3) (sunFundRep 3))
    (charPlaq_conj (SUNGroup 3) (sunFundRep 3))
    (charPlaq_inv (SUNGroup 3) (sunFundRep 3)) β a g3 U3 V3
  have hm3' : ∀ p : Plaquette4D N, ymExpect4D (SUNGroup 3)
      (charPlaq (SUNGroup 3) (sunFundRep 3)) β N
      (fun U ↦ Real.exp (θ * (((3 : ℕ) : ℝ) -
        charPlaq (SUNGroup 3) (sunFundRep 3) (plaquetteHolonomy4D U p)))) ≤ K3 := fun p ↦ by
    simp only [Nat.cast_ofNat]
    exact hm3 p
  have h2_3 := klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D (SUNGroup 3)
    (sunFundRep 3) β a ε hθ hm3' V3
  have h1_1 := klineGlobal_markov_partition_and_coarseGaugeInv_linkHaar4D Circle hNM
    (continuous_charPlaq Circle klnlCircleFundRep)
    (charPlaq_conj Circle klnlCircleFundRep)
    (charPlaq_inv Circle klnlCircleFundRep) β a g1 U1 V1
  have hm1' : ∀ p : Plaquette4D N, ymExpect4D Circle
      (charPlaq Circle klnlCircleFundRep) β N
      (fun U ↦ Real.exp (θ * (((1 : ℕ) : ℝ) -
        charPlaq Circle klnlCircleFundRep (plaquetteHolonomy4D U p)))) ≤ K1 := by
    intro p
    simp only [hu1_char, Nat.cast_one]
    exact hm1 p
  have h2_1 := klineSmallLargeSplit_and_couplingFree_tailBound_linkHaar4D Circle
    klnlCircleFundRep β a ε hθ hm1' V1
  have htail1 := h2_1.2.2.2.2.2.2
  rw [h2_1.2.2.2.2.2.1] at htail1
  have hev1 : klineSmallFieldEvent4D Circle klnlCircleFundRep (N := N) ε =
      { U : Link4D N → Circle |
        ∀ p : Plaquette4D N, (1 : ℝ) - ((plaquetteHolonomy4D U p : Circle) : ℂ).re ≤ ε } := by
    ext U
    simp [klineSmallFieldEvent4D, hu1_char]
  rw [hev1, hu1_char] at htail1
  rw [hu1_char] at h1_1
  exact ⟨⟨h1_2.2.2.2.2.1, h1_2.2.2.2.2.2, h2_2.2.2.2.2.2.2⟩,
    ⟨h1_3.2.2.2.2.1, h1_3.2.2.2.2.2, h2_3.2.2.2.2.2.2⟩,
    ⟨h1_1.2.2.2.2.1, h1_1.2.2.2.2.2, htail1⟩⟩

end

end Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
