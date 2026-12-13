/-
  Aperanton/PolymerSoftBlockAndCovariantWalsh4D.lean -- ΠΟΛΥΜΕΡΗΣ (`PolySoftBlockWalsh`):
    Tilted-Gibbs Polymer Soft-Block Interpolation on `ymExpect4D` & `swapDefect4D`,
    Exact 4D Coarse Translation Covariance of `pathBlockConf` & `decoration`,
    Upgraded `2^4` Covariant Block-Averaging Walsh–Bloch Coercivity Floor `λ_min^cov = 2`,
    `killingRatio (E_8) = 1` & Positivity of the Adjoint Casimir `(1/12) adjointCasimirSq` vs `U(1) = 0`,
    and `171,366`-Plaquette `13^4` Collar Sharp `8 d_𝔤` Union Bound + Zero-Cut `BDD2` UV Budget.

  Serves:
    `DOCS/III-BALABAN-POLYMER-SOFTBLOCK-AND-COVARIANT-WALSH-4D-PREREGISTRATION.md`
    (staked strictly before code at commit `85c84ba326`, rows `PB1`–`PB5`).

  Relation to `YM Record §5.1` and `Slope §§126–129`:
    1. `PB1`–`PB2` replace the global pointwise/mean decoration sandwich (`HB3` / `SB5`) with the
       exact `[0, 1]`-interpolated tilted-Gibbs cumulant integral on `ymExpect4D` and `swapDefect4D`,
       proving strict positivity of `coarseBoltzmann4D` and `decoration` for `softBlockKer`, exact
       4D coarse site-translation invariance of `pathBlockConf`, `coarseBoltzmann4D`, `decoration`,
       and `polymerRem` on `Nf = fun μ ↦ 2 * Nc μ`, and exact bulk cancellation
       (`2 * 8 L_c^4 - 16 L_c^4 = 0`) of every translation-invariant local coarse potential
       (resolving the `osc ~ L_c^4` obstruction of `Slope §126` item 1);
    2. `PB3` upgrades `ClaimZFullZoneSecular`'s 2-link axial `2^4` fluctuation floor (`6 - 2√7 < 1`)
       to the exact covariant `2^4` block-averaging Brillouin-zone floor `λ_min^cov = 2` across all
       `q ∈ [-π, π]^4` (`2 * walshNormSq 4 B ≤ walshCurlEnergy 4 q B`, sharp `= 2` at `q = ![0, π, 0, 0]`);
    3. `PB4`–`PB5` break `U(1)` group-blindness by proving `killingRatio e8IsCompactConnectedSimpleLieGroup = 1`
       alongside `SU(2) ↦ 4` and `SU(3) ↦ 6`, proving strict positivity of the adjoint Casimir
       `(1/12) * killingRatio L * frobNorm X ^ 2 > 0` (a statement about the Lie algebra: no Haar
       measure, chart or Jacobian is in it) and `afOneLoopStep13 G L > 0`
       across every `IsCompactConnectedSimpleLieGroup G` (versus `0` on commutative `U(1)`), proving
       the `171,366`-plaquette `13^4` collar sharp `8 * simpleLieDim L` union bound on `wilsonProb4D`
       and `ymExpect4D` across every even-side box, and proving three scalar facts (`PB5b`): a `1/169`
       recursion bound on an arbitrary real sequence, `BDD2` at `θ₁ = θ₂ = 0` on abstract sequences,
       and one numeric inequality below `3 / 1600` (no Symanzik coupling is an object of the library).

  Honest Scope & Strict Clay Spec §105 / Law 51 Candor:
    Every theorem is unconditional (`0` cold-box, mass-gap, or continuum-limit hypotheses before `:`;
    `0` conditional open-wall wrapper structures). Neither `(UNB)` nor the four-dimensional continuum
    Yang–Mills mass gap is claimed proved here.
    Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.CovariantSoftBlockStep4D
import Aperanton.ClaimZFullZoneSecular
import Aperanton.SimpleLieSharpRateAndE8Group4D
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.CubeFieldStaticResponse4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.PolymerSoftBlockAndCovariantWalsh4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.E8JacobiAndCompactKilling4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.VerticalCurvatureConstruct
open Aperanton.BalabanDefectDescent4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.MonopoleFreeOpenCylinder4D

noncomputable section

/-! ## Section 1 (`PB1`): Positivity of `coarseEffAction` / `polymerRem` & Exact 4D Coarse Translation Covariance -/

section SoftBlockPositivityAndCovariance

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma integral_pos_of_cont_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ U, 0 < f U) :
    0 < ∫ U : Link4D N → G, f U ∂(linkHaar4D G N) := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hpos_min : 0 < f u₀ := hf_pos u₀
  have hle : ∀ U : Link4D N → G, f u₀ ≤ f U := fun U ↦ hu₀ (Set.mem_univ U)
  have hint : Integrable f (linkHaar4D G N) := integrable_continuous_linkHaar4D G hf_cont
  have hint_le := integral_mono (integrable_const _) hint hle
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le hpos_min hint_le

/-- **PB1a (`coarseBoltzmann4D_softBlockKer_pos`):**
    For every continuous `s : G → ℝ` and block map `B`, `coarseBoltzmann4D G (softBlockKer G s a B) s β V > 0`
    at every coarse configuration `V` (zero regular-set truncation required). -/
theorem coarseBoltzmann4D_softBlockKer_pos
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {B : (Link4D Nf → G) → (Link4D Nc → G)} (hB : Continuous B)
    (V : Link4D Nc → G) :
    0 < coarseBoltzmann4D G (softBlockKer G s a B) s β V := by
  unfold coarseBoltzmann4D
  have hK_pos : ∀ U : Link4D Nf → G, 0 < softBlockKer G s a B U V := fun U ↦
    Finset.prod_pos fun ℓ _ ↦ softLinkKer_pos G hs a (V ℓ) (B U ℓ)
  have hprod_pos : ∀ U : Link4D Nf → G,
      0 < softBlockKer G s a B U V * wilsonBoltzmann4D s β U := fun U ↦
    mul_pos (hK_pos U) (Real.exp_pos _)
  have hK_contV : Continuous fun U : Link4D Nf → G ↦ softBlockKer G s a B U V :=
    (continuous_softBlockKer G hs a hB).comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous fun U : Link4D Nf → G ↦
      softBlockKer G s a B U V * wilsonBoltzmann4D s β U :=
    hK_contV.mul (continuous_wilsonBoltzmann4D G hs β)
  exact integral_pos_of_cont_pos G hcont hprod_pos

/-- Continuity of `V ↦ coarseBoltzmann4D G K s β V` for any jointly continuous kernel `K`. -/
theorem continuous_coarseBoltzmann4D
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K))
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous fun V : Link4D Nc → G ↦ coarseBoltzmann4D G K s β V := by
  unfold coarseBoltzmann4D
  let F : (Link4D Nc → G) → (Link4D Nf → G) → ℝ :=
    fun V U ↦ K U V * wilsonBoltzmann4D s β U
  have hF_uncurry : Continuous (Function.uncurry F) := by
    have hswap : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ (p.2, p.1) :=
      continuous_snd.prodMk continuous_fst
    exact (hK.comp hswap).mul ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set ((Link4D Nc → G) × (Link4D Nf → G)))).exists_bound_of_continuousOn
    hF_uncurry.continuousOn
  exact continuous_of_dominated
    (fun V ↦ (hF_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun V ↦ Filter.Eventually.of_forall fun U ↦ hM (V, U) (Set.mem_univ _))
    (integrable_const M)
    (Filter.Eventually.of_forall fun U ↦
      hF_uncurry.comp (continuous_id.prodMk continuous_const))

/-- **PB1b (`decoration_softBlockKer_pos`):**
    `decoration G (softBlockKer G s a B) s β b V > 0` and is continuous in `V` everywhere on `Link4D Nc → G`. -/
theorem decoration_softBlockKer_pos
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ)
    {B : (Link4D Nf → G) → (Link4D Nc → G)} (hB : Continuous B) :
    (∀ V : Link4D Nc → G, 0 < decoration G (softBlockKer G s a B) s β b V) ∧
      Continuous (decoration G (softBlockKer G s a B) s β b) := by
  refine ⟨fun V ↦ div_pos (coarseBoltzmann4D_softBlockKer_pos G hs a β hB V) (Real.exp_pos _), ?_⟩
  unfold decoration
  exact (continuous_coarseBoltzmann4D G (continuous_softBlockKer G hs a hB) hs β).div
    (continuous_wilsonBoltzmann4D G hs b) (fun _ ↦ (Real.exp_pos _).ne')

/-- Exact Wilsonian coarse effective action `Real.log (coarseBoltzmann4D G K s β V)`. -/
def coarseEffAction {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (s : G → ℝ) (β : ℝ)
    (V : Link4D Nc → G) : ℝ :=
  Real.log (coarseBoltzmann4D G K s β V)

/-- Exact Wilsonian polymer remainder `Real.log (decoration G K s β b V)`. -/
def polymerRem {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (s : G → ℝ) (β b : ℝ)
    (V : Link4D Nc → G) : ℝ :=
  Real.log (decoration G K s β b V)

/-- `Real.exp (polymerRem G (softBlockKer G s a B) s β b V) = decoration ... V` and
    `polymerRem = coarseEffAction - wilsonAction4D s b V` identically everywhere on `Link4D Nc → G`. -/
theorem exp_polymerRem_softBlockKer
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ)
    {B : (Link4D Nf → G) → (Link4D Nc → G)} (hB : Continuous B) :
    Continuous (polymerRem G (softBlockKer G s a B) s β b) ∧
      (∀ V : Link4D Nc → G,
        Real.exp (polymerRem G (softBlockKer G s a B) s β b V) =
          decoration G (softBlockKer G s a B) s β b V ∧
        polymerRem G (softBlockKer G s a B) s β b V =
          coarseEffAction G (softBlockKer G s a B) s β V - wilsonAction4D s b V) := by
  obtain ⟨hpos, hcont⟩ := decoration_softBlockKer_pos G hs a β b hB
  refine ⟨Continuous.log hcont (fun V ↦ (hpos V).ne'), fun V ↦ ⟨Real.exp_log (hpos V), ?_⟩⟩
  unfold polymerRem coarseEffAction decoration wilsonBoltzmann4D
  have hcb := coarseBoltzmann4D_softBlockKer_pos G hs a β hB V
  rw [Real.log_div hcb.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **PB1c (`dblSite4D_add_even`):**
    When every fine side doubles the coarse side (`∀ μ, Nf μ = 2 * Nc μ`), `dblSite4D` is an exact
    group homomorphism `dblSite4D (x + y) = dblSite4D x + dblSite4D y` on `Site4D Nc` with zero
    periodic wraparound defect (`2 * ((a + b) % n) ≡ 2 * a + 2 * b (mod 2 n)`). -/
theorem dblSite4D_add_even {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x y : Site4D Nc) :
    dblSite4D (Nf := Nf) (x + y) = dblSite4D (Nf := Nf) x + dblSite4D (Nf := Nf) y := by
  funext μ
  unfold dblSite4D
  change ((2 * (x μ + y μ).val : ℕ) : ZMod (Nf μ)) =
    ((2 * (x μ).val : ℕ) : ZMod (Nf μ)) + ((2 * (y μ).val : ℕ) : ZMod (Nf μ))
  rw [ZMod.val_add]
  set s := (x μ).val + (y μ).val
  have hdiv : s % Nc μ + Nc μ * (s / Nc μ) = s := Nat.mod_add_div s (Nc μ)
  have hmul : 2 * (s % Nc μ) + Nf μ * (s / Nc μ) = 2 * (x μ).val + 2 * (y μ).val := by
    rw [hNf μ]
    have h2 : 2 * (s % Nc μ) + 2 * Nc μ * (s / Nc μ) = 2 * (s % Nc μ + Nc μ * (s / Nc μ)) := by ring
    rw [h2, hdiv]
    ring
  have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf μ))) hmul
  push_cast at hcast ⊢
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast

/-- **PB1d (`pathBlockConf_shift_covariant`):**
    On `Nf = fun μ ↦ 2 * Nc μ`, shifting fine links by `dblSite4D v` shifts `pathBlockConf G` by `v`. -/
theorem pathBlockConf_shift_covariant {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) (U : Link4D Nf → G) :
    pathBlockConf G (Nc := Nc) (shiftConfig (dblSite4D (Nf := Nf) v) U) =
      shiftConfig v (pathBlockConf G (Nf := Nf) (Nc := Nc) U) := by
  funext ⟨z, μ⟩
  set x : Site4D Nc := z - v
  have hzv : z = x + v := (sub_add_cancel z v).symm
  rw [hzv, shiftConfig_apply]
  unfold pathBlockConf
  dsimp only
  rw [dblSite4D_add_even hNf x v]
  have hsh : shiftSite4D (dblSite4D (Nf := Nf) x + dblSite4D (Nf := Nf) v) μ =
      shiftSite4D (dblSite4D (Nf := Nf) x) μ + dblSite4D (Nf := Nf) v := by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [shiftSite4D, add_right_comm]
    · simp [shiftSite4D, h]
  rw [hsh, shiftConfig_apply, shiftConfig_apply]

/-- **PB1e (`coarseBoltzmann4D_pathBlock_shift_inv` & `decoration_pathBlock_shift_inv`):**
    On `Nf = fun μ ↦ 2 * Nc μ`, `coarseBoltzmann4D`, `decoration`, and `polymerRem` for
    `softBlockKer G s a (pathBlockConf G)` are invariant under every 4D coarse site shift `v : Site4D Nc`. -/
theorem coarseBoltzmann4D_and_decoration_pathBlock_shift_inv
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a β b : ℝ) (v : Site4D Nc) (V : Link4D Nc → G) :
    coarseBoltzmann4D G (softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β (shiftConfig v V) =
      coarseBoltzmann4D G (softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β V ∧
    decoration G (softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β b (shiftConfig v V) =
      decoration G (softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β b V ∧
    polymerRem G (softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β b (shiftConfig v V) =
      polymerRem G (softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc))) s β b V := by
  let B0 := pathBlockConf G (Nf := Nf) (Nc := Nc)
  have hker : ∀ U : Link4D Nf → G,
      softBlockKer G s a B0 (shiftConfig (dblSite4D (Nf := Nf) v) U) (shiftConfig v V) =
        softBlockKer G s a B0 U V := by
    intro U
    unfold softBlockKer B0
    rw [pathBlockConf_shift_covariant G hNf v U,
      ← Equiv.prod_comp (Aperanton.Peristrophe.linkShiftEquiv v)
        (fun ℓ : Link4D Nc ↦ softLinkKer G s a (shiftConfig v V ℓ)
          (shiftConfig v (pathBlockConf G (Nf := Nf) (Nc := Nc) U) ℓ))]
    refine Finset.prod_congr rfl fun ⟨x, μ⟩ _ ↦ ?_
    change softLinkKer G s a (shiftConfig v V (x + v, μ))
      (shiftConfig v (pathBlockConf G (Nf := Nf) (Nc := Nc) U) (x + v, μ)) = _
    rw [shiftConfig_apply, shiftConfig_apply]
  have hcb : coarseBoltzmann4D G (softBlockKer G s a B0) s β (shiftConfig v V) =
      coarseBoltzmann4D G (softBlockKer G s a B0) s β V := by
    unfold coarseBoltzmann4D
    have hmp := Aperanton.Peristrophe.measurePreserving_shiftConfig
      (G := G) (N := Nf) (dblSite4D (Nf := Nf) v)
    conv_lhs =>
      rw [← hmp.map_eq,
        (shiftConfig (G := G) (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [hker U, Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig]
  have hdec : decoration G (softBlockKer G s a B0) s β b (shiftConfig v V) =
      decoration G (softBlockKer G s a B0) s β b V := by
    unfold decoration
    rw [hcb, Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig]
  exact ⟨hcb, hdec, congrArg Real.log hdec⟩

end SoftBlockPositivityAndCovariance

/-! ## Section 2 (`PB2`): `[0, 1]` Tilted-Gibbs Polymer Cumulant Integral & Bulk `2 × 8 L_c^4 - 16 L_c^4 = 0` Cancellation -/

section TiltedGibbsPolymerInterpolation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma continuous_wilsonAction4D_fn {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) :
    Continuous (wilsonAction4D (N := N) s b) :=
  continuous_const.mul
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))

/-- Tilted Boltzmann weight `exp(wilsonAction4D s b V + t * R V)` along polymer interpolation `t ∈ [0, 1]`. -/
def tiltedBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (b : ℝ)
    (R : (Link4D N → G) → ℝ) (t : ℝ) (V : Link4D N → G) : ℝ :=
  Real.exp (wilsonAction4D s b V + t * R V)

/-- Tilted partition function `∫ exp(wilsonAction4D s b V + t * R V) dHaar(V)`. -/
def tiltedPartition4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (b : ℝ)
    (R : (Link4D N → G) → ℝ) (t : ℝ) : ℝ :=
  ∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V ∂(linkHaar4D G N)

/-- Tilted Gibbs expectation `E^{(b, t R)}_N[F]` interpolating `ymExpect4D G s b N` (`t = 0`) and
    the polymer-decorated coarse measure (`t = 1`). -/
def tiltedExpect4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (b : ℝ)
    (R : (Link4D N → G) → ℝ) (t : ℝ) (F : (Link4D N → G) → ℝ) : ℝ :=
  (∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V * F V ∂(linkHaar4D G N)) /
    tiltedPartition4D G s b R t

lemma continuous_tiltedBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R) (t : ℝ) :
    Continuous (tiltedBoltzmann4D G s b R t) :=
  Real.continuous_exp.comp ((continuous_wilsonAction4D_fn G hs b).add (continuous_const.mul hR))

theorem tiltedPartition4D_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R) (t : ℝ) :
    0 < tiltedPartition4D G s b R t :=
  integral_pos_of_cont_pos G (continuous_tiltedBoltzmann4D G hs b hR t) (fun _ ↦ Real.exp_pos _)

/-- At `t = 0`, `tiltedPartition4D` and `tiltedExpect4D` coincide identically with `wilsonPartition4D` and `ymExpect4D`. -/
theorem tilted_at_zero_eq_wilson {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (b : ℝ) (R : (Link4D N → G) → ℝ) (F : (Link4D N → G) → ℝ) :
    tiltedPartition4D G s b R 0 = wilsonPartition4D G s b N ∧
      tiltedExpect4D G s b R 0 F = ymExpect4D G s b N F := by
  have hpt : ∀ V : Link4D N → G, tiltedBoltzmann4D G s b R 0 V = wilsonBoltzmann4D s b V := fun V ↦ by
    unfold tiltedBoltzmann4D wilsonBoltzmann4D
    rw [zero_mul, add_zero]
  have hZ : tiltedPartition4D G s b R 0 = wilsonPartition4D G s b N := by
    unfold tiltedPartition4D wilsonPartition4D
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  refine ⟨hZ, ?_⟩
  unfold tiltedExpect4D ymExpect4D
  rw [hZ]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; rw [hpt V])

/-- At `t = 1`, `tiltedPartition4D G s b R 1 / wilsonPartition4D G s b N = ymExpect4D G s b N (exp ∘ R)`. -/
theorem tiltedPartition4D_one_div_wilson {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (b : ℝ) (R : (Link4D N → G) → ℝ) :
    tiltedPartition4D G s b R 1 / wilsonPartition4D G s b N =
      ymExpect4D G s b N (fun V ↦ Real.exp (R V)) := by
  unfold tiltedPartition4D ymExpect4D tiltedBoltzmann4D wilsonBoltzmann4D
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [one_mul, Real.exp_add]

/-- Linearity of `tiltedExpect4D` on constants and finite sums. -/
theorem tiltedExpect4D_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R)
    (t c : ℝ) :
    tiltedExpect4D G s b R t (fun _ ↦ c) = c := by
  unfold tiltedExpect4D
  have hpos := tiltedPartition4D_pos G hs b hR t
  have hint : (∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V * c ∂(linkHaar4D G N)) =
      tiltedPartition4D G s b R t * c := integral_mul_const c _
  rw [hint, mul_div_cancel_left₀ c hpos.ne']

theorem tiltedExpect4D_add {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R)
    (t : ℝ) {F₁ F₂ : (Link4D N → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    tiltedExpect4D G s b R t (fun V ↦ F₁ V + F₂ V) =
      tiltedExpect4D G s b R t F₁ + tiltedExpect4D G s b R t F₂ := by
  unfold tiltedExpect4D
  have hcW := continuous_tiltedBoltzmann4D G hs b hR t
  have hi1 : Integrable (fun V ↦ tiltedBoltzmann4D G s b R t V * F₁ V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hcW.mul hF₁)
  have hi2 : Integrable (fun V ↦ tiltedBoltzmann4D G s b R t V * F₂ V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hcW.mul hF₂)
  have hpt : (fun V : Link4D N → G ↦ tiltedBoltzmann4D G s b R t V * (F₁ V + F₂ V)) =
      fun V ↦ tiltedBoltzmann4D G s b R t V * F₁ V + tiltedBoltzmann4D G s b R t V * F₂ V := by
    funext V; ring
  rw [hpt, integral_add hi1 hi2, add_div]

theorem tiltedExpect4D_finset_sum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R)
    (t : ℝ) {ι : Type*} (S : Finset ι) (F : ι → (Link4D N → G) → ℝ)
    (hF : ∀ i ∈ S, Continuous (F i)) :
    tiltedExpect4D G s b R t (fun V ↦ ∑ i ∈ S, F i V) =
      ∑ i ∈ S, tiltedExpect4D G s b R t (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using tiltedExpect4D_const G hs b hR t 0
  | @insert a s' ha ih =>
    have hpt : (fun V : Link4D N → G ↦ ∑ i ∈ insert a s', F i V) =
        fun V ↦ F a V + ∑ i ∈ s', F i V := by
      funext V; exact Finset.sum_insert ha
    rw [hpt, tiltedExpect4D_add G hs b hR t (hF a (Finset.mem_insert_self a s'))
        (continuous_finsetSum _ fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **PB2a (`hasDerivAt_log_tiltedPartition4D`):**
    `d/dt log (tiltedPartition4D G s b R t) = tiltedExpect4D G s b R t R` for every `t : ℝ`. -/
theorem hasDerivAt_log_tiltedPartition4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R)
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (tiltedPartition4D G s b R t))
      (tiltedExpect4D G s b R t₀ R) t₀ := by
  have hSc := continuous_wilsonAction4D_fn G (N := N) hs b
  obtain ⟨BS, hBS⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
    hSc.continuousOn
  obtain ⟨BR, hBR⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
    hR.continuousOn
  have hBR0 : 0 ≤ BR := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hBR (fun _ ↦ 1) (Set.mem_univ _))
  set M_exp : ℝ := |BS| + (|t₀| + 1) * BR
  have h_bound : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      ‖tiltedBoltzmann4D G s b R t V * R V‖ ≤ Real.exp M_exp * BR := by
    refine Filter.Eventually.of_forall fun V t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hSV : |wilsonAction4D s b V| ≤ |BS| := by
      have h1 : |wilsonAction4D s b V| ≤ BS := by simpa [Real.norm_eq_abs] using hBS V (Set.mem_univ V)
      exact h1.trans (le_abs_self BS)
    have hRV : |R V| ≤ BR := by simpa [Real.norm_eq_abs] using hBR V (Set.mem_univ V)
    have hexp : tiltedBoltzmann4D G s b R t V ≤ Real.exp M_exp := by
      unfold tiltedBoltzmann4D
      apply Real.exp_le_exp.mpr
      have h1 : wilsonAction4D s b V ≤ |BS| := (le_abs_self _).trans hSV
      have h2 : t * R V ≤ (|t₀| + 1) * BR :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht1 hRV (abs_nonneg _) (by positivity))
      dsimp only [M_exp]
      linarith
    have htb_pos : 0 < tiltedBoltzmann4D G s b R t V := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos htb_pos]
    exact mul_le_mul hexp hRV (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ tiltedBoltzmann4D G s b R τ V)
        (tiltedBoltzmann4D G s b R t V * R V) t := by
    refine Filter.Eventually.of_forall fun V t _ ↦ ?_
    unfold tiltedBoltzmann4D
    have hlin : HasDerivAt (fun τ : ℝ ↦ wilsonAction4D s b V + τ * R V) (R V) t := by
      have hm : HasDerivAt (fun τ : ℝ ↦ τ * R V) (1 * R V) t := (hasDerivAt_id t).mul_const (R V)
      have ha : HasDerivAt (fun τ : ℝ ↦ wilsonAction4D s b V + τ * R V) (0 + 1 * R V) t :=
        (hasDerivAt_const t (wilsonAction4D s b V)).add hm
      simpa only [zero_add, one_mul] using ha
    exact hlin.exp
  have hZ_deriv : HasDerivAt (fun t : ℝ ↦ tiltedPartition4D G s b R t)
      (∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t₀ V * R V ∂(linkHaar4D G N)) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G N)
      (F := fun (t : ℝ) (V : Link4D N → G) ↦ tiltedBoltzmann4D G s b R t V)
      (F' := fun (t : ℝ) (V : Link4D N → G) ↦ tiltedBoltzmann4D G s b R t V * R V)
      (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * BR)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall fun t ↦ (continuous_tiltedBoltzmann4D G hs b hR t).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G (continuous_tiltedBoltzmann4D G hs b hR t₀))
      ((continuous_tiltedBoltzmann4D G hs b hR t₀).mul hR).aestronglyMeasurable
      h_bound (integrable_const _) h_diff).2
  exact hZ_deriv.log (tiltedPartition4D_pos G hs b hR t₀).ne'

lemma continuous_tiltedExpect4D_in_t {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) {R : (Link4D N → G) → ℝ} (hR : Continuous R)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    Continuous fun t : ℝ ↦ tiltedExpect4D G s b R t F := by
  have hZ_cont : Continuous fun t : ℝ ↦ tiltedPartition4D G s b R t :=
    continuous_iff_continuousAt.mpr fun t₀ ↦ by
      have hd := hasDerivAt_log_tiltedPartition4D G hs b hR t₀
      have hexp : (fun t ↦ Real.exp (Real.log (tiltedPartition4D G s b R t))) =
          fun t ↦ tiltedPartition4D G s b R t := by
        funext t; exact Real.exp_log (tiltedPartition4D_pos G hs b hR t)
      rw [← hexp]
      exact Real.continuous_exp.continuousAt.comp hd.continuousAt
  unfold tiltedExpect4D
  refine Continuous.div ?_ hZ_cont (fun t ↦ (tiltedPartition4D_pos G hs b hR t).ne')
  let G_fn : ℝ → (Link4D N → G) → ℝ := fun t V ↦ tiltedBoltzmann4D G s b R t V * F V
  have hjoint : Continuous (Function.uncurry G_fn) := by
    have hexp : Continuous fun p : ℝ × (Link4D N → G) ↦
        Real.exp (wilsonAction4D s b p.2 + p.1 * R p.2) :=
      Real.continuous_exp.comp
        (((continuous_wilsonAction4D_fn G hs b).comp continuous_snd).add
          (continuous_fst.mul (hR.comp continuous_snd)))
    exact hexp.mul (hF.comp continuous_snd)
  rw [continuous_iff_continuousAt]
  intro t₀
  have hSc := continuous_wilsonAction4D_fn G (N := N) hs b
  obtain ⟨BS, hBS⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
    hSc.continuousOn
  obtain ⟨BR, hBR⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
    hR.continuousOn
  obtain ⟨BF, hBF⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
    hF.continuousOn
  have hBR0 : 0 ≤ BR := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hBR (fun _ ↦ 1) (Set.mem_univ _))
  set M_exp : ℝ := |BS| + (|t₀| + 1) * BR
  exact continuousAt_of_dominated
    (Filter.Eventually.of_forall fun t ↦
      (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ one_pos) fun t ht ↦
      Filter.Eventually.of_forall fun V ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
        have hSV : |wilsonAction4D s b V| ≤ |BS| :=
          (by simpa [Real.norm_eq_abs] using hBS V (Set.mem_univ V) : |wilsonAction4D s b V| ≤ BS).trans (le_abs_self _)
        have hRV : |R V| ≤ BR := by simpa [Real.norm_eq_abs] using hBR V (Set.mem_univ V)
        have hFV : |F V| ≤ |BF| :=
          (by simpa [Real.norm_eq_abs] using hBF V (Set.mem_univ V) : |F V| ≤ BF).trans (le_abs_self _)
        have hexp : tiltedBoltzmann4D G s b R t V ≤ Real.exp M_exp := by
          unfold tiltedBoltzmann4D
          apply Real.exp_le_exp.mpr
          have h1 : wilsonAction4D s b V ≤ |BS| := (le_abs_self _).trans hSV
          have h2 : t * R V ≤ (|t₀| + 1) * BR :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht1 hRV (abs_nonneg _) (by positivity))
          dsimp only [M_exp]; linarith
        change ‖tiltedBoltzmann4D G s b R t V * F V‖ ≤ Real.exp M_exp * |BF|
        have htb_pos : 0 < tiltedBoltzmann4D G s b R t V := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos htb_pos]
        exact mul_le_mul hexp hFV (abs_nonneg _) (Real.exp_pos _).le)
    (integrable_const (Real.exp M_exp * |BF|))
    (Filter.Eventually.of_forall fun V ↦
      (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- **PB2b (`decoration_defect_eq_intervalIntegral`):**
    For `softBlockKer` on the half and full boxes (`0 ≤ β`, `0 ≤ b`), the exact fine-to-coarse
    `swapDefect4D` difference equals the `[0, 1]` integral of `2 E^{(b, t R_h)}_half[R_h] - E^{(b, t R_f)}_full[R_f]`. -/
theorem decoration_defect_eq_intervalIntegral
    {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {B_h : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G)}
    {B_f : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G)}
    (hBh : Continuous B_h) (hBf : Continuous B_f)
    {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) :
    let R_h := polymerRem G (softBlockKer G s a B_h) s β b
    let R_f := polymerRem G (softBlockKer G s a B_f) s β b
    swapDefect4D G s β L_f = swapDefect4D G s b L_c +
      ∫ t in (0 : ℝ)..1,
        (2 * tiltedExpect4D G s b R_h t R_h - tiltedExpect4D G s b R_f t R_f) := by
  intro R_h R_f
  obtain ⟨hRh_cont, hRh_id⟩ := exp_polymerRem_softBlockKer G hs a β b hBh
  obtain ⟨hRf_cont, hRf_id⟩ := exp_polymerRem_softBlockKer G hs a β b hBf
  rw [swapDefect4D_decoration_eq G
    (continuous_softBlockKer G hs a hBh) (continuous_softBlockKer G hs a hBf)
    (integral_softBlockKer G hs a B_h) (integral_softBlockKer G hs a B_f) hs hβ hb]
  congr 1
  let g : ℝ → ℝ := fun t ↦
    2 * Real.log (tiltedPartition4D G s b R_h t) - Real.log (tiltedPartition4D G s b R_f t)
  let g' : ℝ → ℝ := fun t ↦
    2 * tiltedExpect4D G s b R_h t R_h - tiltedExpect4D G s b R_f t R_f
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦
    ((hasDerivAt_log_tiltedPartition4D G hs b hRh_cont t).const_mul 2).sub
      (hasDerivAt_log_tiltedPartition4D G hs b hRf_cont t)
  have hg'_cont : Continuous g' :=
    (continuous_const.mul (continuous_tiltedExpect4D_in_t G hs b hRh_cont hRh_cont)).sub
      (continuous_tiltedExpect4D_in_t G hs b hRf_cont hRf_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 1)
  rw [hftc]
  dsimp only [g]
  rw [(tilted_at_zero_eq_wilson G s b R_h R_h).1, (tilted_at_zero_eq_wilson G s b R_f R_f).1]
  have hZh_pos := wilsonPartition4D_pos G hs b (boxHalf4D L_c)
  have hZf_pos := wilsonPartition4D_pos G hs b (boxFull4D L_c)
  have hZ1h_pos := tiltedPartition4D_pos G hs b hRh_cont 1
  have hZ1f_pos := tiltedPartition4D_pos G hs b hRf_cont 1
  have hexp_h : ymExpect4D G s b (boxHalf4D L_c) (decoration G (softBlockKer G s a B_h) s β b) =
      tiltedPartition4D G s b R_h 1 / wilsonPartition4D G s b (boxHalf4D L_c) := by
    rw [tiltedPartition4D_one_div_wilson G s b R_h]
    exact congrArg (ymExpect4D G s b (boxHalf4D L_c)) (funext fun V ↦ (hRh_id V).1.symm)
  have hexp_f : ymExpect4D G s b (boxFull4D L_c) (decoration G (softBlockKer G s a B_f) s β b) =
      tiltedPartition4D G s b R_f 1 / wilsonPartition4D G s b (boxFull4D L_c) := by
    rw [tiltedPartition4D_one_div_wilson G s b R_f]
    exact congrArg (ymExpect4D G s b (boxFull4D L_c)) (funext fun V ↦ (hRf_id V).1.symm)
  rw [hexp_h, hexp_f, Real.log_div hZ1h_pos.ne' hZh_pos.ne', Real.log_div hZ1f_pos.ne' hZf_pos.ne']
  ring

private lemma card_site4D_half_eq (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
  have : NeZero (2 * L) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩
  unfold Site4D
  rw [Fintype.card_pi, Fin.prod_univ_four]
  change Fintype.card (ZMod L) * Fintype.card (ZMod (2 * L)) *
      Fintype.card (ZMod (2 * L)) * Fintype.card (ZMod (2 * L)) = 8 * L ^ 4
  rw [ZMod.card, ZMod.card]
  ring

private lemma card_site4D_full_eq (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxFull4D L)) = 16 * L ^ 4 := by
  have : NeZero (2 * L) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩
  unfold Site4D
  rw [Fintype.card_pi, Fin.prod_univ_four]
  change Fintype.card (ZMod (2 * L)) * Fintype.card (ZMod (2 * L)) *
      Fintype.card (ZMod (2 * L)) * Fintype.card (ZMod (2 * L)) = 16 * L ^ 4
  rw [ZMod.card]
  ring

/-- **PB2c (`tilted_bulk_sum_cancels_exact`):**
    Exact `2 × 8 L_c^4 - 16 L_c^4 = 0` bulk cancellation under `tiltedExpect4D`: for any coarse
    potentials splitting into extensive vacuum constant + site-summed local potential + winding remainder,
    the vacuum constant `c₀` drops out identically and the bulk extensive sum collapses to
    `16 L_c^4 * (E_half[r_h 0] - E_full[r_f 0])`. -/
theorem tilted_bulk_sum_cancels_exact
    {L_c : ℕ} [NeZero L_c] {s : G → ℝ} (hs : Continuous s) (b t c₀ : ℝ)
    {R_h : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {R_f : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hRh : Continuous R_h) (hRf : Continuous R_f)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V, R_h V = (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V, R_f V = (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_shift : ∀ x, tiltedExpect4D G s b R_h t (r_h x) = tiltedExpect4D G s b R_h t (r_h 0))
    (hrf_shift : ∀ x, tiltedExpect4D G s b R_f t (r_f x) = tiltedExpect4D G s b R_f t (r_f 0)) :
    2 * tiltedExpect4D G s b R_h t R_h - tiltedExpect4D G s b R_f t R_f =
      16 * (L_c : ℝ) ^ 4 *
        (tiltedExpect4D G s b R_h t (r_h 0) - tiltedExpect4D G s b R_f t (r_f 0)) +
      (2 * tiltedExpect4D G s b R_h t R_wind_h - tiltedExpect4D G s b R_f t R_wind_f) := by
  let Ch : (Link4D (boxHalf4D L_c) → G) → ℝ := fun _ ↦ (8 * (L_c : ℝ) ^ 4) * c₀
  let Sh : (Link4D (boxHalf4D L_c) → G) → ℝ := fun V ↦ ∑ x, r_h x V
  let CSh : (Link4D (boxHalf4D L_c) → G) → ℝ := fun V ↦ Ch V + Sh V
  have hCh_cont : Continuous Ch := continuous_const
  have hSh_cont : Continuous Sh := continuous_finsetSum _ fun x _ ↦ hrh_cont x
  have hCSh_cont : Continuous CSh := hCh_cont.add hSh_cont
  let Cf : (Link4D (boxFull4D L_c) → G) → ℝ := fun _ ↦ (16 * (L_c : ℝ) ^ 4) * c₀
  let Sf : (Link4D (boxFull4D L_c) → G) → ℝ := fun V ↦ ∑ x, r_f x V
  let CSf : (Link4D (boxFull4D L_c) → G) → ℝ := fun V ↦ Cf V + Sf V
  have hCf_cont : Continuous Cf := continuous_const
  have hSf_cont : Continuous Sf := continuous_finsetSum _ fun x _ ↦ hrf_cont x
  have hCSf_cont : Continuous CSf := hCf_cont.add hSf_cont
  have harg_h : tiltedExpect4D G s b R_h t R_h =
      tiltedExpect4D G s b R_h t (fun V ↦ CSh V + R_wind_h V) :=
    congrArg (tiltedExpect4D G s b R_h t) (funext hRh_decomp)
  have harg_f : tiltedExpect4D G s b R_f t R_f =
      tiltedExpect4D G s b R_f t (fun V ↦ CSf V + R_wind_f V) :=
    congrArg (tiltedExpect4D G s b R_f t) (funext hRf_decomp)
  have hEh : tiltedExpect4D G s b R_h t R_h =
      (8 * (L_c : ℝ) ^ 4) * c₀ +
        (8 * (L_c : ℝ) ^ 4) * tiltedExpect4D G s b R_h t (r_h 0) +
        tiltedExpect4D G s b R_h t R_wind_h := by
    rw [harg_h,
      tiltedExpect4D_add G hs b hRh t hCSh_cont hwh_cont,
      tiltedExpect4D_add G hs b hRh t hCh_cont hSh_cont,
      tiltedExpect4D_const G hs b hRh t _,
      tiltedExpect4D_finset_sum G hs b hRh t Finset.univ r_h (fun x _ ↦ hrh_cont x)]
    rw [Finset.sum_congr rfl fun x _ ↦ hrh_shift x, Finset.sum_const, Finset.card_univ,
      card_site4D_half_eq L_c, nsmul_eq_mul]
    push_cast; ring
  have hEf : tiltedExpect4D G s b R_f t R_f =
      (16 * (L_c : ℝ) ^ 4) * c₀ +
        (16 * (L_c : ℝ) ^ 4) * tiltedExpect4D G s b R_f t (r_f 0) +
        tiltedExpect4D G s b R_f t R_wind_f := by
    rw [harg_f,
      tiltedExpect4D_add G hs b hRf t hCSf_cont hwf_cont,
      tiltedExpect4D_add G hs b hRf t hCf_cont hSf_cont,
      tiltedExpect4D_const G hs b hRf t _,
      tiltedExpect4D_finset_sum G hs b hRf t Finset.univ r_f (fun x _ ↦ hrf_cont x)]
    rw [Finset.sum_congr rfl fun x _ ↦ hrf_shift x, Finset.sum_const, Finset.card_univ,
      card_site4D_full_eq L_c, nsmul_eq_mul]
    push_cast; ring
  rw [hEh, hEf]
  ring

/-- **PB2d (`swapDefect4D_le_of_tilted_polymer_shift`):**
    Any uniform bound `≤ ε` on `2 E^{(b, t R_h)}_half[R_h] - E^{(b, t R_f)}_full[R_f]` across `t ∈ [0, 1]`
    yields `swapDefect4D G s β L_f ≤ swapDefect4D G s b L_c + ε` via the Mean Value Theorem on `[0, 1]`
    (slot `hbnd` is the anti-island measure hypothesis tested by `Forged1`). -/
theorem swapDefect4D_le_of_tilted_polymer_shift
    {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {B_h : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G)}
    {B_f : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G)}
    (hBh : Continuous B_h) (hBf : Continuous B_f)
    {β b ε : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltedExpect4D G s b (polymerRem G (softBlockKer G s a B_h) s β b) t
            (polymerRem G (softBlockKer G s a B_h) s β b) -
        tiltedExpect4D G s b (polymerRem G (softBlockKer G s a B_f) s β b) t
            (polymerRem G (softBlockKer G s a B_f) s β b) ≤ ε) :
    swapDefect4D G s β L_f ≤ swapDefect4D G s b L_c + ε := by
  set R_h := polymerRem G (softBlockKer G s a B_h) s β b
  set R_f := polymerRem G (softBlockKer G s a B_f) s β b
  obtain ⟨hRh_cont, hRh_id⟩ := exp_polymerRem_softBlockKer G hs a β b hBh
  obtain ⟨hRf_cont, hRf_id⟩ := exp_polymerRem_softBlockKer G hs a β b hBf
  let g : ℝ → ℝ := fun t ↦
    2 * Real.log (tiltedPartition4D G s b R_h t) - Real.log (tiltedPartition4D G s b R_f t)
  let g' : ℝ → ℝ := fun t ↦
    2 * tiltedExpect4D G s b R_h t R_h - tiltedExpect4D G s b R_f t R_f
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    ((hasDerivAt_log_tiltedPartition4D G hs b hRh_cont t).const_mul 2).sub
      (hasDerivAt_log_tiltedPartition4D G hs b hRf_cont t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont
    (fun t _ ↦ hg_deriv t)
  rw [sub_zero, div_one] at hc_eq
  have hle : g 1 - g 0 ≤ ε := by
    rw [← hc_eq]
    exact hbnd c ⟨hc_mem.1.le, hc_mem.2.le⟩
  rw [swapDefect4D_decoration_eq G
    (continuous_softBlockKer G hs a hBh) (continuous_softBlockKer G hs a hBf)
    (integral_softBlockKer G hs a B_h) (integral_softBlockKer G hs a B_f) hs hβ hb]
  have hZh_pos := wilsonPartition4D_pos G hs b (boxHalf4D L_c)
  have hZf_pos := wilsonPartition4D_pos G hs b (boxFull4D L_c)
  have hZ1h_pos := tiltedPartition4D_pos G hs b hRh_cont 1
  have hZ1f_pos := tiltedPartition4D_pos G hs b hRf_cont 1
  have hexp_h : ymExpect4D G s b (boxHalf4D L_c) (decoration G (softBlockKer G s a B_h) s β b) =
      tiltedPartition4D G s b R_h 1 / wilsonPartition4D G s b (boxHalf4D L_c) := by
    rw [tiltedPartition4D_one_div_wilson G s b R_h]
    exact congrArg (ymExpect4D G s b (boxHalf4D L_c)) (funext fun V ↦ (hRh_id V).1.symm)
  have hexp_f : ymExpect4D G s b (boxFull4D L_c) (decoration G (softBlockKer G s a B_f) s β b) =
      tiltedPartition4D G s b R_f 1 / wilsonPartition4D G s b (boxFull4D L_c) := by
    rw [tiltedPartition4D_one_div_wilson G s b R_f]
    exact congrArg (ymExpect4D G s b (boxFull4D L_c)) (funext fun V ↦ (hRf_id V).1.symm)
  have hdiff_eq :
      2 * Real.log (ymExpect4D G s b (boxHalf4D L_c) (decoration G (softBlockKer G s a B_h) s β b)) -
        Real.log (ymExpect4D G s b (boxFull4D L_c) (decoration G (softBlockKer G s a B_f) s β b)) =
      g 1 - g 0 := by
    dsimp only [g]
    rw [hexp_h, hexp_f, (tilted_at_zero_eq_wilson G s b R_h R_h).1,
      (tilted_at_zero_eq_wilson G s b R_f R_f).1,
      Real.log_div hZ1h_pos.ne' hZh_pos.ne', Real.log_div hZ1f_pos.ne' hZf_pos.ne']
    ring
  linarith

end TiltedGibbsPolymerInterpolation

/-! ## Section 3 (`PB3`): Upgraded `2^4` Covariant Block-Averaging Walsh–Bloch Coercivity Floor `λ_min^cov = 2` -/

section CovariantWalshFloorTwo

/-- On `[-π, π]`, `blochGamma θ ^ 2 = 4 cos^2(θ/4) = 2 (1 + cos(θ/2)) ≥ 2` and `blochSigma θ ^ 2 ≤ 2`. -/
lemma blochGamma_sq_ge_two_and_sigma_sq_le_two {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    2 ≤ blochGamma θ ^ 2 ∧ blochSigma θ ^ 2 ≤ 2 := by
  have hhalf_mem : θ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_nn : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc hhalf_mem
  have hdbl : Real.cos (θ / 2) = 2 * Real.cos (θ / 4) ^ 2 - 1 := by
    have hq : θ / 2 = 2 * (θ / 4) := by ring
    rw [hq, Real.cos_two_mul]
  have hgam : 2 ≤ blochGamma θ ^ 2 := by
    unfold blochGamma
    nlinarith
  have hsum := (bloch_trig_identities θ).1
  exact ⟨hgam, by linarith⟩

/-- **PB3a (`optical_walshW_ge_two`):**
    Across the entire Brillouin zone `q ∈ [-π, π]^4`, every non-zero parity `s ≠ zeroCube 4`
    satisfies `2 ≤ walshW q s`. -/
theorem optical_walshW_ge_two {q : Fin 4 → ℝ}
    (hq : ∀ μ : Fin 4, q μ ∈ Set.Icc (-Real.pi) Real.pi)
    {s : ParityCube 4} (hs : s ≠ zeroCube 4) :
    2 ≤ walshW q s := by
  have hex : ∃ μ₀ : Fin 4, s μ₀ = true := by
    by_contra hall
    push Not at hall
    apply hs
    funext μ
    cases hsm : s μ
    · rfl
    · exfalso; exact hall μ hsm
  obtain ⟨μ₀, hμ₀⟩ := hex
  have hsingle : (walshZ q s μ₀) ^ 2 ≤ walshW q s :=
    Finset.single_le_sum (f := fun μ : Fin 4 ↦ (walshZ q s μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ₀)
  have hz : walshZ q s μ₀ = blochGamma (q μ₀) := by simp [walshZ, hμ₀]
  rw [hz] at hsingle
  exact (blochGamma_sq_ge_two_and_sigma_sq_le_two (hq μ₀)).1.trans hsingle

/-- **PB3b (`cellMean_walsh_curl_ge_two_normSq`):**
    Under the 16-site cell-mean wire constraint (`∀ μ, B (zeroCube 4) μ = 0`) and 15-site relative
    gauge divergence (`∃ α, ∀ s, ∑ μ, walshZ q s μ * B s μ = α`), `α = 0` is forced identically and
    `2 * walshNormSq 4 B ≤ walshCurlEnergy 4 q B` for every `q ∈ [-π, π]^4`. -/
theorem cellMean_walsh_curl_ge_two_normSq {q : Fin 4 → ℝ}
    (hq : ∀ μ : Fin 4, q μ ∈ Set.Icc (-Real.pi) Real.pi)
    (B : RealWalshField 4) {α : ℝ}
    (hwire : ∀ μ : Fin 4, B (zeroCube 4) μ = 0)
    (hdiv : ∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q s μ * B s μ) = α) :
    α = 0 ∧ 2 * walshNormSq 4 B ≤ walshCurlEnergy 4 q B := by
  have hα : α = 0 := by
    have h0 := hdiv (zeroCube 4)
    simp [hwire] at h0
    exact h0.symm
  refine ⟨hα, ?_⟩
  unfold walshNormSq walshCurlEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [hdiv s, hα]
  by_cases hs : s = zeroCube 4
  · subst hs
    simp [hwire]
  · have hw2 := optical_walshW_ge_two hq hs
    have hnn : 0 ≤ ∑ μ : Fin 4, (B s μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right hw2 hnn
    linarith

/-- **PB3c (`covariant8_walsh_curl_ge_two_normSq`):**
    Under the 8-path Bloch-covariant wire constraint
    `∀ μ, blochGamma (q μ) * B (zeroCube 4) μ + blochSigma (q μ) * B (flipCube (zeroCube 4) μ) μ = 0`
    and 16-site horizontal projection `∀ s, ∑ μ, walshZ q s μ * B s μ = 0`,
    `2 * walshNormSq 4 B ≤ walshCurlEnergy 4 q B` across all `q ∈ [-π, π]^4` via the exact mode-pair
    identity `(2 - σ_μ^2) * (B_μ(e_μ)^2 - B_μ(0)^2) ≥ 0`. -/
theorem covariant8_walsh_curl_ge_two_normSq {q : Fin 4 → ℝ}
    (hq : ∀ μ : Fin 4, q μ ∈ Set.Icc (-Real.pi) Real.pi)
    (B : RealWalshField 4)
    (hwire : ∀ μ : Fin 4,
      blochGamma (q μ) * B (zeroCube 4) μ +
        blochSigma (q μ) * B (flipCube (zeroCube 4) μ) μ = 0)
    (hdiv : ∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q s μ * B s μ) = 0) :
    2 * walshNormSq 4 B ≤ walshCurlEnergy 4 q B := by
  let eCube : Fin 4 → ParityCube 4 := fun μ ↦ flipCube (zeroCube 4) μ
  have he_ne_zero : ∀ μ : Fin 4, eCube μ ≠ zeroCube 4 := fun μ h ↦ by
    have := congrFun h μ
    simp [eCube, flipCube, zeroCube] at this
  have he_inj : Function.Injective eCube := fun μ₁ μ₂ h ↦ by
    by_contra hne
    have := congrFun h μ₁
    simp [eCube, flipCube, zeroCube, hne] at this
  let S_pair : Finset (ParityCube 4) :=
    insert (zeroCube 4) (Finset.univ.image eCube)
  have hzero_not_img : zeroCube 4 ∉ Finset.univ.image eCube := by
    rw [Finset.mem_image]
    rintro ⟨μ, _, h⟩
    exact he_ne_zero μ h
  have hcurl_simp : walshCurlEnergy 4 q B =
      ∑ s : ParityCube 4, walshW q s * ∑ μ : Fin 4, (B s μ) ^ 2 := by
    unfold walshCurlEnergy
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hdiv s]; ring
  rw [hcurl_simp]
  unfold walshNormSq
  rw [Finset.mul_sum]
  rw [← Finset.sum_sdiff (Finset.subset_univ S_pair),
    ← Finset.sum_sdiff (s₁ := S_pair) (s₂ := Finset.univ)
      (f := fun s ↦ walshW q s * ∑ μ : Fin 4, (B s μ) ^ 2) (Finset.subset_univ S_pair)]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_ne : s ≠ zeroCube 4 := by
      intro h0
      subst h0
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert_self _ _)
    exact mul_le_mul_of_nonneg_right (optical_walshW_ge_two hq hs_ne)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [Finset.sum_insert hzero_not_img, Finset.sum_insert hzero_not_img,
      Finset.sum_image (fun a _ b _ hab ↦ he_inj hab),
      Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
    have hpair : ∀ μ : Fin 4,
        2 * ((B (zeroCube 4) μ) ^ 2 + (B (eCube μ) μ) ^ 2) ≤
          (blochSigma (q μ)) ^ 2 * (B (zeroCube 4) μ) ^ 2 +
            walshW q (eCube μ) * (B (eCube μ) μ) ^ 2 := by
      intro μ
      obtain ⟨hgam2, hsig2⟩ := blochGamma_sq_ge_two_and_sigma_sq_le_two (hq μ)
      have hrel : blochGamma (q μ) * B (zeroCube 4) μ = -blochSigma (q μ) * B (eCube μ) μ := by
        linarith [hwire μ]
      have hsq_rel : blochGamma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2 =
          blochSigma (q μ) ^ 2 * (B (eCube μ) μ) ^ 2 := by
        calc blochGamma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2
            = (blochGamma (q μ) * B (zeroCube 4) μ) ^ 2 := by ring
          _ = (-blochSigma (q μ) * B (eCube μ) μ) ^ 2 := by rw [hrel]
          _ = blochSigma (q μ) ^ 2 * (B (eCube μ) μ) ^ 2 := by ring
      have hB0_le : (B (zeroCube 4) μ) ^ 2 ≤ (B (eCube μ) μ) ^ 2 := by
        have h1 : 2 * (B (zeroCube 4) μ) ^ 2 ≤ blochGamma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2 :=
          mul_le_mul_of_nonneg_right hgam2 (sq_nonneg _)
        have h2 : blochSigma (q μ) ^ 2 * (B (eCube μ) μ) ^ 2 ≤ 2 * (B (eCube μ) μ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsig2 (sq_nonneg _)
        linarith
      have hW_e_ge_gam : blochGamma (q μ) ^ 2 ≤ walshW q (eCube μ) := by
        have hs1 : (walshZ q (eCube μ) μ) ^ 2 ≤ walshW q (eCube μ) :=
          Finset.single_le_sum (f := fun ν : Fin 4 ↦ (walshZ q (eCube μ) ν) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
        have hz : walshZ q (eCube μ) μ = blochGamma (q μ) := by
          simp [walshZ, eCube, flipCube, zeroCube]
        rwa [hz] at hs1
      have hsum4 := (bloch_trig_identities (q μ)).1
      have hkey : 2 * ((B (zeroCube 4) μ) ^ 2 + (B (eCube μ) μ) ^ 2) ≤
          blochSigma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2 +
            blochGamma (q μ) ^ 2 * (B (eCube μ) μ) ^ 2 := by
        have hdiff : blochSigma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2 +
            blochGamma (q μ) ^ 2 * (B (eCube μ) μ) ^ 2 -
            2 * ((B (zeroCube 4) μ) ^ 2 + (B (eCube μ) μ) ^ 2) =
          (2 - blochSigma (q μ) ^ 2) * ((B (eCube μ) μ) ^ 2 - (B (zeroCube 4) μ) ^ 2) := by
          linear_combination (B (eCube μ) μ) ^ 2 * hsum4
        have hnn : 0 ≤ (2 - blochSigma (q μ) ^ 2) * ((B (eCube μ) μ) ^ 2 - (B (zeroCube 4) μ) ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      exact hkey.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hW_e_ge_gam (sq_nonneg _)))
    have hW0_ge_sig : ∀ μ : Fin 4, blochSigma (q μ) ^ 2 ≤ walshW q (zeroCube 4) := fun μ ↦ by
      have hs1 : (walshZ q (zeroCube 4) μ) ^ 2 ≤ walshW q (zeroCube 4) :=
        Finset.single_le_sum (f := fun ν : Fin 4 ↦ (walshZ q (zeroCube 4) ν) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
      simpa [walshZ, zeroCube] using hs1
    have he_split : ∀ μ : Fin 4,
        2 * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) - 2 * (B (eCube μ) μ) ^ 2 ≤
          walshW q (eCube μ) * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) -
            walshW q (eCube μ) * (B (eCube μ) μ) ^ 2 := by
      intro μ
      have hw2 := optical_walshW_ge_two hq (he_ne_zero μ)
      have hrest_nn : 0 ≤ (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) - (B (eCube μ) μ) ^ 2 := by
        have h1 : (B (eCube μ) μ) ^ 2 ≤ ∑ ν : Fin 4, (B (eCube μ) ν) ^ 2 :=
          Finset.single_le_sum (f := fun ν : Fin 4 ↦ (B (eCube μ) ν) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
        linarith
      have hm := mul_le_mul_of_nonneg_right hw2 hrest_nn
      linarith
    have hsum_pair :
        2 * (∑ μ : Fin 4, (B (zeroCube 4) μ) ^ 2) +
          ∑ μ : Fin 4, 2 * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) ≤
        (∑ μ : Fin 4, blochSigma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2) +
          ∑ μ : Fin 4, walshW q (eCube μ) * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) := by
      have hlhs : 2 * (∑ μ : Fin 4, (B (zeroCube 4) μ) ^ 2) +
          (∑ μ : Fin 4, 2 * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2)) =
        ∑ μ : Fin 4, (2 * ((B (zeroCube 4) μ) ^ 2 + (B (eCube μ) μ) ^ 2) +
          (2 * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) - 2 * (B (eCube μ) μ) ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring
      have hrhs : (∑ μ : Fin 4, blochSigma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2) +
          (∑ μ : Fin 4, walshW q (eCube μ) * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2)) =
        ∑ μ : Fin 4, ((blochSigma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2 +
            walshW q (eCube μ) * (B (eCube μ) μ) ^ 2) +
          (walshW q (eCube μ) * (∑ ν : Fin 4, (B (eCube μ) ν) ^ 2) -
            walshW q (eCube μ) * (B (eCube μ) μ) ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [hlhs, hrhs]
      exact Finset.sum_le_sum fun μ _ ↦ add_le_add (hpair μ) (he_split μ)
    have h0_up : (∑ μ : Fin 4, blochSigma (q μ) ^ 2 * (B (zeroCube 4) μ) ^ 2) ≤
        walshW q (zeroCube 4) * ∑ μ : Fin 4, (B (zeroCube 4) μ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right (hW0_ge_sig μ) (sq_nonneg _)
    linarith

/-- **PB3d (`covariant_walsh_floor_two_sharp_and_beats_axial`):**
    Exact sharpness `walshCurlEnergy 4 q₀ B₀ = 2 = 2 * walshNormSq 4 B₀` at `q₀ = ![0, π, 0, 0]`
    on the transverse optical mode `B₀ (e_1) 2 = 1`, and strict improvement `6 - 2 * √7 < 1 < 2`
    over the 2-link axial secular root of `ClaimZFullZoneSecular`. -/
theorem covariant_walsh_floor_two_sharp_and_beats_axial :
    let q₀ : Fin 4 → ℝ := ![0, Real.pi, 0, 0]
    let B₀ : RealWalshField 4 := fun s μ ↦
      if s = flipCube (zeroCube 4) 1 ∧ μ = 2 then 1 else 0
    (∀ μ : Fin 4, q₀ μ ∈ Set.Icc (-Real.pi) Real.pi) ∧
    (∀ μ : Fin 4, B₀ (zeroCube 4) μ = 0) ∧
    (∀ μ : Fin 4, blochGamma (q₀ μ) * B₀ (zeroCube 4) μ +
      blochSigma (q₀ μ) * B₀ (flipCube (zeroCube 4) μ) μ = 0) ∧
    (∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q₀ s μ * B₀ s μ) = 0) ∧
    walshNormSq 4 B₀ = 1 ∧
    walshCurlEnergy 4 q₀ B₀ = 2 ∧
    6 - 2 * Real.sqrt 7 < 1 := by
  intro q₀ B₀
  have hpi := Real.pi_pos
  have hq_mem : ∀ μ : Fin 4, q₀ μ ∈ Set.Icc (-Real.pi) Real.pi := fun μ ↦ by
    fin_cases μ <;> simp [q₀, Set.mem_Icc, hpi.le]
  have he1_ne : flipCube (zeroCube 4) 1 ≠ zeroCube 4 := by
    intro h
    have := congrFun h 1
    simp [flipCube, zeroCube] at this
  have hB0_zero : ∀ μ : Fin 4, B₀ (zeroCube 4) μ = 0 := fun μ ↦ by
    simp [B₀, he1_ne.symm]
  have hwire8 : ∀ μ : Fin 4, blochGamma (q₀ μ) * B₀ (zeroCube 4) μ +
      blochSigma (q₀ μ) * B₀ (flipCube (zeroCube 4) μ) μ = 0 := fun μ ↦ by
    rw [hB0_zero μ, mul_zero, zero_add]
    fin_cases μ <;> simp [B₀, q₀, blochSigma]
  have hdiv0 : ∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q₀ s μ * B₀ s μ) = 0 := fun s ↦ by
    by_cases hs : s = flipCube (zeroCube 4) 1
    · subst hs
      rw [Fin.sum_univ_four]
      have hz2 : walshZ q₀ (flipCube (zeroCube 4) 1) 2 = 0 := by
        simp [walshZ, flipCube, zeroCube, q₀, blochSigma]
      simp [B₀, hz2]
    · refine Finset.sum_eq_zero fun μ _ ↦ ?_
      simp [B₀, hs]
  have hnorm1 : walshNormSq 4 B₀ = 1 := by
    unfold walshNormSq
    rw [Finset.sum_eq_single (flipCube (zeroCube 4) 1)]
    · rw [Fin.sum_univ_four]
      simp [B₀]
    · intro s _ hs
      exact Finset.sum_eq_zero fun μ _ ↦ by simp [B₀, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcurl2 : walshCurlEnergy 4 q₀ B₀ = 2 := by
    unfold walshCurlEnergy
    simp_rw [hdiv0]
    rw [Finset.sum_eq_single (flipCube (zeroCube 4) 1)]
    · have hsum_sq : (∑ μ : Fin 4, (B₀ (flipCube (zeroCube 4) 1) μ) ^ 2) = 1 := by
        rw [Fin.sum_univ_four]; simp [B₀]
      rw [hsum_sq, mul_one]
      unfold walshW
      rw [Fin.sum_univ_four]
      have hz0 : walshZ q₀ (flipCube (zeroCube 4) 1) 0 = 0 := by
        simp [walshZ, flipCube, zeroCube, q₀, blochSigma]
      have hz2 : walshZ q₀ (flipCube (zeroCube 4) 1) 2 = 0 := by
        simp [walshZ, flipCube, zeroCube, q₀, blochSigma]
      have hz3 : walshZ q₀ (flipCube (zeroCube 4) 1) 3 = 0 := by
        simp [walshZ, flipCube, zeroCube, q₀, blochSigma]
      have hz1 : (walshZ q₀ (flipCube (zeroCube 4) 1) 1) ^ 2 = 2 := by
        have h : walshZ q₀ (flipCube (zeroCube 4) 1) 1 = 2 * Real.cos (Real.pi / 4) := by
          simp [walshZ, flipCube, zeroCube, q₀, blochGamma]
        rw [h, Real.cos_pi_div_four]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [hs2]
      rw [hz0, hz1, hz2, hz3]
      norm_num
    · intro s _ hs
      have h0 : (∑ μ : Fin 4, (B₀ s μ) ^ 2) = 0 :=
        Finset.sum_eq_zero fun μ _ ↦ by simp [B₀, hs]
      rw [h0]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hax : 6 - 2 * Real.sqrt 7 < 1 := by
    have h25 : (25 : ℝ) < 28 := by norm_num
    have hsq : (5 : ℝ) < 2 * Real.sqrt 7 := by
      have h1 : Real.sqrt 25 < Real.sqrt 28 := Real.sqrt_lt_sqrt (by norm_num) h25
      have h25_eq : Real.sqrt (25 : ℝ) = 5 := by norm_num
      have h28_eq : Real.sqrt (28 : ℝ) = 2 * Real.sqrt 7 := by
        rw [show (28 : ℝ) = 4 * 7 by norm_num, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      linarith
    linarith
  exact ⟨hq_mem, hB0_zero, hwire8, hdiv0, hnorm1, hcurl2, hax⟩

end CovariantWalshFloorTwo

/-! ## Section 4 (`PB4`): `killingRatio (E_8) = 1` & Positivity of the Adjoint Casimir vs `U(1)` -/

section E8KillingRatioAndHaarTrace

private lemma frobInner_adMatC_eq_sixty (x y : E8Compact) :
    frobInner (adMatC x) (adMatC y) = 60 * e8Inner x y := by
  unfold frobInner
  rw [adMatC_skew x, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have htr : ((adMatC x * adMatC y).trace).re = (adMatR x * adMatR y).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
      adMatC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htr]
  have hk' : (adMatR x * adMatR y).trace = _root_.killingForm ℝ E8Compact x y := by
    rw [_root_.killingForm_apply_apply]
    unfold adMatR
    rw [← LinearMap.toMatrix_comp e8Fin248Basis e8Fin248Basis e8Fin248Basis,
      LinearMap.trace_eq_matrix_trace ℝ e8Fin248Basis]
  rw [hk', e8Compact_killingForm_eq_neg_sixty]
  ring

/-- **PB4a (`killingRatio_e8_eq_one`):**
    On `E8CompactGroup ≤ U(248)` (`e8IsCompactConnectedSimpleLieGroup`), `killingRatio = 1`,
    complementing `killingRatio_su2_eq_four` (`= 4`) and `SU(3)` (`= 6`). -/
theorem killingRatio_e8_eq_one :
    killingRatio e8IsCompactConnectedSimpleLieGroup = 1 := by
  -- Step 1: Work on `e8Subgroup` (`Fin 248`) first so all matrix dimensions are manifestly `248`:
  have hmem_sub : ∀ x : E8Compact,
      ((1 / Real.sqrt 60 : ℝ) • adMatC x) ∈ lieTangent e8Subgroup isClosed_e8Subgroup := fun x ↦
    (lieTangent e8Subgroup isClosed_e8Subgroup).smul_mem _
      ((SetLike.ext_iff.mp lieTangent_e8Subgroup_eq (adMatC x)).mpr ⟨x, rfl⟩)
  let e_sub : Fin 248 → lieTangent e8Subgroup isClosed_e8Subgroup :=
    fun i ↦ ⟨(1 / Real.sqrt 60 : ℝ) • adMatC (e8Fin248Basis i), hmem_sub (e8Fin248Basis i)⟩
  have hs60_sq : (1 / Real.sqrt 60 : ℝ) * (1 / Real.sqrt 60 : ℝ) * 60 = 1 := by
    have hsq : Real.sqrt 60 * Real.sqrt 60 = 60 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 60 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hspan_sub : ∀ w : lieTangent e8Subgroup isClosed_e8Subgroup,
      w.1 = linComb e_sub (fun i ↦ frobInner (e_sub i).1 w.1) := by
    intro w
    rcases (SetLike.ext_iff.mp lieTangent_e8Subgroup_eq w.1).mp w.2 with ⟨x, hx⟩
    rw [← hx]
    unfold linComb
    have hterm : ∀ i : Fin 248,
        frobInner (e_sub i).1 (adMatC x) • (e_sub i).1 =
          adMatC (e8Fin248Equiv x i • e8Fin248Basis i) := by
      intro i
      dsimp only [e_sub]
      rw [frobInner_smul_left, frobInner_adMatC_eq_sixty, e8Inner_basis_left,
        smul_smul, map_smul]
      congr 1
      linear_combination (e8Fin248Equiv x i) * hs60_sq
    simp_rw [hterm, ← map_sum]
    congr 1
    apply e8Fin248Equiv.injective
    ext k
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e8Fin248Equiv_basis]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  set X₀ : Matrix (Fin 248) (Fin 248) ℂ := adMatC (e8Fin248Basis 0)
  have hX₀_sub : X₀ ∈ lieTangent e8Subgroup isClosed_e8Subgroup :=
    (SetLike.ext_iff.mp lieTangent_e8Subgroup_eq X₀).mpr ⟨e8Fin248Basis 0, rfl⟩
  have had_sub : adMat e_sub X₀ = adMatR (e8Fin248Basis 0) := by
    ext i j
    unfold adMat
    dsimp only [e_sub, X₀]
    have hcomm : adMatC (e8Fin248Basis 0) * ((1 / Real.sqrt 60 : ℝ) • adMatC (e8Fin248Basis j)) -
        ((1 / Real.sqrt 60 : ℝ) • adMatC (e8Fin248Basis j)) * adMatC (e8Fin248Basis 0) =
      (1 / Real.sqrt 60 : ℝ) • adMatC ⁅e8Fin248Basis 0, e8Fin248Basis j⁆ := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← adMatC_commutator]
    rw [hcomm, frobInner_smul_left, frobInner_smul_right, frobInner_adMatC_eq_sixty,
      e8Inner_basis_left]
    have hentry : e8Fin248Equiv ⁅e8Fin248Basis 0, e8Fin248Basis j⁆ i =
        adMatR (e8Fin248Basis 0) i j := by
      rw [← adMatR_mulVec, e8Fin248Equiv_basis, Matrix.mulVec_single_one]
      rfl
    rw [hentry]
    linear_combination (adMatR (e8Fin248Basis 0) i j) * hs60_sq
  have he0 : e8Inner (e8Fin248Basis 0) (e8Fin248Basis 0) = 1 := by
    rw [e8Inner_basis_left, e8Fin248Equiv_basis]; simp
  have hkill_sub : killingBilinear e_sub X₀ X₀ = 60 := by
    rw [killingBilinear_eq_neg_trace_adMat (fun _ hW ↦ lieTangent_skew hW)
      (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB) e_sub hspan_sub hX₀_sub, had_sub]
    have hk2 : (adMatR (e8Fin248Basis 0) * adMatR (e8Fin248Basis 0)).trace =
        _root_.killingForm ℝ E8Compact (e8Fin248Basis 0) (e8Fin248Basis 0) := by
      rw [_root_.killingForm_apply_apply]
      unfold adMatR
      rw [← LinearMap.toMatrix_comp e8Fin248Basis e8Fin248Basis e8Fin248Basis,
        LinearMap.trace_eq_matrix_trace ℝ e8Fin248Basis]
    rw [hk2, e8Compact_killingForm_eq_neg_sixty, he0]
    norm_num
  have hfrob_sub : frobInner X₀ X₀ = 60 := by
    dsimp only [X₀]
    rw [frobInner_adMatC_eq_sixty, he0]
    norm_num
  -- Step 2: Transfer `e_sub` to `carrierRange e8IsCompactConnectedSimpleLieGroup`:
  let L := e8IsCompactConnectedSimpleLieGroup
  have hmem_to_sub : ∀ u : unitaryGroup (Fin 248) ℂ, u ∈ carrierRange L ↔ u ∈ e8Subgroup := fun u ↦
    ⟨by rintro ⟨g, rfl⟩; exact g.2, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩
  have htan_iff : ∀ M : Matrix (Fin 248) (Fin 248) ℂ,
      M ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) ↔
        M ∈ lieTangent e8Subgroup isClosed_e8Subgroup := fun M ↦
    ⟨fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_to_sub _).mp (hexp t)⟩,
     fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_to_sub _).mpr (hexp t)⟩⟩
  let e_e8 : Fin 248 → lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    fun i ↦ ⟨(e_sub i).1, (htan_iff _).mpr (e_sub i).2⟩
  have hspan_e8 : ∀ w : lieTangent (carrierRange L) (isClosed_carrierRange L),
      w.1 = linComb e_e8 (fun i ↦ frobInner (e_e8 i).1 w.1) :=
    fun w ↦ hspan_sub ⟨w.1, (htan_iff _).mp w.2⟩
  have hX₀_mem : X₀ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    (htan_iff X₀).mpr hX₀_sub
  have hprop := killingBilinear_eq_killingRatio L e_e8 hspan_e8 hX₀_mem hX₀_mem
  have hk_eq : killingBilinear e_e8 X₀ X₀ = 60 := hkill_sub
  have hf_eq : @frobInner L.repDim X₀ X₀ = 60 := hfrob_sub
  rw [hk_eq, hf_eq] at hprop
  linarith

/-- **PB4b (`adjointCasimirSq_pos_on_simple_and_zero_on_commutative`): A LIE-ALGEBRA STATEMENT.**
    For every `(G, L : IsCompactConnectedSimpleLieGroup G)`: `0 < afOneLoopStep13 G L`; for every
    non-zero `X ∈ lieTangent (carrierRange L)`,
    `(1/12) * adjointCasimirSq (canonicalLieBasis L) X = (1/12) * killingRatio L * frobNorm X ^ 2`
    and it is strictly positive; and on any commutative matrix Lie subalgebra (`U(1)` foil)
    `adjointCasimirSq = 0` identically.

    What it is not: a statement about the Haar measure.  No Haar measure, no chart of the group and
    no Jacobian is in it.  That `(1/12) * adjointCasimirSq` is the second-order coefficient of the
    Haar density in exponential coordinates is NOT proved here, and the chart theorem for the Haar
    measure (for `SU(2)`: the density `(sin r / r)^2` on the ball of radius `π`) is not in this
    library; only the Weyl formula for class functions is. -/
theorem adjointCasimirSq_pos_on_simple_and_zero_on_commutative
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < afOneLoopStep13 G L ∧
    (∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), X ≠ 0 →
      (1 / 12 : ℝ) * adjointCasimirSq (canonicalLieBasis L) X =
        (1 / 12 : ℝ) * killingRatio L * frobNorm X ^ 2 ∧
      0 < (1 / 12 : ℝ) * adjointCasimirSq (canonicalLieBasis L) X) ∧
    (∀ {d k : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
       (hcomm : ∀ A ∈ V, ∀ B ∈ V, A * B = B * A) (e : Fin k → V) (X : Matrix (Fin d) (Fin d) ℂ),
       X ∈ V → (1 / 12 : ℝ) * adjointCasimirSq e X = 0) := by
  refine ⟨(afOneLoopStep13_pos G L).1, fun X hX hXne ↦ ?_, fun V hcomm e X hX ↦ ?_⟩
  · have heq := adjointCasimirSq_eq_killingRatio L (canonicalLieBasis L) (span_canonicalLieBasis L) hX
    have hfn_pos : 0 < frobNorm X := by
      rcases (frobNorm_nonneg X).eq_or_lt with h0 | hpos
      · exfalso; exact hXne (frobNorm_eq_zero.mp h0.symm)
      · exact hpos
    have hkr_pos := killingRatio_pos L
    refine ⟨by rw [heq]; ring, ?_⟩
    rw [heq]
    positivity
  · rw [abelian_adjointCasimirSq_zero V hcomm e hX, mul_zero]

end E8KillingRatioAndHaarTrace

/-! ## Section 5 (`PB5`): `171,366`-Plaquette `13^4` Collar Sharp `8 d_𝔤` Union Bound & Zero-Cut `BDD2` UV Budget -/

section CollarUnionAndZeroCutBDD2

/-- Finite union bound on `wilsonProb4D`. -/
lemma wilsonProb4D_biUnion_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {ι : Type*} (S : Finset ι) (E : ι → Set (Link4D N → G))
    (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    wilsonProb4D G s β N {U | ∃ i ∈ S, U ∈ E i} ≤
      ∑ i ∈ S, wilsonProb4D G s β N (E i) := by
  classical
  unfold wilsonProb4D
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β N).le
  have hW_int := integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)
  have hmeas_union : MeasurableSet {U : Link4D N → G | ∃ i ∈ S, U ∈ E i} := by
    have heq : {U : Link4D N → G | ∃ i ∈ S, U ∈ E i} = ⋃ i ∈ S, E i := by
      ext U; simp
    rw [heq]
    exact S.measurableSet_biUnion hE
  have hint_rhs : Integrable (fun U : Link4D N → G ↦
      ∑ i ∈ S, (E i).indicator (wilsonBoltzmann4D s β) U) (linkHaar4D G N) :=
    integrable_finsetSum S fun i hi ↦ hW_int.indicator (hE i hi)
  have hmono := integral_mono (hW_int.indicator hmeas_union) hint_rhs fun U ↦ by
    by_cases hU : U ∈ {U : Link4D N → G | ∃ i ∈ S, U ∈ E i}
    · rw [Set.indicator_of_mem hU]
      obtain ⟨i₀, hi₀S, hi₀U⟩ := hU
      have h1 : wilsonBoltzmann4D s β U = (E i₀).indicator (wilsonBoltzmann4D s β) U :=
        (Set.indicator_of_mem hi₀U _).symm
      rw [h1]
      exact Finset.single_le_sum (f := fun i ↦ (E i).indicator (wilsonBoltzmann4D s β) U)
        (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U) hi₀S
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U
  exact hmono.trans (le_of_eq (integral_finsetSum S fun i hi ↦ hW_int.indicator (hE i hi)))

/-- **PB5a (`simple_collar13_plaquette_union_largeField_evenBox`):**
    On every even-side box `N` (`∀ μ, N μ = 2 * n μ`) and every finite collar/footprint `S` of at most
    `6 * 13 ^ 4 = 171,366` plaquettes, the joint large-field event on `wilsonProb4D` and any bounded
    observable split on `ymExpect4D` decay with the sharp Lie-algebra exponent `8 * simpleLieDim L`. -/
theorem simple_collar13_plaquette_union_largeField_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    6 * 13 ^ 4 = 171366 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ (S : Finset (Plaquette4D N)), S.card ≤ 6 * 13 ^ 4 →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (δ : ℝ),
        wilsonProb4D G L.carrier.wilsonPlaq β N
            {U | ∃ p ∈ S, δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          171366 * C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) ∧
        ∀ {F w : (Link4D N → G) → ℝ} {M_F : ℝ},
          Continuous F → Continuous w →
          (∀ U, |F U| ≤ M_F) → (∀ U, 0 ≤ w U ∧ w U ≤ 1) →
          (∀ U, (∀ p ∈ S, (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) < δ) → w U = 1) →
          |ymExpect4D G L.carrier.wilsonPlaq β N F -
              ymExpect4D G L.carrier.wilsonPlaq β N (fun U ↦ F U * w U)| ≤
            M_F * (171366 * C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) := by
  have h171 : 6 * 13 ^ 4 = 171366 := by decide
  obtain ⟨C_rate, hC_pos, hsingle⟩ := simple_lie_plaquette_largeField_evenBox L
  refine ⟨h171, C_rate, hC_pos, fun {N} _ n hN S hScard {β} hβ δ ↦ ?_⟩
  have hs_cont : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  let E : Plaquette4D N → Set (Link4D N → G) :=
    fun p ↦ {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hE_meas : ∀ p ∈ S, MeasurableSet (E p) := fun p _ ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hunion : wilsonProb4D G L.carrier.wilsonPlaq β N {U | ∃ p ∈ S, U ∈ E p} ≤
      171366 * C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) := by
    have h1 := wilsonProb4D_biUnion_le hs_cont β S E hE_meas
    have h2 : ∑ p ∈ S, wilsonProb4D G L.carrier.wilsonPlaq β N (E p) ≤
        (S.card : ℝ) * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) := by
      calc ∑ p ∈ S, wilsonProb4D G L.carrier.wilsonPlaq β N (E p)
          ≤ ∑ _p ∈ S, (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) :=
            Finset.sum_le_sum fun p _ ↦ hsingle n hN hβ p δ
        _ = (S.card : ℝ) * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.card : ℝ) ≤ 171366 := by
      rw [h171] at hScard
      exact_mod_cast hScard
    have hterm_nn : 0 ≤ C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) := by
      have hβ0 : 0 ≤ β := by linarith
      positivity
    calc wilsonProb4D G L.carrier.wilsonPlaq β N {U | ∃ p ∈ S, U ∈ E p}
        ≤ (S.card : ℝ) * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) := h1.trans h2
      _ ≤ 171366 * (C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) :=
          mul_le_mul_of_nonneg_right hcard_le hterm_nn
      _ = 171366 * C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) := by ring
  refine ⟨hunion, fun {F w M_F} hFc hwc hFM hw01 hw_small ↦ ?_⟩
  have hM_nn : 0 ≤ M_F := (abs_nonneg _).trans (hFM (fun _ ↦ 1))
  set Ω_bad : Set (Link4D N → G) := {U | ∃ p ∈ S, U ∈ E p}
  have hΩ_meas : MeasurableSet Ω_bad := by
    classical
    have heq : Ω_bad = ⋃ p ∈ S, E p := by ext U; simp [Ω_bad]
    rw [heq]
    exact S.measurableSet_biUnion hE_meas
  have hZ_pos := wilsonPartition4D_pos G hs_cont β N
  have hW_cont := continuous_wilsonBoltzmann4D G (N := N) hs_cont β
  have hW_int := integrable_continuous_linkHaar4D G hW_cont
  have hF_int : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hW_cont.mul hFc)
  have hFw_int : Integrable (fun U ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F U * w U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hW_cont.mul (hFc.mul hwc))
  unfold ymExpect4D
  rw [← sub_div, abs_div, abs_of_pos hZ_pos]
  have hnum : |∫ U, wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U ∂(linkHaar4D G N) -
        ∫ U, wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F U * w U) ∂(linkHaar4D G N)| ≤
      M_F * ∫ U, Ω_bad.indicator (wilsonBoltzmann4D L.carrier.wilsonPlaq β) U ∂(linkHaar4D G N) := by
    rw [← integral_sub hF_int hFw_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm
      (fun U : Link4D N → G ↦ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U -
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F U * w U))).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hF_int.sub hFw_int).norm ((hW_int.indicator hΩ_meas).const_mul M_F) fun U ↦ ?_
    change ‖wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U -
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F U * w U)‖ ≤
      M_F * Ω_bad.indicator (wilsonBoltzmann4D L.carrier.wilsonPlaq β) U
    rw [Real.norm_eq_abs]
    have hfactor : wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U -
        wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F U * w U) =
      wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U * (1 - w U) := by ring
    have hwb_pos : 0 < wilsonBoltzmann4D L.carrier.wilsonPlaq β U := Real.exp_pos _
    rw [hfactor, abs_mul, abs_mul, abs_of_pos hwb_pos,
      abs_of_nonneg (by linarith [(hw01 U).2] : 0 ≤ 1 - w U)]
    by_cases hU : U ∈ Ω_bad
    · rw [Set.indicator_of_mem hU]
      have h1w : 1 - w U ≤ 1 := by linarith [(hw01 U).1]
      calc wilsonBoltzmann4D L.carrier.wilsonPlaq β U * |F U| * (1 - w U)
          ≤ wilsonBoltzmann4D L.carrier.wilsonPlaq β U * M_F * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hFM U) hwb_pos.le) h1w
              (by linarith [(hw01 U).2]) (mul_nonneg hwb_pos.le hM_nn)
        _ = M_F * wilsonBoltzmann4D L.carrier.wilsonPlaq β U := by ring
    · rw [Set.indicator_of_notMem hU]
      have hall_lt : ∀ p ∈ S, (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) < δ := by
        intro p hp
        by_contra hge
        exact hU ⟨p, hp, not_lt.mp hge⟩
      rw [hw_small U hall_lt, sub_self, mul_zero, mul_zero]
  calc |∫ U, wilsonBoltzmann4D L.carrier.wilsonPlaq β U * F U ∂(linkHaar4D G N) -
          ∫ U, wilsonBoltzmann4D L.carrier.wilsonPlaq β U * (F U * w U) ∂(linkHaar4D G N)| /
        wilsonPartition4D G L.carrier.wilsonPlaq β N
      ≤ (M_F * ∫ U, Ω_bad.indicator (wilsonBoltzmann4D L.carrier.wilsonPlaq β) U ∂(linkHaar4D G N)) /
          wilsonPartition4D G L.carrier.wilsonPlaq β N :=
        div_le_div_of_nonneg_right hnum hZ_pos.le
    _ = M_F * wilsonProb4D G L.carrier.wilsonPlaq β N Ω_bad := by
        unfold wilsonProb4D; ring
    _ ≤ M_F * (171366 * C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ))) :=
        mul_le_mul_of_nonneg_left hunion hM_nn

/-- Inverse-cube erosion telescoping along `B (k + 1) ≤ B k - δ_step` (`0 < δ_step`, `0 < β_*`). -/
theorem inv_cube_sum_along_erosion_le
    {B : ℕ → ℝ} {β_star δ_step C_3 : ℝ} (r : ℕ)
    (hβ_pos : 0 < β_star) (hδ_pos : 0 < δ_step) (hC3_nn : 0 ≤ C_3)
    (herode : ∀ k < r, B (k + 1) ≤ B k - δ_step)
    (hlast : 0 < r → β_star ≤ B (r - 1)) :
    (∑ k ∈ Finset.range r, C_3 / (B k) ^ 3) ≤
      C_3 * (1 / β_star ^ 3 + 1 / (2 * δ_step * β_star ^ 2)) := by
  have hfloor := backward_coupling_floor_of_erosion herode hlast
  suffices h1 : ∀ n : ℕ, (∑ j ∈ Finset.range n, 1 / (β_star + (j : ℝ) * δ_step) ^ 3) ≤
      1 / β_star ^ 3 + 1 / (2 * δ_step * β_star ^ 2) by
    have hstep_le : ∀ k ∈ Finset.range r,
        1 / (B k) ^ 3 ≤ 1 / (β_star + ((r - 1 - k : ℕ) : ℝ) * δ_step) ^ 3 := by
      intro k hk
      have hk_lt : k < r := Finset.mem_range.mp hk
      have hlo_pos : 0 < β_star + ((r - 1 - k : ℕ) : ℝ) * δ_step := by positivity
      exact one_div_le_one_div_of_le (pow_pos hlo_pos 3)
        (pow_le_pow_left₀ hlo_pos.le (hfloor k hk_lt) 3)
    have hrev : (∑ k ∈ Finset.range r, 1 / (β_star + ((r - 1 - k : ℕ) : ℝ) * δ_step) ^ 3) =
        ∑ j ∈ Finset.range r, 1 / (β_star + (j : ℝ) * δ_step) ^ 3 := by
      refine Finset.sum_bij (fun k _ ↦ r - 1 - k)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
        (fun j hj ↦ ⟨r - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ ↦ rfl)
    calc (∑ k ∈ Finset.range r, C_3 / (B k) ^ 3)
        = C_3 * ∑ k ∈ Finset.range r, 1 / (B k) ^ 3 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ C_3 * ∑ k ∈ Finset.range r, 1 / (β_star + ((r - 1 - k : ℕ) : ℝ) * δ_step) ^ 3 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_le) hC3_nn
      _ = C_3 * ∑ j ∈ Finset.range r, 1 / (β_star + (j : ℝ) * δ_step) ^ 3 := by rw [hrev]
      _ ≤ C_3 * (1 / β_star ^ 3 + 1 / (2 * δ_step * β_star ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1 r) hC3_nn
  intro n
  rcases n with _ | m
  · simp; positivity
  · have hsplit : (∑ j ∈ Finset.range (m + 1), 1 / (β_star + (j : ℝ) * δ_step) ^ 3) =
        1 / β_star ^ 3 + ∑ i ∈ Finset.range m, 1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 3 := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit]
    have htel_term : ∀ i : ℕ,
        1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 3 ≤
          (1 / (2 * δ_step)) *
            (1 / (β_star + (i : ℝ) * δ_step) ^ 2 -
              1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 2) := by
      intro i
      set x : ℝ := β_star + (i : ℝ) * δ_step
      have hx_pos : 0 < x := by dsimp [x]; positivity
      have hx1_eq : β_star + ((i + 1 : ℕ) : ℝ) * δ_step = x + δ_step := by
        dsimp [x]; push_cast; ring
      rw [hx1_eq]
      have hx1_pos : 0 < x + δ_step := by linarith
      have hrhs_eq : (1 / (2 * δ_step)) * (1 / x ^ 2 - 1 / (x + δ_step) ^ 2) =
          (2 * x + δ_step) / (2 * x ^ 2 * (x + δ_step) ^ 2) := by
        have hd_ne : δ_step ≠ 0 := hδ_pos.ne'
        have hx_ne : x ≠ 0 := hx_pos.ne'
        have hx1_ne : x + δ_step ≠ 0 := hx1_pos.ne'
        field_simp [hd_ne, hx_ne, hx1_ne]
        ring
      rw [hrhs_eq, div_le_div_iff₀ (pow_pos hx1_pos 3) (by positivity)]
      nlinarith [mul_pos hx_pos hδ_pos, sq_pos_of_pos hδ_pos, sq_pos_of_pos hx1_pos]
    have htel_sum : ∀ k : ℕ,
        (∑ i ∈ Finset.range k,
          (1 / (β_star + (i : ℝ) * δ_step) ^ 2 -
            1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 2)) =
          1 / β_star ^ 2 - 1 / (β_star + (k : ℝ) * δ_step) ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have htail_le : (∑ i ∈ Finset.range m, 1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 3) ≤
        1 / (2 * δ_step * β_star ^ 2) := by
      calc (∑ i ∈ Finset.range m, 1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 3)
          ≤ ∑ i ∈ Finset.range m, (1 / (2 * δ_step)) *
              (1 / (β_star + (i : ℝ) * δ_step) ^ 2 -
                1 / (β_star + ((i + 1 : ℕ) : ℝ) * δ_step) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ htel_term i
        _ = (1 / (2 * δ_step)) * (1 / β_star ^ 2 - 1 / (β_star + (m : ℝ) * δ_step) ^ 2) := by
            rw [← Finset.mul_sum, htel_sum m]
        _ ≤ (1 / (2 * δ_step)) * (1 / β_star ^ 2) := by
            have hpos_m : 0 ≤ 1 / (β_star + (m : ℝ) * δ_step) ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / (2 * δ_step * β_star ^ 2) := by ring
    linarith

/-- **PB5b (`recursion_169_bound_and_defect_telescope_and_numeric_budget`): THREE SCALAR FACTS.**
    1. A real sequence with `|c (k + 1)| ≤ (1 / 169) * |c k| + C_sym` and `c 0 = 0` stays under
       `(169 / 168) * C_sym` at every `k : ℕ`;
    2. `BDD2` (`multi_step_blocking_defect_telescope`) at `θ₁ = 0`, `θ₂ = 0`: for two abstract positive
       sequences `Z1`, `Z2` obeying the two recursions of the statement, the `r`-step defect is
       bounded by `∑_{k < r} η_poly k`;
    3. For `δ_step ≥ 11 / 100`, `1 / 144^3 + 1 / (2 * δ_step * 144^2) < 3 / 1600`.

    What it is not: a statement about Symanzik couplings or about a partition function of the
    lattice.  No Symanzik coupling is an object of this library; `c`, `Z1`, `Z2` are arbitrary real
    sequences, and that the lattice supplies sequences obeying these recursions is not proved. -/
theorem recursion_169_bound_and_defect_telescope_and_numeric_budget :
    (∀ (c : ℕ → ℝ) {C_sym : ℝ}, 0 ≤ C_sym → c 0 = 0 →
      (∀ k : ℕ, |c (k + 1)| ≤ (1 / 169 : ℝ) * |c k| + C_sym) →
      ∀ k : ℕ, |c k| ≤ (169 / 168 : ℝ) * C_sym) ∧
    (∀ (r : ℕ) (Z1 Z2 c n1 n2 δ1 δ2 η_poly : ℕ → ℝ),
      (∀ k ≤ r, 0 < Z1 k) → (∀ k ≤ r, 0 < Z2 k) →
      (∀ k < r, n2 k = 2 * n1 k) →
      (∀ k < r, |2 * δ1 k - δ2 k| ≤ η_poly k) →
      (∀ k < r, Z1 (k + 1) = Real.exp (c k * n1 k) * (Z1 k * Real.exp (δ1 k))) →
      (∀ k < r, Z2 (k + 1) = Real.exp (c k * n2 k) * (Z2 k * Real.exp (δ2 k))) →
      2 * Real.log (Z1 0) - Real.log (Z2 0) ≤
        (2 * Real.log (Z1 r) - Real.log (Z2 r)) + ∑ k ∈ Finset.range r, η_poly k) ∧
    (∀ {δ_step : ℝ}, (11 / 100 : ℝ) ≤ δ_step →
      1 / (144 : ℝ) ^ 3 + 1 / (2 * δ_step * (144 : ℝ) ^ 2) < 3 / 1600) := by
  refine ⟨fun c {C_sym} hCsym hc0 hstep k ↦ ?_, fun r Z1 Z2 c n1 n2 δ1 δ2 η_poly hZ1 hZ2 hn hpoly hs1 hs2 ↦ ?_,
    fun {δ_step} hδ ↦ ?_⟩
  · induction k with
    | zero => rw [hc0, abs_zero]; positivity
    | succ k ih =>
      calc |c (k + 1)| ≤ (1 / 169 : ℝ) * |c k| + C_sym := hstep k
        _ ≤ (1 / 169 : ℝ) * ((169 / 168 : ℝ) * C_sym) + C_sym := by linarith
        _ = (169 / 168 : ℝ) * C_sym := by ring
  · have h := multi_step_blocking_defect_telescope r Z1 Z2 (fun _ ↦ 0) (fun _ ↦ 0) c n1 n2 δ1 δ2 η_poly
      hZ1 hZ2 (fun _ _ ↦ ⟨le_rfl, by norm_num⟩) (fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩) hn hpoly
      (fun k hk ↦ by simpa using hs1 k hk) (fun k hk ↦ by simpa using hs2 k hk)
    simpa using h
  · have hpos1 : (0 : ℝ) < 2 * (11 / 100 : ℝ) * (144 : ℝ) ^ 2 := by norm_num
    have hle : 1 / (2 * δ_step * (144 : ℝ) ^ 2) ≤ 1 / (2 * (11 / 100 : ℝ) * (144 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hpos1 (by nlinarith)
    have hnum : 1 / (144 : ℝ) ^ 3 + 1 / (2 * (11 / 100 : ℝ) * (144 : ℝ) ^ 2) < 3 / 1600 := by
      norm_num
    linarith

end CollarUnionAndZeroCutBDD2

end

end Aperanton.PolymerSoftBlockAndCovariantWalsh4D

#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.coarseBoltzmann4D_softBlockKer_pos
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.decoration_softBlockKer_pos
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.exp_polymerRem_softBlockKer
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.dblSite4D_add_even
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.pathBlockConf_shift_covariant
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.coarseBoltzmann4D_and_decoration_pathBlock_shift_inv
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.hasDerivAt_log_tiltedPartition4D
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.decoration_defect_eq_intervalIntegral
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.tilted_bulk_sum_cancels_exact
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.swapDefect4D_le_of_tilted_polymer_shift
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.optical_walshW_ge_two
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.cellMean_walsh_curl_ge_two_normSq
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.covariant8_walsh_curl_ge_two_normSq
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.covariant_walsh_floor_two_sharp_and_beats_axial
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.killingRatio_e8_eq_one
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.adjointCasimirSq_pos_on_simple_and_zero_on_commutative
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.simple_collar13_plaquette_union_largeField_evenBox
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.inv_cube_sum_along_erosion_le
#print axioms Aperanton.PolymerSoftBlockAndCovariantWalsh4D.recursion_169_bound_and_defect_telescope_and_numeric_budget
