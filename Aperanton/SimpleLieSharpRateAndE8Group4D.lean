/-
  Aperanton/SimpleLieSharpRateAndE8Group4D.lean -- Sharp `β^(8 d_𝔤)` Lie-Algebra Plaquette Rate
  for All Simple Groups and Compact `Ad(E_8) ≤ U(248)` Lie-Group Closure (`Step B2` / `Wall 5a`).

  Page (committed strictly prior to this organ at `b865c89a49`):
    `DOCS/III-SIMPLE-LIE-SHARP-RATE-AND-E8-GROUP-4D-PREREGISTRATION.md`

  Proves `SL1`–`SL5` with zero `sorry`, zero custom `axiom`, and zero `native_decide`:
  * `SL1` (`simple_lie_ball_mass_ge`, `simple_lie_rate_of_ballMoment`): transfers
    `haarBall_lower_regular` along `probHaar_map_carrierOnto` to obtain the intrinsic Lie-algebra
    Haar ball lower bound `C_ball * r ^ d_𝔤` and the box-free `β ^ (8 * d_𝔤)` rate step.
  * `SL2` (`simple_lie_exp_plaquette_deficit_le_evenBox`, `simple_lie_plaquette_largeField_evenBox`):
    upgrades the representation-grid exponent `16 d^2` (`CarrierSmallBallRate4D`) to the sharp
    intrinsic Lie-algebra exponent `8 * d_𝔤` across every `(G, L : IsCompactConnectedSimpleLieGroup G)`
    on every box of four even sides.
  * `SL3` (`E8CompactGroup`, `connectedSpace_e8CompactGroup`, `lieTangent_e8Subgroup_eq`,
    `finrank_lieTangent_e8Subgroup`): constructs the compact connected matrix Lie group
    `E8CompactGroup ≤ U(248)` from `E8Compact`, proves every derivation of `E8Compact` is inner,
    and proves `lieTangent e8Subgroup isClosed_e8Subgroup = e8MatrixLieAlg` (`finrank = 248`).
  * `SL4` (`e8FundRep_isSubspaceIrreducible`, `e8CompactGroup_center_eq_bot`,
    `e8CompactGroup_normal_dichotomy`, `e8Adjoint_isSimpleGroup`): proves `ℂ`-irreducibility on
    `ℂ^{248}`, center triviality (`Nat.card = 1`), and abstract normal-subgroup simplicity via the
    `248`-factor commutator-product Banach contraction.
  * `SL5` (`e8IsCompactConnectedSimpleLieGroup`, `e8FaithfulGaugeCarrier`,
    `e8_sharp_vs_grid_exponent`, `so2_not_compactConnectedSimpleLieGroup`): seals Wall 5a.

  Honest scope (Law 51): `W = 0` classical Haar-ball volume scaling and compact `Ad(E_8)` group
  simplicity. `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/
import Aperanton.CarrierSmallBallRate4D
import Aperanton.SimpleLieKillingCasimir4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.E8JacobiAndCompactKilling4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology Matrix Finset
open scoped Nat BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.WeakCouplingFloor4D
open Aperanton.EvenBoxPlaquetteChessboard4D Aperanton.CarrierSmallBallRate4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D Aperanton.E8JacobiAndCompactKilling4D

namespace Aperanton.SimpleLieSharpRateAndE8Group4D

noncomputable section

/-! ## Section 1 (`SL1` & `SL2`): Sharp `β^(8 d_𝔤)` Lie-Algebra Plaquette Rate on Every Even-Side Box -/

section SharpLieRate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Intrinsic Lie-algebra dimension `d_𝔤 = finrank ℝ (lieTangent (carrierRange L))` of `(G, L)`. -/
def simpleLieDim (L : IsCompactConnectedSimpleLieGroup G) : ℕ :=
  Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L))

/-- Exact Frobenius-deficit identity `2 * (L.repDim - L.carrier.wilsonPlaq g) = frobNorm (u - 1)^2`
    relating `wilsonPlaq` on `G` to `frobNorm` on `carrierRange L`. -/
lemma two_wilsonPlaq_deficit_eq_frobNorm_sq (L : IsCompactConnectedSimpleLieGroup G) (g : G) :
    2 * ((L.repDim : ℝ) - L.carrier.wilsonPlaq g) =
      frobNorm (((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 := by
  have h1 : L.carrier.wilsonPlaq g = charPlaq G L.carrier.rep g := rfl
  have h2 := two_deficit_eq L.carrier.rep (1 : G) g
  rw [inv_one, one_mul, ← h1] at h2
  rw [h2, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : ((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j =
      L.carrier.rep.ρ g i j := rfl
  have hone : L.carrier.rep.ρ (1 : G) i j = (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) i j := by
    rw [L.carrier.rep.ρ_one]
  rw [Complex.normSq_apply, Matrix.sub_apply, hval, hone, Complex.sub_re, Complex.sub_im]

/-- **SL1a (`simple_lie_ball_mass_ge`):** Intrinsic Lie-algebra Haar small-ball lower bound on `G`:
    there exists `C_ball > 0` such that for all `0 < r ≤ 1`,
    `C_ball * r ^ simpleLieDim L ≤ ((probHaar G) {g | L.repDim - L.carrier.wilsonPlaq g < r ^ 2}).toReal`. -/
theorem simple_lie_ball_mass_ge (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_ball : ℝ, 0 < C_ball ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_ball * r ^ simpleLieDim L ≤
        ((probHaar G) {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2}).toReal := by
  obtain ⟨C_lo, hClo_pos, hlo⟩ :=
    haarBall_lower_regular (carrierRange L) (isClosed_carrierRange L)
  refine ⟨C_lo / (2 : ℝ) ^ simpleLieDim L, div_pos hClo_pos (by positivity), fun r hr0 hr1 ↦ ?_⟩
  have hr_half0 : 0 < r / 2 := by linarith
  have hr_half1 : r / 2 ≤ 1 := by linarith
  have hball := hlo (r / 2) hr_half0 hr_half1
  have hsub : (carrierOnto L) ⁻¹' haarBall (carrierRange L) (r / 2) ⊆
      {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2} := by
    intro g hg
    change (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2
    change frobNorm (((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ≤ r / 2 at hg
    have hnn := frobNorm_nonneg (((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1)
    have hsq : frobNorm (((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 ≤
        (r / 2) ^ 2 := pow_le_pow_left₀ hnn hg 2
    have hr4 : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
    rw [hr4] at hsq
    have hdef := two_wilsonPlaq_deficit_eq_frobNorm_sq L g
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
    linarith
  have hm_onto : Measurable (carrierOnto L) := (continuous_carrierOnto L).measurable
  have hmeas_ball : MeasurableSet (haarBall (carrierRange L) (r / 2)) :=
    measurableSet_haarBall (carrierRange L) (r / 2)
  have hmap_eq : ((probHaar (carrierRange L)).real (haarBall (carrierRange L) (r / 2))) =
      ((probHaar G) ((carrierOnto L) ⁻¹' haarBall (carrierRange L) (r / 2))).toReal := by
    rw [MeasureTheory.measureReal_def, ← probHaar_map_carrierOnto L,
      Measure.map_apply hm_onto hmeas_ball]
  have hmono : ((probHaar G) ((carrierOnto L) ⁻¹' haarBall (carrierRange L) (r / 2))).toReal ≤
      ((probHaar G) {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top (probHaar G) _) (measure_mono hsub)
  have halg : C_lo / (2 : ℝ) ^ simpleLieDim L * r ^ simpleLieDim L =
      C_lo * (r / 2) ^ simpleLieDim L := by
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
  unfold simpleLieDim at halg ⊢
  rw [halg]
  exact (hball.trans_eq hmap_eq).trans hmono

/-- **SL1b (`simple_lie_rate_of_ballMoment`):** Box-free sharp `β ^ (8 * d_𝔤)` rate step from a
    small-ball lower bound of exponent `d_𝔤` evaluated at `r = 1 / √β` (`β ≥ 1`). -/
theorem simple_lie_rate_of_ballMoment (L : IsCompactConnectedSimpleLieGroup G)
    {C_ball : ℝ} (hC : 0 < C_ball)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_ball * r ^ simpleLieDim L ≤
        ((probHaar G) {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2}).toReal)
    {X β : ℝ} (hβ : 1 ≤ β)
    (hPC : ∀ r : ℝ, 0 < r → r ≤ 1 →
      X ≤ (((probHaar G) {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ^ 16 *
        Real.exp (24 * β * ((L.repDim : ℝ) - ((L.repDim : ℝ) - 16 * r ^ 2)))) :
    X ≤ (C_ball⁻¹ ^ 16 * Real.exp 384) * β ^ (8 * simpleLieDim L) := by
  have hβ0 : 0 < β := by linarith
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  set r : ℝ := 1 / Real.sqrt β
  have hr0 : 0 < r := div_pos zero_lt_one hsqrt
  have hr1 : r ≤ 1 := (div_le_one hsqrt).mpr hsqrt1
  have hr2 : r ^ 2 = 1 / β := by
    dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hPC' := hPC r hr0 hr1
  have hexp : 24 * β * ((L.repDim : ℝ) - ((L.repDim : ℝ) - 16 * r ^ 2)) = 384 := by
    have h1 : 24 * β * ((L.repDim : ℝ) - ((L.repDim : ℝ) - 16 * r ^ 2)) =
        384 * (β * r ^ 2) := by ring
    rw [h1, hr2, mul_one_div, div_self hβ0.ne', mul_one]
  rw [hexp] at hPC'
  have hv := hball r hr0 hr1
  have hv0 : 0 < C_ball * r ^ simpleLieDim L := mul_pos hC (pow_pos hr0 _)
  have hinv : (((probHaar G) {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ≤
      (C_ball * r ^ simpleLieDim L)⁻¹ := inv_anti₀ hv0 hv
  have hpow16 : (((probHaar G) {g : G | (L.repDim : ℝ) - L.carrier.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ^ 16 ≤
      ((C_ball * r ^ simpleLieDim L)⁻¹) ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hinv 16
  have hr_pow : ((r ^ simpleLieDim L)⁻¹) ^ 16 = β ^ (8 * simpleLieDim L) := by
    rw [← inv_pow, ← pow_mul, show simpleLieDim L * 16 = 2 * (8 * simpleLieDim L) by ring,
      pow_mul, inv_pow, hr2, one_div, inv_inv]
  have halg : ((C_ball * r ^ simpleLieDim L)⁻¹) ^ 16 * Real.exp 384 =
      (C_ball⁻¹ ^ 16 * Real.exp 384) * β ^ (8 * simpleLieDim L) := by
    rw [mul_inv, mul_pow, hr_pow]
    ring
  exact hPC'.trans ((mul_le_mul_of_nonneg_right hpow16 (Real.exp_pos _).le).trans_eq halg)

/-- **SL2a (`simple_lie_exp_plaquette_deficit_le_evenBox`):** For every `(G, L : IsCompactConnectedSimpleLieGroup G)`,
    there exists `C_rate > 0` (free of `N`, `n`, `p`, `β`, `θ`) such that on every box of four even
    sides and at every plaquette, `E[exp (θ (d - s (U_p)))] ≤ C_rate * β ^ (8 * simpleLieDim L)`
    for all `β ≥ 1` and `0 ≤ θ ≤ β`. -/
theorem simple_lie_exp_plaquette_deficit_le_evenBox (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β θ : ℝ}, 1 ≤ β → 0 ≤ θ → θ ≤ β → ∀ p : Plaquette4D N,
        ymExpect4D G L.carrier.wilsonPlaq β N
            (fun U ↦ Real.exp (θ * ((L.repDim : ℝ) -
              L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
          C_rate * β ^ (8 * simpleLieDim L) := by
  obtain ⟨C_ball, hC_pos, hball⟩ := simple_lie_ball_mass_ge L
  refine ⟨C_ball⁻¹ ^ 16 * Real.exp 384, by positivity,
    fun {N} _ n hN {β θ} hβ hθ0 hθβ p ↦ ?_⟩
  refine simple_lie_rate_of_ballMoment L hC_pos hball hβ fun r hr0 _ ↦ ?_
  have hplaq_eq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq_eq]
  have hW : IsOpen {g : G | (L.repDim : ℝ) - charPlaq G L.carrier.rep g < r ^ 2} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G L.carrier.rep)) continuous_const
  have h1W : (1 : G) ∈ {g : G | (L.repDim : ℝ) - charPlaq G L.carrier.rep g < r ^ 2} := by
    change (L.repDim : ℝ) - charPlaq G L.carrier.rep 1 < r ^ 2
    rw [charPlaq_one_dim, sub_self]
    exact sq_pos_of_pos hr0
  have hmax : ∀ g : G, charPlaq G L.carrier.rep g ≤ charPlaq G L.carrier.rep 1 := fun g ↦ by
    rw [charPlaq_one_dim]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G L.carrier.rep g)
  have hPC := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN
    (continuous_charPlaq G L.carrier.rep) (charPlaq_conj G L.carrier.rep)
    (charPlaq_inv G L.carrier.rep) hmax hW h1W
    (m := (L.repDim : ℝ) - 16 * r ^ 2)
    (fun a ha b hb c hc e he ↦ carrier_plaquette_floor L.carrier.rep ha hb hc he) hθ0 hθβ p
  rw [charPlaq_one_dim] at hPC
  exact hPC

/-- **SL2b (`simple_lie_plaquette_largeField_evenBox`):** Sharp `C_rate * β ^ (8 * simpleLieDim L) * exp (-(β * δ))`
    single-plaquette large-field bound on every box of four even sides for every
    `(G, L : IsCompactConnectedSimpleLieGroup G)`. -/
theorem simple_lie_plaquette_largeField_evenBox (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G L.carrier.wilsonPlaq β N
            {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) := by
  obtain ⟨C_rate, hC_pos, hexp_bound⟩ := simple_lie_exp_plaquette_deficit_le_evenBox L
  refine ⟨C_rate, hC_pos, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hmom := hexp_bound n hN hβ (by linarith : (0 : ℝ) ≤ β) le_rfl p
  have hplaq_eq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq G L.carrier.rep)
    β p (θ := β) (δ := δ) (K := C_rate * β ^ (8 * simpleLieDim L)) (by linarith)
    (by rw [charPlaq_one_dim, ← hplaq_eq]; exact hmom)
  rw [charPlaq_one_dim, ← hplaq_eq] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

end SharpLieRate

/-! ## Section 2 (`SL3`, Part 1): Euclidean `Fin 248` Coordinates, Adjoint Matrices, & Inner Derivations of `E8Compact` -/

lemma card_e8BasisIdx : Fintype.card E8BasisIdx = 248 := by
  have h := Module.finrank_eq_card_basis e8CompactBasis
  rw [finrank_e8Compact] at h
  exact h.symm

/-- Canonical index bijection `E8BasisIdx ≃ Fin 248`. -/
def e8IdxEquiv : E8BasisIdx ≃ Fin 248 :=
  Fintype.equivFinOfCardEq card_e8BasisIdx

/-- Parseval identity on `E8Compact`: `e8Inner x y = ∑ idx, e8CompactCoordEquiv x idx * e8CompactCoordEquiv y idx`. -/
lemma e8Inner_eq_sum_coords (x y : E8Compact) :
    e8Inner x y = ∑ idx : E8BasisIdx, e8CompactCoordEquiv x idx * e8CompactCoordEquiv y idx := by
  rw [Fintype.sum_sum_type]
  unfold e8Inner e8CompactCoordEquiv so16CoordEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
  congr 1
  have hskew_x : ∀ μ ν : Fin 16, x.val.1.1 ν μ = -x.val.1.1 μ ν := fun μ ν ↦ by
    have h := congrFun (congrFun x.val.1.2 μ) ν
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hskew_y : ∀ μ ν : Fin 16, y.val.1.1 ν μ = -y.val.1.1 μ ν := fun μ ν ↦ by
    have h := congrFun (congrFun y.val.1.2 μ) ν
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag_x : ∀ μ : Fin 16, x.val.1.1 μ μ = 0 := fun μ ↦ by linarith [hskew_x μ μ]
  have hsplit : (∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * y.val.1.1 μ ν) =
      2 * ∑ p : UpperPair16, x.val.1.1 p.1.1 p.1.2 * y.val.1.1 p.1.1 p.1.2 := by
    have hpair : ∑ p : UpperPair16, x.val.1.1 p.1.1 p.1.2 * y.val.1.1 p.1.1 p.1.2 =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 < q.2),
          x.val.1.1 q.1 q.2 * y.val.1.1 q.1 q.2 := by
      refine Finset.sum_bij (fun (p : UpperPair16) _ ↦ p.1)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
        (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hpair, ← Fintype.sum_prod_type']
    have huniv : (Finset.univ : Finset (Fin 16 × Fin 16)) =
        Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 < q.2) ∪
        (Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.2 < q.1) ∪
          Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 = q.2)) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy q.1 q.2 with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    have hdisj1 : Disjoint (Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 < q.2))
        (Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.2 < q.1) ∪
          Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 = q.2)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with h2 | h2
      · exact lt_asymm h1 h2
      · exact (ne_of_lt h1) h2
    have hdisj2 : Disjoint (Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.2 < q.1))
        (Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 = q.2)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact (ne_of_lt h1) h2.symm
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hzero : (∑ q ∈ Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 = q.2),
        x.val.1.1 q.1 q.2 * y.val.1.1 q.1 q.2) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2, hdiag_x, zero_mul]
    have hswap : (∑ q ∈ Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.2 < q.1),
        x.val.1.1 q.1 q.2 * y.val.1.1 q.1 q.2) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 16 × Fin 16 ↦ q.1 < q.2),
          x.val.1.1 q.1 q.2 * y.val.1.1 q.1 q.2 := by
      refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
        (fun b hb ↦ ⟨(b.2, b.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
        (fun q _ ↦ by rw [hskew_x q.2 q.1, hskew_y q.2 q.1]; ring)
    rw [hzero, add_zero, hswap, two_mul]
  rw [hsplit]; ring

/-- Isometric `ℝ`-linear equivalence `E8Compact ≃ₗ[ℝ] (Fin 248 → ℝ)` sending `e8Inner` to `dotProduct`. -/
def e8Fin248Equiv : E8Compact ≃ₗ[ℝ] (Fin 248 → ℝ) :=
  e8CompactCoordEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ e8IdxEquiv.symm)

lemma e8Inner_eq_dotProduct (x y : E8Compact) :
    e8Inner x y = dotProduct (e8Fin248Equiv x) (e8Fin248Equiv y) := by
  rw [e8Inner_eq_sum_coords]
  unfold dotProduct e8Fin248Equiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  exact (e8IdxEquiv.symm.sum_comp (fun idx ↦ e8CompactCoordEquiv x idx * e8CompactCoordEquiv y idx)).symm

/-- Orthonormal basis `Fin 248` of `E8Compact`. -/
def e8Fin248Basis : Module.Basis (Fin 248) ℝ E8Compact :=
  Module.Basis.ofEquivFun e8Fin248Equiv

lemma e8Fin248Equiv_basis (i : Fin 248) :
    e8Fin248Equiv (e8Fin248Basis i) = Pi.single i 1 := by
  unfold e8Fin248Basis
  rw [Module.Basis.coe_ofEquivFun, e8Fin248Equiv.apply_symm_apply]

lemma e8Inner_basis_left (i : Fin 248) (x : E8Compact) :
    e8Inner (e8Fin248Basis i) x = e8Fin248Equiv x i := by
  rw [e8Inner_eq_dotProduct, e8Fin248Equiv_basis, single_dotProduct, one_mul]

private lemma e8Compact_sum_basis (w : E8Compact) :
    w = ∑ i : Fin 248, e8Fin248Equiv w i • e8Fin248Basis i := by
  apply e8Fin248Equiv.injective
  ext i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e8Fin248Equiv_basis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Every Derivation `D` of `E8Compact` (`D ⁅y, z⁆ = ⁅D y, z⁆ + ⁅y, D z⁆`) is inner (`D = ad x₀`). -/
theorem e8Compact_derivation_eq_ad (D : E8Compact →ₗ[ℝ] E8Compact)
    (hD : ∀ y z : E8Compact, D ⁅y, z⁆ = ⁅D y, z⁆ + ⁅y, D z⁆) :
    ∃ x₀ : E8Compact, ∀ y : E8Compact, D y = ⁅x₀, y⁆ := by
  have hex_ℓ : ∃ ℓ : E8Compact →ₗ[ℝ] ℝ,
      ∀ y z : E8Compact, ℓ ⁅y, z⁆ = killingForm ℝ E8Compact (D y) z := by
    have had_comm : ∀ y : E8Compact,
        D ∘ₗ LieAlgebra.ad ℝ E8Compact y =
          LieAlgebra.ad ℝ E8Compact y ∘ₗ D + LieAlgebra.ad ℝ E8Compact (D y) := by
      intro y
      refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.ad_apply]
      rw [hD y z, add_comm]
    refine ⟨{ toFun := fun w ↦ LinearMap.trace ℝ E8Compact (D ∘ₗ LieAlgebra.ad ℝ E8Compact w)
              map_add' := fun u v ↦ by rw [map_add, LinearMap.comp_add, map_add]
              map_smul' := fun r u ↦ by
                rw [map_smul, LinearMap.comp_smul, map_smul, RingHom.id_apply] },
      fun y z ↦ ?_⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have had_brack : LieAlgebra.ad ℝ E8Compact ⁅y, z⁆ =
        LieAlgebra.ad ℝ E8Compact y ∘ₗ LieAlgebra.ad ℝ E8Compact z -
          LieAlgebra.ad ℝ E8Compact z ∘ₗ LieAlgebra.ad ℝ E8Compact y := by
      refine LinearMap.ext fun w ↦ ?_
      simp only [LieAlgebra.ad_apply, LinearMap.sub_apply, LinearMap.comp_apply]
      exact eq_sub_of_add_eq (leibniz_lie y z w).symm
    have hc1 : D ∘ₗ (LieAlgebra.ad ℝ E8Compact y ∘ₗ LieAlgebra.ad ℝ E8Compact z) =
        (D ∘ₗ LieAlgebra.ad ℝ E8Compact y) ∘ₗ LieAlgebra.ad ℝ E8Compact z :=
      LinearMap.ext fun _ ↦ rfl
    have htr_cancel :
        LinearMap.trace ℝ E8Compact
            ((LieAlgebra.ad ℝ E8Compact y ∘ₗ D) ∘ₗ LieAlgebra.ad ℝ E8Compact z) =
          LinearMap.trace ℝ E8Compact
            (D ∘ₗ (LieAlgebra.ad ℝ E8Compact z ∘ₗ LieAlgebra.ad ℝ E8Compact y)) := by
      have ha1 : (LieAlgebra.ad ℝ E8Compact y ∘ₗ D) ∘ₗ LieAlgebra.ad ℝ E8Compact z =
          LieAlgebra.ad ℝ E8Compact y ∘ₗ (D ∘ₗ LieAlgebra.ad ℝ E8Compact z) :=
        LinearMap.ext fun _ ↦ rfl
      have ha2 : (D ∘ₗ LieAlgebra.ad ℝ E8Compact z) ∘ₗ LieAlgebra.ad ℝ E8Compact y =
          D ∘ₗ (LieAlgebra.ad ℝ E8Compact z ∘ₗ LieAlgebra.ad ℝ E8Compact y) :=
        LinearMap.ext fun _ ↦ rfl
      rw [ha1, LinearMap.trace_comp_comm', ha2]
    rw [had_brack, LinearMap.comp_sub, map_sub, hc1, had_comm y, LinearMap.add_comp, map_add,
      htr_cancel, add_sub_cancel_left, killingForm_apply_apply]
  obtain ⟨ℓ, hℓ_brack⟩ := hex_ℓ
  have hex_x₀ : ∃ x₀ : E8Compact, ∀ w : E8Compact, killingForm ℝ E8Compact x₀ w = ℓ w := by
    let x₀ : E8Compact := e8Fin248Equiv.symm (fun i : Fin 248 ↦ (-1 / 60 : ℝ) * ℓ (e8Fin248Basis i))
    refine ⟨x₀, fun w ↦ ?_⟩
    rw [e8Compact_killingForm_eq_neg_sixty, e8Inner_eq_dotProduct]
    have hfx₀ : e8Fin248Equiv x₀ = fun i : Fin 248 ↦ (-1 / 60 : ℝ) * ℓ (e8Fin248Basis i) :=
      e8Fin248Equiv.apply_symm_apply _
    rw [hfx₀]
    unfold dotProduct
    have hsum : -60 * ∑ i : Fin 248, (-1 / 60 : ℝ) * ℓ (e8Fin248Basis i) * e8Fin248Equiv w i =
        ∑ i : Fin 248, e8Fin248Equiv w i * ℓ (e8Fin248Basis i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    conv_rhs => rw [e8Compact_sum_basis w, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
  obtain ⟨x₀, hx₀_kill⟩ := hex_x₀
  refine ⟨x₀, fun y ↦ ?_⟩
  have hkill_zero : ∀ z : E8Compact, killingForm ℝ E8Compact (D y - ⁅x₀, y⁆) z = 0 := by
    intro z
    rw [map_sub, LinearMap.sub_apply, ← hℓ_brack y z]
    have hinv : killingForm ℝ E8Compact ⁅x₀, y⁆ z = killingForm ℝ E8Compact x₀ ⁅y, z⁆ := by
      rw [e8Compact_killingForm_eq_neg_sixty, e8Compact_killingForm_eq_neg_sixty]
      have hskew := e8Compact_ad_skew y x₀ z
      have hsk : ⁅y, x₀⁆ = -⁅x₀, y⁆ := (lie_skew y x₀).symm
      rw [hsk] at hskew
      have hneg : e8Inner (-⁅x₀, y⁆) z = -e8Inner ⁅x₀, y⁆ z := by
        change e8InnerBilin (-⁅x₀, y⁆) z = -e8InnerBilin ⁅x₀, y⁆ z
        rw [map_neg, LinearMap.neg_apply]
      linarith
    rw [hinv, hx₀_kill ⁅y, z⁆, sub_self]
  by_contra hne
  have hsub_ne : D y - ⁅x₀, y⁆ ≠ 0 := sub_ne_zero.mpr hne
  have hneg := e8Compact_killingForm_neg_of_ne_zero hsub_ne
  rw [hkill_zero (D y - ⁅x₀, y⁆)] at hneg
  exact lt_irrefl 0 hneg

/-- Real `248 × 248` adjoint matrix of `x : E8Compact` with respect to `e8Fin248Basis`. -/
def adMatR (x : E8Compact) : Matrix (Fin 248) (Fin 248) ℝ :=
  LinearMap.toMatrix e8Fin248Basis e8Fin248Basis (LieAlgebra.ad ℝ E8Compact x)

lemma adMatR_mulVec (x y : E8Compact) :
    (adMatR x).mulVec (e8Fin248Equiv y) = e8Fin248Equiv ⁅x, y⁆ := by
  have hrepr : ∀ z : E8Compact, (⇑(e8Fin248Basis.repr z) : Fin 248 → ℝ) = e8Fin248Equiv z :=
    fun _ ↦ rfl
  have h := LinearMap.toMatrix_mulVec_repr e8Fin248Basis e8Fin248Basis
    (LieAlgebra.ad ℝ E8Compact x) y
  change (adMatR x).mulVec ⇑(e8Fin248Basis.repr y) = ⇑(e8Fin248Basis.repr ⁅x, y⁆) at h
  rwa [hrepr y, hrepr ⁅x, y⁆] at h

lemma adMatR_transpose (x : E8Compact) : (adMatR x)ᵀ = -adMatR x := by
  ext i j
  have h1 : (adMatR x) i j = dotProduct (Pi.single i 1) ((adMatR x).mulVec (Pi.single j 1)) := by
    rw [single_dotProduct, one_mul, Matrix.mulVec_single_one]; rfl
  have h2 : (adMatR x) j i = dotProduct ((adMatR x).mulVec (Pi.single i 1)) (Pi.single j 1) := by
    rw [dotProduct_single, mul_one, Matrix.mulVec_single_one]; rfl
  rw [Matrix.transpose_apply, Matrix.neg_apply, h1, h2,
    ← e8Fin248Equiv_basis i, ← e8Fin248Equiv_basis j,
    adMatR_mulVec, adMatR_mulVec, ← e8Inner_eq_dotProduct, ← e8Inner_eq_dotProduct]
  linarith [e8Compact_ad_skew x (e8Fin248Basis i) (e8Fin248Basis j)]

lemma adMatR_commutator (x y : E8Compact) :
    adMatR ⁅x, y⁆ = adMatR x * adMatR y - adMatR y * adMatR x := by
  unfold adMatR
  have h : LieAlgebra.ad ℝ E8Compact ⁅x, y⁆ =
      LieAlgebra.ad ℝ E8Compact x ∘ₗ LieAlgebra.ad ℝ E8Compact y -
        LieAlgebra.ad ℝ E8Compact y ∘ₗ LieAlgebra.ad ℝ E8Compact x := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LieAlgebra.ad_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    exact eq_sub_of_add_eq (leibniz_lie x y z).symm
  rw [h, map_sub, LinearMap.toMatrix_comp e8Fin248Basis e8Fin248Basis e8Fin248Basis,
    LinearMap.toMatrix_comp e8Fin248Basis e8Fin248Basis e8Fin248Basis]

lemma adMatR_injective : Function.Injective adMatR := by
  intro x y hxy
  have h0 : ∀ z : E8Compact, ⁅x - y, z⁆ = 0 := by
    intro z
    apply e8Fin248Equiv.injective
    rw [map_zero, ← adMatR_mulVec]
    have hsub : adMatR (x - y) = adMatR x - adMatR y := by
      unfold adMatR; rw [map_sub, map_sub]
    rw [hsub, hxy, sub_self, Matrix.zero_mulVec]
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hneg := e8Compact_killingForm_neg_of_ne_zero hsub_ne
  have hkill0 : killingForm ℝ E8Compact (x - y) (x - y) = 0 := by
    rw [killingForm_apply_apply]
    have had0 : LieAlgebra.ad ℝ E8Compact (x - y) = 0 :=
      LinearMap.ext fun z ↦ h0 z
    rw [had0, LinearMap.zero_comp, map_zero]
  rw [hkill0] at hneg
  exact lt_irrefl 0 hneg

/-- Complex `248 × 248` skew-Hermitian adjoint matrix `adMatC x : E8Compact →ₗ[ℝ] M_248(ℂ)`. -/
def adMatC : E8Compact →ₗ[ℝ] Matrix (Fin 248) (Fin 248) ℂ where
  toFun x := (adMatR x).map Complex.ofReal
  map_add' x y := by
    have h : adMatR (x + y) = adMatR x + adMatR y := by unfold adMatR; rw [map_add, map_add]
    rw [h]; ext i j; simp
  map_smul' r x := by
    have h : adMatR (r • x) = r • adMatR x := by unfold adMatR; rw [map_smul, map_smul]
    rw [h]; ext i j; simp [Complex.real_smul]

lemma adMatC_apply_re (x : E8Compact) (i j : Fin 248) :
    (adMatC x i j).re = adMatR x i j := by
  simp [adMatC]

lemma adMatC_apply_im (x : E8Compact) (i j : Fin 248) :
    (adMatC x i j).im = 0 := by
  simp [adMatC]

lemma adMatC_skew (x : E8Compact) : (adMatC x)ᴴ = -adMatC x := by
  ext i j
  simp only [adMatC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun (adMatR_transpose x) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h, Complex.ofReal_neg]

lemma adMatC_commutator (x y : E8Compact) :
    adMatC ⁅x, y⁆ = adMatC x * adMatC y - adMatC y * adMatC x := by
  ext i j
  simp only [adMatC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.map_apply]
  have h := congrFun (congrFun (adMatR_commutator x y) i) j
  simp only [Matrix.sub_apply, Matrix.mul_apply] at h
  exact_mod_cast h

lemma adMatC_injective : Function.Injective adMatC := by
  intro x y hxy
  apply adMatR_injective
  ext i j
  have h := congrArg Complex.re (congrFun (congrFun hxy i) j)
  simpa [adMatC] using h

/-- Image submodule `e8MatrixLieAlg ≤ M_248(ℂ)` of `adMatC`. -/
def e8MatrixLieAlg : Submodule ℝ (Matrix (Fin 248) (Fin 248) ℂ) :=
  LinearMap.range adMatC

lemma finrank_e8MatrixLieAlg : Module.finrank ℝ e8MatrixLieAlg = 248 := by
  unfold e8MatrixLieAlg
  rw [LinearMap.finrank_range_of_inj adMatC_injective, finrank_e8Compact]

/-! ## Section 3 (`SL3`, Part 2): `E8CompactGroup ≤ U(248)`, Connectedness, & `lieTangent` Equality -/

/-- Associate an `ℝ`-linear endomorphism of `E8Compact` to the real part of any `M : M_248(ℂ)`. -/
def matToE8Lin (M : Matrix (Fin 248) (Fin 248) ℂ) : E8Compact →ₗ[ℝ] E8Compact :=
  e8Fin248Equiv.symm.toLinearMap ∘ₗ Matrix.toLin' (M.map Complex.re) ∘ₗ e8Fin248Equiv.toLinearMap

/-- `O(1)` coordinate evaluation of `matToE8Lin` without unfolding `e8Fin248Equiv.symm`. -/
lemma e8Fin248Equiv_matToE8Lin (M : Matrix (Fin 248) (Fin 248) ℂ) (w : E8Compact) :
    e8Fin248Equiv (matToE8Lin M w) = (M.map Complex.re).mulVec (e8Fin248Equiv w) := by
  unfold matToE8Lin
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
    e8Fin248Equiv.apply_symm_apply]

private lemma matrix_eq_of_mulVec_eq {R₀ : Type*} [CommSemiring R₀]
    {M N : Matrix (Fin 248) (Fin 248) R₀}
    (h : ∀ v : Fin 248 → R₀, M.mulVec v = N.mulVec v) : M = N := by
  ext i j
  have hj := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
  exact hj

private lemma one_map_re_248 :
    (1 : Matrix (Fin 248) (Fin 248) ℂ).map Complex.re = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma matToE8Lin_one : matToE8Lin 1 = LinearMap.id := by
  refine LinearMap.ext fun x ↦ e8Fin248Equiv.injective ?_
  rw [e8Fin248Equiv_matToE8Lin, one_map_re_248, Matrix.one_mulVec, LinearMap.id_apply]

lemma matToE8Lin_mul_of_im_zero {M N : Matrix (Fin 248) (Fin 248) ℂ}
    (hM : ∀ i j, (M i j).im = 0) (hN : ∀ i j, (N i j).im = 0) :
    matToE8Lin (M * N) = matToE8Lin M ∘ₗ matToE8Lin N := by
  have hre : (M * N).map Complex.re = M.map Complex.re * N.map Complex.re := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
      hM, hN, mul_zero, sub_zero]
  refine LinearMap.ext fun x ↦ e8Fin248Equiv.injective ?_
  rw [e8Fin248Equiv_matToE8Lin, LinearMap.comp_apply, e8Fin248Equiv_matToE8Lin,
    e8Fin248Equiv_matToE8Lin, hre, Matrix.mulVec_mulVec]

lemma matToE8Lin_adMatC (x : E8Compact) :
    matToE8Lin (adMatC x) = LieAlgebra.ad ℝ E8Compact x := by
  have hre : (adMatC x).map Complex.re = adMatR x := by
    ext i j; exact adMatC_apply_re x i j
  refine LinearMap.ext fun y ↦ e8Fin248Equiv.injective ?_
  rw [e8Fin248Equiv_matToE8Lin, hre, adMatR_mulVec, LieAlgebra.ad_apply]

private lemma one_im_zero_248 (i j : Fin 248) :
    ((1 : Matrix (Fin 248) (Fin 248) ℂ) i j).im = 0 := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne h]; rfl

/-- Full orthogonal Lie-algebra automorphism group `E8AutFull ≤ U(248)` of `E8Compact`. -/
def e8AutFull : Subgroup (Matrix.unitaryGroup (Fin 248) ℂ) where
  carrier := {u | (∀ i j : Fin 248, (u.1 i j).im = 0) ∧
    (∀ x y : E8Compact, matToE8Lin u.1 ⁅x, y⁆ = ⁅matToE8Lin u.1 x, matToE8Lin u.1 y⁆)}
  one_mem' := by
    refine ⟨one_im_zero_248, fun x y ↦ ?_⟩
    change matToE8Lin 1 ⁅x, y⁆ = ⁅matToE8Lin 1 x, matToE8Lin 1 y⁆
    rw [matToE8Lin_one]; rfl
  mul_mem' := by
    rintro a b ⟨ha_im, ha_aut⟩ ⟨hb_im, hb_aut⟩
    refine ⟨fun i j ↦ ?_, fun x y ↦ ?_⟩
    · change ((a.1 * b.1) i j).im = 0
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, ha_im, hb_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    · change matToE8Lin (a.1 * b.1) ⁅x, y⁆ = ⁅matToE8Lin (a.1 * b.1) x, matToE8Lin (a.1 * b.1) y⁆
      rw [matToE8Lin_mul_of_im_zero ha_im hb_im]
      simp only [LinearMap.comp_apply, hb_aut, ha_aut]
  inv_mem' := by
    rintro a ⟨ha_im, ha_aut⟩
    have hinv_eq : (a⁻¹ : Matrix.unitaryGroup (Fin 248) ℂ).1 = a.1ᴴ := by
      have hl : (a⁻¹).1 * a.1 = 1 := by change ((a⁻¹ * a).1) = 1; simp
      have hu : a.1 * a.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp a.2
      calc (a⁻¹).1 = (a⁻¹).1 * (a.1 * a.1ᴴ) := by rw [hu, Matrix.mul_one]
        _ = ((a⁻¹).1 * a.1) * a.1ᴴ := by rw [← Matrix.mul_assoc]
        _ = a.1ᴴ := by rw [hl, Matrix.one_mul]
    have hinv_im : ∀ i j : Fin 248, ((a⁻¹).1 i j).im = 0 := fun i j ↦ by
      rw [hinv_eq, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, ha_im j i, neg_zero]
    refine ⟨hinv_im, fun x y ↦ ?_⟩
    have hleft : matToE8Lin a.1 ∘ₗ matToE8Lin (a⁻¹).1 = LinearMap.id := by
      rw [← matToE8Lin_mul_of_im_zero ha_im hinv_im]
      have hm : a.1 * (a⁻¹).1 = 1 := by change (a * a⁻¹).1 = 1; simp
      rw [hm, matToE8Lin_one]
    have hright : matToE8Lin (a⁻¹).1 ∘ₗ matToE8Lin a.1 = LinearMap.id := by
      rw [← matToE8Lin_mul_of_im_zero hinv_im ha_im]
      have hm : (a⁻¹).1 * a.1 = 1 := by change (a⁻¹ * a).1 = 1; simp
      rw [hm, matToE8Lin_one]
    have happ_left : ∀ z : E8Compact, matToE8Lin a.1 (matToE8Lin (a⁻¹).1 z) = z := fun z ↦
      congrFun (congrArg DFunLike.coe hleft) z
    have happ_right : ∀ z : E8Compact, matToE8Lin (a⁻¹).1 (matToE8Lin a.1 z) = z := fun z ↦
      congrFun (congrArg DFunLike.coe hright) z
    have hinj : Function.Injective (matToE8Lin a.1) := fun u v huv ↦ by
      have := congrArg (matToE8Lin (a⁻¹).1) huv
      rwa [happ_right u, happ_right v] at this
    apply hinj
    rw [happ_left ⁅x, y⁆, ha_aut, happ_left x, happ_left y]

/-- Coordinate polynomial identity for `e8Fin248Equiv ⁅u, v⁆ k` avoiding any topology on `E8Compact`. -/
private lemma e8Fin248Equiv_lie_apply (u v : E8Compact) (k : Fin 248) :
    e8Fin248Equiv ⁅u, v⁆ k =
      ∑ p : Fin 248, ∑ q : Fin 248,
        e8Fin248Equiv ⁅e8Fin248Basis p, e8Fin248Basis q⁆ k *
          (e8Fin248Equiv u p * e8Fin248Equiv v q) := by
  conv_lhs => rw [e8Compact_sum_basis u, e8Compact_sum_basis v]
  simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul, map_sum, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

lemma isClosed_e8AutFull :
    IsClosed (e8AutFull : Set (Matrix.unitaryGroup (Fin 248) ℂ)) := by
  have hcl1 : IsClosed {u : Matrix.unitaryGroup (Fin 248) ℂ | ∀ i j, (u.1 i j).im = 0} := by
    have heq : {u : Matrix.unitaryGroup (Fin 248) ℂ | ∀ i j, (u.1 i j).im = 0} =
        ⋂ i : Fin 248, ⋂ j : Fin 248, {u | (u.1 i j).im = 0} := by ext u; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (Complex.continuous_im.comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
        continuous_const
  have hcl2 : IsClosed {u : Matrix.unitaryGroup (Fin 248) ℂ |
      ∀ x y : E8Compact, matToE8Lin u.1 ⁅x, y⁆ = ⁅matToE8Lin u.1 x, matToE8Lin u.1 y⁆} := by
    have heq : {u : Matrix.unitaryGroup (Fin 248) ℂ |
        ∀ x y : E8Compact, matToE8Lin u.1 ⁅x, y⁆ = ⁅matToE8Lin u.1 x, matToE8Lin u.1 y⁆} =
        ⋂ x : E8Compact, ⋂ y : E8Compact, ⋂ k : Fin 248,
          {u | e8Fin248Equiv (matToE8Lin u.1 ⁅x, y⁆) k =
            e8Fin248Equiv ⁅matToE8Lin u.1 x, matToE8Lin u.1 y⁆ k} := by
      ext u
      simp only [Set.mem_iInter]
      exact ⟨fun h x y k ↦ congrFun (congrArg e8Fin248Equiv (h x y)) k,
        fun h x y ↦ e8Fin248Equiv.injective (funext fun k ↦ h x y k)⟩
    rw [heq]
    have hcont_entry : ∀ (p a : Fin 248),
        Continuous (fun u : Matrix.unitaryGroup (Fin 248) ℂ ↦ (u.1 p a).re) := fun p a ↦ by
      have hm : Continuous (fun M : Matrix (Fin 248) (Fin 248) ℂ ↦ M p a) :=
        (continuous_apply a).comp (continuous_apply p)
      exact Complex.continuous_re.comp (hm.comp continuous_subtype_val)
    have hcont_coord : ∀ (w : E8Compact) (p : Fin 248),
        Continuous (fun u : Matrix.unitaryGroup (Fin 248) ℂ ↦
          e8Fin248Equiv (matToE8Lin u.1 w) p) := fun w p ↦ by
      have hfn : (fun u : Matrix.unitaryGroup (Fin 248) ℂ ↦
          e8Fin248Equiv (matToE8Lin u.1 w) p) =
          fun u ↦ ∑ a : Fin 248, (u.1 p a).re * e8Fin248Equiv w a := by
        ext u
        rw [e8Fin248Equiv_matToE8Lin]
        simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum _ fun a _ ↦ (hcont_entry p a).mul continuous_const
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun k ↦ ?_
    have hrhs_fn : (fun u : Matrix.unitaryGroup (Fin 248) ℂ ↦
        e8Fin248Equiv ⁅matToE8Lin u.1 x, matToE8Lin u.1 y⁆ k) =
        fun u ↦ ∑ p : Fin 248, ∑ q : Fin 248,
          e8Fin248Equiv ⁅e8Fin248Basis p, e8Fin248Basis q⁆ k *
            (e8Fin248Equiv (matToE8Lin u.1 x) p * e8Fin248Equiv (matToE8Lin u.1 y) q) := by
      ext u; exact e8Fin248Equiv_lie_apply _ _ k
    refine isClosed_eq (hcont_coord ⁅x, y⁆ k) ?_
    rw [hrhs_fn]
    exact continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
      continuous_const.mul ((hcont_coord x p).mul (hcont_coord y q))
  exact hcl1.inter hcl2

instance instCompactSpaceE8AutFull : CompactSpace e8AutFull :=
  isCompact_iff_compactSpace.mp isClosed_e8AutFull.isCompact

/-- Identity component subgroup of `e8AutFull`. -/
def e8AutConn : Subgroup e8AutFull where
  carrier := connectedComponent (1 : e8AutFull)
  one_mem' := mem_connectedComponent
  mul_mem' {a b} ha hb := by
    have hmul : IsPreconnected ((fun x : e8AutFull ↦ a * x) '' connectedComponent (1 : e8AutFull)) :=
      isPreconnected_connectedComponent.image _ (continuous_const.mul continuous_id).continuousOn
    have hsub := hmul.subset_connectedComponent ⟨1, mem_connectedComponent, mul_one a⟩
    have hab : a * b ∈ connectedComponent a := hsub ⟨b, hb, rfl⟩
    rwa [← connectedComponent_eq ha] at hab
  inv_mem' {a} ha := by
    have hinv : IsPreconnected ((fun x : e8AutFull ↦ x⁻¹) '' connectedComponent (1 : e8AutFull)) :=
      isPreconnected_connectedComponent.image _ continuous_inv.continuousOn
    exact hinv.subset_connectedComponent ⟨1, mem_connectedComponent, inv_one⟩ ⟨a, ha, rfl⟩

/-- Compact connected `Ad(E_8)` subgroup `e8Subgroup ≤ Matrix.unitaryGroup (Fin 248) ℂ`. -/
def e8Subgroup : Subgroup (Matrix.unitaryGroup (Fin 248) ℂ) :=
  e8AutConn.map e8AutFull.subtype

/-- **SL3 (`E8CompactGroup`):** The compact connected matrix Lie group `Ad(E_8) ≤ U(248)`. -/
abbrev E8CompactGroup : Type := e8Subgroup

@[ext] lemma e8CompactGroup_ext {g h : E8CompactGroup}
    (heq : (g.1.1 : Matrix (Fin 248) (Fin 248) ℂ) = h.1.1) : g = h :=
  Subtype.ext (Subtype.ext heq)

theorem isClosed_e8Subgroup :
    IsClosed (e8Subgroup : Set (Matrix.unitaryGroup (Fin 248) ℂ)) := by
  have hcp : IsCompact (connectedComponent (1 : e8AutFull)) :=
    isClosed_connectedComponent.isCompact
  have himg : (e8Subgroup : Set (Matrix.unitaryGroup (Fin 248) ℂ)) =
      Subtype.val '' connectedComponent (1 : e8AutFull) := by
    ext u; simp [e8Subgroup, e8AutConn]
  rw [himg]
  exact (hcp.image continuous_subtype_val).isClosed

instance (priority := 10000) instGroupE8CompactGroup : Group E8CompactGroup :=
  Subgroup.toGroup e8Subgroup
instance (priority := 10000) instMonoidE8CompactGroup : Monoid E8CompactGroup :=
  instGroupE8CompactGroup.toMonoid
instance (priority := 10000) instMulOneClassE8CompactGroup : MulOneClass E8CompactGroup :=
  instMonoidE8CompactGroup.toMulOneClass
instance instCompactSpaceE8CompactGroup : CompactSpace E8CompactGroup :=
  isCompact_iff_compactSpace.mp isClosed_e8Subgroup.isCompact
instance instT2SpaceE8CompactGroup : T2Space E8CompactGroup := inferInstance
instance instIsTopologicalGroupE8CompactGroup : IsTopologicalGroup E8CompactGroup := inferInstance
instance instSecondCountableE8CompactGroup : SecondCountableTopology E8CompactGroup := by
  have emb : Topology.IsInducing (fun g : E8CompactGroup ↦ (g.1.1 : Matrix (Fin 248) (Fin 248) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact emb.secondCountableTopology
instance instMeasurableSpaceE8CompactGroup : MeasurableSpace E8CompactGroup := borel E8CompactGroup
instance instBorelSpaceE8CompactGroup : BorelSpace E8CompactGroup := ⟨rfl⟩

/-- **SL3b (`connectedSpace_e8CompactGroup`):** `E8CompactGroup` is connected. -/
theorem connectedSpace_e8CompactGroup : ConnectedSpace E8CompactGroup := by
  let phiConn : e8AutConn → E8CompactGroup := fun a ↦ ⟨a.1.1, ⟨a.1, a.2, rfl⟩⟩
  have hsurj : Function.Surjective phiConn := by
    rintro ⟨u, ⟨a, ha, rfl⟩⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have hcont : Continuous phiConn :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hconn : ConnectedSpace e8AutConn :=
    Subtype.connectedSpace ⟨⟨1, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩
  have hpre_univ : IsPreconnected (Set.univ : Set E8CompactGroup) := by
    have himg : phiConn '' (Set.univ : Set e8AutConn) = Set.univ := by
      rw [Set.image_univ, hsurj.range_eq]
    rw [← himg]
    exact (@isPreconnected_univ e8AutConn _ hconn.toPreconnectedSpace).image phiConn hcont.continuousOn
  exact { toPreconnectedSpace := ⟨hpre_univ⟩, toNonempty := ⟨1⟩ }

instance instConnectedSpaceE8CompactGroup : ConnectedSpace E8CompactGroup :=
  connectedSpace_e8CompactGroup

/-- Entrywise derivative of `t ↦ NormedSpace.exp (t • A)` for `A : M_248(ℂ)`. -/
private lemma hasDerivAt_matrix_exp_entry (A : Matrix (Fin 248) (Fin 248) ℂ) (t : ℝ)
    (i j : Fin 248) :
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
      have h3 : 0 ≤ frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 * Real.exp (frobNorm A)) :=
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
        frobNorm (NormedSpace.exp (t • A)) *
          ((|h| * frobNorm A) ^ 2 * Real.exp (frobNorm A)) := by
      calc frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A))
          ≤ frobNorm (NormedSpace.exp (t • A)) * frobNorm (NormedSpace.exp (h • A) - 1 - h • A) :=
            frobNorm_mul_le _ _
        _ ≤ frobNorm (NormedSpace.exp (t • A)) *
            ((|h| * frobNorm A) ^ 2 * Real.exp (|h| * frobNorm A)) :=
            mul_le_mul_of_nonneg_left hrem (frobNorm_nonneg _)
        _ ≤ frobNorm (NormedSpace.exp (t • A)) *
            ((|h| * frobNorm A) ^ 2 * Real.exp (frobNorm A)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _)) (frobNorm_nonneg _)
    have habs_pos : 0 < |h| := abs_pos.mpr hh_ne
    calc |h|⁻¹ * frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A))
        ≤ |h|⁻¹ * (frobNorm (NormedSpace.exp (t • A)) *
            ((|h| * frobNorm A) ^ 2 * Real.exp (frobNorm A))) :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr habs_pos.le)
      _ = |h| * (frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 * Real.exp (frobNorm A))) := by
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

/-- Diamond-free `Complex.re` and `Complex.im` derivatives for `f : ℝ → ℂ`. -/
private lemma hasDerivAt_re_of_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).re) f'.re t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have h1 := hb hh_ne hh_dist
  rw [dist_eq_norm] at h1
  rw [Real.dist_eq]
  have hre : h⁻¹ • ((f (t + h)).re - (f t).re) - f'.re =
      (h⁻¹ • (f (t + h) - f t) - f').re := by
    simp [Complex.real_smul]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans_lt h1

private lemma hasDerivAt_im_of_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).im) f'.im t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have h1 := hb hh_ne hh_dist
  rw [dist_eq_norm] at h1
  rw [Real.dist_eq]
  have him : h⁻¹ • ((f (t + h)).im - (f t).im) - f'.im =
      (h⁻¹ • (f (t + h) - f t) - f').im := by
    simp [Complex.real_smul]
  rw [him]
  exact (Complex.abs_im_le_norm _).trans_lt h1

/-- Commutation `NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A)` from `matrix_exp_hasSum`. -/
private lemma exp_smul_comm_self (A : Matrix (Fin 248) (Fin 248) ℂ) (s : ℝ) :
    NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) := by
  have hpow_comm : ∀ n : ℕ, ((n !⁻¹ : ℚ) • (s • A) ^ n) * A =
      A * ((n !⁻¹ : ℚ) • (s • A) ^ n) := by
    intro n
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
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
  have hcontL : Continuous (fun M : Matrix (Fin 248) (Fin 248) ℂ ↦ M * A) :=
    continuous_id.matrix_mul continuous_const
  have hcontR : Continuous (fun M : Matrix (Fin 248) (Fin 248) ℂ ↦ A * M) :=
    continuous_const.matrix_mul continuous_id
  have hL := (hcontL.tendsto _).comp hsum
  have hR := (hcontR.tendsto _).comp hsum
  have heq : ((fun M ↦ M * A) ∘ fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) =
      ((fun M ↦ A * M) ∘ fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) := by
    ext1 N
    simp only [Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hpow_comm n
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- Entrywise reality `(NormedSpace.exp (s • A) i j).im = 0` when `∀ p q, (A p q).im = 0`. -/
private lemma exp_smul_im_zero_of_im_zero {A : Matrix (Fin 248) (Fin 248) ℂ}
    (hA : ∀ p q : Fin 248, (A p q).im = 0) (s : ℝ) (i j : Fin 248) :
    (NormedSpace.exp (s • A) i j).im = 0 := by
  have hpow_im : ∀ (n : ℕ) (p q : Fin 248), (((s • A) ^ n) p q).im = 0 := by
    intro n
    induction n with
    | zero =>
      intro p q
      rw [pow_zero]
      exact one_im_zero_248 p q
    | succ k ih =>
      intro p q
      rw [pow_succ]
      simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.im_sum, Complex.mul_im, ih, hA, Complex.ofReal_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hpart_im : ∀ N : ℕ, ((∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) i j).im = 0 := by
    intro N
    simp only [Matrix.sum_apply, Matrix.smul_apply, rat_inv_factorial_smul_eq_real,
      Complex.real_smul, Complex.im_sum, Complex.mul_im, Complex.ofReal_im, hpow_im,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hsum := (matrix_exp_hasSum (s • A)).tendsto_sum_nat
  have hcont : Continuous (fun M : Matrix (Fin 248) (Fin 248) ℂ ↦ (M i j).im) :=
    Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
  have hlim := (hcont.tendsto _).comp hsum
  have hconst : ((fun M : Matrix (Fin 248) (Fin 248) ℂ ↦ (M i j).im) ∘
      fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℚ) • (s • A) ^ n) = fun _ ↦ 0 := by
    ext N; exact hpart_im N
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Every `adMatC x` exponentiates into `e8AutFull` (and hence into `e8Subgroup`). -/
lemma exp_adMatC_mem_e8AutFull (x : E8Compact) (t : ℝ) :
    expUnitary (t • adMatC x) (skew_real_smul t (adMatC_skew x)) ∈ e8AutFull := by
  have him : ∀ (s : ℝ) (i j : Fin 248), (NormedSpace.exp (s • adMatC x) i j).im = 0 :=
    fun s i j ↦ exp_smul_im_zero_of_im_zero (adMatC_apply_im x) s i j
  refine ⟨him t, fun y z ↦ ?_⟩
  let U : ℝ → Matrix (Fin 248) (Fin 248) ℂ := fun s ↦ NormedSpace.exp (s • adMatC x)
  let V : ℝ → Matrix (Fin 248) (Fin 248) ℂ := fun s ↦ NormedSpace.exp (s • (-adMatC x))
  have hUV : ∀ s : ℝ, U s * V s = 1 := fun s ↦ by
    dsimp [U, V]
    have hc : Commute (s • adMatC x) (s • (-adMatC x)) := by
      change (s • adMatC x) * (s • (-adMatC x)) = (s • (-adMatC x)) * (s • adMatC x)
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hV_im : ∀ s i j, (V s i j).im = 0 := fun s i j ↦ by
    dsimp [V]
    exact exp_smul_im_zero_of_im_zero
      (fun p q ↦ by simp [adMatC_apply_im x]) s i j
  let F : ℝ → E8Compact := fun s ↦
    matToE8Lin (V s) ⁅matToE8Lin (U s) y, matToE8Lin (U s) z⁆
  have hF_const : ∀ k : Fin 248, e8Fin248Equiv (F t) k = e8Fin248Equiv (F 0) k := by
    intro k
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ e8Fin248Equiv (F r) k) 0 s := by
      intro s
      have hdU_re : ∀ i j : Fin 248,
          HasDerivAt (fun r : ℝ ↦ (U r i j).re) (((U s * adMatC x) i j).re) s := fun i j ↦
        hasDerivAt_re_of_complex (hasDerivAt_matrix_exp_entry (adMatC x) s i j)
      have hdV_re : ∀ i j : Fin 248,
          HasDerivAt (fun r : ℝ ↦ (V r i j).re) (((V s * (-adMatC x)) i j).re) s := fun i j ↦
        hasDerivAt_re_of_complex (hasDerivAt_matrix_exp_entry (-adMatC x) s i j)
      let c_brack : Fin 248 → Fin 248 → Fin 248 → ℝ :=
        fun p q m ↦ e8Fin248Equiv ⁅e8Fin248Basis p, e8Fin248Basis q⁆ m
      have hcoord_eq : ∀ r : ℝ, e8Fin248Equiv (F r) k =
          ∑ m : Fin 248, (V r k m).re *
            (∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
              ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
                (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b))) := by
        intro r
        dsimp only [F]
        set yr := matToE8Lin (U r) y
        set zr := matToE8Lin (U r) z
        have hV_act : e8Fin248Equiv (matToE8Lin (V r) ⁅yr, zr⁆) k =
            ∑ m : Fin 248, (V r k m).re * e8Fin248Equiv ⁅yr, zr⁆ m := by
          rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
        rw [hV_act]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        rw [e8Fin248Equiv_lie_apply yr zr m]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hyr : e8Fin248Equiv yr p = ∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a := by
          dsimp only [yr]; rw [e8Fin248Equiv_matToE8Lin]; rfl
        have hzr : e8Fin248Equiv zr q = ∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b := by
          dsimp only [zr]; rw [e8Fin248Equiv_matToE8Lin]; rfl
        rw [hyr, hzr]
      simp_rw [hcoord_eq]
      have hd_U_vec : ∀ (w : E8Compact) (p : Fin 248),
          HasDerivAt (fun r : ℝ ↦ ∑ a : Fin 248, (U r p a).re * e8Fin248Equiv w a)
            (e8Fin248Equiv ⁅x, matToE8Lin (U s) w⁆ p) s := by
        intro w p
        have hd1 := HasDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
          (hdU_re p a).mul_const (e8Fin248Equiv w a)
        have hfn : (∑ a ∈ Finset.univ, fun r : ℝ ↦ (U r p a).re * e8Fin248Equiv w a) =
            fun r : ℝ ↦ ∑ a : Fin 248, (U r p a).re * e8Fin248Equiv w a := by
          ext r; simp
        rw [hfn] at hd1
        have hcomm_U : U s * adMatC x = adMatC x * U s := exp_smul_comm_self (adMatC x) s
        have hval : (∑ a ∈ Finset.univ, ((U s * adMatC x) p a).re * e8Fin248Equiv w a) =
            e8Fin248Equiv ⁅x, matToE8Lin (U s) w⁆ p := by
          rw [hcomm_U]
          have hlin : matToE8Lin (adMatC x * U s) w = ⁅x, matToE8Lin (U s) w⁆ := by
            rw [matToE8Lin_mul_of_im_zero (adMatC_apply_im x) (him s),
              LinearMap.comp_apply, matToE8Lin_adMatC, LieAlgebra.ad_apply]
          rw [← hlin, e8Fin248Equiv_matToE8Lin]
          simp [Matrix.mulVec, dotProduct]
        rwa [hval] at hd1
      have hd_inner : ∀ m : Fin 248,
          HasDerivAt (fun r : ℝ ↦ ∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
              ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
                (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b)))
            (e8Fin248Equiv ⁅x, ⁅matToE8Lin (U s) y, matToE8Lin (U s) z⁆⁆ m) s := by
        intro m
        have hd_q : ∀ p : Fin 248,
            HasDerivAt (fun r : ℝ ↦ ∑ q : Fin 248, c_brack p q m *
              ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
                (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b)))
              (∑ q ∈ Finset.univ, c_brack p q m *
                (e8Fin248Equiv ⁅x, matToE8Lin (U s) y⁆ p *
                  (∑ b : Fin 248, (U s q b).re * e8Fin248Equiv z b) +
                (∑ a : Fin 248, (U s p a).re * e8Fin248Equiv y a) *
                  e8Fin248Equiv ⁅x, matToE8Lin (U s) z⁆ q)) s := by
          intro p
          have hd0 := HasDerivAt.sum fun q (_ : q ∈ Finset.univ) ↦
            ((hd_U_vec y p).mul (hd_U_vec z q)).const_mul (c_brack p q m)
          have hfn : (∑ q ∈ Finset.univ, fun r : ℝ ↦ c_brack p q m *
              (((fun r ↦ ∑ a, (U r p a).re * e8Fin248Equiv y a) *
                fun r ↦ ∑ b, (U r q b).re * e8Fin248Equiv z b) r)) =
              fun r : ℝ ↦ ∑ q : Fin 248, c_brack p q m *
                ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
                  (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b)) := by
            ext r; simp
          rwa [hfn] at hd0
        have hd1 := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hd_q p
        have hfn1 : (∑ p ∈ Finset.univ, fun r : ℝ ↦ ∑ q : Fin 248, c_brack p q m *
            ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
              (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b))) =
            fun r : ℝ ↦ ∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
              ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
                (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b)) := by
          ext r; simp
        rw [hfn1] at hd1
        set ys := matToE8Lin (U s) y
        set zs := matToE8Lin (U s) z
        have hsum_val : (∑ p ∈ Finset.univ, ∑ q ∈ Finset.univ, c_brack p q m *
            (e8Fin248Equiv ⁅x, ys⁆ p * (∑ b : Fin 248, (U s q b).re * e8Fin248Equiv z b) +
              (∑ a : Fin 248, (U s p a).re * e8Fin248Equiv y a) * e8Fin248Equiv ⁅x, zs⁆ q)) =
            e8Fin248Equiv ⁅x, ⁅ys, zs⁆⁆ m := by
          have hys : ∀ p, (∑ a : Fin 248, (U s p a).re * e8Fin248Equiv y a) = e8Fin248Equiv ys p := fun p ↦ by
            dsimp only [ys]; rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
          have hzs : ∀ q, (∑ b : Fin 248, (U s q b).re * e8Fin248Equiv z b) = e8Fin248Equiv zs q := fun q ↦ by
            dsimp only [zs]; rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
          simp_rw [hys, hzs, mul_add, Finset.sum_add_distrib]
          rw [← e8Fin248Equiv_lie_apply ⁅x, ys⁆ zs m, ← e8Fin248Equiv_lie_apply ys ⁅x, zs⁆ m,
            ← Pi.add_apply, ← map_add, ← leibniz_lie x ys zs]
        rwa [hsum_val] at hd1
      have hd_tot := HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦
        (hdV_re k m).mul (hd_inner m)
      have hfn_tot : (∑ m ∈ Finset.univ,
          ((fun r ↦ (V r k m).re) * fun r ↦ ∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
            ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
              (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b)))) =
          fun r : ℝ ↦ ∑ m : Fin 248, (V r k m).re *
            (∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
              ((∑ a : Fin 248, (U r p a).re * e8Fin248Equiv y a) *
                (∑ b : Fin 248, (U r q b).re * e8Fin248Equiv z b))) := by
        ext r; simp
      rw [hfn_tot] at hd_tot
      set ws := ⁅matToE8Lin (U s) y, matToE8Lin (U s) z⁆
      have hws_val : ∀ m : Fin 248,
          (∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
            ((∑ a : Fin 248, (U s p a).re * e8Fin248Equiv y a) *
              (∑ b : Fin 248, (U s q b).re * e8Fin248Equiv z b))) = e8Fin248Equiv ws m := by
        intro m
        set ys := matToE8Lin (U s) y
        set zs := matToE8Lin (U s) z
        have hys : ∀ p, (∑ a : Fin 248, (U s p a).re * e8Fin248Equiv y a) = e8Fin248Equiv ys p := fun p ↦ by
          dsimp only [ys]; rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
        have hzs : ∀ q, (∑ b : Fin 248, (U s q b).re * e8Fin248Equiv z b) = e8Fin248Equiv zs q := fun q ↦ by
          dsimp only [zs]; rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
        simp_rw [hys, hzs]
        exact (e8Fin248Equiv_lie_apply ys zs m).symm
      have hzero_sum : (∑ m ∈ Finset.univ,
          (((V s * (-adMatC x)) k m).re *
            (∑ p : Fin 248, ∑ q : Fin 248, c_brack p q m *
              ((∑ a : Fin 248, (U s p a).re * e8Fin248Equiv y a) *
                (∑ b : Fin 248, (U s q b).re * e8Fin248Equiv z b))) +
            (V s k m).re * e8Fin248Equiv ⁅x, ws⁆ m)) = 0 := by
        simp_rw [hws_val, Finset.sum_add_distrib]
        have hterm1 : (∑ m : Fin 248, ((V s * (-adMatC x)) k m).re * e8Fin248Equiv ws m) =
            -(e8Fin248Equiv (matToE8Lin (V s) ⁅x, ws⁆) k) := by
          have hmul : V s * (-adMatC x) = -(V s * adMatC x) := Matrix.mul_neg _ _
          rw [hmul]
          have hlin : matToE8Lin (V s * adMatC x) ws = matToE8Lin (V s) ⁅x, ws⁆ := by
            rw [matToE8Lin_mul_of_im_zero (hV_im s) (adMatC_apply_im x),
              LinearMap.comp_apply, matToE8Lin_adMatC, LieAlgebra.ad_apply]
          rw [← hlin, e8Fin248Equiv_matToE8Lin]
          simp [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        have hterm2 : (∑ m : Fin 248, (V s k m).re * e8Fin248Equiv ⁅x, ws⁆ m) =
            e8Fin248Equiv (matToE8Lin (V s) ⁅x, ws⁆) k := by
          rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
        rw [hterm1, hterm2, neg_add_cancel]
      rwa [hzero_sum] at hd_tot
    exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
      (fun s ↦ (hderiv0 s).deriv) t 0
  have hFeq : F t = F 0 :=
    e8Fin248Equiv.injective (funext hF_const)
  have hF0 : F 0 = ⁅y, z⁆ := by
    dsimp only [F, U, V]
    simp only [zero_smul, NormedSpace.exp_zero, matToE8Lin_one, LinearMap.id_apply]
  rw [hF0] at hFeq
  have happ := congrArg (matToE8Lin (U t)) hFeq
  dsimp only [F] at happ
  rw [← LinearMap.comp_apply, ← matToE8Lin_mul_of_im_zero (him t) (hV_im t),
    hUV t, matToE8Lin_one, LinearMap.id_apply] at happ
  exact happ.symm

/-- Exponential path `e8Exp x t ∈ E8CompactGroup` for `x : E8Compact`. -/
def e8Exp (x : E8Compact) (t : ℝ) : E8CompactGroup :=
  ⟨expUnitary (t • adMatC x) (skew_real_smul t (adMatC_skew x)), by
    refine ⟨⟨expUnitary (t • adMatC x) (skew_real_smul t (adMatC_skew x)),
      exp_adMatC_mem_e8AutFull x t⟩, ?_, rfl⟩
    let γ : ℝ → e8AutFull := fun s ↦
      ⟨expUnitary (s • adMatC x) (skew_real_smul s (adMatC_skew x)),
        exp_adMatC_mem_e8AutFull x s⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_matrix_exp.comp (continuous_id.smul continuous_const)) _) _
    have hγ0 : γ 0 = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp ((0 : ℝ) • adMatC x) = 1
      simp
    exact (isConnected_range hγ_cont).isPreconnected.subset_connectedComponent ⟨0, hγ0⟩ ⟨t, rfl⟩⟩

/-- **SL3c (`lieTangent_e8Subgroup_eq`):** Exact tangent Lie algebra identity
    `lieTangent e8Subgroup isClosed_e8Subgroup = e8MatrixLieAlg`. -/
theorem lieTangent_e8Subgroup_eq :
    lieTangent e8Subgroup isClosed_e8Subgroup = e8MatrixLieAlg := by
  refine le_antisymm ?_ ?_
  · intro X hX
    have hmem_aut : ∀ t : ℝ, expUnitary (t • X) (skew_real_smul t hX.1) ∈ e8AutFull := by
      intro t
      rcases hX.2 t with ⟨a, _, ha_eq⟩
      rw [← ha_eq]; exact a.2
    have hX_im : ∀ i j : Fin 248, (X i j).im = 0 := by
      intro i j
      have hd := hasDerivAt_im_of_complex (hasDerivAt_matrix_exp_entry X 0 i j)
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hd
      have hzero : (fun s : ℝ ↦ (NormedSpace.exp (s • X) i j).im) = fun _ ↦ 0 := by
        ext s; exact (hmem_aut s).1 i j
      rw [hzero] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    set D : E8Compact →ₗ[ℝ] E8Compact := matToE8Lin X
    have hD_der : ∀ y z : E8Compact, D ⁅y, z⁆ = ⁅D y, z⁆ + ⁅y, D z⁆ := by
      intro y z
      apply e8Fin248Equiv.injective; ext k
      let W : ℝ → Matrix (Fin 248) (Fin 248) ℂ := fun s ↦ NormedSpace.exp (s • X)
      have hdW_re : ∀ p q : Fin 248,
          HasDerivAt (fun s : ℝ ↦ (W s p q).re) ((X p q).re) 0 := fun p q ↦ by
        have hd := hasDerivAt_re_of_complex (hasDerivAt_matrix_exp_entry X 0 p q)
        simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using hd
      have hd_vec : ∀ (w : E8Compact) (p : Fin 248),
          HasDerivAt (fun s : ℝ ↦ e8Fin248Equiv (matToE8Lin (W s) w) p)
            (e8Fin248Equiv (D w) p) 0 := by
        intro w p
        have heq_f : (fun s : ℝ ↦ e8Fin248Equiv (matToE8Lin (W s) w) p) =
            fun s ↦ ∑ a : Fin 248, (W s p a).re * e8Fin248Equiv w a := by
          ext s; rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
        rw [heq_f]
        have hd1 := HasDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦
          (hdW_re p a).mul_const (e8Fin248Equiv w a)
        have hfn : (∑ a ∈ Finset.univ, fun s : ℝ ↦ (W s p a).re * e8Fin248Equiv w a) =
            fun s : ℝ ↦ ∑ a : Fin 248, (W s p a).re * e8Fin248Equiv w a := by
          ext s; simp
        rw [hfn] at hd1
        have hval : (∑ a ∈ Finset.univ, (X p a).re * e8Fin248Equiv w a) = e8Fin248Equiv (D w) p := by
          dsimp only [D]; rw [e8Fin248Equiv_matToE8Lin]; simp [Matrix.mulVec, dotProduct]
        rwa [hval] at hd1
      have hd_lhs : HasDerivAt (fun s : ℝ ↦ e8Fin248Equiv (matToE8Lin (W s) ⁅y, z⁆) k)
          (e8Fin248Equiv (D ⁅y, z⁆) k) 0 := hd_vec ⁅y, z⁆ k
      let c_brack : Fin 248 → Fin 248 → ℝ :=
        fun p q ↦ e8Fin248Equiv ⁅e8Fin248Basis p, e8Fin248Basis q⁆ k
      have hd_rhs : HasDerivAt
          (fun s : ℝ ↦ e8Fin248Equiv ⁅matToE8Lin (W s) y, matToE8Lin (W s) z⁆ k)
          (e8Fin248Equiv (⁅D y, z⁆ + ⁅y, D z⁆) k) 0 := by
        have heq_r : (fun s : ℝ ↦ e8Fin248Equiv ⁅matToE8Lin (W s) y, matToE8Lin (W s) z⁆ k) =
            fun s ↦ ∑ p : Fin 248, ∑ q : Fin 248, c_brack p q *
              (e8Fin248Equiv (matToE8Lin (W s) y) p * e8Fin248Equiv (matToE8Lin (W s) z) q) := by
          ext s; exact e8Fin248Equiv_lie_apply _ _ k
        rw [heq_r]
        have hd_q : ∀ p : Fin 248,
            HasDerivAt (fun s : ℝ ↦ ∑ q : Fin 248, c_brack p q *
              (e8Fin248Equiv (matToE8Lin (W s) y) p * e8Fin248Equiv (matToE8Lin (W s) z) q))
              (∑ q ∈ Finset.univ, c_brack p q *
                (e8Fin248Equiv (D y) p * e8Fin248Equiv (matToE8Lin (W 0) z) q +
                  e8Fin248Equiv (matToE8Lin (W 0) y) p * e8Fin248Equiv (D z) q)) 0 := by
          intro p
          have hd0 := HasDerivAt.sum fun q (_ : q ∈ Finset.univ) ↦
            ((hd_vec y p).mul (hd_vec z q)).const_mul (c_brack p q)
          have hfn : (∑ q ∈ Finset.univ, fun s : ℝ ↦ c_brack p q *
              (((fun s ↦ e8Fin248Equiv (matToE8Lin (W s) y) p) *
                fun s ↦ e8Fin248Equiv (matToE8Lin (W s) z) q) s)) =
              fun s : ℝ ↦ ∑ q : Fin 248, c_brack p q *
                (e8Fin248Equiv (matToE8Lin (W s) y) p * e8Fin248Equiv (matToE8Lin (W s) z) q) := by
            ext s; simp
          rwa [hfn] at hd0
        have hd1 := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hd_q p
        have hfn1 : (∑ p ∈ Finset.univ, fun s : ℝ ↦ ∑ q : Fin 248, c_brack p q *
            (e8Fin248Equiv (matToE8Lin (W s) y) p * e8Fin248Equiv (matToE8Lin (W s) z) q)) =
            fun s : ℝ ↦ ∑ p : Fin 248, ∑ q : Fin 248, c_brack p q *
              (e8Fin248Equiv (matToE8Lin (W s) y) p * e8Fin248Equiv (matToE8Lin (W s) z) q) := by
          ext s; simp
        rw [hfn1] at hd1
        have hW0 : matToE8Lin (W 0) = LinearMap.id := by
          dsimp only [W]; rw [zero_smul, NormedSpace.exp_zero, matToE8Lin_one]
        rw [hW0] at hd1
        simp only [LinearMap.id_apply, mul_add, Finset.sum_add_distrib] at hd1
        rw [← e8Fin248Equiv_lie_apply (D y) z k, ← e8Fin248Equiv_lie_apply y (D z) k,
          ← Pi.add_apply, ← map_add] at hd1
        exact hd1
      have hfun_eq : (fun s : ℝ ↦ e8Fin248Equiv (matToE8Lin (W s) ⁅y, z⁆) k) =
          (fun s : ℝ ↦ e8Fin248Equiv ⁅matToE8Lin (W s) y, matToE8Lin (W s) z⁆ k) := by
        ext s; exact congrFun (congrArg e8Fin248Equiv ((hmem_aut s).2 y z)) k
      rw [hfun_eq] at hd_lhs
      exact hd_lhs.unique hd_rhs
    obtain ⟨x₀, hx₀⟩ := e8Compact_derivation_eq_ad D hD_der
    refine ⟨x₀, ?_⟩
    have hD_eq : D = matToE8Lin (adMatC x₀) := by
      rw [matToE8Lin_adMatC]
      exact LinearMap.ext fun y ↦ hx₀ y
    have hcol : (adMatC x₀).map Complex.re = X.map Complex.re := by
      refine matrix_eq_of_mulVec_eq fun v ↦ ?_
      set w := e8Fin248Equiv.symm v
      have hw : e8Fin248Equiv w = v := e8Fin248Equiv.apply_symm_apply v
      have heq_w : e8Fin248Equiv (matToE8Lin (adMatC x₀) w) = e8Fin248Equiv (D w) :=
        congrArg e8Fin248Equiv (congrFun (congrArg DFunLike.coe hD_eq.symm) w)
      dsimp only [D] at heq_w
      rw [e8Fin248Equiv_matToE8Lin, e8Fin248Equiv_matToE8Lin, hw] at heq_w
      exact heq_w
    ext i j
    apply Complex.ext
    · exact congrFun (congrFun hcol i) j
    · rw [adMatC_apply_im, hX_im]
  · rintro X ⟨x, rfl⟩
    refine ⟨adMatC_skew x, fun t ↦ (e8Exp x t).2⟩

/-- **SL3d (`finrank_lieTangent_e8Subgroup`):** `Module.finrank ℝ (lieTangent e8Subgroup isClosed_e8Subgroup) = 248`. -/
theorem finrank_lieTangent_e8Subgroup :
    Module.finrank ℝ (lieTangent e8Subgroup isClosed_e8Subgroup) = 248 := by
  rw [lieTangent_e8Subgroup_eq, finrank_e8MatrixLieAlg]

/-! ## Section 4 (`SL4`): `ℂ`-Irreducibility on `ℂ^{248}`, Trivial Center, & Abstract Normal-Subgroup Simplicity -/

/-- Canonical `248`-dimensional continuous unitary representation of `E8CompactGroup`. -/
def e8FundRep : ContUnitaryRep E8CompactGroup 248 where
  ρ g := g.1.1
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary g := Matrix.mem_unitaryGroup_iff.mp g.1.2
  ρ_cont i j := by
    have hm : Continuous (fun M : Matrix (Fin 248) (Fin 248) ℂ ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hm.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Real-and-imaginary decomposition `E8Compact × E8Compact → (Fin 248 → ℂ)` for complexified `E8Compact`. -/
def e8EmbedC (a b : E8Compact) : Fin 248 → ℂ :=
  fun i ↦ (e8Fin248Equiv a i : ℂ) + Complex.I * (e8Fin248Equiv b i : ℂ)

private lemma e8EmbedC_re_im (v : Fin 248 → ℂ) :
    e8EmbedC (e8Fin248Equiv.symm (fun i ↦ (v i).re))
      (e8Fin248Equiv.symm (fun i ↦ (v i).im)) = v := by
  ext i
  simp only [e8EmbedC, e8Fin248Equiv.apply_symm_apply]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (v i)

private lemma e8EmbedC_zero : e8EmbedC 0 0 = 0 := by
  ext i; simp [e8EmbedC]

private lemma e8EmbedC_add (a₁ b₁ a₂ b₂ : E8Compact) :
    e8EmbedC (a₁ + a₂) (b₁ + b₂) = e8EmbedC a₁ b₁ + e8EmbedC a₂ b₂ := by
  ext i
  simp only [e8EmbedC, map_add, Pi.add_apply, Complex.ofReal_add]
  ring

private lemma e8EmbedC_neg (a b : E8Compact) :
    e8EmbedC (-a) (-b) = -e8EmbedC a b := by
  ext i
  simp only [e8EmbedC, map_neg, Pi.neg_apply, Complex.ofReal_neg]
  ring

private lemma e8EmbedC_sub (a₁ b₁ a₂ b₂ : E8Compact) :
    e8EmbedC (a₁ - a₂) (b₁ - b₂) = e8EmbedC a₁ b₁ - e8EmbedC a₂ b₂ := by
  ext i
  simp only [e8EmbedC, map_sub, Pi.sub_apply, Complex.ofReal_sub]
  ring

private lemma e8EmbedC_real_smul (r : ℝ) (a b : E8Compact) :
    e8EmbedC (r • a) (r • b) = (r : ℂ) • e8EmbedC a b := by
  ext i
  simp only [e8EmbedC, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private lemma e8EmbedC_I_smul (a b : E8Compact) :
    Complex.I • e8EmbedC a b = e8EmbedC (-b) a := by
  ext i
  simp only [e8EmbedC, map_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_neg]
  rw [mul_add, ← mul_assoc, Complex.I_mul_I]
  ring

private lemma e8EmbedC_adMatC (x a b : E8Compact) :
    (adMatC x).mulVec (e8EmbedC a b) = e8EmbedC ⁅x, a⁆ ⁅x, b⁆ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, adMatC, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.map_apply, e8EmbedC]
  have ha := congrFun (adMatR_mulVec x a) i
  have hb := congrFun (adMatR_mulVec x b) i
  simp only [Matrix.mulVec, dotProduct] at ha hb
  have hsplit : (∑ j : Fin 248, (adMatR x i j : ℂ) *
      ((e8Fin248Equiv a j : ℂ) + Complex.I * (e8Fin248Equiv b j : ℂ))) =
      (((∑ j : Fin 248, adMatR x i j * e8Fin248Equiv a j : ℝ) : ℂ) +
        Complex.I * ((∑ j : Fin 248, adMatR x i j * e8Fin248Equiv b j : ℝ) : ℂ)) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  exact congrArg₂ (fun u v : ℝ ↦ (u : ℂ) + Complex.I * (v : ℂ)) ha hb

/-- **SL4a (`e8FundRep_isSubspaceIrreducible`):** `ℂ^{248}` is subspace-irreducible under `E8CompactGroup`
    (combining `e8Compact_ideal_dichotomy` with negative-definiteness of `killingForm ℝ E8Compact`
    to exclude complex-structure splitting). -/
theorem e8FundRep_isSubspaceIrreducible : IsSubspaceIrreducible e8FundRep := by
  refine ⟨by decide, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hW_cl : IsClosed (W : Set (Fin 248 → ℂ)) :=
      (W.restrictScalars ℝ).closed_of_finiteDimensional
    have had_inv : ∀ (x : E8Compact) (v : Fin 248 → ℂ), v ∈ W → (adMatC x).mulVec v ∈ W := by
      intro x v hv
      have hseq_mem : ∀ n : ℕ,
          (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) •
            ((e8FundRep.ρ (e8Exp x (1 / (n + 1 : ℝ)))).mulVec v - v) ∈ W := by
        intro n
        exact W.smul_mem _ (W.sub_mem (hW (e8Exp x (1 / (n + 1 : ℝ))) v hv) hv)
      have hseq_lim : Tendsto (fun n : ℕ ↦
          (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) •
            ((e8FundRep.ρ (e8Exp x (1 / (n + 1 : ℝ)))).mulVec v - v))
          atTop (𝓝 ((adMatC x).mulVec v)) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        have hentry : ∀ j : Fin 248,
            Tendsto (fun n : ℕ ↦
              (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) *
                (NormedSpace.exp ((1 / (n + 1 : ℝ)) • adMatC x) i j -
                  (1 : Matrix (Fin 248) (Fin 248) ℂ) i j))
              atTop (𝓝 (adMatC x i j)) := by
          intro j
          have hd := hasDerivAt_matrix_exp_entry (adMatC x) 0 i j
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd
          simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, zero_add] at hd
          have hnhds : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Filter.Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
          have hcomp := hd.comp hnhds
          refine hcomp.congr fun n ↦ ?_
          dsimp only [Function.comp]
          rw [Complex.real_smul, Complex.ofReal_inv]
        have hsum_tend := tendsto_finsetSum (Finset.univ : Finset (Fin 248)) fun j _ ↦
          (hentry j).mul_const (v j)
        have hgoal_eq : ((adMatC x).mulVec v) i = ∑ j : Fin 248, adMatC x i j * v j := rfl
        rw [hgoal_eq]
        refine hsum_tend.congr fun n ↦ ?_
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        change (∑ j : Fin 248, (((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹ *
            (NormedSpace.exp ((1 / (n + 1 : ℝ)) • adMatC x) i j -
              (1 : Matrix (Fin 248) (Fin 248) ℂ) i j)) * v j) =
          ((1 / (n + 1 : ℝ) : ℝ) : ℂ)⁻¹ *
            ((NormedSpace.exp ((1 / (n + 1 : ℝ)) • adMatC x)).mulVec v i - v i)
        have hv_id : v i = (1 : Matrix (Fin 248) (Fin 248) ℂ).mulVec v i := by simp
        conv_rhs => rw [hv_id]
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hW_cl.mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_mem)
    let J₁ : LieIdeal ℝ E8Compact :=
      { carrier := {a : E8Compact | ∃ b : E8Compact, e8EmbedC a b ∈ W}
        zero_mem' := ⟨0, by rw [e8EmbedC_zero]; exact W.zero_mem⟩
        add_mem' := fun {a₁ a₂} ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦
          ⟨b₁ + b₂, by rw [e8EmbedC_add]; exact W.add_mem hb₁ hb₂⟩
        smul_mem' := fun r {a} ⟨b, hb⟩ ↦
          ⟨r • b, by rw [e8EmbedC_real_smul]; exact W.smul_mem (r : ℂ) hb⟩
        lie_mem := fun {x a} ⟨b, hb⟩ ↦
          ⟨⁅x, b⁆, by rw [← e8EmbedC_adMatC]; exact had_inv x _ hb⟩ }
    have hJ₁_ne_bot : J₁ ≠ ⊥ := by
      obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      set a := e8Fin248Equiv.symm (fun i ↦ (v i).re)
      set b := e8Fin248Equiv.symm (fun i ↦ (v i).im)
      have hv_eq : e8EmbedC a b = v := e8EmbedC_re_im v
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := by
          intro hb
          apply hv_ne
          rw [← hv_eq, ha0, hb, e8EmbedC_zero]
        intro hJbot
        have hb_mem : b ∈ J₁ := by
          refine ⟨0, ?_⟩
          have h1 : e8EmbedC 0 b ∈ W := by rw [← ha0, hv_eq]; exact hvW
          have h2 : (-Complex.I) • e8EmbedC 0 b = e8EmbedC b 0 := by
            rw [neg_smul, e8EmbedC_I_smul, ← e8EmbedC_neg, neg_neg, neg_zero]
          rw [← h2]
          exact W.smul_mem (-Complex.I) h1
        rw [hJbot, LieSubmodule.mem_bot] at hb_mem
        exact hb0 hb_mem
      · intro hJbot
        have ha_mem : a ∈ J₁ := ⟨b, hv_eq.symm ▸ hvW⟩
        rw [hJbot, LieSubmodule.mem_bot] at ha_mem
        exact ha0 ha_mem
    have hJ₁_top : J₁ = ⊤ := (e8Compact_ideal_dichotomy J₁).resolve_left hJ₁_ne_bot
    let J₀ : LieIdeal ℝ E8Compact :=
      { carrier := {a : E8Compact | e8EmbedC a 0 ∈ W}
        zero_mem' := by change e8EmbedC 0 0 ∈ W; rw [e8EmbedC_zero]; exact W.zero_mem
        add_mem' := fun {a₁ a₂} h₁ h₂ ↦ by
          change e8EmbedC (a₁ + a₂) 0 ∈ W
          have := W.add_mem h₁ h₂
          rwa [← e8EmbedC_add, add_zero] at this
        smul_mem' := fun r {a} h ↦ by
          change e8EmbedC (r • a) 0 ∈ W
          have := W.smul_mem (r : ℂ) h
          rwa [← e8EmbedC_real_smul, smul_zero] at this
        lie_mem := fun {x a} h ↦ by
          change e8EmbedC ⁅x, a⁆ 0 ∈ W
          have := had_inv x _ h
          rwa [e8EmbedC_adMatC, lie_zero] at this }
    rcases e8Compact_ideal_dichotomy J₀ with hJ₀_bot | hJ₀_top
    · exfalso
      have huniq : ∀ (a b₁ b₂ : E8Compact),
          e8EmbedC a b₁ ∈ W → e8EmbedC a b₂ ∈ W → b₁ = b₂ := by
        intro a b₁ b₂ h₁ h₂
        have hdiff : e8EmbedC 0 (b₁ - b₂) ∈ W := by
          have := W.sub_mem h₁ h₂
          rwa [← e8EmbedC_sub, sub_self] at this
        have hreal : e8EmbedC (b₁ - b₂) 0 ∈ W := by
          have h2 : (-Complex.I) • e8EmbedC 0 (b₁ - b₂) = e8EmbedC (b₁ - b₂) 0 := by
            rw [neg_smul, e8EmbedC_I_smul, ← e8EmbedC_neg, neg_neg, neg_zero]
          rw [← h2]
          exact W.smul_mem (-Complex.I) hdiff
        have hmem0 : b₁ - b₂ ∈ J₀ := hreal
        rw [hJ₀_bot, LieSubmodule.mem_bot] at hmem0
        exact sub_eq_zero.mp hmem0
      have hex : ∀ a : E8Compact, ∃ b : E8Compact, e8EmbedC a b ∈ W := fun a ↦ by
        have ha : a ∈ J₁ := by rw [hJ₁_top]; trivial
        exact ha
      let J : E8Compact →ₗ[ℝ] E8Compact :=
        { toFun := fun a ↦ Classical.choose (hex a)
          map_add' := fun a₁ a₂ ↦ by
            refine huniq (a₁ + a₂) _ _ (Classical.choose_spec (hex (a₁ + a₂))) ?_
            rw [e8EmbedC_add]
            exact W.add_mem (Classical.choose_spec (hex a₁)) (Classical.choose_spec (hex a₂))
          map_smul' := fun r a ↦ by
            refine huniq (r • a) _ _ (Classical.choose_spec (hex (r • a))) ?_
            change e8EmbedC (r • a) (r • Classical.choose (hex a)) ∈ W
            rw [e8EmbedC_real_smul]
            exact W.smul_mem (r : ℂ) (Classical.choose_spec (hex a)) }
      have hJ_mem : ∀ a : E8Compact, e8EmbedC a (J a) ∈ W := fun a ↦ Classical.choose_spec (hex a)
      have hJ_sq : ∀ a : E8Compact, J (J a) = -a := by
        intro a
        have h1 : e8EmbedC (-J a) a ∈ W := by
          rw [← e8EmbedC_I_smul]; exact W.smul_mem Complex.I (hJ_mem a)
        have h2 : J (-J a) = a := huniq (-J a) _ _ (hJ_mem (-J a)) h1
        rw [map_neg] at h2
        exact neg_eq_iff_eq_neg.mp h2
      have hJ_lie : ∀ x a : E8Compact, J ⁅x, a⁆ = ⁅x, J a⁆ := fun x a ↦
        huniq ⁅x, a⁆ _ _ (hJ_mem ⁅x, a⁆)
          (by rw [← e8EmbedC_adMatC]; exact had_inv x _ (hJ_mem a))
      have had_J_sq : ∀ x : E8Compact,
          LieAlgebra.ad ℝ E8Compact (J x) ∘ₗ LieAlgebra.ad ℝ E8Compact (J x) =
            -(LieAlgebra.ad ℝ E8Compact x ∘ₗ LieAlgebra.ad ℝ E8Compact x) := by
        intro x
        refine LinearMap.ext fun a ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LieAlgebra.ad_apply]
        have hJx : ∀ u : E8Compact, ⁅J x, u⁆ = J ⁅x, u⁆ := fun u ↦ by
          have hsk1 : ⁅J x, u⁆ = -⁅u, J x⁆ := (lie_skew (J x) u).symm
          have hsk2 : -⁅u, x⁆ = ⁅x, u⁆ := lie_skew x u
          rw [hsk1, ← hJ_lie u x, ← map_neg, hsk2]
        rw [hJx, hJx, ← hJ_lie x ⁅x, a⁆, hJ_sq]
      set x₀ : E8Compact := e8Fin248Basis 0
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        have := congrFun (congrArg e8Fin248Equiv h0) 0
        rw [e8Fin248Equiv_basis] at this
        simp at this
      have hJx₀_ne : J x₀ ≠ 0 := by
        intro h0
        have := congrArg J h0
        rw [map_zero, hJ_sq] at this
        exact hx₀_ne (neg_eq_zero.mp this)
      have hkill_rel : killingForm ℝ E8Compact (J x₀) (J x₀) =
          -killingForm ℝ E8Compact x₀ x₀ := by
        rw [killingForm_apply_apply, killingForm_apply_apply, had_J_sq, map_neg]
      have hk1 := e8Compact_killingForm_neg_of_ne_zero hx₀_ne
      have hk2 := e8Compact_killingForm_neg_of_ne_zero hJx₀_ne
      linarith
    · rw [eq_top_iff]
      intro v _
      set a := e8Fin248Equiv.symm (fun i ↦ (v i).re)
      set b := e8Fin248Equiv.symm (fun i ↦ (v i).im)
      have haW : e8EmbedC a 0 ∈ W := by
        have : a ∈ J₀ := by rw [hJ₀_top]; trivial
        exact this
      have hbW : e8EmbedC b 0 ∈ W := by
        have : b ∈ J₀ := by rw [hJ₀_top]; trivial
        exact this
      have hIbW : e8EmbedC 0 b ∈ W := by
        have h := W.smul_mem Complex.I hbW
        rwa [e8EmbedC_I_smul, neg_zero] at h
      have hsum := W.add_mem haW hIbW
      rw [← e8EmbedC_add, add_zero, zero_add, e8EmbedC_re_im] at hsum
      exact hsum

/-- Canonical `CompactNonAbelianGaugeCarrier E8CompactGroup 248`. -/
def e8GaugeCarrier : CompactNonAbelianGaugeCarrier E8CompactGroup 248 where
  rep := e8FundRep
  two_le_dim := by decide
  subspace_irred := e8FundRep_isSubspaceIrreducible

/-- Key automorphism conjugation identity: for any `g : E8CompactGroup` and `Y : E8Compact`,
    `g * adMatC Y * g⁻¹ = adMatC (matToE8Lin g Y)`. -/
lemma e8CompactGroup_conj_adMatC (g : E8CompactGroup) (Y : E8Compact) :
    g.1.1 * adMatC Y * (g⁻¹).1.1 = adMatC (matToE8Lin g.1.1 Y) := by
  rcases g.2 with ⟨ag, _, hag⟩
  have hg_im : ∀ i j : Fin 248, (g.1.1 i j).im = 0 := by rw [← hag]; exact ag.2.1
  have hg_aut : ∀ x y : E8Compact,
      matToE8Lin g.1.1 ⁅x, y⁆ = ⁅matToE8Lin g.1.1 x, matToE8Lin g.1.1 y⁆ := by
    rw [← hag]; exact ag.2.2
  rcases (g⁻¹).2 with ⟨ag_inv, _, hag_inv⟩
  have hginv_im : ∀ i j : Fin 248, ((g⁻¹).1.1 i j).im = 0 := by rw [← hag_inv]; exact ag_inv.2.1
  have hprod_im : ∀ i j : Fin 248, ((g.1.1 * adMatC Y * (g⁻¹).1.1) i j).im = 0 := by
    intro i j
    set M1 : Matrix (Fin 248) (Fin 248) ℂ := g.1.1 * adMatC Y
    have h1_im : ∀ p q : Fin 248, (M1 p q).im = 0 := fun p q ↦ by
      dsimp only [M1]
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hg_im, adMatC_apply_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    change ((M1 * (g⁻¹).1.1) i j).im = 0
    simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, h1_im, hginv_im,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hlin_eq : matToE8Lin (g.1.1 * adMatC Y * (g⁻¹).1.1) =
      matToE8Lin (adMatC (matToE8Lin g.1.1 Y)) := by
    have h1_im : ∀ p q : Fin 248, ((g.1.1 * adMatC Y) p q).im = 0 := fun p q ↦ by
      simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hg_im, adMatC_apply_im,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    rw [matToE8Lin_mul_of_im_zero h1_im hginv_im,
      matToE8Lin_mul_of_im_zero hg_im (adMatC_apply_im Y),
      matToE8Lin_adMatC, matToE8Lin_adMatC]
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hg_aut]
    have hcancel : matToE8Lin g.1.1 (matToE8Lin (g⁻¹).1.1 z) = z := by
      have h := matToE8Lin_mul_of_im_zero hg_im hginv_im
      have hm : g.1.1 * (g⁻¹).1.1 = 1 := by change (g * g⁻¹).1.1 = 1; simp
      rw [hm, matToE8Lin_one] at h
      exact congrFun (congrArg DFunLike.coe h.symm) z
    rw [hcancel]
  have hcol : (g.1.1 * adMatC Y * (g⁻¹).1.1).map Complex.re =
      (adMatC (matToE8Lin g.1.1 Y)).map Complex.re := by
    refine matrix_eq_of_mulVec_eq fun v ↦ ?_
    set w := e8Fin248Equiv.symm v
    have hw : e8Fin248Equiv w = v := e8Fin248Equiv.apply_symm_apply v
    have heq_w := congrArg e8Fin248Equiv (congrFun (congrArg DFunLike.coe hlin_eq) w)
    rw [e8Fin248Equiv_matToE8Lin, e8Fin248Equiv_matToE8Lin, hw] at heq_w
    exact heq_w
  ext i j
  apply Complex.ext
  · exact congrFun (congrFun hcol i) j
  · rw [hprod_im, adMatC_apply_im]

/-- Matrix exponential conjugation by `g : E8CompactGroup`. -/
lemma e8CompactGroup_conj_exp (g : E8CompactGroup) (M : Matrix (Fin 248) (Fin 248) ℂ) :
    g.1.1 * NormedSpace.exp M * (g⁻¹).1.1 = NormedSpace.exp (g.1.1 * M * (g⁻¹).1.1) := by
  let u : (Matrix (Fin 248) (Fin 248) ℂ)ˣ :=
    { val := g.1.1
      inv := (g⁻¹).1.1
      val_inv := by change (g * g⁻¹).1.1 = 1; simp
      inv_val := by change (g⁻¹ * g).1.1 = 1; simp }
  exact (Matrix.exp_units_conj u M).symm

/-- **SL4b (`e8CompactGroup_center_eq_bot`):** `Subgroup.center E8CompactGroup = ⊥`. -/
theorem e8CompactGroup_center_eq_bot :
    Subgroup.center E8CompactGroup = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_bot]
  rcases z.2 with ⟨az, _, haz⟩
  have hz_im : ∀ i j : Fin 248, (z.1.1 i j).im = 0 := by rw [← haz]; exact az.2.1
  have hcomm_ad : ∀ x : E8Compact, matToE8Lin z.1.1 x = x := by
    intro x
    have hmat_comm : z.1.1 * adMatC x * (z⁻¹).1.1 = adMatC x := by
      have hexp_eq : ∀ s : ℝ, NormedSpace.exp (s • (z.1.1 * adMatC x * (z⁻¹).1.1)) =
          NormedSpace.exp (s • adMatC x) := by
        intro s
        have h1 : s • (z.1.1 * adMatC x * (z⁻¹).1.1) = z.1.1 * (s • adMatC x) * (z⁻¹).1.1 := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        rw [h1, ← e8CompactGroup_conj_exp]
        have hzc : z * e8Exp x s * z⁻¹ = e8Exp x s := by
          have hc := (Subgroup.mem_center_iff.mp hz (e8Exp x s)).symm
          calc z * e8Exp x s * z⁻¹ = e8Exp x s * z * z⁻¹ := by rw [hc]
            _ = e8Exp x s := by rw [mul_assoc, mul_inv_cancel, mul_one]
        exact congrArg (fun g : E8CompactGroup ↦ g.1.1) hzc
      ext i j
      have hd1 := hasDerivAt_matrix_exp_entry (z.1.1 * adMatC x * (z⁻¹).1.1) 0 i j
      have hd2 := hasDerivAt_matrix_exp_entry (adMatC x) 0 i j
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hd1 hd2
      have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (z.1.1 * adMatC x * (z⁻¹).1.1)) i j) =
          fun s : ℝ ↦ NormedSpace.exp (s • adMatC x) i j := by
        ext s; rw [hexp_eq s]
      rw [hfun] at hd1
      exact hd1.unique hd2
    rw [e8CompactGroup_conj_adMatC] at hmat_comm
    exact adMatC_injective hmat_comm
  have hcol : z.1.1.map Complex.re = (1 : Matrix (Fin 248) (Fin 248) ℂ).map Complex.re := by
    refine matrix_eq_of_mulVec_eq fun v ↦ ?_
    set w := e8Fin248Equiv.symm v
    have hw : e8Fin248Equiv w = v := e8Fin248Equiv.apply_symm_apply v
    have heq_w := congrArg e8Fin248Equiv (hcomm_ad w)
    rw [e8Fin248Equiv_matToE8Lin, hw] at heq_w
    rw [heq_w, one_map_re_248, Matrix.one_mulVec]
  apply e8CompactGroup_ext
  ext i j
  apply Complex.ext
  · exact congrFun (congrFun hcol i) j
  · change (z.1.1 i j).im = ((1 : Matrix (Fin 248) (Fin 248) ℂ) i j).im
    rw [hz_im, one_im_zero_248]

theorem e8CompactGroup_center_card :
    Nat.card (Subgroup.center E8CompactGroup) = 1 := by
  rw [e8CompactGroup_center_eq_bot]
  exact Subgroup.card_bot

/-- Explicit closed-form `ℝ`-linear left inverse `M_248(ℂ) →ₗ[ℝ] E8Compact` of `adMatC`
    using `killingForm (e8Fin248Basis i) x = -60 * e8Fin248Equiv x i`. -/
def invAdMatC : Matrix (Fin 248) (Fin 248) ℂ →ₗ[ℝ] E8Compact where
  toFun M := (-1 / 60 : ℝ) • ∑ i : Fin 248,
    ((adMatR (e8Fin248Basis i) * M.map Complex.re).trace) • e8Fin248Basis i
  map_add' M₁ M₂ := by
    have hre : (M₁ + M₂).map Complex.re = M₁.map Complex.re + M₂.map Complex.re := by
      ext p q; simp
    rw [hre]
    have hsum : (∑ i : Fin 248,
        ((adMatR (e8Fin248Basis i) * (M₁.map Complex.re + M₂.map Complex.re)).trace) • e8Fin248Basis i) =
        (∑ i : Fin 248, ((adMatR (e8Fin248Basis i) * M₁.map Complex.re).trace) • e8Fin248Basis i) +
          (∑ i : Fin 248, ((adMatR (e8Fin248Basis i) * M₂.map Complex.re).trace) • e8Fin248Basis i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, Matrix.trace_add, add_smul]
    rw [hsum, smul_add]
  map_smul' r M := by
    have hre : (r • M).map Complex.re = r • M.map Complex.re := by
      ext p q; simp [Complex.real_smul]
    rw [hre, RingHom.id_apply, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.mul_smul_comm, Matrix.trace_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring

lemma invAdMatC_adMatC (x : E8Compact) : invAdMatC (adMatC x) = x := by
  unfold invAdMatC
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hre : (adMatC x).map Complex.re = adMatR x := by
    ext p q; exact adMatC_apply_re x p q
  rw [hre]
  have htr : ∀ i : Fin 248,
      (adMatR (e8Fin248Basis i) * adMatR x).trace = -60 * e8Fin248Equiv x i := by
    intro i
    have hk : (adMatR (e8Fin248Basis i) * adMatR x).trace =
        killingForm ℝ E8Compact (e8Fin248Basis i) x := by
      rw [killingForm_apply_apply]
      unfold adMatR
      rw [← LinearMap.toMatrix_comp e8Fin248Basis e8Fin248Basis e8Fin248Basis,
        LinearMap.trace_eq_matrix_trace ℝ e8Fin248Basis]
    rw [hk, e8Compact_killingForm_eq_neg_sixty, e8Inner_basis_left]
  simp_rw [htr]
  apply e8Fin248Equiv.injective
  ext k
  simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, e8Fin248Equiv_basis]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma adMatC_invAdMatC_of_mem_lieTangent {P : Matrix (Fin 248) (Fin 248) ℂ}
    (hP : P ∈ lieTangent e8Subgroup isClosed_e8Subgroup) :
    adMatC (invAdMatC P) = P := by
  rw [lieTangent_e8Subgroup_eq] at hP
  rcases hP with ⟨x, rfl⟩
  rw [invAdMatC_adMatC]

private lemma invAdMatC_congr_re {M₁ M₂ : Matrix (Fin 248) (Fin 248) ℂ}
    (hM : M₁.map Complex.re = M₂.map Complex.re) :
    invAdMatC M₁ = invAdMatC M₂ := by
  change (-1 / 60 : ℝ) • ∑ i : Fin 248,
      ((adMatR (e8Fin248Basis i) * M₁.map Complex.re).trace) • e8Fin248Basis i =
    (-1 / 60 : ℝ) • ∑ i : Fin 248,
      ((adMatR (e8Fin248Basis i) * M₂.map Complex.re).trace) • e8Fin248Basis i
  rw [hM]

/-- Local injectivity of `projLie e8Subgroup` on a Frobenius ball around `1 ∈ E8CompactGroup`. -/
private lemma exists_projLie_injective_radius :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ u₁ u₂ : E8CompactGroup,
      frobNorm (u₁.1.1 - 1) < δ₁ → frobNorm (u₂.1.1 - 1) < δ₁ →
      projLie e8Subgroup isClosed_e8Subgroup (u₁.1.1 - 1) =
        projLie e8Subgroup isClosed_e8Subgroup (u₂.1.1 - 1) →
      u₁ = u₂ := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ :=
    exists_ball_subset_exp_lieTangent e8Subgroup isClosed_e8Subgroup
  refine ⟨min (δ₀ / 4) (1 / 40), lt_min (by positivity) (by norm_num),
    fun u₁ u₂ hu₁ hu₂ hproj ↦ ?_⟩
  set δ₁ := min (δ₀ / 4) (1 / 40)
  have hδ₁_lt_δ₀ : 2 * δ₁ < δ₀ := by
    have hle : δ₁ ≤ δ₀ / 4 := min_le_left _ _
    linarith
  have hδ₁_le : δ₁ ≤ 1 / 40 := min_le_right _ _
  set w : E8CompactGroup := u₁ * u₂⁻¹
  have hw_diff : w.1.1 - 1 = (u₁.1.1 - u₂.1.1) * (u₂⁻¹).1 := by
    have hmul : u₂.1.1 * (u₂⁻¹).1.1 = 1 := by change (u₂ * u₂⁻¹).1.1 = 1; simp
    calc w.1.1 - 1 = u₁.1.1 * (u₂⁻¹).1.1 - u₂.1.1 * (u₂⁻¹).1.1 := by rw [hmul]; rfl
      _ = (u₁.1.1 - u₂.1.1) * (u₂⁻¹).1 := by rw [Matrix.sub_mul]
  have hw_norm : frobNorm (w.1.1 - 1) < 2 * δ₁ := by
    rw [hw_diff, frobNorm_unitary_mul_right _ (u₂⁻¹).1]
    have htri : u₁.1.1 - u₂.1.1 = (u₁.1.1 - 1) - (u₂.1.1 - 1) := by ext i j; simp
    rw [htri]
    linarith [frobNorm_sub_le (u₁.1.1 - 1) (u₂.1.1 - 1)]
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
    rw [hid]
    have htri := frobNorm_add_le P (NormedSpace.exp P - 1 - P)
    nlinarith [frobNorm_nonneg P]
  have hu_diff : u₁.1.1 - u₂.1.1 =
      P + ((NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := by
    have hw_val : w.1.1 = NormedSpace.exp P := congrArg Subtype.val hw_exp
    have hu₁_eq : u₁.1.1 = w.1.1 * u₂.1.1 := by
      change u₁.1.1 = (u₁ * u₂⁻¹ * u₂).1.1
      rw [inv_mul_cancel_right]
    rw [hu₁_eq, hw_val, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  have hproj0 : projLie e8Subgroup isClosed_e8Subgroup (u₁.1.1 - u₂.1.1) = 0 := by
    have heq : u₁.1.1 - u₂.1.1 = (u₁.1.1 - 1) - (u₂.1.1 - 1) := by ext i j; simp
    rw [heq, projLie_sub, hproj, sub_self]
  have hprojP : projLie e8Subgroup isClosed_e8Subgroup P = P := by
    have horth := projLie_orth e8Subgroup isClosed_e8Subgroup P
      (P - projLie e8Subgroup isClosed_e8Subgroup P)
      ((lieTangent e8Subgroup isClosed_e8Subgroup).sub_mem hP_mem (projLie_mem _ _ P))
    rw [frobInner_self_eq_frobNorm_sq] at horth
    exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))).symm
  have hP_eq_neg_proj : P = -projLie e8Subgroup isClosed_e8Subgroup
      ((NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := by
    set R := (NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)
    have hsub : projLie e8Subgroup isClosed_e8Subgroup (u₁.1.1 - u₂.1.1) -
        projLie e8Subgroup isClosed_e8Subgroup R =
        projLie e8Subgroup isClosed_e8Subgroup P := by
      rw [← projLie_sub, show (u₁.1.1 - u₂.1.1) - R = P by rw [hu_diff]; ext i j; simp]
    rw [hproj0, zero_sub, hprojP] at hsub
    exact hsub.symm
  have hP_bound : frobNorm P ≤ (1 / 2 : ℝ) * frobNorm P := by
    set R := (NormedSpace.exp P - 1 - P) + (NormedSpace.exp P - 1) * (u₂.1.1 - 1)
    have hn1 : frobNorm P = frobNorm (projLie e8Subgroup isClosed_e8Subgroup R) := by
      conv_lhs => rw [hP_eq_neg_proj, frobNorm_neg]
    have hn2 : frobNorm (projLie e8Subgroup isClosed_e8Subgroup R) ≤ frobNorm R :=
      projLie_frobNorm_le _ _ R
    have hn3 : frobNorm R ≤ frobNorm (NormedSpace.exp P - 1 - P) +
        frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1)) := frobNorm_add_le _ _
    have hn4 : frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1)) ≤
        (2 * frobNorm P) * δ₁ := by
      calc frobNorm ((NormedSpace.exp P - 1) * (u₂.1.1 - 1))
          ≤ frobNorm (NormedSpace.exp P - 1) * frobNorm (u₂.1.1 - 1) := frobNorm_mul_le _ _
        _ ≤ (2 * frobNorm P) * δ₁ :=
            mul_le_mul hexp_sub1 hu₂.le (frobNorm_nonneg _) (by linarith [frobNorm_nonneg P])
    nlinarith [frobNorm_nonneg P]
  have hP0 : P = 0 := frobNorm_eq_zero.mp (by linarith [frobNorm_nonneg P])
  have hw1 : w = 1 := by
    apply e8CompactGroup_ext
    have hw_val : w.1.1 = NormedSpace.exp P := congrArg Subtype.val hw_exp
    rw [hw_val, hP0, NormedSpace.exp_zero]; rfl
  exact mul_inv_eq_one.mp hw1

/-- Single commutator factor `exp(s • A) * exp(-(s • B))` Lipschitz & remainder bounds
    when `frobNorm A ≤ 1`, `frobNorm B ≤ 1`, and `|s|, |t| ≤ ρ ≤ 1 / 20`. -/
private lemma single_factor_lip_bounds {A B : Matrix (Fin 248) (Fin 248) ℂ}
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
  have h0_tenth : frobNorm (0 : Matrix (Fin 248) (Fin 248) ℂ) ≤ 1 / 10 := by simp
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
    have heq : -(s • B) - -(t • B) = -((s - t) • B) := by rw [sub_smul]; ext i j; simp; ring
    rw [heq, frobNorm_neg, frobNorm_smul]; nlinarith [abs_nonneg (s - t), frobNorm_nonneg B]
  have hremA : frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A)) ≤
      4 * ρ * |s - t| := by
    have hr := exp_sub_exp_sub_linear_bound (s • A) (t • A)
    have hsum_n : frobNorm (s • A) + frobNorm (t • A) ≤ 2 * ρ := by
      rw [frobNorm_smul, frobNorm_smul]; nlinarith [abs_nonneg s, abs_nonneg t, frobNorm_nonneg A]
    have he2 : Real.exp (frobNorm (s • A) + frobNorm (t • A)) ≤ 2 :=
      hexp_le_two (by linarith)
    calc frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A) - (s • A - t • A))
        ≤ (frobNorm (s • A) + frobNorm (t • A)) *
            Real.exp (frobNorm (s • A) + frobNorm (t • A)) * frobNorm (s • A - t • A) := hr
      _ ≤ (2 * ρ * 2) * |s - t| := by
          refine mul_le_mul ?_ hdA (frobNorm_nonneg _) (by positivity)
          exact mul_le_mul hsum_n he2 (Real.exp_pos _).le (by positivity)
      _ = 4 * ρ * |s - t| := by ring
  have hremB : frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) -
      (-(s • B) - -(t • B))) ≤ 4 * ρ * |s - t| := by
    have hr := exp_sub_exp_sub_linear_bound (-(s • B)) (-(t • B))
    have hsum_n : frobNorm (-(s • B)) + frobNorm (-(t • B)) ≤ 2 * ρ := by
      rw [frobNorm_neg, frobNorm_neg, frobNorm_smul, frobNorm_smul]
      nlinarith [abs_nonneg s, abs_nonneg t, frobNorm_nonneg B]
    have he2 : Real.exp (frobNorm (-(s • B)) + frobNorm (-(t • B))) ≤ 2 :=
      hexp_le_two (by linarith)
    calc frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B)) -
          (-(s • B) - -(t • B)))
        ≤ (frobNorm (-(s • B)) + frobNorm (-(t • B))) *
            Real.exp (frobNorm (-(s • B)) + frobNorm (-(t • B))) *
            frobNorm (-(s • B) - -(t • B)) := hr
      _ ≤ (2 * ρ * 2) * |s - t| := by
          refine mul_le_mul ?_ hdB (frobNorm_nonneg _) (by positivity)
          exact mul_le_mul hsum_n he2 (Real.exp_pos _).le (by positivity)
      _ = 4 * ρ * |s - t| := by ring
  have hlipA : frobNorm (NormedSpace.exp (s • A) - NormedSpace.exp (t • A)) ≤ (3 / 2 : ℝ) * |s - t| :=
    (exp_biLipschitz_tenth hsA_tenth htA_tenth).2.trans
      (mul_le_mul_of_nonneg_left hdA (by positivity))
  have hlipB : frobNorm (NormedSpace.exp (-(s • B)) - NormedSpace.exp (-(t • B))) ≤
      (3 / 2 : ℝ) * |s - t| :=
    (exp_biLipschitz_tenth hsB_tenth htB_tenth).2.trans
      (mul_le_mul_of_nonneg_left hdB (by positivity))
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
  have hprod_eq : ∀ (M N : Matrix (Fin 248) (Fin 248) ℂ),
      M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := fun M N ↦ by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hprod_cross : frobNorm (eAs * eBs - eAt * eBt) ≤ 6 * ρ * |s - t| := by
    have hbilin : ∀ X₁ X₂ Y₁ Y₂ : Matrix (Fin 248) (Fin 248) ℂ,
        X₁ * Y₁ - X₂ * Y₂ = (X₁ - X₂) * Y₁ + X₂ * (Y₁ - Y₂) := fun X₁ X₂ Y₁ Y₂ ↦ by
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    have hid : eAs * eBs - eAt * eBt = (eAs - eAt) * eBs + eAt * (eBs - eBt) :=
      hbilin eAs eAt eBs eBt
    rw [hid]
    have hm1 := frobNorm_add_le ((eAs - eAt) * eBs) (eAt * (eBs - eBt))
    have hm2 : frobNorm ((eAs - eAt) * eBs) ≤ ((3 / 2 : ℝ) * |s - t|) * ((3 / 2 : ℝ) * ρ) := by
      calc frobNorm ((eAs - eAt) * eBs) ≤ frobNorm (eAs - eAt) * frobNorm eBs := frobNorm_mul_le _ _
        _ ≤ ((3 / 2 : ℝ) * |s - t|) * ((3 / 2 : ℝ) * ρ) :=
            mul_le_mul (by rwa [heA_diff]) (heB_s.trans (by linarith))
              (frobNorm_nonneg _) (by positivity)
    have hm3 : frobNorm (eAt * (eBs - eBt)) ≤ ((3 / 2 : ℝ) * ρ) * ((3 / 2 : ℝ) * |s - t|) := by
      calc frobNorm (eAt * (eBs - eBt)) ≤ frobNorm eAt * frobNorm (eBs - eBt) := frobNorm_mul_le _ _
        _ ≤ ((3 / 2 : ℝ) * ρ) * ((3 / 2 : ℝ) * |s - t|) :=
            mul_le_mul (heA_t.trans (by linarith)) (by rwa [heB_diff])
              (frobNorm_nonneg _) (by positivity)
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
  · have hid : NormedSpace.exp (s • A) * NormedSpace.exp (-(s • B)) - 1 =
        eAs + eBs + eAs * eBs :=
      hprod_eq (NormedSpace.exp (s • A)) (NormedSpace.exp (-(s • B)))
    rw [hid]
    have ht1 := frobNorm_add_le (eAs + eBs) (eAs * eBs)
    have ht2 := frobNorm_add_le eAs eBs
    have hm : frobNorm (eAs * eBs) ≤ ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ) :=
      (frobNorm_mul_le _ _).trans (mul_le_mul heA_s (heB_s.trans (by linarith))
        (frobNorm_nonneg _) (by linarith [abs_nonneg s]))
    have hρ_s : ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ) ≤ (9 / 80 : ℝ) * |s| := by
      have h1 : (3 / 2 : ℝ) * ρ ≤ 3 / 40 := by linarith
      calc ((3 / 2 : ℝ) * |s|) * ((3 / 2 : ℝ) * ρ)
          ≤ ((3 / 2 : ℝ) * |s|) * (3 / 40) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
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
        Complex.real_smul, Complex.ofReal_sub] at h1ij h2ij ⊢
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

/-- Helper 1 for `SL4c`: for any nontrivial normal subgroup `N` of `E8CompactGroup`, the set
    `{x - n_R x | n ∈ N, x ∈ E8Compact}` contains an `ℝ`-basis of `E8Compact`. -/
private lemma e8CompactGroup_normal_span_basis (N : Subgroup E8CompactGroup) (hN : N.Normal)
    (hbot : N ≠ ⊥) :
    ∃ (b_N : Module.Basis (Fin 248) ℝ E8Compact)
      (nk : Fin 248 → E8CompactGroup) (Xk : Fin 248 → E8Compact),
      (∀ k : Fin 248, nk k ∈ N) ∧
      (∀ k : Fin 248, Xk k - matToE8Lin (nk k).1.1 (Xk k) = b_N k) := by
  have hex_g₀ : ∃ g₀ ∈ N, g₀ ≠ 1 := by
    by_contra hall
    apply hbot
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hg1
    exact hall ⟨g, hg, hg1⟩
  obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := hex_g₀
  have hex_x₀ : ∃ x₀ : E8Compact, x₀ - matToE8Lin g₀.1.1 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg₀_ne
    rcases g₀.2 with ⟨ag, _, hag⟩
    have hg_im : ∀ i j : Fin 248, (g₀.1.1 i j).im = 0 := by rw [← hag]; exact ag.2.1
    have hcol : g₀.1.1.map Complex.re = (1 : Matrix (Fin 248) (Fin 248) ℂ).map Complex.re := by
      refine matrix_eq_of_mulVec_eq fun v ↦ ?_
      set w := e8Fin248Equiv.symm v
      have hw : e8Fin248Equiv w = v := e8Fin248Equiv.apply_symm_apply v
      have hw_eq : matToE8Lin g₀.1.1 w = w := (sub_eq_zero.mp (hall w)).symm
      have heq_w := congrArg e8Fin248Equiv hw_eq
      rw [e8Fin248Equiv_matToE8Lin, hw] at heq_w
      rw [heq_w, one_map_re_248, Matrix.one_mulVec]
    apply e8CompactGroup_ext
    ext i j; apply Complex.ext
    · exact congrFun (congrFun hcol i) j
    · change (g₀.1.1 i j).im = ((1 : Matrix (Fin 248) (Fin 248) ℂ) i j).im
      rw [hg_im, one_im_zero_248]
  obtain ⟨x₀, hx₀_ne⟩ := hex_x₀
  let S_gen : Set E8Compact :=
    {w : E8Compact | ∃ n ∈ N, ∃ x : E8Compact, w = x - matToE8Lin n.1.1 x}
  set W_N : Submodule ℝ E8Compact := Submodule.span ℝ S_gen
  set W_coord : Submodule ℝ (Fin 248 → ℝ) := W_N.map e8Fin248Equiv.toLinearMap
  have hWcoord_cl : IsClosed (W_coord : Set (Fin 248 → ℝ)) :=
    W_coord.closed_of_finiteDimensional
  have hWN_lie : ∀ (y : E8Compact) {w : E8Compact}, w ∈ W_N → ⁅y, w⁆ ∈ W_N := by
    intro y w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro w₀ ⟨n, hn, x, rfl⟩
      set w₀ := x - matToE8Lin n.1.1 x
      have hseq_mem : ∀ k : ℕ,
          e8Fin248Equiv ((1 / (k + 1 : ℝ) : ℝ)⁻¹ •
            (matToE8Lin (e8Exp y (1 / (k + 1 : ℝ))).1.1 w₀ - w₀)) ∈ W_coord := by
        intro k
        set u := e8Exp y (1 / (k + 1 : ℝ))
        set n' := u * n * u⁻¹
        have hn' : n' ∈ N := hN.conj_mem n hn u
        have hu_im : ∀ i j : Fin 248, (u.1.1 i j).im = 0 := by
          rcases u.2 with ⟨au, _, hau⟩; rw [← hau]; exact au.2.1
        have hn_im : ∀ i j : Fin 248, (n.1.1 i j).im = 0 := by
          rcases n.2 with ⟨an, _, han⟩; rw [← han]; exact an.2.1
        have hn'_im : ∀ i j : Fin 248, (n'.1.1 i j).im = 0 := by
          rcases n'.2 with ⟨an', _, han'⟩; rw [← han']; exact an'.2.1
        have hconj_act : matToE8Lin u.1.1 (matToE8Lin n.1.1 x) =
            matToE8Lin n'.1.1 (matToE8Lin u.1.1 x) := by
          rw [← LinearMap.comp_apply, ← matToE8Lin_mul_of_im_zero hu_im hn_im,
            ← LinearMap.comp_apply, ← matToE8Lin_mul_of_im_zero hn'_im hu_im]
          have hmul : n' * u = u * n := by dsimp [n']; group
          have hmat : n'.1.1 * u.1.1 = u.1.1 * n.1.1 :=
            congrArg (fun g : E8CompactGroup ↦ g.1.1) hmul
          rw [hmat]
        have hmem_u : matToE8Lin u.1.1 w₀ ∈ W_N := by
          dsimp only [w₀]
          rw [map_sub, hconj_act]
          exact Submodule.subset_span ⟨n', hn', matToE8Lin u.1.1 x, rfl⟩
        exact ⟨_, W_N.smul_mem _ (W_N.sub_mem hmem_u (Submodule.subset_span ⟨n, hn, x, rfl⟩)), rfl⟩
      have hcoord : Tendsto (fun k : ℕ ↦
          e8Fin248Equiv ((1 / (k + 1 : ℝ) : ℝ)⁻¹ •
            (matToE8Lin (e8Exp y (1 / (k + 1 : ℝ))).1.1 w₀ - w₀)))
          atTop (𝓝 (e8Fin248Equiv ⁅y, w₀⁆)) := by
        refine tendsto_pi_nhds.mpr fun p ↦ ?_
        have hentry : ∀ q : Fin 248,
            Tendsto (fun k : ℕ ↦
              (1 / (k + 1 : ℝ) : ℝ)⁻¹ *
                ((NormedSpace.exp ((1 / (k + 1 : ℝ)) • adMatC y) p q).re -
                  ((1 : Matrix (Fin 248) (Fin 248) ℂ) p q).re))
              atTop (𝓝 (adMatR y p q)) := by
          intro q
          have hd := hasDerivAt_re_of_complex (hasDerivAt_matrix_exp_entry (adMatC y) 0 p q)
          rw [hasDerivAt_iff_tendsto_slope_zero] at hd
          simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, zero_add,
            adMatC_apply_re] at hd
          have hnhds : Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Filter.Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩
          exact (hd.comp hnhds).congr fun k ↦ by dsimp only [Function.comp]; rfl
        have hsum_t := tendsto_finsetSum (Finset.univ : Finset (Fin 248)) fun q _ ↦
          (hentry q).mul_const (e8Fin248Equiv w₀ q)
        have hgoal : e8Fin248Equiv ⁅y, w₀⁆ p =
            ∑ q : Fin 248, adMatR y p q * e8Fin248Equiv w₀ q := by
          rw [← adMatR_mulVec]; rfl
        rw [hgoal]
        refine hsum_t.congr fun k ↦ ?_
        simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have hw₀_id : e8Fin248Equiv w₀ p =
            ∑ q : Fin 248, ((1 : Matrix (Fin 248) (Fin 248) ℂ) p q).re * e8Fin248Equiv w₀ q := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hqp; simp [Matrix.one_apply_ne (Ne.symm hqp)]
          · intro h; exact absurd (Finset.mem_univ p) h
        have hexp_act : e8Fin248Equiv (matToE8Lin (e8Exp y (1 / (k + 1 : ℝ))).1.1 w₀) p =
            ∑ q : Fin 248, (NormedSpace.exp ((1 / (k + 1 : ℝ)) • adMatC y) p q).re *
              e8Fin248Equiv w₀ q := by
          rw [e8Fin248Equiv_matToE8Lin]; simp [e8Exp, Matrix.mulVec, dotProduct]
        rw [hexp_act, hw₀_id, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      have hmem_coord := hWcoord_cl.mem_of_tendsto hcoord (Filter.Eventually.of_forall hseq_mem)
      rcases hmem_coord with ⟨u_mem, hu_WN, hu_eq⟩
      exact e8Fin248Equiv.injective hu_eq ▸ hu_WN
    · rw [lie_zero]; exact W_N.zero_mem
    · intro u v _ _ hu hv; rw [lie_add]; exact W_N.add_mem hu hv
    · intro r u _ hu; rw [lie_smul]; exact W_N.smul_mem r hu
  let J_N : LieIdeal ℝ E8Compact :=
    { toSubmodule := W_N
      lie_mem := fun {y w} hw ↦ hWN_lie y hw }
  have hJN_ne_bot : J_N ≠ ⊥ := by
    intro hb
    have hmem : x₀ - matToE8Lin g₀.1.1 x₀ ∈ J_N :=
      Submodule.subset_span ⟨g₀, hg₀_mem, x₀, rfl⟩
    rw [hb, LieSubmodule.mem_bot] at hmem
    exact hx₀_ne hmem
  have hJN_top : J_N = ⊤ := (e8Compact_ideal_dichotomy J_N).resolve_left hJN_ne_bot
  have hWN_top : Submodule.span ℝ S_gen = ⊤ := congrArg LieSubmodule.toSubmodule hJN_top
  obtain ⟨b_set, hb_sub, hspan_b, hli_b⟩ := exists_linearIndependent ℝ S_gen
  have hfin_b : Finite b_set := hli_b.finite
  letI : Fintype b_set := @Fintype.ofFinite b_set hfin_b
  let b_raw : Module.Basis b_set ℝ E8Compact :=
    Module.Basis.mk hli_b (by rw [Subtype.range_coe, hspan_b, hWN_top])
  have hcard_b : Fintype.card b_set = 248 := by
    have h := Module.finrank_eq_card_basis b_raw
    rw [finrank_e8Compact] at h
    exact h.symm
  let e_idx : Fin 248 ≃ b_set := (Fintype.equivFinOfCardEq hcard_b).symm
  let b_N : Module.Basis (Fin 248) ℝ E8Compact := b_raw.reindex e_idx.symm
  have hb_N_mem : ∀ k : Fin 248, b_N k ∈ S_gen := fun k ↦ by
    have : b_N k = (e_idx k : E8Compact) := by simp [b_N, b_raw]
    rw [this]
    exact hb_sub (e_idx k).2
  choose nk hnk_mem Xk hXk_eq using hb_N_mem
  exact ⟨b_N, nk, Xk, hnk_mem, fun k ↦ (hXk_eq k).symm⟩

/-- Helper 1b for `SL4c`: `ℓ¹`-to-Frobenius operator bound for any `ℝ`-linear functional family
    factoring through `Complex.re`. -/
private lemma exists_lin_map_l1_le_frobNorm
    (L : Matrix (Fin 248) (Fin 248) ℂ →ₗ[ℝ] (Fin 248 → ℝ))
    (hre : ∀ M₁ M₂ : Matrix (Fin 248) (Fin 248) ℂ,
      M₁.map Complex.re = M₂.map Complex.re → L M₁ = L M₂) :
    ∃ C_L : ℝ, 1 ≤ C_L ∧
      ∀ M : Matrix (Fin 248) (Fin 248) ℂ, (∑ k : Fin 248, |L M k|) ≤ C_L * frobNorm M := by
  have hex_E : ∃ E_re : Fin 248 → Fin 248 → Matrix (Fin 248) (Fin 248) ℂ,
      ∀ M : Matrix (Fin 248) (Fin 248) ℂ,
        M.map Complex.re = (∑ p : Fin 248, ∑ q : Fin 248, (M p q).re • E_re p q).map Complex.re := by
    refine ⟨fun p q ↦ Matrix.of fun i j ↦ if i = p ∧ j = q then 1 else 0, fun M ↦ ?_⟩
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hqj; simp [hqj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro p _ hpi
      exact Finset.sum_eq_zero fun q _ ↦ by simp [hpi.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨E_re, hE_re⟩ := hex_E
  refine ⟨1 + ∑ p : Fin 248, ∑ q : Fin 248, ∑ k : Fin 248, |L (E_re p q) k|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    fun M ↦ ?_⟩
  have hLM : L M = ∑ p : Fin 248, ∑ q : Fin 248, (M p q).re • L (E_re p q) := by
    rw [hre M _ (hE_re M), map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ map_smul L ((M p q).re) (E_re p q)
  have hentry_re : ∀ p q : Fin 248, |(M p q).re| ≤ frobNorm M := fun p q ↦
    (Complex.abs_re_le_norm (M p q)).trans (matrix_entry_norm_le_frobNorm M p q)
  rw [hLM]
  calc (∑ k : Fin 248, |(∑ p : Fin 248, ∑ q : Fin 248, (M p q).re • L (E_re p q)) k|)
      ≤ ∑ k : Fin 248, ∑ p : Fin 248, ∑ q : Fin 248, |(M p q).re| * |L (E_re p q) k| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [abs_mul]
    _ = ∑ p : Fin 248, ∑ q : Fin 248, |(M p q).re| * ∑ k : Fin 248, |L (E_re p q) k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p : Fin 248, ∑ q : Fin 248, frobNorm M * ∑ k : Fin 248, |L (E_re p q) k| :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (hentry_re p q)
            (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    _ = (∑ p : Fin 248, ∑ q : Fin 248, ∑ k : Fin 248, |L (E_re p q) k|) * frobNorm M := by
        simp_rw [← Finset.mul_sum]; ring
    _ ≤ (1 + ∑ p : Fin 248, ∑ q : Fin 248, ∑ k : Fin 248, |L (E_re p q) k|) * frobNorm M :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (frobNorm_nonneg M)

/-- Helper 1c for `SL4c`: opaque normalized commutator factors `commFactor k s ∈ N` and `L_inv`. -/
private lemma e8CompactGroup_commFactor_setup (N : Subgroup E8CompactGroup) (hN : N.Normal)
    (hbot : N ≠ ⊥) :
    ∃ (A B : Fin 248 → Matrix (Fin 248) (Fin 248) ℂ)
      (commFactor : Fin 248 → ℝ → E8CompactGroup)
      (L_inv : Matrix (Fin 248) (Fin 248) ℂ →ₗ[ℝ] (Fin 248 → ℝ))
      (C_L : ℝ),
      1 ≤ C_L ∧
      (∀ k : Fin 248, frobNorm (A k) ≤ 1) ∧
      (∀ k : Fin 248, frobNorm (B k) ≤ 1) ∧
      (∀ (k : Fin 248) (s : ℝ), commFactor k s ∈ N) ∧
      (∀ (k : Fin 248) (s : ℝ),
        (commFactor k s).1.1 = NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • B k))) ∧
      (∀ {P : Matrix (Fin 248) (Fin 248) ℂ},
        P ∈ lieTangent e8Subgroup isClosed_e8Subgroup →
        ∑ k : Fin 248, L_inv P k • (A k - B k) = P) ∧
      (∀ M : Matrix (Fin 248) (Fin 248) ℂ, (∑ k : Fin 248, |L_inv M k|) ≤ C_L * frobNorm M) := by
  obtain ⟨b_N, nk, Xk, hnk_mem, hXk_eq⟩ := e8CompactGroup_normal_span_basis N hN hbot
  have hex_R : ∃ R_sum : ℝ, 0 < R_sum ∧ ∀ k : Fin 248, frobNorm (adMatC (Xk k)) ≤ R_sum :=
    ⟨1 + ∑ j : Fin 248, frobNorm (adMatC (Xk j)),
     lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _),
     fun k ↦ (Finset.single_le_sum (f := fun j : Fin 248 ↦ frobNorm (adMatC (Xk j)))
       (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_univ k)).trans
       (le_add_of_nonneg_left zero_le_one)⟩
  obtain ⟨R_sum, hR_pos, hXk_le_R⟩ := hex_R
  have hex_lam : ∃ lam0 : ℝ, 0 < lam0 ∧ R_sum * lam0 = 1 ∧ lam0 * R_sum ≤ 1 :=
    ⟨1 / R_sum, div_pos zero_lt_one hR_pos, mul_one_div_cancel hR_pos.ne',
     by rw [one_div_mul_cancel hR_pos.ne']⟩
  obtain ⟨lam0, hlam0_pos, hR_lam0, _⟩ := hex_lam
  have hex_AB : ∃ (A B : Fin 248 → Matrix (Fin 248) (Fin 248) ℂ)
      (commFactor : Fin 248 → ℝ → E8CompactGroup),
      (∀ k : Fin 248, A k - B k = lam0 • adMatC (b_N k)) ∧
      (∀ k : Fin 248, frobNorm (A k) ≤ 1) ∧
      (∀ k : Fin 248, frobNorm (B k) ≤ 1) ∧
      (∀ (k : Fin 248) (s : ℝ), commFactor k s ∈ N) ∧
      (∀ (k : Fin 248) (s : ℝ),
        (commFactor k s).1.1 = NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • B k))) := by
    let X' : Fin 248 → E8Compact := fun k ↦ lam0 • Xk k
    let A : Fin 248 → Matrix (Fin 248) (Fin 248) ℂ := fun k ↦ adMatC (X' k)
    let B : Fin 248 → Matrix (Fin 248) (Fin 248) ℂ :=
      fun k ↦ adMatC (matToE8Lin (nk k).1.1 (X' k))
    have hAB_sub : ∀ k : Fin 248, A k - B k = lam0 • adMatC (b_N k) := fun k ↦ by
      dsimp only [A, B, X']
      rw [map_smul, map_smul, map_smul, ← smul_sub, ← map_sub, hXk_eq k]
    have hA_norm : ∀ k : Fin 248, frobNorm (A k) ≤ 1 := fun k ↦ by
      dsimp only [A, X']
      rw [map_smul, frobNorm_smul, abs_of_pos hlam0_pos]
      have h1 : lam0 * frobNorm (adMatC (Xk k)) ≤ lam0 * R_sum :=
        mul_le_mul_of_nonneg_left (hXk_le_R k) hlam0_pos.le
      rwa [mul_comm lam0 R_sum, hR_lam0] at h1
    have hB_norm : ∀ k : Fin 248, frobNorm (B k) ≤ 1 := fun k ↦ by
      have hconj : B k = (nk k).1.1 * A k * ((nk k)⁻¹).1.1 :=
        (e8CompactGroup_conj_adMatC (nk k) (X' k)).symm
      rw [hconj, frobNorm_unitary_mul_right _ ((nk k)⁻¹).1,
        frobNorm_unitary_mul_left (nk k).1]
      exact hA_norm k
    let commFactor : Fin 248 → ℝ → E8CompactGroup :=
      fun k s ↦ e8Exp (X' k) s * nk k * (e8Exp (X' k) s)⁻¹ * (nk k)⁻¹
    have hcomm_mem : ∀ (k : Fin 248) (s : ℝ), commFactor k s ∈ N := fun k s ↦ by
      dsimp only [commFactor]
      have h1 : e8Exp (X' k) s * nk k * (e8Exp (X' k) s)⁻¹ ∈ N :=
        hN.conj_mem (nk k) (hnk_mem k) (e8Exp (X' k) s)
      exact N.mul_mem h1 (N.inv_mem (hnk_mem k))
    have hcomm_mat : ∀ (k : Fin 248) (s : ℝ),
        (commFactor k s).1.1 = NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • B k)) := by
      intro k s
      have hexp_inv : ((e8Exp (X' k) s)⁻¹).1.1 = NormedSpace.exp (-(s • A k)) := by
        have hmul : (e8Exp (X' k) s).1.1 * NormedSpace.exp (-(s • A k)) = 1 := by
          change NormedSpace.exp (s • A k) * NormedSpace.exp (-(s • A k)) = 1
          have hc : Commute (s • A k) (-(s • A k)) := by
            change (s • A k) * -(s • A k) = -(s • A k) * (s • A k); simp
          rw [← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
        have hl : ((e8Exp (X' k) s)⁻¹).1.1 * (e8Exp (X' k) s).1.1 = 1 := by
          change ((e8Exp (X' k) s)⁻¹ * e8Exp (X' k) s).1.1 = 1; simp
        calc ((e8Exp (X' k) s)⁻¹).1.1
            = ((e8Exp (X' k) s)⁻¹).1.1 * ((e8Exp (X' k) s).1.1 * NormedSpace.exp (-(s • A k))) := by
              rw [hmul, Matrix.mul_one]
          _ = (((e8Exp (X' k) s)⁻¹).1.1 * (e8Exp (X' k) s).1.1) * NormedSpace.exp (-(s • A k)) := by
              rw [← Matrix.mul_assoc]
          _ = NormedSpace.exp (-(s • A k)) := by rw [hl, Matrix.one_mul]
      have hconj : (nk k).1.1 * NormedSpace.exp (-(s • A k)) * ((nk k)⁻¹).1.1 =
          NormedSpace.exp (-(s • B k)) := by
        rw [e8CompactGroup_conj_exp]
        congr 1
        rw [Matrix.mul_neg, Matrix.neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        dsimp only [A, B]
        rw [e8CompactGroup_conj_adMatC]
      change (e8Exp (X' k) s).1.1 * (nk k).1.1 * ((e8Exp (X' k) s)⁻¹).1.1 * ((nk k)⁻¹).1.1 = _
      rw [hexp_inv, Matrix.mul_assoc (e8Exp (X' k) s).1.1, Matrix.mul_assoc (e8Exp (X' k) s).1.1,
        hconj]
      rfl
    exact ⟨A, B, commFactor, hAB_sub, hA_norm, hB_norm, hcomm_mem, hcomm_mat⟩
  obtain ⟨A, B, commFactor, hAB_sub, hA_norm, hB_norm, hcomm_mem, hcomm_mat⟩ := hex_AB
  have hex_Linv : ∃ L_inv : Matrix (Fin 248) (Fin 248) ℂ →ₗ[ℝ] (Fin 248 → ℝ),
      (∀ M₁ M₂ : Matrix (Fin 248) (Fin 248) ℂ,
        M₁.map Complex.re = M₂.map Complex.re → L_inv M₁ = L_inv M₂) ∧
      (∀ {P : Matrix (Fin 248) (Fin 248) ℂ},
        P ∈ lieTangent e8Subgroup isClosed_e8Subgroup →
        ∑ k : Fin 248, L_inv P k • (A k - B k) = P) := by
    let L_inv : Matrix (Fin 248) (Fin 248) ℂ →ₗ[ℝ] (Fin 248 → ℝ) :=
      R_sum • (b_N.equivFun.toLinearMap ∘ₗ invAdMatC)
    refine ⟨L_inv, fun M₁ M₂ hM ↦ ?_, fun {P} hP ↦ ?_⟩
    · have hinv : invAdMatC M₁ = invAdMatC M₂ := invAdMatC_congr_re hM
      dsimp only [L_inv]
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, hinv]
    · have hterm : ∀ k : Fin 248, L_inv P k • (A k - B k) =
          adMatC ((b_N.repr (invAdMatC P)) k • b_N k) := fun k ↦ by
        rw [hAB_sub k]
        have hLk : L_inv P k = R_sum * (b_N.repr (invAdMatC P)) k := by
          dsimp only [L_inv]
          rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
        rw [hLk, smul_smul, mul_right_comm R_sum _ lam0, hR_lam0, one_mul, map_smul]
      simp_rw [hterm]
      rw [← map_sum, b_N.sum_repr, adMatC_invAdMatC_of_mem_lieTangent hP]
  obtain ⟨L_inv, hL_re, hL_id⟩ := hex_Linv
  obtain ⟨C_L, hCL_ge1, hCL_bound⟩ := exists_lin_map_l1_le_frobNorm L_inv hL_re
  exact ⟨A, B, commFactor, L_inv, C_L, hCL_ge1, hA_norm, hB_norm, hcomm_mem, hcomm_mat,
    hL_id, hCL_bound⟩

/-- Helper 2 for `SL4c`: builds the `248`-factor commutator-product map `G_map : (Fin 248 → ℝ) → E8CompactGroup`
    in `N`, its tangent linear right-inverse `L_inv`, and quadratic remainder `rem248`. -/
private lemma e8CompactGroup_commProduct_map (N : Subgroup E8CompactGroup) (hN : N.Normal)
    (hbot : N ≠ ⊥) :
    ∃ (G_map : (Fin 248 → ℝ) → E8CompactGroup)
      (L_inv : Matrix (Fin 248) (Fin 248) ℂ →ₗ[ℝ] (Fin 248 → ℝ))
      (rem248 : (Fin 248 → ℝ) → Matrix (Fin 248) (Fin 248) ℂ)
      (C_L : ℝ),
      1 ≤ C_L ∧
      (∀ c : Fin 248 → ℝ, G_map c ∈ N) ∧
      rem248 0 = 0 ∧
      (∀ {P : Matrix (Fin 248) (Fin 248) ℂ},
        P ∈ lieTangent e8Subgroup isClosed_e8Subgroup →
        (G_map (L_inv P)).1.1 - 1 - rem248 (L_inv P) = P) ∧
      (∀ M : Matrix (Fin 248) (Fin 248) ℂ, (∑ k : Fin 248, |L_inv M k|) ≤ C_L * frobNorm M) ∧
      (∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 → ∀ c c' : Fin 248 → ℝ,
        (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
        frobNorm ((G_map c').1.1 - 1) ≤ 4 * (248 : ℝ) * ρ ∧
        frobNorm (rem248 c - rem248 c') ≤
          (32 * (248 : ℝ) + 16 * (248 : ℝ) ^ 2) * ρ * ∑ k : Fin 248, |c k - c' k|) := by
  obtain ⟨A, B, commFactor, L_inv, C_L, hCL_ge1, hA_norm, hB_norm, hcomm_mem, hcomm_mat,
    hL_id, hCL_bound⟩ := e8CompactGroup_commFactor_setup N hN hbot
  have hex_seq : ∃ (prodGroup : ℕ → (Fin 248 → ℝ) → E8CompactGroup)
      (linSum : ℕ → (Fin 248 → ℝ) → Matrix (Fin 248) (Fin 248) ℂ),
      (∀ c, prodGroup 0 c = 1) ∧
      (∀ m c, prodGroup (m + 1) c =
        if hm : m < 248 then prodGroup m c * commFactor ⟨m, hm⟩ (c ⟨m, hm⟩) else prodGroup m c) ∧
      (∀ c, linSum 0 c = 0) ∧
      (∀ m c, linSum (m + 1) c =
        if hm : m < 248 then linSum m c + c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else linSum m c) :=
    ⟨fun j c ↦ Nat.rec 1 (fun m acc ↦
        if hm : m < 248 then acc * commFactor ⟨m, hm⟩ (c ⟨m, hm⟩) else acc) j,
     fun j c ↦ Nat.rec 0 (fun m acc ↦
        if hm : m < 248 then acc + c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else acc) j,
     fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨prodGroup, linSum, hprod_zero, hprod_succ, hlin_zero, hlin_succ⟩ := hex_seq
  have hprod_mem : ∀ j c, prodGroup j c ∈ N := fun j c ↦ by
    induction j with
    | zero => rw [hprod_zero]; exact N.one_mem
    | succ m ih =>
      rw [hprod_succ]
      split_ifs with hm
      · exact N.mul_mem ih (hcomm_mem _ _)
      · exact ih
  have hlin_248 : ∀ c : Fin 248 → ℝ,
      linSum 248 c = ∑ k : Fin 248, c k • (A k - B k) := by
    intro c
    have hrange : ∀ j : ℕ, j ≤ 248 →
        linSum j c = ∑ m ∈ Finset.range j,
          (if hm : m < 248 then c ⟨m, hm⟩ • (A ⟨m, hm⟩ - B ⟨m, hm⟩) else 0) := by
      intro j hj
      induction j with
      | zero => simp [hlin_zero]
      | succ m ih =>
        have hm : m < 248 := Nat.lt_of_succ_le hj
        rw [hlin_succ, dite_eq_left hm, Finset.sum_range_succ, dite_eq_left hm, ih hm.le]
    rw [hrange 248 le_rfl]
    refine Finset.sum_bij (fun m hm ↦ (⟨m, Finset.mem_range.mp hm⟩ : Fin 248))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ h ↦ congrArg Fin.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, Fin.eta k k.2⟩)
      (fun m hm ↦ by rw [dite_eq_left (Finset.mem_range.mp hm)])
  have hex_rem : ∃ remMat : ℕ → (Fin 248 → ℝ) → Matrix (Fin 248) (Fin 248) ℂ,
      ∀ j c, remMat j c = (prodGroup j c).1.1 - 1 - linSum j c :=
    ⟨fun j c ↦ (prodGroup j c).1.1 - 1 - linSum j c, fun _ _ ↦ rfl⟩
  obtain ⟨remMat, hrem_def⟩ := hex_rem
  have hrem_zero_vec : ∀ j : ℕ, prodGroup j 0 = 1 ∧ linSum j 0 = 0 ∧ remMat j 0 = 0 := by
    intro j
    induction j with
    | zero => exact ⟨hprod_zero 0, hlin_zero 0, by rw [hrem_def, hprod_zero 0, hlin_zero 0]; simp⟩
    | succ m ih =>
      rcases ih with ⟨hp0, hl0, _⟩
      have hp1 : prodGroup (m + 1) 0 = 1 := by
        rw [hprod_succ]; split_ifs with hm
        · rw [hp0, one_mul]
          apply e8CompactGroup_ext
          rw [hcomm_mat]; simp
        · exact hp0
      have hl1 : linSum (m + 1) 0 = 0 := by
        rw [hlin_succ]; split_ifs with hm <;> simp [hl0]
      exact ⟨hp1, hl1, by rw [hrem_def, hp1, hl1]; simp⟩
  have hprod_lip : ∀ (j : ℕ), j ≤ 248 → ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 / 20 →
      ∀ (c c' : Fin 248 → ℝ),
        (∀ k, |c k| ≤ ρ) → (∀ k, |c' k| ≤ ρ) →
        frobNorm ((prodGroup j c).1.1 - (prodGroup j c').1.1) ≤
          4 * ∑ k : Fin 248, |c k - c' k| ∧
        frobNorm ((prodGroup j c').1.1 - 1) ≤ 4 * (j : ℝ) * ρ ∧
        frobNorm (remMat j c - remMat j c') ≤
          (32 * (j : ℝ) + 16 * (j : ℝ) ^ 2) * ρ * ∑ k : Fin 248, |c k - c' k| := by
    intro j hj ρ hρ0 hρ20 c c' hc hc'
    set S := ∑ k : Fin 248, |c k - c' k|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    induction j with
    | zero =>
      rw [hrem_def, hrem_def]
      simp [hprod_zero, hlin_zero, hS_nn]
    | succ m ih =>
      have hm : m < 248 := Nat.lt_of_succ_le hj
      rcases ih hm.le with ⟨ih_diff, ih_one, ih_rem⟩
      set km : Fin 248 := ⟨m, hm⟩
      have hkm_le_S : |c km - c' km| ≤ S :=
        Finset.single_le_sum (f := fun k : Fin 248 ↦ |c k - c' k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ km)
      obtain ⟨hf_lip, hf_one_c, hf_rem⟩ := single_factor_lip_bounds (hA_norm km) (hB_norm km)
        hρ0 hρ20 (hc km) (hc' km)
      obtain ⟨_, hf_one_c', _⟩ := single_factor_lip_bounds (hA_norm km) (hB_norm km)
        hρ0 hρ20 (hc' km) (hc' km)
      rw [← hcomm_mat km (c km), ← hcomm_mat km (c' km)] at hf_lip hf_rem
      rw [← hcomm_mat km (c km)] at hf_one_c
      rw [← hcomm_mat km (c' km)] at hf_one_c'
      have hpartial : ∀ r : ℕ, r ≤ 248 →
          frobNorm ((prodGroup r c).1.1 - (prodGroup r c').1.1) ≤
            4 * ∑ i ∈ Finset.range r,
              (if hi : i < 248 then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0) := by
        intro r hr
        induction r with
        | zero => simp [hprod_zero]
        | succ q ihq =>
          have hq : q < 248 := Nat.lt_of_succ_le hr
          set kq : Fin 248 := ⟨q, hq⟩
          obtain ⟨hq_lip, _, _⟩ := single_factor_lip_bounds (hA_norm kq) (hB_norm kq)
            hρ0 hρ20 (hc kq) (hc' kq)
          rw [← hcomm_mat kq (c kq), ← hcomm_mat kq (c' kq)] at hq_lip
          rw [hprod_succ q c, hprod_succ q c', dite_eq_left hq, dite_eq_left hq,
            Finset.sum_range_succ, dite_eq_left hq]
          change frobNorm ((prodGroup q c).1.1 * (commFactor kq (c kq)).1.1 -
              (prodGroup q c').1.1 * (commFactor kq (c' kq)).1.1) ≤ _
          have hid : (prodGroup q c).1.1 * (commFactor kq (c kq)).1.1 -
              (prodGroup q c').1.1 * (commFactor kq (c' kq)).1.1 =
              ((prodGroup q c).1.1 - (prodGroup q c').1.1) * (commFactor kq (c kq)).1.1 +
                (prodGroup q c').1.1 * ((commFactor kq (c kq)).1.1 - (commFactor kq (c' kq)).1.1) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
          rw [hid]
          have ht := frobNorm_add_le
            (((prodGroup q c).1.1 - (prodGroup q c').1.1) * (commFactor kq (c kq)).1.1)
            ((prodGroup q c').1.1 * ((commFactor kq (c kq)).1.1 - (commFactor kq (c' kq)).1.1))
          rw [frobNorm_unitary_mul_right _ (commFactor kq (c kq)).1,
            frobNorm_unitary_mul_left (prodGroup q c').1] at ht
          linarith [ihq hq.le]
      have hrange_le_S : ∀ r : ℕ, r ≤ 248 →
          (∑ i ∈ Finset.range r, (if hi : i < 248 then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0)) ≤ S := by
        intro r hr
        have hsub : (Finset.range r).attach.image
            (fun x : {i // i ∈ Finset.range r} ↦
              (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin 248)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have h1 : (∑ i ∈ Finset.range r,
            (if hi : i < 248 then |c ⟨i, hi⟩ - c' ⟨i, hi⟩| else 0)) =
            ∑ k ∈ (Finset.range r).attach.image
              (fun x : {i // i ∈ Finset.range r} ↦
                (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hr⟩ : Fin 248)),
              |c k - c' k| := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach (Finset.range r)]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [dite_eq_left (lt_of_lt_of_le (Finset.mem_range.mp x.2) hr)]
          · intro x _ y _ hxy
            exact Subtype.ext (congrArg Fin.val hxy)
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      refine ⟨?_, ?_, ?_⟩
      · exact (hpartial (m + 1) hj).trans
          (mul_le_mul_of_nonneg_left (hrange_le_S (m + 1) hj) (by norm_num))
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
      · rw [hrem_def (m + 1) c, hrem_def (m + 1) c']
        rw [hrem_def m c, hrem_def m c'] at ih_rem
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
          have hprod_one : ∀ M N : Matrix (Fin 248) (Fin 248) ℂ,
              M * N - 1 = (M - 1) + (N - 1) + (M - 1) * (N - 1) := fun M N ↦ by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.one_mul]
            abel
          have hPM1 := hprod_one Pc Mc
          have hPM2 := hprod_one Pc' Mc'
          have hcross : (Pc - 1) * (Mc - 1) - (Pc' - 1) * (Mc' - 1) =
              (Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc') := by
            have hp_sub : Pc - Pc' = (Pc - 1) - (Pc' - 1) := (sub_sub_sub_cancel_right Pc Pc' 1).symm
            have hm_sub : Mc - Mc' = (Mc - 1) - (Mc' - 1) := (sub_sub_sub_cancel_right Mc Mc' 1).symm
            rw [hp_sub, hm_sub,
              Matrix.sub_mul (Pc - 1) (Pc' - 1) (Mc - 1),
              Matrix.mul_sub (Pc' - 1) (Mc - 1) (Mc' - 1)]
            abel
          dsimp only [Rc, Rc']
          rw [hPM1, hPM2, ← hcross]
          abel
        change frobNorm ((Pc * Mc - 1 - (Lc + c km • (A km - B km))) -
            (Pc' * Mc' - 1 - (Lc' + c' km • (A km - B km)))) ≤ _
        rw [hid]
        have ht1 := frobNorm_add_le (((Pc - 1 - Lc) - (Pc' - 1 - Lc')) + (Rc - Rc'))
          ((Pc - Pc') * (Mc - 1) + (Pc' - 1) * (Mc - Mc'))
        have ht2 := frobNorm_add_le ((Pc - 1 - Lc) - (Pc' - 1 - Lc')) (Rc - Rc')
        have ht3 := frobNorm_add_le ((Pc - Pc') * (Mc - 1)) ((Pc' - 1) * (Mc - Mc'))
        have hm1 : frobNorm ((Pc - Pc') * (Mc - 1)) ≤ (4 * S) * (4 * ρ) :=
          (frobNorm_mul_le _ _).trans
            (mul_le_mul ih_diff (hf_one_c.trans (by linarith [hc km]))
              (frobNorm_nonneg _) (by positivity))
        have hm2 : frobNorm ((Pc' - 1) * (Mc - Mc')) ≤ (4 * (m : ℝ) * ρ) * (4 * S) :=
          (frobNorm_mul_le _ _).trans
            (mul_le_mul ih_one (hf_lip.trans (by linarith))
              (frobNorm_nonneg _) (by positivity))
        have hf_rem_S : frobNorm (Rc - Rc') ≤ 16 * ρ * S :=
          hf_rem.trans (mul_le_mul_of_nonneg_left hkm_le_S (by positivity))
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hρS_nn : 0 ≤ ρ * S := mul_nonneg hρ0 hS_nn
        push_cast
        nlinarith
  refine ⟨prodGroup 248, L_inv, remMat 248, C_L, hCL_ge1, hprod_mem 248, (hrem_zero_vec 248).2.2,
    fun {P} hP ↦ ?_, hCL_bound, fun {ρ} hρ0 hρ20 c c' hc hc' ↦ ?_⟩
  · rw [hrem_def 248 (L_inv P), hlin_248 (L_inv P), hL_id hP]
    abel
  · have h := hprod_lip 248 le_rfl hρ0 hρ20 c c' hc hc'
    have hc248 : ((248 : ℕ) : ℝ) = (248 : ℝ) := Nat.cast_ofNat
    rw [hc248] at h
    exact ⟨h.2.1, h.2.2⟩

/-- **SL4c (`e8CompactGroup_normal_dichotomy`):** Every abstract normal subgroup `N` of
    `E8CompactGroup` (closed or not!) satisfies `N = ⊥ ∨ N = ⊤`. -/
theorem e8CompactGroup_normal_dichotomy (N : Subgroup E8CompactGroup) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨G_map, L_inv, rem248, C_L, hCL_ge1, hG_mem, hrem_zero, hG_lin, hCL_bound, hG_lip⟩ :=
      e8CompactGroup_commProduct_map N hN hbot
    obtain ⟨δ₁, hδ₁_pos, hinj_proj⟩ := exists_projLie_injective_radius
    have hCL_pos : 0 < C_L := by linarith
    set ρ : ℝ := min (1 / 20) (min (1 / (2000000 * C_L)) (δ₁ / 2000))
    have hρ_pos : 0 < ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hρ_le20 : ρ ≤ 1 / 20 := min_le_left _ _
    have hρ_CL : 1000000 * ρ * C_L ≤ 1 / 2 := by
      have hle : ρ ≤ 1 / (2000000 * C_L) := (min_le_right _ _).trans (min_le_left _ _)
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1000000)) hCL_pos.le
      have hval : 1000000 * (1 / (2000000 * C_L)) * C_L = 1 / 2 := by
        field_simp [hCL_pos.ne']; ring
      rwa [hval] at hm
    have hρ_δ₁ : 4 * 248 * ρ < δ₁ := by
      have hle : ρ ≤ δ₁ / 2000 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    set r_target : ℝ := min (ρ / (2 * C_L)) δ₁
    have hr_pos : 0 < r_target := lt_min (div_pos hρ_pos (by positivity)) hδ₁_pos
    have hball_in_N : ∀ h : E8CompactGroup, frobNorm (h.1.1 - 1) < r_target → h ∈ N := by
      intro h hh_lt
      set Z := projLie e8Subgroup isClosed_e8Subgroup (h.1.1 - 1)
      have hZ_mem : Z ∈ lieTangent e8Subgroup isClosed_e8Subgroup := projLie_mem _ _ _
      have hZ_norm : frobNorm Z ≤ ρ / (2 * C_L) :=
        (projLie_frobNorm_le _ _ _).trans (hh_lt.le.trans (min_le_left _ _))
      let F_rem : Matrix (Fin 248) (Fin 248) ℂ → Matrix (Fin 248) (Fin 248) ℂ :=
        fun P ↦ projLie e8Subgroup isClosed_e8Subgroup (rem248 (L_inv P))
      have hFrem_zero : F_rem 0 = 0 := by
        dsimp only [F_rem]; rw [map_zero, hrem_zero, projLie_zero]
      have hFrem_lip : ∀ P₁ P₂ : Matrix (Fin 248) (Fin 248) ℂ,
          frobNorm P₁ ≤ ρ / C_L → frobNorm P₂ ≤ ρ / C_L →
          frobNorm (F_rem P₁ - F_rem P₂) ≤ (1 / 2 : ℝ) * frobNorm (P₁ - P₂) := by
        intro P₁ P₂ hP₁ hP₂
        have hc₁ : ∀ k, |L_inv P₁ k| ≤ ρ := fun k ↦ by
          have h1 : |L_inv P₁ k| ≤ ∑ j : Fin 248, |L_inv P₁ j| :=
            Finset.single_le_sum (f := fun j : Fin 248 ↦ |L_inv P₁ j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
          have h2 : C_L * frobNorm P₁ ≤ ρ := by
            calc C_L * frobNorm P₁ ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP₁ hCL_pos.le
              _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
          exact h1.trans ((hCL_bound P₁).trans h2)
        have hc₂ : ∀ k, |L_inv P₂ k| ≤ ρ := fun k ↦ by
          have h1 : |L_inv P₂ k| ≤ ∑ j : Fin 248, |L_inv P₂ j| :=
            Finset.single_le_sum (f := fun j : Fin 248 ↦ |L_inv P₂ j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
          have h2 : C_L * frobNorm P₂ ≤ ρ := by
            calc C_L * frobNorm P₂ ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP₂ hCL_pos.le
              _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
          exact h1.trans ((hCL_bound P₂).trans h2)
        have hrem_lip := (hG_lip hρ_pos.le hρ_le20 (L_inv P₁) (L_inv P₂) hc₁ hc₂).2
        have hsub_Linv : (∑ k : Fin 248, |L_inv P₁ k - L_inv P₂ k|) ≤ C_L * frobNorm (P₁ - P₂) := by
          have heq : ∀ k, L_inv P₁ k - L_inv P₂ k = L_inv (P₁ - P₂) k := fun k ↦ by
            rw [map_sub]; rfl
          simp_rw [heq]; exact hCL_bound (P₁ - P₂)
        have hcoef : (32 * (248 : ℝ) + 16 * (248 : ℝ) ^ 2) ≤ 1000000 := by norm_num
        dsimp only [F_rem]
        rw [← projLie_sub]
        calc frobNorm (projLie e8Subgroup isClosed_e8Subgroup
              (rem248 (L_inv P₁) - rem248 (L_inv P₂)))
            ≤ frobNorm (rem248 (L_inv P₁) - rem248 (L_inv P₂)) := projLie_frobNorm_le _ _ _
          _ ≤ (32 * (248 : ℝ) + 16 * (248 : ℝ) ^ 2) * ρ *
                ∑ k : Fin 248, |L_inv P₁ k - L_inv P₂ k| := hrem_lip
          _ ≤ 1000000 * ρ * (C_L * frobNorm (P₁ - P₂)) := by
              refine mul_le_mul ?_ hsub_Linv (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right hcoef hρ_pos.le
          _ = (1000000 * ρ * C_L) * frobNorm (P₁ - P₂) := by ring
          _ ≤ (1 / 2 : ℝ) * frobNorm (P₁ - P₂) :=
              mul_le_mul_of_nonneg_right hρ_CL (frobNorm_nonneg _)
      let iter : ℕ → Matrix (Fin 248) (Fin 248) ℂ := fun n ↦
        Nat.rec 0 (fun _ Pn ↦ Z - F_rem Pn) n
      have hiter0 : iter 0 = 0 := rfl
      have hiter_succ : ∀ n, iter (n + 1) = Z - F_rem (iter n) := fun _ ↦ rfl
      have hiter_mem : ∀ n, iter n ∈ lieTangent e8Subgroup isClosed_e8Subgroup := by
        intro n; induction n with
        | zero => exact (lieTangent e8Subgroup isClosed_e8Subgroup).zero_mem
        | succ m _ =>
          rw [hiter_succ]
          exact (lieTangent e8Subgroup isClosed_e8Subgroup).sub_mem hZ_mem (projLie_mem _ _ _)
      have hiter_ball : ∀ n, frobNorm (iter n) ≤ ρ / C_L := by
        intro n; induction n with
        | zero => rw [hiter0, frobNorm_zero]; positivity
        | succ m ih =>
          rw [hiter_succ]
          have hlip := hFrem_lip (iter m) 0 ih (by rw [frobNorm_zero]; positivity)
          rw [hFrem_zero, sub_zero, sub_zero] at hlip
          have htri := frobNorm_sub_le Z (F_rem (iter m))
          have hhalf : ρ / (2 * C_L) = (1 / 2 : ℝ) * (ρ / C_L) := by ring
          linarith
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
      have hP_mem : P_star ∈ lieTangent e8Subgroup isClosed_e8Subgroup :=
        (isClosed_lieTangent e8Subgroup isClosed_e8Subgroup).mem_of_tendsto hP_conv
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
          rw [frobNorm_zero] at h0
          exact h0.congr fun _ ↦ rfl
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
        have h1 : |L_inv P_star k| ≤ ∑ j : Fin 248, |L_inv P_star j| :=
          Finset.single_le_sum (f := fun j : Fin 248 ↦ |L_inv P_star j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
        have h2 : C_L * frobNorm P_star ≤ ρ := by
          calc C_L * frobNorm P_star ≤ C_L * (ρ / C_L) := mul_le_mul_of_nonneg_left hP_ball hCL_pos.le
            _ = ρ := mul_div_cancel₀ ρ hCL_pos.ne'
        exact h1.trans ((hCL_bound P_star).trans h2)
      have hu_norm : frobNorm (u_star.1.1 - 1) < δ₁ := by
        have hle := (hG_lip hρ_pos.le hρ_le20 (L_inv P_star) (L_inv P_star) hc_star hc_star).1
        exact hle.trans_lt hρ_δ₁
      have hproj_Pstar : projLie e8Subgroup isClosed_e8Subgroup P_star = P_star := by
        have horth := projLie_orth e8Subgroup isClosed_e8Subgroup P_star
          (P_star - projLie e8Subgroup isClosed_e8Subgroup P_star)
          ((lieTangent e8Subgroup isClosed_e8Subgroup).sub_mem hP_mem (projLie_mem _ _ P_star))
        rw [frobInner_self_eq_frobNorm_sq] at horth
        exact (sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))).symm
      have hproj_eq : projLie e8Subgroup isClosed_e8Subgroup (u_star.1.1 - 1) = Z := by
        have hid : (u_star.1.1 - 1) - rem248 (L_inv P_star) = P_star := hG_lin hP_mem
        have hsub := projLie_sub e8Subgroup isClosed_e8Subgroup
          (u_star.1.1 - 1) (rem248 (L_inv P_star))
        rw [hid, hproj_Pstar] at hsub
        change P_star = projLie e8Subgroup isClosed_e8Subgroup (u_star.1.1 - 1) - F_rem P_star at hsub
        have hsub' : Z - F_rem P_star =
            projLie e8Subgroup isClosed_e8Subgroup (u_star.1.1 - 1) - F_rem P_star :=
          hfixed.symm.trans hsub
        exact (sub_left_inj.mp hsub').symm
      have h_eq : h = u_star :=
        hinj_proj h u_star (hh_lt.trans_le (min_le_right _ _)) hu_norm hproj_eq.symm
      exact h_eq ▸ hu_mem_N
    have hnhds : (N : Set E8CompactGroup) ∈ 𝓝 (1 : E8CompactGroup) := by
      set B_open : Set E8CompactGroup := {h : E8CompactGroup | frobNorm (h.1.1 - 1) < r_target}
      have hopen : IsOpen B_open :=
        isOpen_lt (continuous_frobNorm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
          continuous_const
      have h1B : (1 : E8CompactGroup) ∈ B_open := by
        change frobNorm ((1 : Matrix (Fin 248) (Fin 248) ℂ) - 1) < r_target
        simpa using hr_pos
      exact Filter.mem_of_superset (hopen.mem_nhds h1B) hball_in_N
    have hcl_top := subgroup_closure_eq_top_of_mem_nhds_one hnhds
    rwa [Subgroup.closure_eq] at hcl_top

/-- **SL4d (`e8Adjoint_isSimpleGroup`):** `IsSimpleGroup (E8CompactGroup ⧸ Subgroup.center E8CompactGroup)`. -/
theorem e8Adjoint_isSimpleGroup :
    IsSimpleGroup (E8CompactGroup ⧸ Subgroup.center E8CompactGroup) := by
  have hnt : Nontrivial (E8CompactGroup ⧸ Subgroup.center E8CompactGroup) := by
    set x₀ := e8Fin248Basis 0
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have := congrFun (congrArg e8Fin248Equiv h0) 0
      rw [e8Fin248Equiv_basis] at this
      simp at this
    set t₀ : ℝ := 1 / (20 * (frobNorm (adMatC x₀) + 1))
    have ht₀_pos : 0 < t₀ := by
      have := frobNorm_nonneg (adMatC x₀); positivity
    refine ⟨⟨QuotientGroup.mk (e8Exp x₀ t₀), 1, ?_⟩⟩
    intro heq
    have hmem : e8Exp x₀ t₀ ∈ Subgroup.center E8CompactGroup :=
      (QuotientGroup.eq_one_iff _).mp heq
    rw [e8CompactGroup_center_eq_bot, Subgroup.mem_bot] at hmem
    have hmat1 : NormedSpace.exp (t₀ • adMatC x₀) = 1 :=
      congrArg (fun g : E8CompactGroup ↦ g.1.1) hmem
    have hnorm_le : frobNorm (t₀ • adMatC x₀) ≤ 1 / 10 := by
      rw [frobNorm_smul, abs_of_pos ht₀_pos]
      dsimp only [t₀]
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith [frobNorm_nonneg (adMatC x₀)])]
      linarith [frobNorm_nonneg (adMatC x₀)]
    have hbi := (exp_biLipschitz_tenth hnorm_le
      (by simp : frobNorm (0 : Matrix (Fin 248) (Fin 248) ℂ) ≤ 1 / 10)).1
    rw [hmat1, NormedSpace.exp_zero, sub_self, frobNorm_zero, sub_zero] at hbi
    have hfn0 : frobNorm (t₀ • adMatC x₀) = 0 := by linarith [frobNorm_nonneg (t₀ • adMatC x₀)]
    have had0 : adMatC x₀ = 0 := by
      have h0 := frobNorm_eq_zero.mp hfn0
      exact (smul_eq_zero.mp h0).resolve_left ht₀_pos.ne'
    exact hx₀_ne (adMatC_injective (had0.trans (map_zero adMatC).symm))
  refine ⟨fun K hK ↦ ?_⟩
  let Npre : Subgroup E8CompactGroup :=
    K.comap (QuotientGroup.mk' (Subgroup.center E8CompactGroup))
  have hNpre : Npre.Normal := normal_comap_hom _ K hK
  rcases e8CompactGroup_normal_dichotomy Npre hNpre with hbot | htop
  · left; rw [eq_bot_iff]; intro q hq; rw [Subgroup.mem_bot]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Npre := hq
    rw [hbot, Subgroup.mem_bot] at hg
    rw [hg]; rfl
  · right; rw [eq_top_iff]; intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Npre := by rw [htop]; trivial
    exact hg

/-! ## Section 5 (`SL5`): `e8IsCompactConnectedSimpleLieGroup`, `e8FaithfulGaugeCarrier`, `β^1984`, & `SO(2)` Refusal -/

/-- **SL5a (`e8IsCompactConnectedSimpleLieGroup`):** Concrete `IsCompactConnectedSimpleLieGroup`
    witness for the `248`-dimensional compact connected exceptional Lie group `E_8`, sealing Wall 5a. -/
def e8IsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E8CompactGroup where
  connected := connectedSpace_e8CompactGroup
  repDim := 248
  hrepDim := by decide
  carrier := e8GaugeCarrier
  quotientDatum := CompactSimpleGaugeFamily.e8.toCentralQuotientDatum
  hCenter_finite := by
    rw [e8CompactGroup_center_eq_bot]
    exact Set.finite_singleton 1
  hCenter_card := e8CompactGroup_center_card
  hClosedNormal_dichotomy := fun N hN _ ↦ by
    rcases e8CompactGroup_normal_dichotomy N hN with hbot | htop
    · right; rw [hbot]; exact bot_le
    · left; exact htop
  hAdjointSimple := e8Adjoint_isSimpleGroup

lemma e8FundRep_injective : Function.Injective e8FundRep.ρ := by
  intro g h hgh
  exact e8CompactGroup_ext hgh

/-- **SL5b (`e8FaithfulGaugeCarrier`):** Canonical CP-9 `FaithfulGaugeCarrier E8CompactGroup 248`. -/
def e8FaithfulGaugeCarrier : FaithfulGaugeCarrier E8CompactGroup 248 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup e8IsCompactConnectedSimpleLieGroup e8FundRep_injective

/-- `simpleLieDim e8IsCompactConnectedSimpleLieGroup = 248`. -/
theorem simpleLieDim_e8_eq :
    simpleLieDim e8IsCompactConnectedSimpleLieGroup = 248 := by
  unfold simpleLieDim
  let H_range : Subgroup (Matrix.unitaryGroup (Fin 248) ℂ) :=
    carrierRange e8IsCompactConnectedSimpleLieGroup
  have hClosed_range : IsClosed (H_range : Set (Matrix.unitaryGroup (Fin 248) ℂ)) :=
    isClosed_carrierRange e8IsCompactConnectedSimpleLieGroup
  change Module.finrank ℝ (lieTangent H_range hClosed_range) = 248
  have hrange : H_range = e8Subgroup := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩; exact g.2
    · intro hu; exact ⟨⟨u, hu⟩, rfl⟩
  have htan : lieTangent H_range hClosed_range =
      lieTangent e8Subgroup isClosed_e8Subgroup := by
    ext X
    change (∃ hX : Xᴴ = -X, ∀ t : ℝ, expUnitary (t • X) (skew_real_smul t hX) ∈ H_range) ↔
      (∃ hX : Xᴴ = -X, ∀ t : ℝ, expUnitary (t • X) (skew_real_smul t hX) ∈ e8Subgroup)
    rw [hrange]
  rw [htan, finrank_lieTangent_e8Subgroup]

/-- **SL5c (`e8_sharp_vs_grid_exponent`):** Explicit `E_8` rate-exponent reduction (`1984` vs `984064`)
    and concrete `β ^ 1984 * exp (-(β * δ))` even-box plaquette large-field bound on `E8CompactGroup`. -/
theorem e8_sharp_vs_grid_exponent :
    8 * simpleLieDim e8IsCompactConnectedSimpleLieGroup = 1984 ∧
      1984 < e8IsCompactConnectedSimpleLieGroup.repDim *
        e8IsCompactConnectedSimpleLieGroup.repDim * 16 ∧
      ∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D E8CompactGroup e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
              {U | δ ≤ 248 - e8IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ 1984 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_e8_eq
  refine ⟨by rw [hdim], by decide, ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e8IsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb
  exact hb

/-- **SL5d (`so2_not_compactConnectedSimpleLieGroup`):** Two-sided abelian control refusing `SO(2)`. -/
theorem so2_not_compactConnectedSimpleLieGroup :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) :=
  ⟨fun L ↦ L.carrier.not_mul_comm so2_mul_comm⟩

end

end Aperanton.SimpleLieSharpRateAndE8Group4D

#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.simple_lie_ball_mass_ge
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.simple_lie_rate_of_ballMoment
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.simple_lie_exp_plaquette_deficit_le_evenBox
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.simple_lie_plaquette_largeField_evenBox
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8Compact_derivation_eq_ad
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.connectedSpace_e8CompactGroup
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.lieTangent_e8Subgroup_eq
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.finrank_lieTangent_e8Subgroup
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8FundRep_isSubspaceIrreducible
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8CompactGroup_center_eq_bot
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8CompactGroup_normal_dichotomy
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8Adjoint_isSimpleGroup
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8IsCompactConnectedSimpleLieGroup
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8FaithfulGaugeCarrier
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.e8_sharp_vs_grid_exponent
#print axioms Aperanton.SimpleLieSharpRateAndE8Group4D.so2_not_compactConnectedSimpleLieGroup
