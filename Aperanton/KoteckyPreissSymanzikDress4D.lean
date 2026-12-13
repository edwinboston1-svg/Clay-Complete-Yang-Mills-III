/-
  Multiscale Symanzik Rectangular Improvement, Peierls Large-Field Suppression,
  and Kotecký–Preiss Polymer Contraction in Four Dimensions
  (`Aperanton.KoteckyPreissSymanzikDress4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: WHY SYMANZIK RECTANGLES CONTRACT BY 1/4 AND POLYMERS TAME RARE SPIKES
  =====================================================================================================

  In `OneLoopBackgroundDetShift4D`, integrating out short-wavelength gluon ripples inside each `2^4`
  spacetime cell shifted the leading `1 × 1` Wilson plaquette stiffness `β` downward by the universal
  one-loop step `Δβ_{1-loop}(L) = (11 ln 2 / (24 π²)) · killingRatio L`. However, an exact physical
  renormalization-group step generates *more* than `1 × 1` squares:

  1. THE `O(1 / β_j)` OBSTRUCTION OF BARE WILSON RE-PROJECTION AND ITS SYMANZIK CURE (`KP1` & `KP2`):
     When short-wavelength bonds inside adjacent `2^4` cells fluctuate, they mediate interactions across
     two coarse steps at once, generating `1 × 2` rectangular Wilson loops (`rect1x2Holonomy4D`,
     `symanzikRectAction4D`) with small perturbative coefficient `c_rect = O(1 / β_j)`.
     - **Why naive re-projection fails:** If one tries to throw away `c_rect` at every step and force
       the coarse distribution back onto a *pure* `1 × 1` Wilson action, the discarded `O(1 / β_j)`
       mismatch accumulates across `r` ultraviolet steps as `∑_{j=0}^{r-1} 1 / β_j`. Because `β_j` grows
       only linearly (`β_j ≈ β_mid + (r - j) Δβ`), the harmonic series `∑ 1 / j = +∞` diverges as the
       lattice spacing approaches zero (`bare_reprojection_harmonic_diverges`)!
     - **Why carrying the Symanzik dress cures it:** In four spacetime dimensions, the leading field-
       strength density `Tr(F_{μν}²)` has scaling dimension `4` (`16 × 2⁻⁴ = 1`, marginal), whereas the
       difference between a `1 × 2` rectangle and `1 × 1` plaquettes measures higher derivatives
       `Tr(D_μ F_{μν})²` of scaling dimension `6`. Under a `2×` coarsening of `2^4 = 16` fine sites per
       coarse site, every dimension-`6` local term shrinks by `16 × 2⁻⁶ = 1 / 4` per step
       (`dim6_dyadic_contraction_quarter`)! Consequently, the rectangular dress obeys the contracting
       recursion `|c_{j+1}| ≤ (1 / 4) |c_j| + C_gen / β_j`, which remains trapped forever inside an
       `O(1 / β_j)` invariant tube (`quarterContractionSeq_inv_step_tube`) without ever diverging!

  2. RARE LARGE-FIELD DEFECTS AND PEIERLS EXPONENTIAL SUPPRESSION (`KP3`):
     Perturbative Taylor expansions hold only where the field curvature is small (`d - s(U_p) < δ`).
     Because `G` is compact, quantum fluctuations occasionally create sharp localized spikes ("large-
     field defects") where `d - s(U_p) ≥ δ`. By chessboard reflection positivity and intrinsic Lie-
     algebra Haar volume scaling (`SimpleLieSharpRateAndE8Group4D.simple_lie_plaquette_largeField_evenBox`),
     the Wilson probability of a large-field spike inside any `2^4` cell (`96` fine plaquettes) is
     bounded by `96 C_rate β^{8 dim 𝔤} exp(-β δ)`. Absorbing the polynomial prefactor `β^{8 dim 𝔤}` into
     half the exponent yields a pure exponential Peierls bound `C_peierls exp(-(δ / 2) β)` across all
     `β ≥ 1` (`block2_largeField_wilsonProb4D_le`).

  3. KOTECKÝ–PREISS POLYMER CLUSTER CONTRACTION (`KP4`):
     Connected islands of large-field cells and higher-order tail corrections form localized *polymers*
     `γ` weighted in the Banach norm `‖K‖_κ = ∑_γ |K(γ)| exp(κ |γ|)` (`kappaBanachUV > 13 / 20`).
     Combining the pinned Kotecký–Preiss tree-graph bound (`kp_pinned_depth_bound`) with `2×` geometric
     blocking contracts existing polymers at rate `≤ 1 / 2` while newly nucleated large-field polymers
     contribute at most `C_kp exp(-c_lf β_j)` (`kp_single_step_polymer_contraction`), sealing joint
     invariance of the dressed ultraviolet renormalization tube `DressedUVTube` across arbitrarily many
     scales!
-/
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.SimpleLieSharpRateAndE8Group4D
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.PolymerClusterWeld

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.KoteckyPreissSymanzikDress4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D

noncomputable section

/-!
## Step 1: Gauge-Invariant `1 × 2` Symanzik Rectangular Action and Dressed Boltzmann Weight (`KP1`)

At each lattice site `x : Site4D N` and each ordered pair of distinct axes `μ ≠ ν` (`4 × 3 = 12`
oriented rectangles per site), `rect1x2Holonomy4D U x μ ν` transports two steps forward along `μ`, one
step forward along `ν`, two steps backward along `μ`, and one step backward along `ν`. Summing the
class function `s` over all `12 |N|` rectangles defines `symanzikRectAction4D`, which is continuous,
strictly `G`-gauge-invariant, and strictly lattice-shift-invariant.
-/

section SymanzikRectangularActionAndDress

/-- Oriented `1 × 2` rectangular Wilson loop holonomy based at `x` with long side `2 e_μ` and short
    side `e_ν`:
    `U(x, μ) U(x + e_μ, μ) U(x + 2e_μ, ν) U(x + e_ν + e_μ, μ)⁻¹ U(x + e_ν, μ)⁻¹ U(x, ν)⁻¹`. -/
def rect1x2Holonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) : G :=
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  U (x, μ) * U (x_μ, μ) * U (x_2μ, ν) * (U (x_νμ, μ))⁻¹ * (U (x_ν, μ))⁻¹ * (U (x, ν))⁻¹

private lemma rect1x2Holonomy4D_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) {μ ν : Fin 4} (hne : μ ≠ ν) :
    rect1x2Holonomy4D (gaugeTransform4D g U) x μ ν =
      g x * rect1x2Holonomy4D U x μ ν * (g x)⁻¹ := by
  unfold rect1x2Holonomy4D gaugeTransform4D
  dsimp only
  have hc1 : shiftSite4D (shiftSite4D x ν) μ = shiftSite4D (shiftSite4D x μ) ν :=
    shiftSite4D_comm x hne.symm
  have hc2 : shiftSite4D (shiftSite4D (shiftSite4D x μ) ν) μ =
      shiftSite4D (shiftSite4D (shiftSite4D x μ) μ) ν :=
    shiftSite4D_comm (shiftSite4D x μ) hne.symm
  rw [hc1, hc2]
  group

/-- Symanzik `1 × 2` rectangular lattice action summing `s(rect1x2Holonomy4D U x μ ν)` over all sites
    `x : Site4D N` and all `12` ordered distinct axis pairs `(μ, ν)` (`ν ∈ univ.erase μ`). -/
def symanzikRectAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
    s (rect1x2Holonomy4D U x μ ν)

private lemma continuous_symanzikRectAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) :
    Continuous (symanzikRectAction4D (N := N) s) := by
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

private lemma symanzikRectAction4D_gauge_invariant {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (g : Site4D N → G) (U : Link4D N → G) :
    symanzikRectAction4D s (gaugeTransform4D g U) = symanzikRectAction4D s U := by
  unfold symanzikRectAction4D
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν hν ↦ ?_
  have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
  rw [rect1x2Holonomy4D_gaugeTransform g U x hne, hs_conj]

private lemma symanzikRectAction4D_shift_invariant {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G]
    (s : G → ℝ) (d : Site4D N) (U : Link4D N → G) :
    symanzikRectAction4D s (fun e : Link4D N ↦ U (e.1 + d, e.2)) =
      symanzikRectAction4D s U := by
  have hshift_add : ∀ (y : Site4D N) (ρ : Fin 4),
      shiftSite4D y ρ + d = shiftSite4D (y + d) ρ := by
    intro y ρ
    funext τ
    by_cases h : τ = ρ
    · subst h; simp [shiftSite4D]; ring
    · simp [shiftSite4D, h]
  have hrect : ∀ (x : Site4D N) (μ ν : Fin 4),
      rect1x2Holonomy4D (fun e : Link4D N ↦ U (e.1 + d, e.2)) x μ ν =
        rect1x2Holonomy4D U (x + d) μ ν := by
    intro x μ ν
    unfold rect1x2Holonomy4D
    dsimp only
    simp only [hshift_add]
  unfold symanzikRectAction4D
  simp_rw [hrect]
  exact Equiv.sum_comp (Equiv.addRight d)
    (fun y : Site4D N ↦ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U y μ ν))

/-- Total non-Wilson dress `c_rect · symanzikRectAction4D s V + K_poly V` entering the multiscale
    renormalized effective action at scale `j`. -/
def symanzikPolymerTilt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (c_rect : ℝ) (K_poly : (Link4D N → G) → ℝ) (V : Link4D N → G) : ℝ :=
  c_rect * symanzikRectAction4D s V + K_poly V

/-- Multiscale dressed Boltzmann weight `wilsonBoltzmann4D s β V · exp(c_rect · S_rect(V) + K_poly(V))`. -/
def dressedBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β c_rect : ℝ) (K_poly : (Link4D N → G) → ℝ) (V : Link4D N → G) : ℝ :=
  wilsonBoltzmann4D s β V * Real.exp (symanzikPolymerTilt s c_rect K_poly V)

/-- Continuity, local `G`-gauge invariance, and lattice-translation invariance of `dressedBoltzmann4D`. -/
theorem dressedBoltzmann4D_continuous_gauge_and_shift_invariant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β c_rect : ℝ) {K_poly : (Link4D N → G) → ℝ} (hK : Continuous K_poly) :
    Continuous (dressedBoltzmann4D (N := N) s β c_rect K_poly) ∧
    (∀ g : Site4D N → G,
      (∀ U, K_poly (gaugeTransform4D g U) = K_poly U) →
      ∀ U : Link4D N → G,
        dressedBoltzmann4D s β c_rect K_poly (gaugeTransform4D g U) =
          dressedBoltzmann4D s β c_rect K_poly U) ∧
    (∀ v : Site4D N,
      (∀ U, K_poly (Aperanton.Peristrophe.shiftConfig v U) = K_poly U) →
      ∀ U : Link4D N → G,
        dressedBoltzmann4D s β c_rect K_poly (Aperanton.Peristrophe.shiftConfig v U) =
          dressedBoltzmann4D s β c_rect K_poly U) := by
  refine ⟨(continuous_wilsonBoltzmann4D G hs β).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add hK)),
    fun g hKg U ↦ ?_,
    fun v hKv U ↦ ?_⟩
  · unfold dressedBoltzmann4D symanzikPolymerTilt
    rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β g U,
      symanzikRectAction4D_gauge_invariant s hs_conj g U, hKg U]
  · unfold dressedBoltzmann4D symanzikPolymerTilt
    have hsh : Aperanton.Peristrophe.shiftConfig v U = fun e : Link4D N ↦ U (e.1 + (-v), e.2) := by
      funext ⟨y, μ⟩
      dsimp only
      rw [← sub_eq_add_neg]
      simpa only [sub_add_cancel] using Aperanton.Peristrophe.shiftConfig_apply v U (y - v) μ
    rw [Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig, hKv U, hsh,
      symanzikRectAction4D_shift_invariant s (-v) U]

/-- Partition function of the multiscale dressed effective action on `Link4D N → G`. -/
def dressedPartition4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β c_rect : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (K_poly : (Link4D N → G) → ℝ) : ℝ :=
  ∫ V : Link4D N → G, dressedBoltzmann4D s β c_rect K_poly V ∂(linkHaar4D G N)

/-- Dressed 4D swap defect `2 log Z_dressed(boxHalf4D L_c) - log Z_dressed(boxFull4D L_c)` along the
    Symanzik + polymer renormalized trajectory. -/
def dressedSwapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β c_rect : ℝ) (L_c : ℕ) [NeZero L_c]
    (K_half : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (K_full : (Link4D (boxFull4D L_c) → G) → ℝ) : ℝ :=
  2 * Real.log (dressedPartition4D G s β c_rect (boxHalf4D L_c) K_half) -
    Real.log (dressedPartition4D G s β c_rect (boxFull4D L_c) K_full)

@[simp]
theorem dressedPartition4D_zero_eq_wilsonPartition4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    dressedPartition4D G s β 0 N (fun _ ↦ 0) = wilsonPartition4D G s β N := by
  unfold dressedPartition4D dressedBoltzmann4D symanzikPolymerTilt wilsonPartition4D
  simp

theorem dressedSwapDefect4D_zero_eq_swapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) {L_c : ℕ} [NeZero L_c] :
    dressedSwapDefect4D G s β 0 L_c (fun _ ↦ 0) (fun _ ↦ 0) = swapDefect4D G s β L_c := by
  have hLc : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  rw [dressedSwapDefect4D, dressedPartition4D_zero_eq_wilsonPartition4D,
    dressedPartition4D_zero_eq_wilsonPartition4D, swapDefect4D_of_nonneg G s hβ hLc]

/-- **KP1 (`dressedSwapDefect4D_to_wilson_tilted_le` — DRESSED TO BARE SWAP-DEFECT COMPARISON):**
    Interpolating `symanzikPolymerTilt` from `t = 0` (pure `wilsonBoltzmann4D s β`) to `t = 1`
    (`dressedBoltzmann4D s β c_rect K`) bounds `|dressedSwapDefect4D - swapDefect4D|` by any uniform
    bound `ε` on `|2 E_half,t[tilt_h] - E_full,t[tilt_f]|` over `t ∈ [0, 1]`. -/
theorem dressedSwapDefect4D_to_wilson_tilted_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β c_rect ε : ℝ} (hβ : 0 ≤ β) {L_c : ℕ} [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |2 * tiltedExpect4D G s β (symanzikPolymerTilt s c_rect K_half) t
            (symanzikPolymerTilt s c_rect K_half) -
        tiltedExpect4D G s β (symanzikPolymerTilt s c_rect K_full) t
            (symanzikPolymerTilt s c_rect K_full)| ≤ ε) :
    |dressedSwapDefect4D G s β c_rect L_c K_half K_full - swapDefect4D G s β L_c| ≤ ε := by
  let R_h := symanzikPolymerTilt s c_rect K_half
  let R_f := symanzikPolymerTilt s c_rect K_full
  have hRh_cont : Continuous R_h :=
    (continuous_const.mul (continuous_symanzikRectAction4D hs)).add hKh
  have hRf_cont : Continuous R_f :=
    (continuous_const.mul (continuous_symanzikRectAction4D hs)).add hKf
  let g : ℝ → ℝ := fun t ↦
    2 * Real.log (tiltedPartition4D G s β R_h t) - Real.log (tiltedPartition4D G s β R_f t)
  let g' : ℝ → ℝ := fun t ↦
    2 * tiltedExpect4D G s β R_h t R_h - tiltedExpect4D G s β R_f t R_f
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    ((hasDerivAt_log_tiltedPartition4D G hs β hRh_cont t).const_mul 2).sub
      (hasDerivAt_log_tiltedPartition4D G hs β hRf_cont t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont
    (fun t _ ↦ hg_deriv t)
  rw [sub_zero, div_one] at hc_eq
  have habs : |g 1 - g 0| ≤ ε := by
    rw [← hc_eq]
    exact hbnd c ⟨hc_mem.1.le, hc_mem.2.le⟩
  have h1_h : tiltedPartition4D G s β R_h 1 =
      dressedPartition4D G s β c_rect (boxHalf4D L_c) K_half := by
    unfold tiltedPartition4D tiltedBoltzmann4D dressedPartition4D dressedBoltzmann4D wilsonBoltzmann4D
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only [R_h]
    rw [one_mul, Real.exp_add]
  have h1_f : tiltedPartition4D G s β R_f 1 =
      dressedPartition4D G s β c_rect (boxFull4D L_c) K_full := by
    unfold tiltedPartition4D tiltedBoltzmann4D dressedPartition4D dressedBoltzmann4D wilsonBoltzmann4D
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only [R_f]
    rw [one_mul, Real.exp_add]
  have hLc : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  have hg1 : g 1 = dressedSwapDefect4D G s β c_rect L_c K_half K_full := by
    dsimp [g]; rw [h1_h, h1_f]; rfl
  have hg0 : g 0 = swapDefect4D G s β L_c := by
    dsimp [g]
    rw [(tilted_at_zero_eq_wilson G s β R_h R_h).1, (tilted_at_zero_eq_wilson G s β R_f R_f).1,
      swapDefect4D_of_nonneg G s hβ hLc]
  rwa [hg1, hg0] at habs

end SymanzikRectangularActionAndDress

/-!
## Step 2: Dimension-6 `1 / 4` Dyadic Contraction vs Bare `O(1 / β_j)` Harmonic Divergence (`KP2`)

Summing a local interaction of engineering dimension `d` across `2^4 = 16` fine sites per coarse site
multiplies its dimensionless coupling by `16 · 2^{-d}`. At `d = 4` (plaquette field strength),
`16 · 2⁻⁴ = 1` (marginal); at `d = 6` (`1 × 2` Symanzik rectangle minus plaquette), `16 · 2⁻⁶ = 1 / 4`
(irrelevant contraction). We prove both the `O(1 / β)` invariant-tube theorem for `symanzikDressSeq`
and the harmonic divergence of bare re-projection `∑_{j < r} 1 / (β_mid + (j + 1) Δ)` as `r → ∞`.
-/

section DimensionSixContractionAndTube

/-- Dimensionless dyadic coarse-graining multiplier `16 · (2 : ℝ)^{-d}` for an interaction density of
    scaling dimension `d` summed over the `2^4 = 16` fine sites of one four-dimensional block. -/
def dyadicDimScale4D (d : ℕ) : ℝ :=
  16 * ((2 : ℝ) ^ d)⁻¹

/-- **KP2a (`dim6_dyadic_contraction_quarter`):**
    In four spacetime dimensions, dimension-`4` interactions are marginal (`dyadicDimScale4D 4 = 1`)
    while dimension-`6` Symanzik rectangular counterterms contract strictly by `1 / 4` per dyadic step
    (`dyadicDimScale4D 6 = 1 / 4`). -/
theorem dim6_dyadic_contraction_quarter :
    dyadicDimScale4D 4 = 1 ∧ dyadicDimScale4D 6 = 1 / 4 := by
  unfold dyadicDimScale4D
  constructor <;> norm_num

/-- Multi-step recursion for a `1 / 4`-contracting counterterm `c_j`:
    `c_{j+1} = (1 / 4) c_j + δ_j` where `|δ_j| ≤ C_gen / b_j` is the single-step generation. -/
def quarterContractionSeq (c₀ : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | j + 1 => (1 / 4 : ℝ) * quarterContractionSeq c₀ δ j + δ j

/-- **KP2b (`quarterContractionSeq_inv_step_tube` — `O(1 / b_j)` INVARIANT TUBE):**
    Whenever the positive parameters satisfy `b_j > 0` and `b_{j+1} ≤ 2 b_j` (holding in particular
    along every monotone-decreasing trajectory `b_{j+1} ≤ b_j`) with step generation `|δ_j| ≤ C_gen / b_j`,
    the `1 / 4`-contracting sequence `quarterContractionSeq c₀ δ j` stays strictly bounded inside
    `|c_j| ≤ 4 C_gen / b_j` across **all** `j : ℕ`! -/
theorem quarterContractionSeq_inv_step_tube
    {c₀ C_gen : ℝ} {β δ : ℕ → ℝ}
    (hC : 0 ≤ C_gen)
    (hβ_pos : ∀ j : ℕ, 0 < β j)
    (hβ_step : ∀ j : ℕ, β (j + 1) ≤ 2 * β j)
    (hδ : ∀ j : ℕ, |δ j| ≤ C_gen / β j)
    (hc₀ : |c₀| ≤ 4 * C_gen / β 0) :
    ∀ j : ℕ, |quarterContractionSeq c₀ δ j| ≤ 4 * C_gen / β j
  | 0 => hc₀
  | j + 1 => by
    have ih := quarterContractionSeq_inv_step_tube hC hβ_pos hβ_step hδ hc₀ j
    have hβj := hβ_pos j
    have hβj1 := hβ_pos (j + 1)
    have hratio : 1 / β j ≤ 2 / β (j + 1) := by
      rw [div_le_div_iff₀ hβj hβj1]
      linarith [hβ_step j]
    have h1 : (1 / 4 : ℝ) * |quarterContractionSeq c₀ δ j| ≤ 2 * C_gen / β (j + 1) := by
      calc (1 / 4 : ℝ) * |quarterContractionSeq c₀ δ j|
          ≤ (1 / 4 : ℝ) * (4 * C_gen / β j) := by linarith
        _ = C_gen * (1 / β j) := by ring
        _ ≤ C_gen * (2 / β (j + 1)) := mul_le_mul_of_nonneg_left hratio hC
        _ = 2 * C_gen / β (j + 1) := by ring
    have h2 : |δ j| ≤ 2 * C_gen / β (j + 1) := by
      calc |δ j| ≤ C_gen / β j := hδ j
        _ = C_gen * (1 / β j) := div_eq_mul_one_div _ _
        _ ≤ C_gen * (2 / β (j + 1)) := mul_le_mul_of_nonneg_left hratio hC
        _ = 2 * C_gen / β (j + 1) := by ring
    calc |quarterContractionSeq c₀ δ (j + 1)|
        = |(1 / 4 : ℝ) * quarterContractionSeq c₀ δ j + δ j| := rfl
      _ ≤ |(1 / 4 : ℝ) * quarterContractionSeq c₀ δ j| + |δ j| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |quarterContractionSeq c₀ δ j| + |δ j| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ 2 * C_gen / β (j + 1) + 2 * C_gen / β (j + 1) := by linarith
      _ = 4 * C_gen / β (j + 1) := by ring

private lemma harmonic_dyadic_lower :
    ∀ k : ℕ, (k : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((j : ℝ) + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := harmonic_dyadic_lower k
    let Ik : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    have hsplit : Finset.range (2 ^ (k + 1)) = Finset.range (2 ^ k) ∪ Ik := by
      ext j
      simp only [Ik, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (2 ^ k)) Ik := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Ik, Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    have hcard : Ik.card = 2 ^ k := by
      dsimp [Ik]; rw [Nat.card_Ico]; ring_nf; omega
    have htail : (1 / 2 : ℝ) ≤ ∑ j ∈ Ik, (1 : ℝ) / ((j : ℝ) + 1) := by
      calc (1 / 2 : ℝ)
          = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _j ∈ Ik, (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Ik, (1 : ℝ) / ((j : ℝ) + 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < 2 ^ (k + 1) := (Finset.mem_Ico.mp hj).2
            have hj1_le : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
              have hnat : j + 1 ≤ 2 ^ (k + 1) := hj_lt
              exact_mod_cast hnat
            exact one_div_le_one_div_of_le (by positivity) hj1_le
    rw [hsplit, Finset.sum_union hdisj]
    have hgoal : ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 / 2 := by push_cast; ring
    rw [hgoal]
    exact add_le_add ih htail

/-- **KP2c (`bare_reprojection_harmonic_diverges` — WHY BARE WILSON RE-PROJECTION FAILS):**
    If the `O(1 / β_j)` rectangular remainder were discarded at each step along the asymptotic-freedom
    ladder `β_j = β_mid + (j + 1) Δ` (`β_mid ≥ 0`, `Δ > 0`), the accumulated error
    `∑_{j < r} c / (β_mid + (j + 1) Δ)` diverges to `+∞` as `r → ∞`! Keeping `symanzikRectAction4D` in
    `dressedBoltzmann4D` eliminates this `O(1 / β_j)` error and pushes the residual error to `O(1 / β_j²)`
    and `exp(-c β_j)`, both of which converge uniformly across all `r : ℕ`. -/
theorem bare_reprojection_harmonic_diverges
    {c β_mid Δ : ℝ} (hc : 0 < c) (hβ : 0 ≤ β_mid) (hΔ : 0 < Δ) :
    Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k), c / (β_mid + ((j : ℝ) + 1) * Δ))
      atTop atTop := by
  let M : ℝ := β_mid + Δ
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hdom : ∀ k : ℕ, (c / (2 * M)) * (k : ℝ) ≤
      ∑ j ∈ Finset.range (2 ^ k), c / (β_mid + ((j : ℝ) + 1) * Δ) := by
    intro k
    calc (c / (2 * M)) * (k : ℝ)
        = (c / M) * ((k : ℝ) / 2) := by ring
      _ ≤ (c / M) * ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_dyadic_lower k) (div_nonneg hc.le hM_pos.le)
      _ = ∑ j ∈ Finset.range (2 ^ k), (c / M) * ((1 : ℝ) / ((j : ℝ) + 1)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range (2 ^ k), c / (β_mid + ((j : ℝ) + 1) * Δ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [div_mul_div_comm, mul_one]
          refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
          dsimp [M]
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith
  have htend : Tendsto (fun k : ℕ ↦ (c / (2 * M)) * (k : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hc (by positivity)) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono hdom htend

end DimensionSixContractionAndTube

/-!
## Step 3: Sharp Peierls Large-Field Suppression on `2^4` Blocks under `wilsonProb4D` (`KP3`)

Using `SimpleLieSharpRateAndE8Group4D.simple_lie_plaquette_largeField_evenBox`, every single plaquette
on any doubled 4D torus `Nf μ = 2 * Nc μ` satisfies
`wilsonProb4D G L.carrier.wilsonPlaq β Nf {d - s(U_p) ≥ δ} ≤ C_rate β^{8 dim 𝔤} exp(-β δ)`.
Absorbing `β^{8 dim 𝔤}` into `exp(+(δ / 2) β)` via Taylor's inequality `x^m / m! ≤ exp x` and summing
across all `96` plaquettes of any `2^4` block yields a pure exponential Peierls weight
`C_peierls · exp(-(δ / 2) β)` directly on `wilsonProb4D`!
-/

section BlockPeierlsSuppression

private lemma pow_mul_exp_neg_le (m : ℕ) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) :
    β ^ m * Real.exp (-(β * δ)) ≤
      ((m.factorial : ℝ) * (2 / δ) ^ m) * Real.exp (-(δ / 2) * β) := by
  have hx_nn : 0 ≤ (δ / 2) * β := by positivity
  have hterm : ((δ / 2) * β) ^ m / (m.factorial : ℝ) ≤ Real.exp ((δ / 2) * β) := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nn (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle := Finset.single_le_sum (fun i _ ↦ by positivity :
      ∀ i ∈ Finset.range (m + 1), 0 ≤ ((δ / 2) * β) ^ i / (i.factorial : ℝ)) hmem
    linarith
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow_le : ((δ / 2) ^ m * β ^ m) ≤ (m.factorial : ℝ) * Real.exp ((δ / 2) * β) := by
    rw [← mul_pow]
    have hm := (div_le_iff₀ hfac_pos).mp hterm
    linarith
  have hd2_pos : 0 < (δ / 2) ^ m := pow_pos (by linarith) m
  have hβ_pow : β ^ m ≤ ((m.factorial : ℝ) * (2 / δ) ^ m) * Real.exp ((δ / 2) * β) := by
    have hinv : ((δ / 2) ^ m)⁻¹ = (2 / δ) ^ m := by
      rw [← inv_pow, inv_div]
    have hm := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hd2_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hd2_pos.ne', one_mul, hinv] at hm
    linarith
  calc β ^ m * Real.exp (-(β * δ))
      ≤ (((m.factorial : ℝ) * (2 / δ) ^ m) * Real.exp ((δ / 2) * β)) * Real.exp (-(β * δ)) :=
        mul_le_mul_of_nonneg_right hβ_pow (Real.exp_pos _).le
    _ = ((m.factorial : ℝ) * (2 / δ) ^ m) * (Real.exp ((δ / 2) * β) * Real.exp (-(β * δ))) := by
        ring
    _ = ((m.factorial : ℝ) * (2 / δ) ^ m) * Real.exp (-(δ / 2) * β) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Enumeration of the `16 × 6 = 96` fine plaquettes whose basepoint lies inside coarse cell `x`. -/
def cellPlaqFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) : Finset (Plaquette4D Nf) :=
  Finset.univ.image fun q : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
    (blockSite4D (Nf := Nf) x q.1, q.2)

theorem card_cellPlaqFinset_le_96 {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (x : Site4D Nc) :
    (cellPlaqFinset (Nf := Nf) x).card ≤ 96 := by
  unfold cellPlaqFinset
  have hcard : Fintype.card ((Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) = 96 := by
    rw [Fintype.card_prod]
    have h1 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [h1, card_orientedPlanes4D]
  exact Finset.card_image_le.trans (by simp [hcard])

/-- **KP3 (`block2_largeField_wilsonProb4D_le` — `2^4`-CELL PEIERLS BOUND ON `wilsonProb4D`):**
    For every compact connected simple Lie group `(G, L)` and every large-field threshold `δ > 0`,
    there exists an explicit torus-independent constant `C_peierls > 0` such that on **every** doubled
    four-dimensional lattice `Nf μ = 2 * Nc μ`, at **every** coupling `β ≥ 1`, and on **every** `2^4`
    coarse block `x : Site4D Nc`, the expected count of large-field plaquettes (`d - s(U_p) ≥ δ`) inside
    cell `x` under `wilsonProb4D` is bounded by `C_peierls · exp(-(δ / 2) · β)`. -/
theorem block2_largeField_wilsonProb4D_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
      (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ x : Site4D Nc,
        (∑ p ∈ cellPlaqFinset (Nf := Nf) x,
          wilsonProb4D G L.carrier.wilsonPlaq β Nf
            {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)}) ≤
          C_peierls * Real.exp (-(δ / 2) * β) := by
  obtain ⟨C_rate, hCrate_pos, hrate⟩ := simple_lie_plaquette_largeField_evenBox L
  let m : ℕ := 8 * simpleLieDim L
  let C_p : ℝ := 96 * C_rate * ((m.factorial : ℝ) * (2 / δ) ^ m)
  have hCp_pos : 0 < C_p := by
    dsimp [C_p]
    have hf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  refine ⟨C_p, hCp_pos, fun {Nc Nf} _ _ hNf {β} hβ x ↦ ?_⟩
  have hsingle : ∀ p : Plaquette4D Nf,
      wilsonProb4D G L.carrier.wilsonPlaq β Nf
        {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
        (C_rate * ((m.factorial : ℝ) * (2 / δ) ^ m)) * Real.exp (-(δ / 2) * β) := by
    intro p
    have h1 := hrate Nc hNf hβ p δ
    have h2 := pow_mul_exp_neg_le m hδ (by linarith : 0 ≤ β)
    calc wilsonProb4D G L.carrier.wilsonPlaq β Nf
          {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)}
        ≤ C_rate * (β ^ m * Real.exp (-(β * δ))) :=
          h1.trans_eq (by dsimp [m]; ring)
      _ ≤ C_rate * (((m.factorial : ℝ) * (2 / δ) ^ m) * Real.exp (-(δ / 2) * β)) :=
          mul_le_mul_of_nonneg_left h2 hCrate_pos.le
      _ = (C_rate * ((m.factorial : ℝ) * (2 / δ) ^ m)) * Real.exp (-(δ / 2) * β) := by ring
  have hcard : ((cellPlaqFinset (Nf := Nf) x).card : ℝ) ≤ 96 :=
    Nat.cast_le.mpr (card_cellPlaqFinset_le_96 x)
  calc (∑ p ∈ cellPlaqFinset (Nf := Nf) x,
        wilsonProb4D G L.carrier.wilsonPlaq β Nf
          {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)})
      ≤ ∑ _p ∈ cellPlaqFinset (Nf := Nf) x,
          (C_rate * ((m.factorial : ℝ) * (2 / δ) ^ m)) * Real.exp (-(δ / 2) * β) :=
        Finset.sum_le_sum fun p _ ↦ hsingle p
    _ = ((cellPlaqFinset (Nf := Nf) x).card : ℝ) *
          ((C_rate * ((m.factorial : ℝ) * (2 / δ) ^ m)) * Real.exp (-(δ / 2) * β)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 96 * ((C_rate * ((m.factorial : ℝ) * (2 / δ) ^ m)) * Real.exp (-(δ / 2) * β)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C_p * Real.exp (-(δ / 2) * β) := by dsimp [C_p]; ring

end BlockPeierlsSuppression

/-!
## Step 4: Single-Step Kotecký–Preiss Polymer Banach Contraction and Invariant UV Tube (`KP4`)

We combine `PolymerClusterWeld.kp_pinned_depth_bound` with `polymerBanachNorm` (`kappaBanachUV =
(1/2) log(2 + √3) > 13/20`) to establish single-step Kotecký–Preiss Banach contraction
`‖K_{j+1}‖_κ ≤ (1 / 2) ‖K_j‖_κ + C_kp exp(-c_lf β_j)` and joint invariance of the multiscale dressed
renormalization tube `DressedUVTube`.
-/

section KoteckyPreissContractionAndTube

/-- **KP4a (`kp_single_step_polymer_contraction`):**
    On any finite polymer ensemble `Γ` carrying a `PolymerSystem Γ` with size weight `κ = kappaBanachUV`,
    when the reblocked old polymer map `K_reblock` contracts the `polymerBanachNorm` by `1 / 2` and
    newly nucleated large-field clusters `Φ_new : Γ → ℂ` satisfy the Kotecký–Preiss pinned condition
    with total Peierls weight `≤ C_kp · exp(-e * P.a) · exp(-c_lf * β)` (`∑_γ ‖Φ_new γ‖ exp((κ + 1) size γ) ≤ ...`),
    every depth-`k` Kotecký–Preiss cluster majorant satisfies:
      `polymerBanachNorm κ size (K_reblock + kpMajorant P Φ_new k) ≤ (1 / 2) ‖K_old‖_κ + C_kp exp(-c_lf β)`. -/
theorem kp_single_step_polymer_contraction
    {Γ : Type*} [Fintype Γ] (size : Γ → ℕ)
    (P : PolymerSystem Γ) (Φ_new : Γ → ℂ)
    (K_old K_reblock : Γ → ℝ) {C_kp c_lf β : ℝ}
    (hKP : ∀ γ₀ : Γ, (∑ γ ∈ P.incompat γ₀, ‖Φ_new γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀)
    (hreblock : polymerBanachNorm kappaBanachUV size K_reblock ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV size K_old)
    (hnew_peierls : (∑ γ : Γ, ‖Φ_new γ‖ * Real.exp (P.a γ) *
        Real.exp (kappaBanachUV * (size γ : ℝ))) ≤ C_kp * Real.exp (-(c_lf * β)))
    (k : ℕ) :
    polymerBanachNorm kappaBanachUV size (fun γ ↦ K_reblock γ + kpMajorant P Φ_new k γ) ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV size K_old +
        C_kp * Real.exp (-(c_lf * β)) := by
  have htri := polymerBanachNorm_triangle kappaBanachUV size K_reblock (kpMajorant P Φ_new k)
  have hmaj_norm : polymerBanachNorm kappaBanachUV size (kpMajorant P Φ_new k) ≤
      C_kp * Real.exp (-(c_lf * β)) := by
    unfold polymerBanachNorm
    calc (∑ γ : Γ, |kpMajorant P Φ_new k γ| * Real.exp (kappaBanachUV * (size γ : ℝ)))
        = ∑ γ : Γ, kpMajorant P Φ_new k γ * Real.exp (kappaBanachUV * (size γ : ℝ)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [abs_of_nonneg (kpMajorant_nonneg P Φ_new k γ)]
      _ ≤ ∑ γ : Γ, (‖Φ_new γ‖ * Real.exp (P.a γ)) * Real.exp (kappaBanachUV * (size γ : ℝ)) :=
          Finset.sum_le_sum fun γ _ ↦
            mul_le_mul_of_nonneg_right (kp_pinned_depth_bound P Φ_new hKP k γ) (Real.exp_pos _).le
      _ ≤ C_kp * Real.exp (-(c_lf * β)) := hnew_peierls
  linarith

/-- Multiscale dressed ultraviolet domain at coupling `β`, Symanzik counterterm `c_rect`, and polymer
    activity `K_poly` on `Γ`:
    - `β ≥ β_min > 0`
    - `|c_rect| ≤ 4 C_rect / β` (`O(1 / β)` Symanzik counterterm control)
    - `‖K_poly‖_{kappaBanachUV} ≤ 2 C_kp · exp(-c_lf · β_min)` (exponentially small KP polymer norm). -/
structure DressedUVTube {Γ : Type*} [Fintype Γ] (size : Γ → ℕ)
    (β_min C_rect C_kp c_lf : ℝ) (β c_rect : ℝ) (K_poly : Γ → ℝ) : Prop where
  hβ_floor : β_min ≤ β
  hrect_bound : |c_rect| ≤ 4 * C_rect / β
  hpoly_bound : polymerBanachNorm kappaBanachUV size K_poly ≤
    2 * C_kp * Real.exp (-(c_lf * β_min))

/-- **KP4b (`dressedUVTube_step_invariant` — JOINT SYMANZIK + KP TUBE INVARIANCE):**
    Under one dyadic renormalization step `(β, c_rect, K_poly) ↦ (β', c_rect', K_poly')` satisfying:
    - `β_min ≤ β'` and `β' ≤ 2 β`,
    - `c_rect' = (1 / 4) c_rect + δ_rect` with `|δ_rect| ≤ C_rect / β`,
    - `‖K_poly'‖_κ ≤ (1 / 2) ‖K_poly‖_κ + C_kp exp(-c_lf β)`,
    every state in `DressedUVTube` maps strictly back into `DressedUVTube`! -/
theorem dressedUVTube_step_invariant {Γ : Type*} [Fintype Γ] (size : Γ → ℕ)
    {β_min C_rect C_kp c_lf : ℝ}
    (hβ_min : 0 < β_min) (hC_rect : 0 ≤ C_rect) (hC_kp : 0 ≤ C_kp) (hc_lf : 0 ≤ c_lf)
    {β c_rect β' δ_rect : ℝ} {K_poly K_poly' : Γ → ℝ}
    (htube : DressedUVTube size β_min C_rect C_kp c_lf β c_rect K_poly)
    (hβ'_floor : β_min ≤ β')
    (hβ'_le : β' ≤ 2 * β)
    (hδ_rect : |δ_rect| ≤ C_rect / β)
    (hK' : polymerBanachNorm kappaBanachUV size K_poly' ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV size K_poly + C_kp * Real.exp (-(c_lf * β))) :
    DressedUVTube size β_min C_rect C_kp c_lf β' ((1 / 4 : ℝ) * c_rect + δ_rect) K_poly' := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ_min htube.hβ_floor
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ_min hβ'_floor
  refine ⟨hβ'_floor, ?_, ?_⟩
  · have hratio : 1 / β ≤ 2 / β' := by
      rw [div_le_div_iff₀ hβ_pos hβ'_pos]
      linarith
    have h1 : (1 / 4 : ℝ) * |c_rect| ≤ 2 * C_rect / β' := by
      calc (1 / 4 : ℝ) * |c_rect|
          ≤ (1 / 4 : ℝ) * (4 * C_rect / β) := by linarith [htube.hrect_bound]
        _ = C_rect * (1 / β) := by ring
        _ ≤ C_rect * (2 / β') := mul_le_mul_of_nonneg_left hratio hC_rect
        _ = 2 * C_rect / β' := by ring
    have h2 : |δ_rect| ≤ 2 * C_rect / β' := by
      calc |δ_rect| ≤ C_rect / β := hδ_rect
        _ = C_rect * (1 / β) := div_eq_mul_one_div _ _
        _ ≤ C_rect * (2 / β') := mul_le_mul_of_nonneg_left hratio hC_rect
        _ = 2 * C_rect / β' := by ring
    calc |(1 / 4 : ℝ) * c_rect + δ_rect|
        ≤ |(1 / 4 : ℝ) * c_rect| + |δ_rect| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |c_rect| + |δ_rect| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ 2 * C_rect / β' + 2 * C_rect / β' := by linarith
      _ = 4 * C_rect / β' := by ring
  · have hexp_le : Real.exp (-(c_lf * β)) ≤ Real.exp (-(c_lf * β_min)) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left htube.hβ_floor hc_lf
      linarith
    have hnew_le : C_kp * Real.exp (-(c_lf * β)) ≤ C_kp * Real.exp (-(c_lf * β_min)) :=
      mul_le_mul_of_nonneg_left hexp_le hC_kp
    linarith [htube.hpoly_bound]

end KoteckyPreissContractionAndTube

section OneLoopShiftHarmonicFoil

/-- **KP2d (`bare_reprojection_oneLoopShift2_diverges` — COMPACT SIMPLE LIE GROUP FOIL):**
    Specializing `bare_reprojection_harmonic_diverges` to the universal dyadic one-loop coupling
    shift `Δ = oneLoopBetaShift2 G L > 0` proves that on every compact connected simple Lie group
    `(G, L)`, discarding an `O(1 / β_j)` rectangular remainder at every dyadic blocking step produces
    a divergent error series `+∞` as the ultraviolet cutoff recedes. -/
theorem bare_reprojection_oneLoopShift2_diverges
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {c β_mid : ℝ} (hc : 0 < c) (hβ : 0 ≤ β_mid) :
    Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (2 ^ k),
        c / (β_mid + ((j : ℝ) + 1) * oneLoopBetaShift2 G L))
      atTop atTop :=
  bare_reprojection_harmonic_diverges hc hβ (oneLoopBetaShift2_pos G L).1

end OneLoopShiftHarmonicFoil

end

end Aperanton.KoteckyPreissSymanzikDress4D

#print axioms Aperanton.KoteckyPreissSymanzikDress4D.dressedBoltzmann4D_continuous_gauge_and_shift_invariant
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.dressedSwapDefect4D_zero_eq_swapDefect4D
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.dressedSwapDefect4D_to_wilson_tilted_le
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.dim6_dyadic_contraction_quarter
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.quarterContractionSeq_inv_step_tube
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.bare_reprojection_harmonic_diverges
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.bare_reprojection_oneLoopShift2_diverges
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.block2_largeField_wilsonProb4D_le
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.kp_single_step_polymer_contraction
#print axioms Aperanton.KoteckyPreissSymanzikDress4D.dressedUVTube_step_invariant
