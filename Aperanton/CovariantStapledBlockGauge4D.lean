/-
  Covariant Stapled Block Renormalization and Internal Spanning-Tree Gauge Reduction in Four Dimensions
  (`Aperanton.CovariantStapledBlockGauge4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW FORCES LIVE ON SPACETIME LINKS AND HOW WE ZOOM OUT ACROSS SCALES
  =====================================================================================================

  Imagine four-dimensional spacetime (three directions of space and one direction of Euclidean time)
  modeled at first as a fine grid of points, like a four-dimensional crystal lattice of side lengths
  `Nf = (Nf_0, Nf_1, Nf_2, Nf_3)` with periodic wraparound in every direction (`Site4D Nf`).

  At each point of this grid, a subatomic particle carries an internal "orientation" — a state in an
  internal symmetry space, mathematically described by a compact group `G`. Unlike electric charge
  (where two rotations always commute, `a * b = b * a`), the nuclear forces are governed by
  non-commutative ("non-abelian") symmetry groups such as `SU(2)` or `SU(3)`, where the order of two
  internal rotations matters (`a * b ≠ b * a`).

  Because internal orientations at two neighboring points of spacetime have no pre-ordained alignment,
  comparing a particle's internal state at point `x` with its state one step away at `x + e_μ` requires
  a "rule of parallel transport": a group element `U(x, μ) ∈ G` attached to each directed bond
  `(x, μ)` of the grid (`Link4D Nf → G`). This assignment `U` is the gauge field — the mathematical
  carrier of force.

  1. LOCAL RELABELING FREEDOM (GAUGE SYMMETRY) AND CURVATURE:
     If an observer relabels the internal reference frame independently at every point `x` by a group
     element `g(x) ∈ G`, then a transport rule `U(x, μ)` from `x` to `x + e_μ` is relabeled to
       `U^g(x, μ) = g(x) * U(x, μ) * g(x + e_μ)⁻¹`.
     No physical measurement can depend on this arbitrary local choice of coordinates. When we carry a
     state around the four sides of the smallest `1 × 1` square ("plaquette") in the `(μ, ν)` plane,
       `U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹`,
     all intermediate frame choices cancel, leaving `g(x) * U_p * g(x)⁻¹`. Evaluating a conjugation-
     invariant trace `s(U_p)` (such as the real part of a matrix trace) measures how much the field
     twists around that square — its local curvature or field strength. Quantum mechanics sums over all
     possible field configurations `U` using the uniform group volume (`linkHaar4D G Nf`) weighted by
     the Wilson Boltzmann factor `exp(β * ∑_p s(U_p))`, where `β > 0` controls the stiffness of the
     field at the grid scale.

  2. THE PROBLEM OF ZOOMING OUT (`2^4` BLOCKING):
     To pass from a microscopic grid to continuous physical space — and to relate short-distance
     asymptotic freedom to long-distance mass generation — we group fine grid points into `2 × 2 × 2 × 2`
     hypercubes (`16` fine points per coarse block) so that the fine side lengths satisfy
     `Nf_μ = 2 * Nc_μ`. Each coarse point `x` corresponds to the fine block origin `2x`, and the `16`
     points inside its block are indexed by four binary coordinates `η ∈ {false, true}^4`, written
     `blockSite4D x η = 2x + η`.

     How should a coarse bond `(x, μ)` from `2x` to `2(x + e_μ)` summarize the fine bonds inside the
     `2^4` block?
     - If we read only the single corner 2-step wire `U(2x, μ) * U(2x + e_μ, μ)` (`pathBlockConf`),
       we ignore the other `7` parallel wires of the `2^4` cell. That breaks reflection symmetry across
       the transverse axes and weakens the restoring curl stiffness of short-wavelength fluctuations
       down to `6 - 2√7 ≈ 0.7085 < 1`.
     - Yet in a non-commutative group `G`, we cannot naively average a displaced parallel wire
       `U(2x + η, μ) * U(2x + η + e_μ, μ)` (`η_μ = false`) with the corner wire, because under a local
       frame change `g` the displaced wire transforms at `2x + η` and `2(x + e_μ) + η` rather than at
       the coarse endpoints `2x` and `2(x + e_μ)`.

  3. THE SYMMETRIC STAPLED SOLUTION (`SG1` & `SG2`):
     To compare all `8` parallel wires (`faceOffsets4D μ`, where `η_μ = false`) in the *same* reference
     frame at `2x` and `2(x + e_μ)`, we transport each wire:
       (i)   outward from the block origin `2x` to `2x + η` along the intra-block axes in any axis
             permutation order `σ ∈ Perm(Fin 4)` (`fwdTransPath`),
       (ii)  across the two fine steps in direction `μ` (`longTwoStep`), and
       (iii) back from `2(x + e_μ) + η` to `2(x + e_μ)` along the exact inverse transverse path
             (`(fwdTransPath ...)⁻¹`).
     Every single one of these `8 × 24 = 192` stapled paths `stapledPathHolonomy U ℓ η σ` now starts at
     `2x` and ends at `2(x + e_μ)`. Consequently, under ANY fine frame relabeling `g`, all `192` paths
     transform identically by `g(2x) · Γ · g(2(x + e_μ))⁻¹` (`stapledPathHolonomy_gaugeTransform`)!

     Weighting each coarse bond `V_ℓ` against the average of all `192` paths and normalizing over `V_ℓ`
     defines the positive Markov transition kernel `stapledBlockKer`. Because all `192` paths share the
     same endpoints, the single-bond normalizer `stapledLinkNorm` is strictly invariant under fine gauge
     transformations, the pushed-forward coarse Boltzmann weight is strictly coarse-gauge-invariant,
     and the conditional expectation `condFluctExpect` of any gauge-invariant fine observable given the
     coarse field `V` is strictly `G`-gauge-invariant in `V`.

  4. ELIMINATING INTERNAL REDUNDANCY WITHOUT GHOSTS (`SG3`):
     Inside each `16`-site block, `15` sites have `η ≠ 0`. Connecting the block origin `2x` to each of
     these `15` sites along the highest active axis `lastTrueAxis η` forms a spanning tree of `15 |Nc|`
     fine bonds (`IntraTreeIdx`, `intraBlockTreeLink`), leaving `64 |Nc| - 15 |Nc| = 49 |Nc|` dynamical
     non-tree bonds (`NonTreeLink4D`). Setting `g_U(2x + η)` equal to the root-to-site holonomy along
     this tree (`intraBlockTreeGauge`) depends *only* on the `15 |Nc|` tree bonds, leaves all block
     origins untouched (`g_U(2x) = 1`), and transforms every tree bond simultaneously to the identity
     element `1 ∈ G` (`intraBlockTreeGauge_fixes_tree`). Because the uniform Haar measure on `G` is
     invariant under left and right multiplication (`W_e ↦ a_e * W_e * b_e`), Fubini's theorem integrates
     out all `15 |Nc|` tree bonds with **exact Jacobian `1`** (`integral_linkHaar4D_eq_nonTree_integral`,
     `coarseBoltzmann4D_stapled_eq_nonTree_integral`) — zero Faddeev–Popov ghost determinants appear!

  5. EXACT TRANSLATION SYMMETRY, BULK CANCELLATION, AND COERCIVITY (`SG4` & `SG5`):
     Shifting the fine grid by two units (`dblSite4D v`) shifts the coarse grid by one unit (`v`),
     leaving the coarse effective action and polymer remainder strictly translation-invariant. When
     comparing the half-period torus `(L, 2L, 2L, 2L)` (volume `8 L^4`) against the isotropic torus
     `(2L, 2L, 2L, 2L)` (volume `16 L^4`) in `2 log Z_half - log Z_full`, every extensive vacuum energy
     density cancels identically (`2 × 8 L^4 - 16 L^4 = 0`), reducing the step change of `swapDefect4D`
     to a `[0, 1]` tilted-Gibbs expectation integral (`swapDefect4D_le_of_stapled_tilted_shift`).
     Finally, on every pure-gauge configuration all `192` stapled paths agree with the corner path,
     while on transverse fluctuations the symmetric stapled constraint enforces a sharp curl coercivity
     floor of `4` at zero coarse momentum (`zeroMomentum_walsh_curl_ge_four_normSq`) and `2` across the
     entire Brillouin zone `[-π, π]^4` (`stapled_vs_axial_brillouin_summary`).
-/
import Aperanton.PolymerSoftBlockAndCovariantWalsh4D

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

namespace Aperanton.CovariantStapledBlockGauge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D

noncomputable section

/-!
## Step 1: Decomposing the Fine Torus into `2^4` Hypercubic Blocks and `192` Symmetric Stapled Paths

Each point of the coarse four-dimensional grid `Site4D Nc` sits at an even-coordinate origin `2x` inside
the fine grid `Site4D Nf` (`Nf_μ = 2 * Nc_μ`). Adding a four-bit binary offset `η : Fin 4 → Bool`
visits all `2^4 = 16` fine sites of the block (`blockSite4D x η`), establishing a one-to-one
correspondence `(Site4D Nc × (Fin 4 → Bool)) ≃ Site4D Nf` (`blockSiteEquiv`).

To transport internal symmetry states from `2x` to `2(x + e_μ)` across all `8` parallel wires of the
cell (`faceOffsets4D μ`, where `η_μ = false`) without distorting non-commutative gauge transformations,
each path steps from `2x` to `2x + η` in axis order `σ`, traverses two fine steps along `μ`, and
returns from `2(x + e_μ) + η` to `2(x + e_μ)` along the inverse transverse path. Exponentiating the
average trace similarity over all `8 × 24 = 192` pairs `(η, σ)` and normalizing against the Haar
probability measure produces a strictly positive, continuous Markov transition kernel `stapledBlockKer`.
-/

section StapledBlockGeometryAndKernel

/-- Binary intra-block displacement `0` (`false`) or `1` (`true`) along one lattice axis. -/
def boolStep (b : Bool) : ℕ :=
  bif b then 1 else 0

private lemma boolStep_le_one (b : Bool) : boolStep b ≤ 1 := by
  cases b <;> decide

private lemma boolStep_decide_mod_two (k : ℕ) :
    boolStep (decide (k % 2 = 1)) = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0, boolStep]
  · simp [h1, boolStep]

/-- Fine-grid vector `(η_0, η_1, η_2, η_3) ∈ {0, 1}^4` representing an internal offset inside a `2^4` cell. -/
def fineOffset {Nf : Fin 4 → ℕ} (η : Fin 4 → Bool) : Site4D Nf :=
  fun μ ↦ (boolStep (η μ) : ZMod (Nf μ))

@[simp]
private lemma fineOffset_false {Nf : Fin 4 → ℕ} :
    fineOffset (Nf := Nf) (fun _ ↦ false) = 0 := by
  funext μ
  simp [fineOffset, boolStep]

/-- Fine torus site `2x + η` indexed by coarse block origin `x : Site4D Nc` and intra-block parity `η`. -/
def blockSite4D {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) (η : Fin 4 → Bool) : Site4D Nf :=
  dblSite4D (Nf := Nf) x + fineOffset (Nf := Nf) η

private lemma blockSite4D_apply_natCast {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    blockSite4D (Nf := Nf) x η μ = ((2 * (x μ).val + boolStep (η μ) : ℕ) : ZMod (Nf μ)) := by
  simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]

@[simp]
theorem blockSite4D_zeroParity {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) :
    blockSite4D (Nf := Nf) x (fun _ ↦ false) = dblSite4D (Nf := Nf) x := by
  simp [blockSite4D]

private lemma neZero_fine_of_double {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) : NeZero (Nf μ) :=
  ⟨by rw [hNf μ]; exact Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩

/-- Exact bijection `(Site4D Nc × (Fin 4 → Bool)) ≃ Site4D Nf` partitioning a fine torus of doubled
    side lengths `Nf_μ = 2 * Nc_μ` into `|Nc|` disjoint `2^4` hypercubic cells. -/
def blockSiteEquiv {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (Site4D Nc × (Fin 4 → Bool)) ≃ Site4D Nf where
  toFun p := blockSite4D p.1 p.2
  invFun y :=
    (fun μ ↦ (((y μ).val / 2 : ℕ) : ZMod (Nc μ)),
     fun μ ↦ decide ((y μ).val % 2 = 1))
  left_inv := by
    rintro ⟨x, η⟩
    have hval : ∀ μ : Fin 4,
        (blockSite4D (Nf := Nf) x η μ).val = 2 * (x μ).val + boolStep (η μ) := fun μ ↦ by
      have hlt_x : (x μ).val < Nc μ := ZMod.val_lt (x μ)
      have hb_le : boolStep (η μ) ≤ 1 := boolStep_le_one (η μ)
      have hlt_f : 2 * (x μ).val + boolStep (η μ) < Nf μ := by
        have h := hNf μ; omega
      rw [blockSite4D_apply_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_f]
    ext μ
    · dsimp only
      rw [hval μ]
      have hdiv : (2 * (x μ).val + boolStep (η μ)) / 2 = (x μ).val := by
        cases hη : η μ
        · simp [boolStep]
        · simp [boolStep]; omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · dsimp only
      simp only [hval μ]
      cases hη : η μ <;> simp [boolStep]
  right_inv := by
    intro y
    funext μ
    dsimp only
    haveI : NeZero (Nf μ) := neZero_fine_of_double hNf μ
    rw [blockSite4D_apply_natCast]
    have hlt_y : (y μ).val < Nf μ := ZMod.val_lt (y μ)
    have hdiv_lt : (y μ).val / 2 < Nc μ := by
      have h := hNf μ; omega
    have hval_c : ((((y μ).val / 2 : ℕ) : ZMod (Nc μ))).val = (y μ).val / 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    rw [hval_c, boolStep_decide_mod_two, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- The `8` transverse binary offsets `{ η : Fin 4 → Bool | η μ = false }` indexing the `2^3 = 8`
    parallel longitudinal 2-step wires crossing a `2^4` cell in direction `μ`. -/
def faceOffsets4D (μ : Fin 4) : Finset (Fin 4 → Bool) :=
  Finset.univ.filter fun η : Fin 4 → Bool ↦ η μ = false

theorem card_faceOffsets4D (μ : Fin 4) : (faceOffsets4D μ).card = 8 := by
  fin_cases μ <;> decide

/-- Conditional unit lattice step: stays at `y` when `b = false` and advances to `y + e_ν` when `b = true`. -/
def condStepSite {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) : Site4D Nf :=
  bif b then shiftSite4D y ν else y

private lemma shiftSite4D_eq_add_single {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma condStepSite_eq_add_single {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := by
  cases b
  · simp [condStepSite, boolStep]
  · simp [condStepSite, boolStep, shiftSite4D_eq_add_single]

private lemma sum_perm_single_fineOffset {Nf : Fin 4 → ℕ}
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
  rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
  funext ρ
  simp only [Finset.sum_apply, fineOffset]
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
  · intro h; exact absurd (Finset.mem_univ ρ) h

private lemma condStepSite_four_eq_add_fineOffset {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite
      (condStepSite
        (condStepSite
          (condStepSite z (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
      (σ 3) (η (σ 3)) = z + fineOffset (Nf := Nf) η := by
  simp only [condStepSite_eq_add_single]
  rw [← sum_perm_single_fineOffset η σ, Fin.sum_univ_four]
  abel

private lemma shiftSite4D_shiftSite4D_dblSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    set s : ℕ := (x ν).val + 1
    have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · haveI : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) = 2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]
      dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private lemma shiftSite4D_shiftSite4D_blockSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) x η) μ) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) η := by
  unfold blockSite4D
  rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftSite4D_add,
    shiftSite4D_shiftSite4D_dblSite4D hNf x μ]

/-- Conditional single-bond parallel transport: `1 ∈ G` when `b = false` and `U(y, ν)` when `b = true`. -/
def condStepHol {G : Type*} [One G] {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (y : Site4D Nf) (ν : Fin 4) (b : Bool) : G :=
  bif b then U (y, ν) else 1

/-- Ordered intra-block parallel transport from `z` to `z + fineOffset η` traversing the axes in
    permutation order `σ 0, σ 1, σ 2, σ 3`. -/
def fwdTransPath {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : G :=
  let y0 := z
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  condStepHol U y0 (σ 0) (η (σ 0)) *
    condStepHol U y1 (σ 1) (η (σ 1)) *
    condStepHol U y2 (σ 2) (η (σ 2)) *
    condStepHol U y3 (σ 3) (η (σ 3))

/-- Two-bond longitudinal parallel transport `U(z, μ) * U(z + e_μ, μ)` across one `2^4` cell. -/
def longTwoStep {G : Type*} [Mul G] {Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (z : Site4D Nf) (μ : Fin 4) : G :=
  U (z, μ) * U (shiftSite4D z μ, μ)

/-- Stapled coarse-link holonomy `Γ_{η,σ}(U; ℓ)` from `dblSite4D ℓ.1` to `dblSite4D (shiftSite4D ℓ.1 ℓ.2)`
    routing outward to wire `η` along `σ`, crossing two longitudinal steps along `ℓ.2`, and returning
    along the inverse transverse path. -/
def stapledPathHolonomy {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : G :=
  fwdTransPath U (dblSite4D ℓ.1) η σ *
    longTwoStep U (blockSite4D ℓ.1 η) ℓ.2 *
    (fwdTransPath U (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ)⁻¹

/-- Symmetrized `192`-path coarse-link similarity weight `(a / 192) ∑_{η ∈ faceOffsets4D ℓ.2} ∑_σ s(Γ_{η,σ}⁻¹ · v)`. -/
def stapledLinkAct {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) : ℝ :=
  (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)

theorem stapledLinkAct_def {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a U ℓ v =
      (a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) := rfl

attribute [irreducible] stapledLinkAct

section KernelMeasure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma continuous_stapledLinkAct_right {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    Continuous fun v : G ↦ stapledLinkAct s a U ℓ v := by
  simp_rw [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))

/-- Single-bond Haar partition normalizer `∫_{v ∈ G} exp(stapledLinkAct s a U ℓ v) dHaar(v)`. -/
def stapledLinkNorm {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) : ℝ :=
  ∫ v : G, Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G)

theorem stapledLinkNorm_pos {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    0 < stapledLinkNorm G s a U ℓ := by
  unfold stapledLinkNorm
  have hc : Continuous fun v : G ↦ Real.exp (stapledLinkAct s a U ℓ v) :=
    Real.continuous_exp.comp (continuous_stapledLinkAct_right G hs a U ℓ)
  exact integral_exp_pos
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Normalized single-bond transition density `exp(stapledLinkAct s a U ℓ v) / stapledLinkNorm G s a U ℓ`. -/
def stapledLinkKer {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) : ℝ :=
  Real.exp (stapledLinkAct s a U ℓ v) / stapledLinkNorm G s a U ℓ

theorem stapledLinkKer_pos {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    0 < stapledLinkKer G s a U ℓ v :=
  div_pos (Real.exp_pos _) (stapledLinkNorm_pos G hs a U ℓ)

theorem integral_stapledLinkKer {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    ∫ v : G, stapledLinkKer G s a U ℓ v ∂(probHaar G) = 1 := by
  unfold stapledLinkKer
  rw [integral_div]
  exact div_self (stapledLinkNorm_pos G hs a U ℓ).ne'

/-- Full coarse-grid Markov block kernel factoring across all coarse bonds `ℓ : Link4D Nc`. -/
def stapledBlockKer {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∏ ℓ : Link4D Nc, stapledLinkKer G s a U ℓ (V ℓ)

theorem stapledBlockKer_pos {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    0 < stapledBlockKer G s a U V :=
  Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos G hs a U ℓ (V ℓ)

end KernelMeasure

section KernelContinuityAndMarkov

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma continuous_condStepHol {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

private lemma continuous_fwdTransPath {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol G _ _ _).mul (continuous_condStepHol G _ _ _)).mul
    (continuous_condStepHol G _ _ _)).mul (continuous_condStepHol G _ _ _)

private lemma continuous_stapledPathHolonomy {Nf Nc : Fin 4 → ℕ}
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  exact ((continuous_fwdTransPath G _ η σ).mul
    ((continuous_apply _).mul (continuous_apply _))).mul
    (continuous_fwdTransPath G _ η σ).inv

private lemma continuous_stapledLinkAct_joint (Nf Nc : Fin 4 → ℕ)
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun p : (Link4D Nf → G) × G ↦ stapledLinkAct s a p.1 ℓ p.2 := by
  simp_rw [stapledLinkAct_def]
  refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)
  exact hs.comp (((continuous_stapledPathHolonomy G ℓ η σ).comp continuous_fst).inv.mul continuous_snd)

theorem continuous_stapledLinkNorm (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun U : Link4D Nf → G ↦ stapledLinkNorm G s a U ℓ :=
  continuous_integral_compact (probHaar G)
    (fun (U : Link4D Nf → G) (v : G) ↦ Real.exp (stapledLinkAct s a U ℓ v))
    (Real.continuous_exp.comp (continuous_stapledLinkAct_joint G Nf Nc hs a ℓ))

private lemma continuous_stapledLinkKer_uncurry (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦
      stapledLinkKer G s a p.1 ℓ (p.2 ℓ) := by
  have hact : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦
      stapledLinkAct s a p.1 ℓ (p.2 ℓ) := by
    simp_rw [stapledLinkAct_def]
    refine continuous_const.mul (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)
    exact hs.comp
      (((continuous_stapledPathHolonomy G ℓ η σ).comp continuous_fst).inv.mul
        ((continuous_apply ℓ).comp continuous_snd))
  have hden : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦
      stapledLinkNorm G s a p.1 ℓ :=
    (continuous_stapledLinkNorm G Nf Nc hs a ℓ).comp
      (continuous_fst : Continuous (@Prod.fst (Link4D Nf → G) (Link4D Nc → G)))
  unfold stapledLinkKer
  exact (Real.continuous_exp.comp hact).div hden
    (fun p ↦ (stapledLinkNorm_pos G hs a p.1 ℓ).ne')

theorem continuous_stapledBlockKer {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    Continuous (Function.uncurry (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a)) :=
  continuous_finsetProd Finset.univ
    (f := fun (ℓ : Link4D Nc) (p : (Link4D Nf → G) × (Link4D Nc → G)) ↦
      stapledLinkKer G s a p.1 ℓ (p.2 ℓ))
    fun ℓ _ ↦ continuous_stapledLinkKer_uncurry G Nf Nc hs a ℓ

theorem continuous_stapledBlockKer_left {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (V : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
  (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : Link4D Nf → G ↦ V))

/-- Because each coarse bond integrates independently to `1`, the product kernel `stapledBlockKer`
    integrates to `1` over all coarse configurations `V` at every fine configuration `U`, ensuring
    that coarse-graining neither creates nor destroys total probability weight. -/
theorem integral_stapledBlockKer {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, stapledBlockKer G s a U V ∂(linkHaar4D G Nc) = 1 := by
  unfold stapledBlockKer linkHaar4D
  rw [integral_fintype_pi_prod (probHaar G)
    (fun (ℓ : Link4D Nc) (v : G) ↦ stapledLinkKer G s a U ℓ v)
    (fun ℓ ↦ (Real.continuous_exp.comp (continuous_stapledLinkAct_right G hs a U ℓ)).div_const _)]
  exact Finset.prod_eq_one fun ℓ _ ↦ integral_stapledLinkKer G hs a U ℓ

end KernelContinuityAndMarkov

end StapledBlockGeometryAndKernel

/-!
## Step 2: Exact Non-Abelian Gauge Covariance from Fine Fields to Coarse Fields

Why was it essential to route every displaced wire `η` out from `2x` and back to `2(x + e_μ)`?
Under any fine local frame rotation `g : Site4D Nf → G`, every intermediate group element `g(y)` and
`g(y)⁻¹` along the outward transverse walk, the two longitudinal steps, and the return walk cancels
by associativity, leaving *only* the coarse-origin rotations `g_c(x) = g(2x)` and `g_c(x + e_μ)⁻¹`:
  `stapledPathHolonomy (U^g) ℓ η σ = g_c(ℓ.1) * stapledPathHolonomy U ℓ η σ * g_c(ℓ.1 + e_{ℓ.2})⁻¹`.

For any conjugation-invariant class function `s(h * u * h⁻¹) = s(u)`, this simultaneous transformation
shifts the integration variable `v` of `stapledLinkNorm` by `v ↦ g_c(ℓ.1)⁻¹ * v * g_c(ℓ.1 + e_{ℓ.2})`,
which preserves the Haar measure on `G`. Thus:
1. `stapledLinkNorm` is completely invariant under fine gauge transformations;
2. `stapledBlockKer G s a (U^g) (V^{g_c}) = stapledBlockKer G s a U V`;
3. Pushing forward the fine Wilson measure yields a strictly gauge-invariant coarse Boltzmann weight
   and conditional fluctuation expectation `condFluctExpect`.
-/

section NonAbelianGaugeCovariance

/-- Coarse gauge transformation obtained by sampling a fine gauge transformation `g` at block origins `2x`. -/
def coarseGaugeOf {G : Type*} {Nf Nc : Fin 4 → ℕ} (g : Site4D Nf → G) : Site4D Nc → G :=
  fun x ↦ g (dblSite4D x)

/-- Piecewise-constant extension of a coarse gauge transformation `g_c` across each `2^4` fine cell. -/
def fineLiftGauge {G : Type*} {Nc Nf : Fin 4 → ℕ} (g_c : Site4D Nc → G) : Site4D Nf → G :=
  fun y ↦ g_c (fun μ ↦ (((y μ).val / 2 : ℕ) : ZMod (Nc μ)))

@[simp]
theorem coarseGaugeOf_fineLiftGauge {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g_c : Site4D Nc → G) :
    coarseGaugeOf (Nc := Nc) (fineLiftGauge (Nf := Nf) g_c) = g_c := by
  funext x
  unfold coarseGaugeOf fineLiftGauge
  congr 1
  funext μ
  have hlt_x : (x μ).val < Nc μ := ZMod.val_lt (x μ)
  have hlt_f : 2 * (x μ).val < Nf μ := by have := hNf μ; omega
  unfold dblSite4D
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_f,
    Nat.mul_div_right _ (by decide : 0 < 2), ZMod.natCast_zmod_val]

private lemma condStepHol_gaugeTransform {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepHol (gaugeTransform4D g U) y ν b =
      g y * condStepHol U y ν b * (g (condStepSite y ν b))⁻¹ := by
  cases b
  · simp [condStepHol, condStepSite]
  · simp [condStepHol, condStepSite, gaugeTransform4D]

private lemma fwdTransPath_gaugeTransform {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (gaugeTransform4D g U) z η σ =
      g z * fwdTransPath U z η σ * (g (z + fineOffset (Nf := Nf) η))⁻¹ := by
  unfold fwdTransPath
  dsimp only
  rw [condStepHol_gaugeTransform, condStepHol_gaugeTransform,
    condStepHol_gaugeTransform, condStepHol_gaugeTransform,
    condStepSite_four_eq_add_fineOffset z η σ]
  group

private lemma longTwoStep_gaugeTransform {G : Type*} [Group G] {Nf : Fin 4 → ℕ}
    (g : Site4D Nf → G) (U : Link4D Nf → G) (z : Site4D Nf) (μ : Fin 4) :
    longTwoStep (gaugeTransform4D g U) z μ =
      g z * longTwoStep U z μ * (g (shiftSite4D (shiftSite4D z μ) μ))⁻¹ := by
  unfold longTwoStep gaugeTransform4D
  group

/-- Exact non-abelian gauge covariance of every one of the `192` stapled coarse-link paths. -/
theorem stapledPathHolonomy_gaugeTransform {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nf → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (gaugeTransform4D g U) ℓ η σ =
      coarseGaugeOf g ℓ.1 * stapledPathHolonomy U ℓ η σ *
        (coarseGaugeOf g (shiftSite4D ℓ.1 ℓ.2))⁻¹ := by
  unfold stapledPathHolonomy coarseGaugeOf
  rw [fwdTransPath_gaugeTransform, longTwoStep_gaugeTransform, fwdTransPath_gaugeTransform,
    shiftSite4D_shiftSite4D_blockSite4D hNf ℓ.1 η ℓ.2]
  unfold blockSite4D
  group

private lemma stapledLinkAct_gaugeTransform {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a : ℝ)
    (g : Site4D Nf → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a (gaugeTransform4D g U) ℓ v =
      stapledLinkAct s a U ℓ
        ((coarseGaugeOf g ℓ.1)⁻¹ * v * coarseGaugeOf g (shiftSite4D ℓ.1 ℓ.2)) := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [stapledPathHolonomy_gaugeTransform hNf g U ℓ η σ]
  set a₀ := coarseGaugeOf g ℓ.1
  set b₀ := coarseGaugeOf g (shiftSite4D ℓ.1 ℓ.2)
  set Γ := stapledPathHolonomy U ℓ η σ
  have hgrp : (a₀ * Γ * b₀⁻¹)⁻¹ * v = b₀ * (Γ⁻¹ * (a₀⁻¹ * v * b₀)) * b₀⁻¹ := by group
  rw [hgrp, hs_conj]

section GaugeCovariantKernelAndMeasure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- Bilateral Haar invariance makes the single-bond normalizer `stapledLinkNorm` strictly invariant
    under every fine local gauge transformation `g`. -/
theorem stapledLinkNorm_gauge_inv {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) (g : Site4D Nf → G) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    stapledLinkNorm G s a (gaugeTransform4D g U) ℓ = stapledLinkNorm G s a U ℓ := by
  unfold stapledLinkNorm
  simp_rw [stapledLinkAct_gaugeTransform hNf hs_conj a g U ℓ]
  set a₀ := (coarseGaugeOf (Nc := Nc) g ℓ.1)⁻¹
  set b₀ := coarseGaugeOf (Nc := Nc) g (shiftSite4D ℓ.1 ℓ.2)
  have hmp := measurePreserving_bilateral_mul G a₀ b₀
  have hc : Continuous fun w : G ↦ Real.exp (stapledLinkAct s a U ℓ w) :=
    Real.continuous_exp.comp (continuous_stapledLinkAct_right G hs a U ℓ)
  have hsm : AEStronglyMeasurable (fun w : G ↦ Real.exp (stapledLinkAct s a U ℓ w))
      (Measure.map (fun v : G ↦ a₀ * v * b₀) (probHaar G)) := by
    rw [hmp.map_eq]
    exact hc.aestronglyMeasurable
  have hmap := integral_map hmp.measurable.aemeasurable hsm
  rw [hmp.map_eq] at hmap
  exact hmap.symm

omit [T2Space G] [SecondCountableTopology G] in
/-- Simultaneous fine-and-coarse local gauge invariance of the Markov kernel `stapledBlockKer`. -/
theorem stapledBlockKer_gauge_covariant {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) (g : Site4D Nf → G) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (gaugeTransform4D g U) (gaugeTransform4D (coarseGaugeOf g) V) =
      stapledBlockKer G s a U V := by
  unfold stapledBlockKer stapledLinkKer
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [stapledLinkNorm_gauge_inv G hNf hs hs_conj a g U ℓ,
    stapledLinkAct_gaugeTransform hNf hs_conj a g U ℓ]
  have hcancel : (coarseGaugeOf g ℓ.1)⁻¹ * gaugeTransform4D (coarseGaugeOf g) V ℓ *
      coarseGaugeOf g (shiftSite4D ℓ.1 ℓ.2) = V ℓ := by
    unfold gaugeTransform4D
    group
  rw [hcancel]

omit [T2Space G] in
/-- Lifting any coarse gauge transformation `g_c` via `fineLiftGauge` proves that both the coarse
    Boltzmann weight and its Wilson decoration ratio are strictly invariant under `g_c`. -/
theorem coarseBoltzmann4D_stapled_gauge_inv {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β b : ℝ) (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β (gaugeTransform4D g_c V) =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V ∧
    decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b (gaugeTransform4D g_c V) =
      decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V := by
  set g : Site4D Nf → G := fineLiftGauge g_c
  have hgc : coarseGaugeOf (Nc := Nc) g = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
  have hcb : coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β
        (gaugeTransform4D g_c V) =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
    unfold coarseBoltzmann4D
    set me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
      measurePreserving_gaugeTransform4D G (N := Nf) g
    conv_lhs =>
      rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change stapledBlockKer G s a (gaugeTransform4D g U) (gaugeTransform4D g_c V) *
        wilsonBoltzmann4D s β (gaugeTransform4D g U) = _
    rw [← hgc, stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V,
      wilsonBoltzmann4D_gauge_invariant s hs_conj β g U]
  refine ⟨hcb, ?_⟩
  unfold decoration
  rw [hcb, wilsonBoltzmann4D_gauge_invariant s hs_conj b g_c V]

/-- Conditional expectation `E_{fluct}[F | V]` of a fine-grid observable `F` given a fixed coarse
    field configuration `V` under the stapled block kernel. -/
def condFluctExpect {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  (∫ U : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U * F U
        ∂(linkHaar4D G Nf)) /
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V

omit [T2Space G] in
/-- Every fine-gauge-invariant observable `F` integrates under `condFluctExpect` to a strictly
    coarse-gauge-invariant functional of `V` — ensuring that integrating out short-wavelength
    fluctuations never generates gauge-variant operators on the coarse lattice. -/
theorem condFluctExpect_stapled_gauge_inv {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {F : (Link4D Nf → G) → ℝ}
    (hF_inv : ∀ (g_f : Site4D Nf → G) (U : Link4D Nf → G), F (gaugeTransform4D g_f U) = F U)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    condFluctExpect G s a β F (gaugeTransform4D g_c V) =
      condFluctExpect G s a β F V := by
  unfold condFluctExpect
  rw [(coarseBoltzmann4D_stapled_gauge_inv G hNf hs hs_conj a β 0 g_c V).1]
  congr 1
  set g : Site4D Nf → G := fineLiftGauge g_c
  have hgc : coarseGaugeOf (Nc := Nc) g = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
  set me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
    measurePreserving_gaugeTransform4D G (N := Nf) g
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change stapledBlockKer G s a (gaugeTransform4D g U) (gaugeTransform4D g_c V) *
      wilsonBoltzmann4D s β (gaugeTransform4D g U) * F (gaugeTransform4D g U) = _
  rw [← hgc, stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V,
    wilsonBoltzmann4D_gauge_invariant s hs_conj β g U, hF_inv g U]

end GaugeCovariantKernelAndMeasure

end NonAbelianGaugeCovariance

/-!
## Step 3: Fixing the `15 |Nc|` Intra-Block Spanning-Tree Bonds with Unit Jacobian (`J_FP = 1`)

A `2^4` cell contains `16` sites and `4 × 16 = 64` fine directed bonds. Fifteen of the `16` sites are
displaced from the block origin (`η ≠ 0`). Because local frame rotations at those `15` internal sites
do not touch the coarse block origins (`coarseGaugeOf g = 1`), `15` degrees of freedom per cell are
pure coordinate redundancy rather than physical waves.

In continuum gauge-fixing (such as Landau gauge), removing redundant coordinates introduces a
field-dependent Faddeev–Popov determinant ("ghost particles"). On the lattice, however, we connect
each non-origin site `2x + η` to its parent `2x + treeParentParity η` by clearing its highest `true`
bit `lastTrueAxis η`. This selects `15 |Nc|` distinct intra-block bonds (`intraBlockTreeLink_injective`)
and leaves `49 |Nc|` dynamical non-tree bonds (`card_tree_and_nonTree_links`).

Defining `intraBlockTreeGauge U` at `2x + η` as the ordered holonomy along axes `0, 1, 2, 3` from `2x`
to `2x + η` reads *exclusively* the `15 |Nc|` tree bonds (`intraBlockTreeGauge_eq_of_tree_eq`) and
rotates every tree bond to `1 ∈ G` (`intraBlockTreeGauge_fixes_tree`). Splitting the product Haar
measure into `treeHaar4D × nonTreeHaar4D` and shifting each non-tree bond bilaterally by the tree
gauge reduces any intra-block-gauge-invariant integral on all `64 |Nc|` bonds to an integral over
the `49 |Nc|` non-tree bonds alone with exact unit Jacobian.
-/

section IntraBlockSpanningTreeGauge

/-- The `15` non-origin binary parities `η ≠ (false, false, false, false)` inside a `2^4` cell. -/
abbrev NonZeroParity4D : Type :=
  { η : Fin 4 → Bool // η ≠ fun _ ↦ false }

theorem card_nonZeroParity4D : Fintype.card NonZeroParity4D = 15 := by decide

/-- Index of an intra-block spanning-tree bond: a coarse block `coarse : Site4D Nc` paired with one
    of its `15` non-origin internal sites `parity : NonZeroParity4D`. -/
structure IntraTreeIdx (Nc : Fin 4 → ℕ) where
  coarse : Site4D Nc
  parity : NonZeroParity4D
deriving DecidableEq

/-- Canonical equivalence `IntraTreeIdx Nc ≃ Site4D Nc × NonZeroParity4D`. -/
def intraTreeIdxEquiv (Nc : Fin 4 → ℕ) : IntraTreeIdx Nc ≃ Site4D Nc × NonZeroParity4D where
  toFun t := (t.coarse, t.parity)
  invFun p := ⟨p.1, p.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by cases p; rfl

instance instFintypeIntraTreeIdx (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    Fintype (IntraTreeIdx Nc) :=
  Fintype.ofEquiv (Site4D Nc × NonZeroParity4D) (intraTreeIdxEquiv Nc).symm

theorem card_intraTreeIdx (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    Fintype.card (IntraTreeIdx Nc) = 15 * ∏ μ : Fin 4, Nc μ := by
  rw [Fintype.card_congr (intraTreeIdxEquiv Nc), Fintype.card_prod,
    card_site4D Nc, card_nonZeroParity4D, mul_comm]

/-- Highest active coordinate `μ ∈ Fin 4` in a four-bit binary mask `η`. -/
def lastTrueAxis (η : Fin 4 → Bool) : Fin 4 :=
  bif η 3 then 3 else bif η 2 then 2 else bif η 1 then 1 else 0

/-- Parent binary mask obtained by resetting `lastTrueAxis η` to `false`. -/
def treeParentParity (η : Fin 4 → Bool) : Fin 4 → Bool :=
  Function.update η (lastTrueAxis η) false

private lemma lastTrueAxis_true_of_nonZero (η : NonZeroParity4D) :
    η.1 (lastTrueAxis η.1) = true := by
  rcases η with ⟨η, hne⟩
  by_cases h3 : η 3 = true
  · simp [lastTrueAxis, h3]
  · have h3f : η 3 = false := Bool.eq_false_iff.mpr h3
    by_cases h2 : η 2 = true
    · simp [lastTrueAxis, h3f, h2]
    · have h2f : η 2 = false := Bool.eq_false_iff.mpr h2
      by_cases h1 : η 1 = true
      · simp [lastTrueAxis, h3f, h2f, h1]
      · have h1f : η 1 = false := Bool.eq_false_iff.mpr h1
        by_cases h0 : η 0 = true
        · simp [lastTrueAxis, h3f, h2f, h1f, h0]
        · have h0f : η 0 = false := Bool.eq_false_iff.mpr h0
          exfalso
          apply hne
          funext i
          fin_cases i <;> assumption

private lemma update_treeParentParity_true (η : NonZeroParity4D) :
    Function.update (treeParentParity η.1) (lastTrueAxis η.1) true = η.1 := by
  unfold treeParentParity
  rw [Function.update_idem, ← lastTrueAxis_true_of_nonZero η, Function.update_eq_self]

/-- Directed fine bond stepping from `blockSite4D t.coarse (treeParentParity η)` into
    `blockSite4D t.coarse η` along `lastTrueAxis η`. -/
def intraBlockTreeLink {Nc Nf : Fin 4 → ℕ} (t : IntraTreeIdx Nc) : Link4D Nf :=
  (blockSite4D t.coarse (treeParentParity t.parity.1), lastTrueAxis t.parity.1)

theorem intraBlockTreeLink_injective {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Function.Injective (intraBlockTreeLink (Nc := Nc) (Nf := Nf)) := by
  intro t₁ t₂ h
  have hsite : (blockSiteEquiv hNf) (t₁.coarse, treeParentParity t₁.parity.1) =
      (blockSiteEquiv hNf) (t₂.coarse, treeParentParity t₂.parity.1) := congrArg Prod.fst h
  have haxis : lastTrueAxis t₁.parity.1 = lastTrueAxis t₂.parity.1 := congrArg Prod.snd h
  have hpair := (blockSiteEquiv hNf).injective hsite
  have hcoarse : t₁.coarse = t₂.coarse := congrArg Prod.fst hpair
  have hpar_parent : treeParentParity t₁.parity.1 = treeParentParity t₂.parity.1 :=
    congrArg Prod.snd hpair
  have hpar_val : t₁.parity.1 = t₂.parity.1 := by
    rw [← update_treeParentParity_true t₁.parity, ← update_treeParentParity_true t₂.parity,
      hpar_parent, haxis]
  cases t₁; cases t₂
  simp only [IntraTreeIdx.mk.injEq] at hcoarse ⊢
  exact ⟨hcoarse, Subtype.ext hpar_val⟩

/-- Finite set of all `15 |Nc|` intra-block spanning-tree bonds inside `Link4D Nf`. -/
def treeLinkFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] : Finset (Link4D Nf) :=
  Finset.univ.image (intraBlockTreeLink (Nc := Nc) (Nf := Nf))

/-- Subtype of the `15 |Nc|` intra-block spanning-tree bonds. -/
abbrev TreeLink4D (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : Type :=
  { e : Link4D Nf // e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) }

/-- Subtype of the `49 |Nc|` dynamical non-tree bonds complementing `treeLinkFinset`. -/
abbrev NonTreeLink4D (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] : Type :=
  { e : Link4D Nf // e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) }

theorem card_tree_and_nonTree_links {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    (treeLinkFinset (Nc := Nc) (Nf := Nf)).card = 15 * ∏ μ : Fin 4, Nc μ ∧
      Fintype.card (NonTreeLink4D Nc Nf) = 49 * ∏ μ : Fin 4, Nc μ := by
  have htr : (treeLinkFinset (Nc := Nc) (Nf := Nf)).card = 15 * ∏ μ : Fin 4, Nc μ := by
    unfold treeLinkFinset
    rw [Finset.card_image_of_injective _ (intraBlockTreeLink_injective hNf),
      Finset.card_univ, card_intraTreeIdx Nc]
  refine ⟨htr, ?_⟩
  have htot : Fintype.card (Link4D Nf) = 64 * ∏ μ : Fin 4, Nc μ := by
    rw [card_link4D Nf]
    simp only [Fin.prod_univ_four, hNf]
    ring
  have hcompl : Fintype.card (NonTreeLink4D Nc Nf) =
      Fintype.card (Link4D Nf) - (treeLinkFinset (Nc := Nc) (Nf := Nf)).card := by
    have hc : Fintype.card (TreeLink4D Nc Nf) = (treeLinkFinset (Nc := Nc) (Nf := Nf)).card :=
      Fintype.card_coe _
    rw [← hc]
    exact Fintype.card_subtype_compl (fun e : Link4D Nf ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf))
  omega

/-- Canonical intra-block tree gauge transformation `g_U(2x + η)` equal to the ordered holonomy along
    the spanning tree from the block origin `2x` to `2x + η`. -/
def intraBlockTreeGauge {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) : Site4D Nf → G :=
  fun y ↦
    let p := (blockSiteEquiv hNf).symm y
    fwdTransPath U (dblSite4D p.1) p.2 1

private lemma intraBlockTreeGauge_blockSite4D {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (x : Site4D Nc) (η : Fin 4 → Bool) :
    intraBlockTreeGauge hNf U (blockSite4D x η) = fwdTransPath U (dblSite4D x) η 1 := by
  unfold intraBlockTreeGauge
  have hs : (blockSiteEquiv hNf).symm (blockSite4D x η) = (x, η) :=
    (blockSiteEquiv hNf).left_inv (x, η)
  rw [hs]

theorem coarseGaugeOf_intraBlockTreeGauge {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) :
    coarseGaugeOf (Nc := Nc) (intraBlockTreeGauge hNf U) = 1 := by
  funext x
  unfold coarseGaugeOf
  rw [← blockSite4D_zeroParity x, intraBlockTreeGauge_blockSite4D hNf U x (fun _ ↦ false)]
  simp [fwdTransPath, condStepHol]

private lemma waypoint_prefix_eq {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc)
    (b₀ b₁ b₂ : Bool) :
    condStepSite (dblSite4D (Nf := Nf) x) 0 b₀ = blockSite4D x ![b₀, false, false, false] ∧
    condStepSite (condStepSite (dblSite4D (Nf := Nf) x) 0 b₀) 1 b₁ =
      blockSite4D x ![b₀, b₁, false, false] ∧
    condStepSite (condStepSite (condStepSite (dblSite4D (Nf := Nf) x) 0 b₀) 1 b₁) 2 b₂ =
      blockSite4D x ![b₀, b₁, b₂, false] := by
  refine ⟨?_, ?_, ?_⟩
  · funext μ
    rw [condStepSite_eq_add_single]
    fin_cases μ <;> simp [blockSite4D, fineOffset, boolStep]
  · funext μ
    rw [condStepSite_eq_add_single, condStepSite_eq_add_single]
    fin_cases μ <;> simp [blockSite4D, fineOffset, boolStep, add_assoc]
  · funext μ
    rw [condStepSite_eq_add_single, condStepSite_eq_add_single, condStepSite_eq_add_single]
    fin_cases μ <;> simp [blockSite4D, fineOffset, boolStep, add_assoc]

private lemma shiftSite4D_blockSite4D_parent {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : NonZeroParity4D) :
    shiftSite4D (blockSite4D (Nf := Nf) x (treeParentParity η.1)) (lastTrueAxis η.1) =
      blockSite4D (Nf := Nf) x η.1 := by
  funext ν
  by_cases hν : ν = lastTrueAxis η.1
  · subst hν
    have hp : treeParentParity η.1 (lastTrueAxis η.1) = false := by
      simp [treeParentParity]
    have hη : η.1 (lastTrueAxis η.1) = true := lastTrueAxis_true_of_nonZero η
    simp [shiftSite4D, blockSite4D, fineOffset, hp, hη, boolStep, add_assoc]
  · have hp : treeParentParity η.1 ν = η.1 ν := by
      simp [treeParentParity, hν]
    simp [shiftSite4D, hν, blockSite4D, fineOffset, hp]

private lemma fwdTransPath_id_tree_step {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (x : Site4D Nc) (η : NonZeroParity4D) :
    fwdTransPath U (dblSite4D x) η.1 1 =
      fwdTransPath U (dblSite4D x) (treeParentParity η.1) 1 *
        U (intraBlockTreeLink ⟨x, η⟩) := by
  rcases η with ⟨η, hne⟩
  obtain ⟨hw1, hw2, hw3⟩ := waypoint_prefix_eq (Nf := Nf) x (η 0) (η 1) (η 2)
  by_cases h3 : η 3 = true
  · have hax : lastTrueAxis η = 3 := by simp [lastTrueAxis, h3]
    have hpar : treeParentParity η = ![η 0, η 1, η 2, false] := by
      funext i; fin_cases i <;> simp [treeParentParity, hax]
    unfold fwdTransPath intraBlockTreeLink
    dsimp only [Equiv.Perm.coe_one, id_eq]
    rw [hax, hpar, hw3, h3]
    simp [condStepHol, mul_assoc]
  · have h3f : η 3 = false := Bool.eq_false_iff.mpr h3
    by_cases h2 : η 2 = true
    · have hax : lastTrueAxis η = 2 := by simp [lastTrueAxis, h3f, h2]
      have hpar : treeParentParity η = ![η 0, η 1, false, false] := by
        funext i; fin_cases i <;> simp [treeParentParity, hax, h3f]
      unfold fwdTransPath intraBlockTreeLink
      dsimp only [Equiv.Perm.coe_one, id_eq]
      rw [hax, hpar, hw2, h2, h3f]
      simp [condStepHol, mul_assoc]
    · have h2f : η 2 = false := Bool.eq_false_iff.mpr h2
      by_cases h1 : η 1 = true
      · have hax : lastTrueAxis η = 1 := by simp [lastTrueAxis, h3f, h2f, h1]
        have hpar : treeParentParity η = ![η 0, false, false, false] := by
          funext i; fin_cases i <;> simp [treeParentParity, hax, h2f, h3f]
        unfold fwdTransPath intraBlockTreeLink
        dsimp only [Equiv.Perm.coe_one, id_eq]
        rw [hax, hpar, hw1, h1, h2f, h3f]
        simp [condStepHol, mul_assoc]
      · have h1f : η 1 = false := Bool.eq_false_iff.mpr h1
        have h0 : η 0 = true := by
          by_contra h0n
          have h0f : η 0 = false := Bool.eq_false_iff.mpr h0n
          apply hne; funext i; fin_cases i <;> assumption
        have hax : lastTrueAxis η = 0 := by simp [lastTrueAxis, h3f, h2f, h1f]
        have hpar : treeParentParity η = fun _ ↦ false := by
          funext i; fin_cases i <;> simp [treeParentParity, hax, h1f, h2f, h3f]
        unfold fwdTransPath intraBlockTreeLink
        dsimp only [Equiv.Perm.coe_one, id_eq]
        rw [hax, hpar, blockSite4D_zeroParity, h0, h1f, h2f, h3f]
        simp [condStepHol]

/-- Applying `intraBlockTreeGauge hNf U` gauges all `15 |Nc|` intra-block spanning-tree bonds
    simultaneously to the identity element `1 ∈ G`. -/
theorem intraBlockTreeGauge_fixes_tree {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (t : IntraTreeIdx Nc) :
    gaugeTransform4D (intraBlockTreeGauge hNf U) U (intraBlockTreeLink t) = 1 := by
  rcases t with ⟨x, η⟩
  unfold gaugeTransform4D
  change intraBlockTreeGauge hNf U (blockSite4D x (treeParentParity η.1)) *
      U (intraBlockTreeLink ⟨x, η⟩) *
      (intraBlockTreeGauge hNf U
        (shiftSite4D (blockSite4D x (treeParentParity η.1)) (lastTrueAxis η.1)))⁻¹ = 1
  rw [shiftSite4D_blockSite4D_parent x η,
    intraBlockTreeGauge_blockSite4D hNf U x (treeParentParity η.1),
    intraBlockTreeGauge_blockSite4D hNf U x η.1,
    fwdTransPath_id_tree_step U x η]
  group

private lemma prefix_link_mem_treeLinkFinset {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) :
    (dblSite4D (Nf := Nf) x, (0 : Fin 4)) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧
    (∀ b₀ : Bool,
      (blockSite4D (Nf := Nf) x ![b₀, false, false, false], (1 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ : Bool,
      (blockSite4D (Nf := Nf) x ![b₀, b₁, false, false], (2 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) ∧
    (∀ b₀ b₁ b₂ : Bool,
      (blockSite4D (Nf := Nf) x ![b₀, b₁, b₂, false], (3 : Fin 4)) ∈
        treeLinkFinset (Nc := Nc) (Nf := Nf)) := by
  refine ⟨?_, fun b₀ ↦ ?_, fun b₀ b₁ ↦ ?_, fun b₀ b₁ b₂ ↦ ?_⟩
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![true, false, false, false], by decide⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![true, false, false, false] = 0 := by decide
    have hpar : treeParentParity ![true, false, false, false] = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![b₀, true, false, false], by
      intro h; have := congrFun h 1; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, true, false, false] = 1 := by cases b₀ <;> decide
    have hpar : treeParentParity ![b₀, true, false, false] = ![b₀, false, false, false] := by
      funext i; fin_cases i <;> cases b₀ <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![b₀, b₁, true, false], by
      intro h; have := congrFun h 2; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, b₁, true, false] = 2 := by cases b₀ <;> cases b₁ <;> decide
    have hpar : treeParentParity ![b₀, b₁, true, false] = ![b₀, b₁, false, false] := by
      funext i; fin_cases i <;> cases b₀ <;> cases b₁ <;> decide
    simp [intraBlockTreeLink, hax, hpar]
  · refine Finset.mem_image.mpr ⟨⟨x, ⟨![b₀, b₁, b₂, true], by
      intro h; have := congrFun h 3; simp at this⟩⟩, Finset.mem_univ _, ?_⟩
    have hax : lastTrueAxis ![b₀, b₁, b₂, true] = 3 := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    have hpar : treeParentParity ![b₀, b₁, b₂, true] = ![b₀, b₁, b₂, false] := by
      funext i; fin_cases i <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    simp [intraBlockTreeLink, hax, hpar]

/-- `intraBlockTreeGauge` depends exclusively on the `15 |Nc|` tree bonds and is completely
    independent of all `49 |Nc|` non-tree bonds. -/
theorem intraBlockTreeGauge_eq_of_tree_eq {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → G}
    (htr : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), U₁ e = U₂ e) :
    intraBlockTreeGauge hNf U₁ = intraBlockTreeGauge hNf U₂ := by
  funext y
  unfold intraBlockTreeGauge
  set p := (blockSiteEquiv hNf).symm y
  obtain ⟨hw1, hw2, hw3⟩ := waypoint_prefix_eq (Nf := Nf) p.1 (p.2 0) (p.2 1) (p.2 2)
  obtain ⟨hm0, hm1, hm2, hm3⟩ := prefix_link_mem_treeLinkFinset (Nf := Nf) p.1
  unfold fwdTransPath
  dsimp only [Equiv.Perm.coe_one, id_eq]
  rw [hw3, hw2, hw1]
  have hc0 : condStepHol U₁ (dblSite4D p.1) 0 (p.2 0) =
      condStepHol U₂ (dblSite4D p.1) 0 (p.2 0) := by
    cases p.2 0
    · rfl
    · exact htr _ hm0
  have hc1 : condStepHol U₁ (blockSite4D p.1 ![p.2 0, false, false, false]) 1 (p.2 1) =
      condStepHol U₂ (blockSite4D p.1 ![p.2 0, false, false, false]) 1 (p.2 1) := by
    cases p.2 1
    · rfl
    · exact htr _ (hm1 (p.2 0))
  have hc2 : condStepHol U₁ (blockSite4D p.1 ![p.2 0, p.2 1, false, false]) 2 (p.2 2) =
      condStepHol U₂ (blockSite4D p.1 ![p.2 0, p.2 1, false, false]) 2 (p.2 2) := by
    cases p.2 2
    · rfl
    · exact htr _ (hm2 (p.2 0) (p.2 1))
  have hc3 : condStepHol U₁ (blockSite4D p.1 ![p.2 0, p.2 1, p.2 2, false]) 3 (p.2 3) =
      condStepHol U₂ (blockSite4D p.1 ![p.2 0, p.2 1, p.2 2, false]) 3 (p.2 3) := by
    cases p.2 3
    · rfl
    · exact htr _ (hm3 (p.2 0) (p.2 1) (p.2 2))
  rw [hc0, hc1, hc2, hc3]

/-- Embeds a `49 |Nc|` non-tree bond configuration into the full fine lattice by setting all `15 |Nc|`
    spanning-tree bonds to `1 ∈ G`. -/
def extendTreeOne {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) : Link4D Nf → G :=
  fun e ↦ if he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) then W ⟨e, he⟩ else 1

/-- Reassembles a full fine-lattice configuration from its `15 |Nc|` tree and `49 |Nc|` non-tree parts. -/
def mergeTreeNonTree {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (U_tr : TreeLink4D Nc Nf → G) (W : NonTreeLink4D Nc Nf → G) : Link4D Nf → G :=
  fun e ↦ if he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) then U_tr ⟨e, he⟩ else W ⟨e, he⟩

section NonTreeHaarFubini

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Product Haar probability measure on the `49 |Nc|` dynamical non-tree bonds. -/
def nonTreeHaar4D (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    Measure (NonTreeLink4D Nc Nf → G) :=
  Measure.pi fun _ : NonTreeLink4D Nc Nf ↦ probHaar G

instance instIsProbabilityMeasureNonTreeHaar4D (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] :
    IsProbabilityMeasure (nonTreeHaar4D G Nc Nf) := by
  unfold nonTreeHaar4D; infer_instance

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_extendTreeOne {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

omit [T2Space G] [SecondCountableTopology G] in
/-- Any fine gauge transformation `g` fixing block origins (`coarseGaugeOf g = 1`) leaves
    `stapledBlockKer` invariant at fixed coarse configuration `V`. -/
theorem stapledBlockKer_intraBlock_gauge_inv {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) {g : Site4D Nf → G} (hgc : coarseGaugeOf (Nc := Nc) g = 1)
    (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (gaugeTransform4D g U) V = stapledBlockKer G s a U V := by
  have hcov := stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V
  rwa [hgc, gaugeTransform4D_one] at hcov

omit [T2Space G] in
private lemma measurePreserving_nonTree_bilateral {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (g : Site4D Nf → G) :
    MeasurePreserving
      (fun W : NonTreeLink4D Nc Nf → G ↦
        fun w : NonTreeLink4D Nc Nf ↦ g w.1.1 * W w * (g (shiftSite4D w.1.1 w.1.2))⁻¹)
      (nonTreeHaar4D G Nc Nf) (nonTreeHaar4D G Nc Nf) := by
  let φ : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → G) :=
    fun W w ↦ g w.1.1 * W w * (g (shiftSite4D w.1.1 w.1.2))⁻¹
  have hcont : Continuous φ :=
    continuous_pi fun w ↦ ((continuous_const.mul (continuous_apply w)).mul continuous_const)
  have hmeas : Measurable φ := hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold nonTreeHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : φ ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun w : NonTreeLink4D Nc Nf ↦
        (fun u : G ↦ g w.1.1 * u * (g (shiftSite4D w.1.1 w.1.2))⁻¹) ⁻¹' (s w)) := by
    ext W; simp [φ]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hmp_w := measurePreserving_bilateral_mul G (g w.1.1) (g (shiftSite4D w.1.1 w.1.2))⁻¹
  exact hmp_w.measure_preimage (hs w).nullMeasurableSet

omit [T2Space G] in
/-- Zero-ghost Fubini theorem: for every continuous observable `Φ` invariant under intra-block gauge
    rotations (`coarseGaugeOf g = 1`), the `64 |Nc|`-bond Haar integral equals the `49 |Nc|`-bond
    `nonTreeHaar4D` integral with all `15 |Nc|` tree bonds fixed to `1 ∈ G`. -/
theorem integral_linkHaar4D_eq_nonTree_integral {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {Φ : (Link4D Nf → G) → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, Φ (gaugeTransform4D g U) = Φ U) :
    (∫ U : Link4D Nf → G, Φ U ∂(linkHaar4D G Nf)) =
      ∫ W : NonTreeLink4D Nc Nf → G, Φ (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf) := by
  let P : Link4D Nf → Prop := fun e ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D Nf ↦ G) P
  let μ_tr : Measure (Subtype P → G) :=
    @Measure.pi (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _ (fun _ ↦ probHaar G)
  haveI : IsProbabilityMeasure μ_tr :=
    @Measure.pi.instIsProbabilityMeasure (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _
      (fun _ ↦ probHaar G) _
  have hmp : MeasurePreserving me (linkHaar4D G Nf)
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    unfold linkHaar4D nonTreeHaar4D
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D Nf ↦ probHaar G) P
  have hsymm_eq : ∀ p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G),
      me.symm p = mergeTreeNonTree p.1 p.2 := by
    rintro ⟨U_tr, W⟩
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        mergeTreeNonTree, P, he]
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        mergeTreeNonTree, P, he]
  have hmp_symm : MeasurePreserving me.symm
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) (linkHaar4D G Nf) := hmp.symm
  rw [← hmp_symm.map_eq, me.symm.measurableEmbedding.integral_map]
  have hmerge_cont : Continuous fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
      mergeTreeNonTree p.1 p.2 := by
    refine continuous_pi fun e ↦ ?_
    unfold mergeTreeNonTree
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : TreeLink4D Nc Nf)).comp continuous_fst
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)).comp continuous_snd
  have hInt_prod : Integrable (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
      Φ (me.symm p)) (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    have hc : Continuous fun p ↦ Φ (me.symm p) := by
      simp_rw [hsymm_eq]
      exact hΦ_cont.comp hmerge_cont
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hInt_prod]
  set I₀ : ℝ := ∫ W : NonTreeLink4D Nc Nf → G, Φ (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)
  have hslice_const : ∀ U_tr : TreeLink4D Nc Nf → G,
      (∫ W : NonTreeLink4D Nc Nf → G, Φ (me.symm (U_tr, W)) ∂(nonTreeHaar4D G Nc Nf)) = I₀ := by
    intro U_tr
    simp_rw [hsymm_eq]
    set g₀ : Site4D Nf → G :=
      intraBlockTreeGauge hNf (mergeTreeNonTree U_tr (fun _ ↦ 1))
    have hg₀_coarse : coarseGaugeOf (Nc := Nc) g₀ = 1 :=
      coarseGaugeOf_intraBlockTreeGauge hNf _
    let bilat : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → G) :=
      fun W w ↦ g₀ w.1.1 * W w * (g₀ (shiftSite4D w.1.1 w.1.2))⁻¹
    have hpt_W : ∀ W : NonTreeLink4D Nc Nf → G,
        Φ (mergeTreeNonTree U_tr W) = Φ (extendTreeOne (bilat W)) := by
      intro W
      have hg_eq : intraBlockTreeGauge hNf (mergeTreeNonTree U_tr W) = g₀ :=
        intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦ by
          simp [mergeTreeNonTree, he]
      have hgt_eq : gaugeTransform4D g₀ (mergeTreeNonTree U_tr W) = extendTreeOne (bilat W) := by
        funext e
        by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
          have hfix := intraBlockTreeGauge_fixes_tree hNf (mergeTreeNonTree U_tr W) t
          rw [hg_eq] at hfix
          rw [hfix]
          simp [extendTreeOne, he]
        · simp [extendTreeOne, he, bilat, gaugeTransform4D, mergeTreeNonTree]
      rw [← hΦ_inv g₀ hg₀_coarse (mergeTreeNonTree U_tr W), hgt_eq]
    simp_rw [hpt_W]
    have hmp_b := measurePreserving_nonTree_bilateral G (Nc := Nc) (Nf := Nf) g₀
    have hc_ext : Continuous fun W : NonTreeLink4D Nc Nf → G ↦ Φ (extendTreeOne W) :=
      hΦ_cont.comp (continuous_extendTreeOne G)
    have hsm : AEStronglyMeasurable (fun W : NonTreeLink4D Nc Nf → G ↦ Φ (extendTreeOne W))
        (Measure.map bilat (nonTreeHaar4D G Nc Nf)) := by
      rw [hmp_b.map_eq]
      exact hc_ext.aestronglyMeasurable
    have hmap := integral_map hmp_b.measurable.aemeasurable hsm
    rw [hmp_b.map_eq] at hmap
    exact hmap.symm
  simp_rw [hslice_const]
  simp [integral_const]

omit [T2Space G] in
/-- Exact `49 |Nc|`-bond representation of the coarse Boltzmann weight `coarseBoltzmann4D` with all
    `15 |Nc|` intra-block tree bonds gauged to `1 ∈ G` and unit Jacobian. -/
theorem coarseBoltzmann4D_stapled_eq_nonTree_integral {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (V : Link4D Nc → G) :
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V =
      ∫ W : NonTreeLink4D Nc Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) V *
          wilsonBoltzmann4D s β (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf) := by
  unfold coarseBoltzmann4D
  have hK_contV : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  exact integral_linkHaar4D_eq_nonTree_integral G hNf
    (hK_contV.mul (continuous_wilsonBoltzmann4D G hs β))
    (fun g hgc U ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hgc U V,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β g U])

end NonTreeHaarFubini

end IntraBlockSpanningTreeGauge

/-!
## Step 4: Coarse Translation Symmetry, Vacuum Cancellation, and Tilted-Gibbs Defect Transfer

To detect a positive mass gap in the quantum vacuum, we track the *swap defect*
  `swapDefect4D G s β L = 2 log Z(L, 2L, 2L, 2L) - log Z(2L, 2L, 2L, 2L)`,
which compares two copies of a torus of Euclidean time extent `L` against one torus of doubled time
extent `2L` at the same spatial side `2L`. If the vacuum has a mass gap `Δ > 0`, excited states decay
exponentially across time `L`, driving `swapDefect4D` rapidly toward `0` as `L` grows.

Under `stapledBlockKer`, shifting fine coordinates by `2v` shifts coarse coordinates by `v`, making
the coarse effective action and polymer remainder `polymerRem` strictly translation-invariant.
Because two half-boxes have `2 × 8 L_c^4 = 16 L_c^4` coarse sites — matching the `16 L_c^4` sites of
one full box — every constant vacuum free-energy density `c_0` cancels identically out of
`2 E_half[R_h] - E_full[R_f]`, leaving only genuine finite-size / winding differences that propagate
cleanly from scale `2 * L_c` to `L_c` via the Mean Value Theorem on `[0, 1]`.
-/

section ShiftCovarianceAndTiltedTransfer

private lemma condStepSite_add_shift {Nf : Fin 4 → ℕ}
    (y d : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite (y + d) ν b = condStepSite y ν b + d := by
  cases b
  · rfl
  · exact Peristrophe.shiftSite4D_add y d ν

private lemma condStepHol_shiftConfig {G : Type*} [One G] [MeasurableSpace G] {Nf : Fin 4 → ℕ}
    (d : Site4D Nf) (U : Link4D Nf → G) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepHol (shiftConfig d U) (y + d) ν b = condStepHol U y ν b := by
  cases b
  · rfl
  · exact Peristrophe.shiftConfig_apply d U y ν

private lemma fwdTransPath_shiftConfig {G : Type*} [Group G] [MeasurableSpace G] {Nf : Fin 4 → ℕ}
    (d : Site4D Nf) (U : Link4D Nf → G)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (shiftConfig d U) (z + d) η σ = fwdTransPath U z η σ := by
  unfold fwdTransPath
  simp only [condStepSite_add_shift, condStepHol_shiftConfig]

private lemma stapledPathHolonomy_shiftConfig {G : Type*} [Group G] [MeasurableSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (v : Site4D Nc) (U : Link4D Nf → G) (x : Site4D Nc) (μ : Fin 4)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (shiftConfig (dblSite4D (Nf := Nf) v) U) (x + v, μ) η σ =
      stapledPathHolonomy U (x, μ) η σ := by
  unfold stapledPathHolonomy
  dsimp only
  have hdbl1 : dblSite4D (Nf := Nf) (x + v) = dblSite4D (Nf := Nf) x + dblSite4D (Nf := Nf) v :=
    dblSite4D_add_even hNf x v
  have hsh_add : shiftSite4D (x + v) μ = shiftSite4D x μ + v :=
    Peristrophe.shiftSite4D_add x v μ
  have hdbl2 : dblSite4D (Nf := Nf) (shiftSite4D (x + v) μ) =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) + dblSite4D (Nf := Nf) v := by
    rw [hsh_add, dblSite4D_add_even hNf (shiftSite4D x μ) v]
  have hblk : blockSite4D (Nf := Nf) (x + v) η =
      blockSite4D (Nf := Nf) x η + dblSite4D (Nf := Nf) v := by
    unfold blockSite4D
    rw [hdbl1]; abel
  have hlong : longTwoStep (shiftConfig (dblSite4D (Nf := Nf) v) U)
      (blockSite4D (Nf := Nf) x η + dblSite4D (Nf := Nf) v) μ =
      longTwoStep U (blockSite4D (Nf := Nf) x η) μ := by
    unfold longTwoStep
    rw [Peristrophe.shiftSite4D_add, Peristrophe.shiftConfig_apply, Peristrophe.shiftConfig_apply]
  rw [hdbl1, hdbl2, hblk, fwdTransPath_shiftConfig, hlong, fwdTransPath_shiftConfig]

section ShiftAndTransferTheorems

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- Exact four-dimensional translation covariance of `stapledBlockKer` under simultaneous fine shift
    `dblSite4D v` and coarse shift `v`. -/
theorem stapledBlockKer_shift_covariant {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a : ℝ) (v : Site4D Nc) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (shiftConfig (dblSite4D (Nf := Nf) v) U) (shiftConfig v V) =
      stapledBlockKer G s a U V := by
  unfold stapledBlockKer
  rw [← Equiv.prod_comp (Peristrophe.linkShiftEquiv v)
    (fun ℓ : Link4D Nc ↦ stapledLinkKer G s a
      (shiftConfig (dblSite4D (Nf := Nf) v) U) ℓ (shiftConfig v V ℓ))]
  refine Finset.prod_congr rfl fun ⟨x, μ⟩ _ ↦ ?_
  change stapledLinkKer G s a (shiftConfig (dblSite4D (Nf := Nf) v) U) (x + v, μ)
      (shiftConfig v V (x + v, μ)) =
    stapledLinkKer G s a U (x, μ) (V (x, μ))
  rw [Peristrophe.shiftConfig_apply]
  have hact : ∀ w : G,
      stapledLinkAct s a (shiftConfig (dblSite4D (Nf := Nf) v) U) (x + v, μ) w =
        stapledLinkAct s a U (x, μ) w := fun w ↦ by
    rw [stapledLinkAct_def, stapledLinkAct_def]
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [stapledPathHolonomy_shiftConfig hNf v U x μ η σ]
  unfold stapledLinkKer stapledLinkNorm
  simp_rw [hact]

omit [T2Space G] [SecondCountableTopology G] in
/-- Exact coarse translation invariance of `coarseBoltzmann4D`, `decoration`, and `polymerRem` for
    `stapledBlockKer`. -/
theorem coarseBoltzmann4D_and_decoration_stapled_shift_inv
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (s : G → ℝ) (a β b : ℝ) (v : Site4D Nc) (V : Link4D Nc → G) :
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β (shiftConfig v V) =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V ∧
    decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b (shiftConfig v V) =
      decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V ∧
    polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b (shiftConfig v V) =
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V := by
  have hcb : coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β
        (shiftConfig v V) =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
    unfold coarseBoltzmann4D
    have hmp := Peristrophe.measurePreserving_shiftConfig
      (G := G) (N := Nf) (dblSite4D (Nf := Nf) v)
    conv_lhs =>
      rw [← hmp.map_eq,
        (shiftConfig (G := G) (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [stapledBlockKer_shift_covariant G hNf s a v U V,
      Peristrophe.wilsonBoltzmann4D_shiftConfig]
  have hdec : decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b (shiftConfig v V) =
      decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V := by
    unfold decoration
    rw [hcb, Peristrophe.wilsonBoltzmann4D_shiftConfig]
  exact ⟨hcb, hdec, congrArg Real.log hdec⟩

omit [T2Space G] in
/-- Integrating the pushed-forward coarse Boltzmann weight over the coarse lattice reproduces the
    fine Wilson partition function `wilsonPartition4D G s β Nf` without approximation. -/
theorem wilsonPartition4D_stapled_eq {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) :
    (∫ V : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V
          ∂(linkHaar4D G Nc)) =
      wilsonPartition4D G s β Nf :=
  wilsonPartition4D_soft_block_eq G
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a)
    (integral_stapledBlockKer G hs a) hs β

private instance instNeZeroTwoMul (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- Exact identity decomposing the fine swap defect `swapDefect4D G s β (2 * L_c)` into the coarse
    swap defect at any reference coupling `b ≥ 0` plus the log-expectation ratio of `decoration`. -/
theorem swapDefect4D_stapled_decoration_eq {L_c : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) :
    swapDefect4D G s β (2 * L_c) = swapDefect4D G s b L_c +
      (2 * Real.log (ymExpect4D G s b (boxHalf4D L_c)
            (decoration G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b)) -
        Real.log (ymExpect4D G s b (boxFull4D L_c)
            (decoration G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b))) :=
  swapDefect4D_decoration_eq G
    (continuous_stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) hs a)
    (continuous_stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) hs a)
    (integral_stapledBlockKer G hs a) (integral_stapledBlockKer G hs a) hs hβ hb

theorem coarseBoltzmann4D_stapled_pos {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) :
    0 < coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V := by
  unfold coarseBoltzmann4D
  have hcont : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul
      (continuous_wilsonBoltzmann4D G hs β)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos_min : 0 < stapledBlockKer G s a u₀ V * wilsonBoltzmann4D s β u₀ :=
    mul_pos (stapledBlockKer_pos G hs a u₀ V) (Real.exp_pos _)
  have hle : ∀ U : Link4D Nf → G,
      stapledBlockKer G s a u₀ V * wilsonBoltzmann4D s β u₀ ≤
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U :=
    fun U ↦ hu₀ (Set.mem_univ U)
  have hint := integrable_continuous_linkHaar4D G hcont
  have hint_le := integral_mono (integrable_const _) hint hle
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le hpos_min hint_le

theorem exp_polymerRem_stapled {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) :
    Continuous (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) ∧
      ∀ V : Link4D Nc → G,
        Real.exp (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V) =
          decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V := by
  have hdec_pos : ∀ V : Link4D Nc → G,
      0 < decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V :=
    fun V ↦ div_pos (coarseBoltzmann4D_stapled_pos G hs a β V) (Real.exp_pos _)
  have hdec_cont : Continuous (decoration G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) := by
    unfold decoration
    exact (PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β).div
      (continuous_wilsonBoltzmann4D G hs b) (fun _ ↦ (Real.exp_pos _).ne')
  exact ⟨Continuous.log hdec_cont (fun V ↦ (hdec_pos V).ne'),
    fun V ↦ Real.exp_log (hdec_pos V)⟩

/-- Exact `2 × 8 L_c^4 - 16 L_c^4 = 0` bulk vacuum cancellation for the stapled polymer remainder
    `polymerRem` along the `[0, 1]` tilted-Gibbs interpolation. -/
theorem stapled_polymerRem_bulk_cancels {L_c : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (a β b t c₀ : ℝ)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b V =
        (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V,
      polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b V =
        (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_shift : ∀ x,
      tiltedExpect4D G s b
        (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b) t (r_h x) =
      tiltedExpect4D G s b
        (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b) t (r_h 0))
    (hrf_shift : ∀ x,
      tiltedExpect4D G s b
        (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b) t (r_f x) =
      tiltedExpect4D G s b
        (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b) t (r_f 0)) :
    let R_h := polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b
    let R_f := polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b
    2 * tiltedExpect4D G s b R_h t R_h - tiltedExpect4D G s b R_f t R_f =
      16 * (L_c : ℝ) ^ 4 *
        (tiltedExpect4D G s b R_h t (r_h 0) - tiltedExpect4D G s b R_f t (r_f 0)) +
      (2 * tiltedExpect4D G s b R_h t R_wind_h - tiltedExpect4D G s b R_f t R_wind_f) :=
  tilted_bulk_sum_cancels_exact G hs b t c₀
    (exp_polymerRem_stapled G hs a β b).1 (exp_polymerRem_stapled G hs a β b).1
    r_h r_f R_wind_h R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont
    hRh_decomp hRf_decomp hrh_shift hrf_shift

/-- Tilted-Gibbs transfer inequality for `stapledBlockKer`: bounding the `[0, 1]` interpolated
    expectation difference `2 E_half[R_h] - E_full[R_f]` by `ε` bounds the fine swap defect at
    `2 * L_c` by `swapDefect4D G s b L_c + ε`. -/
theorem swapDefect4D_le_of_stapled_tilted_shift {L_c : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b ε : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * tiltedExpect4D G s b
            (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b) t
            (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b) -
        tiltedExpect4D G s b
            (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b) t
            (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b) ≤ ε) :
    swapDefect4D G s β (2 * L_c) ≤ swapDefect4D G s b L_c + ε := by
  set R_h := polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b
  set R_f := polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b
  obtain ⟨hRh_cont, hRh_id⟩ := exp_polymerRem_stapled G
    (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) hs a β b
  obtain ⟨hRf_cont, hRf_id⟩ := exp_polymerRem_stapled G
    (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) hs a β b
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
  rw [swapDefect4D_stapled_decoration_eq G hs a hβ hb]
  have hZh_pos := wilsonPartition4D_pos G hs b (boxHalf4D L_c)
  have hZf_pos := wilsonPartition4D_pos G hs b (boxFull4D L_c)
  have hZ1h_pos := tiltedPartition4D_pos G hs b hRh_cont 1
  have hZ1f_pos := tiltedPartition4D_pos G hs b hRf_cont 1
  have hexp_h : ymExpect4D G s b (boxHalf4D L_c)
        (decoration G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b) =
      tiltedPartition4D G s b R_h 1 / wilsonPartition4D G s b (boxHalf4D L_c) := by
    rw [tiltedPartition4D_one_div_wilson G s b R_h]
    exact congrArg (ymExpect4D G s b (boxHalf4D L_c)) (funext fun V ↦ (hRh_id V).symm)
  have hexp_f : ymExpect4D G s b (boxFull4D L_c)
        (decoration G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b) =
      tiltedPartition4D G s b R_f 1 / wilsonPartition4D G s b (boxFull4D L_c) := by
    rw [tiltedPartition4D_one_div_wilson G s b R_f]
    exact congrArg (ymExpect4D G s b (boxFull4D L_c)) (funext fun V ↦ (hRf_id V).symm)
  have hdiff_eq :
      2 * Real.log (ymExpect4D G s b (boxHalf4D L_c)
            (decoration G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b)) -
        Real.log (ymExpect4D G s b (boxFull4D L_c)
            (decoration G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b)) =
      g 1 - g 0 := by
    dsimp only [g]
    rw [hexp_h, hexp_f, (tilted_at_zero_eq_wilson G s b R_h R_h).1,
      (tilted_at_zero_eq_wilson G s b R_f R_f).1,
      Real.log_div hZ1h_pos.ne' hZh_pos.ne', Real.log_div hZ1f_pos.ne' hZf_pos.ne']
    ring
  linarith

end ShiftAndTransferTheorems

end ShiftCovarianceAndTiltedTransfer

/-!
## Step 5: Pure-Gauge Consistency and Short-Wavelength Fluctuation Stiffness

Two complementary physical properties seal the stapled block map:
1. **Zero distortion of flat configurations:** When the fine field carries zero curvature (`U = 1^g`),
   parallel transport is path-independent, so all `192` stapled paths coincide identically with the
   corner 2-step holonomy `pathBlockConf`, and `stapledBlockKer` reduces to `softBlockKer`.
2. **Uniform restoring stiffness on non-flat fluctuations:** Expanding small fluctuations inside each
   `2^4` cell in Walsh–Bloch modes `B(s, μ)` at coarse wavevector `q ∈ [-π, π]^4`, the symmetric
   stapled constraint eliminates the cell-average zero mode (`s = 0`) at `q = 0` so every remaining
   transverse fluctuation experiences a quadratic curl restoring force of at least `4 ‖B‖^2` at `q = 0`
   and at least `2 ‖B‖^2` across the entire Brillouin zone `[-π, π]^4` — strictly overcoming the
   asymmetric corner-wire secular root `6 - 2√7 < 1`.
-/

section PureGaugeAndZeroMomentumWalsh

@[simp]
theorem stapledPathHolonomy_one {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (1 : Link4D Nf → G) ℓ η σ = 1 := by
  have hc : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      condStepHol (1 : Link4D Nf → G) y ν b = 1 := by
    intro y ν b; cases b <;> rfl
  simp [stapledPathHolonomy, fwdTransPath, longTwoStep, hc]

/-- On every pure-gauge fine configuration `U = gaugeTransform4D g 1`, all `192` stapled paths
    coincide identically with `pathBlockConf G U ℓ`. -/
theorem stapledPathHolonomy_pureGauge_eq_pathBlock {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g : Site4D Nf → G) (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (gaugeTransform4D g (1 : Link4D Nf → G)) ℓ η σ =
      pathBlockConf G (gaugeTransform4D g (1 : Link4D Nf → G)) ℓ := by
  rw [stapledPathHolonomy_gaugeTransform hNf g 1 ℓ η σ, stapledPathHolonomy_one]
  unfold pathBlockConf coarseGaugeOf gaugeTransform4D
  dsimp only [Pi.one_apply]
  rw [shiftSite4D_shiftSite4D_dblSite4D hNf ℓ.1 ℓ.2]
  group

/-- Consequently, on every pure-gauge configuration `U = gaugeTransform4D g 1`, `stapledBlockKer`
    agrees identically with `softBlockKer G s a (pathBlockConf G)`. -/
theorem stapledBlockKer_pureGauge_eq_softBlockKer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (a : ℝ) (g : Site4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (gaugeTransform4D g (1 : Link4D Nf → G)) V =
      softBlockKer G s a (pathBlockConf G) (gaugeTransform4D g (1 : Link4D Nf → G)) V := by
  set U₀ : Link4D Nf → G := gaugeTransform4D g 1
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hact_eq : ∀ (ℓ : Link4D Nc) (v : G),
      stapledLinkAct s a U₀ ℓ v = a * s ((pathBlockConf G U₀ ℓ)⁻¹ * v) := by
    intro ℓ v
    rw [stapledLinkAct_def]
    have hpath : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        stapledPathHolonomy U₀ ℓ η σ = pathBlockConf G U₀ ℓ :=
      fun η σ ↦ stapledPathHolonomy_pureGauge_eq_pathBlock hNf g ℓ η σ
    have hinner :
        (∑ _σ : Equiv.Perm (Fin 4), s ((pathBlockConf G U₀ ℓ)⁻¹ * v)) =
          24 * s ((pathBlockConf G U₀ ℓ)⁻¹ * v) := by
      rw [Finset.sum_const, Finset.card_univ, hcard_perm, nsmul_eq_mul]
      norm_num
    simp_rw [hpath, hinner]
    rw [Finset.sum_const, card_faceOffsets4D ℓ.2, nsmul_eq_mul]
    ring
  have hnorm_eq : ∀ ℓ : Link4D Nc,
      stapledLinkNorm G s a U₀ ℓ = softLinkNorm G s a := by
    intro ℓ
    unfold stapledLinkNorm softLinkNorm
    simp_rw [hact_eq ℓ]
    exact integral_mul_left_eq_self (μ := probHaar G)
      (fun w : G ↦ Real.exp (a * s w)) (pathBlockConf G U₀ ℓ)⁻¹
  unfold stapledBlockKer softBlockKer stapledLinkKer softLinkKer
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [hact_eq ℓ (V ℓ), hnorm_eq ℓ]

private lemma optical_walshW_zero_ge_four {s : ParityCube 4} (hs : s ≠ zeroCube 4) :
    4 ≤ walshW (0 : Fin 4 → ℝ) s := by
  have hex : ∃ μ₀ : Fin 4, s μ₀ = true := by
    by_contra hall
    push Not at hall
    apply hs
    funext μ
    cases hsm : s μ
    · rfl
    · exfalso; exact hall μ hsm
  obtain ⟨μ₀, hμ₀⟩ := hex
  have hsingle : (walshZ (0 : Fin 4 → ℝ) s μ₀) ^ 2 ≤ walshW (0 : Fin 4 → ℝ) s :=
    Finset.single_le_sum (f := fun μ : Fin 4 ↦ (walshZ (0 : Fin 4 → ℝ) s μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ₀)
  have hz : walshZ (0 : Fin 4 → ℝ) s μ₀ = 2 := by
    simp [walshZ, hμ₀, blochGamma]
  rw [hz] at hsingle
  linarith

/-- Sharp `q = 0` fluctuation curl floor: every zero-mean transverse intra-block fluctuation `B`
    obeys `4 * walshNormSq 4 B ≤ walshCurlEnergy 4 0 B`. -/
theorem zeroMomentum_walsh_curl_ge_four_normSq
    (B : RealWalshField 4)
    (hwire : ∀ μ : Fin 4, B (zeroCube 4) μ = 0)
    (hdiv : ∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ (0 : Fin 4 → ℝ) s μ * B s μ) = 0) :
    4 * walshNormSq 4 B ≤ walshCurlEnergy 4 (0 : Fin 4 → ℝ) B := by
  unfold walshNormSq walshCurlEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [hdiv s]
  by_cases hs : s = zeroCube 4
  · subst hs
    simp [hwire]
  · have hw4 := optical_walshW_zero_ge_four hs
    have hnn : 0 ≤ ∑ μ : Fin 4, (B s μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right hw4 hnn
    linarith

/-- Full Brillouin-zone coercivity summary: sharpness of `= 4` at `q = 0`, global `= 2` floor across
    `[-π, π]^4`, and strict dominance `6 - 2√7 < 1 < 2 < 4` over the corner-wire axial floor. -/
theorem stapled_vs_axial_brillouin_summary :
    let B₁ : RealWalshField 4 := fun s μ ↦
      if s = flipCube (zeroCube 4) 1 ∧ μ = 2 then 1 else 0
    (∀ μ : Fin 4, B₁ (zeroCube 4) μ = 0) ∧
    (∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ (0 : Fin 4 → ℝ) s μ * B₁ s μ) = 0) ∧
    walshNormSq 4 B₁ = 1 ∧
    walshCurlEnergy 4 (0 : Fin 4 → ℝ) B₁ = 4 ∧
    (∀ {q : Fin 4 → ℝ}, (∀ μ : Fin 4, q μ ∈ Set.Icc (-Real.pi) Real.pi) →
      ∀ B : RealWalshField 4,
        (∀ μ : Fin 4, blochGamma (q μ) * B (zeroCube 4) μ +
          blochSigma (q μ) * B (flipCube (zeroCube 4) μ) μ = 0) →
        (∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q s μ * B s μ) = 0) →
        2 * walshNormSq 4 B ≤ walshCurlEnergy 4 q B) ∧
    (6 - 2 * Real.sqrt 7 < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 4) := by
  intro B₁
  have he1_ne : flipCube (zeroCube 4) 1 ≠ zeroCube 4 := by
    intro h
    have := congrFun h 1
    simp [flipCube, zeroCube] at this
  have hB1_zero : ∀ μ : Fin 4, B₁ (zeroCube 4) μ = 0 := fun μ ↦ by
    simp [B₁, he1_ne.symm]
  have hdiv0 : ∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ (0 : Fin 4 → ℝ) s μ * B₁ s μ) = 0 := fun s ↦ by
    by_cases hs : s = flipCube (zeroCube 4) 1
    · subst hs
      rw [Fin.sum_univ_four]
      have hz2 : walshZ (0 : Fin 4 → ℝ) (flipCube (zeroCube 4) 1) 2 = 0 := by
        simp [walshZ, flipCube, zeroCube, blochSigma]
      simp [B₁, hz2]
    · exact Finset.sum_eq_zero fun μ _ ↦ by simp [B₁, hs]
  have hnorm1 : walshNormSq 4 B₁ = 1 := by
    unfold walshNormSq
    rw [Finset.sum_eq_single (flipCube (zeroCube 4) 1)]
    · rw [Fin.sum_univ_four]; simp [B₁]
    · intro s _ hs; exact Finset.sum_eq_zero fun μ _ ↦ by simp [B₁, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcurl4 : walshCurlEnergy 4 (0 : Fin 4 → ℝ) B₁ = 4 := by
    unfold walshCurlEnergy
    simp_rw [hdiv0]
    rw [Finset.sum_eq_single (flipCube (zeroCube 4) 1)]
    · have hsum_sq : (∑ μ : Fin 4, (B₁ (flipCube (zeroCube 4) 1) μ) ^ 2) = 1 := by
        rw [Fin.sum_univ_four]; simp [B₁]
      rw [hsum_sq, mul_one]
      unfold walshW
      rw [Fin.sum_univ_four]
      simp [walshZ, flipCube, zeroCube, blochSigma, blochGamma]
      norm_num
    · intro s _ hs
      have h0 : (∑ μ : Fin 4, (B₁ s μ) ^ 2) = 0 :=
        Finset.sum_eq_zero fun μ _ ↦ by simp [B₁, hs]
      rw [h0]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hB1_zero, hdiv0, hnorm1, hcurl4,
    fun hq B hw hd ↦ covariant8_walsh_curl_ge_two_normSq hq B hw hd,
    ⟨covariant_walsh_floor_two_sharp_and_beats_axial.2.2.2.2.2.2, by norm_num, by norm_num⟩⟩

end PureGaugeAndZeroMomentumWalsh

end

end Aperanton.CovariantStapledBlockGauge4D

#print axioms Aperanton.CovariantStapledBlockGauge4D.card_faceOffsets4D
#print axioms Aperanton.CovariantStapledBlockGauge4D.blockSiteEquiv
#print axioms Aperanton.CovariantStapledBlockGauge4D.continuous_stapledBlockKer
#print axioms Aperanton.CovariantStapledBlockGauge4D.integral_stapledBlockKer
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledPathHolonomy_gaugeTransform
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledLinkNorm_gauge_inv
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledBlockKer_gauge_covariant
#print axioms Aperanton.CovariantStapledBlockGauge4D.coarseBoltzmann4D_stapled_gauge_inv
#print axioms Aperanton.CovariantStapledBlockGauge4D.condFluctExpect_stapled_gauge_inv
#print axioms Aperanton.CovariantStapledBlockGauge4D.intraBlockTreeLink_injective
#print axioms Aperanton.CovariantStapledBlockGauge4D.card_tree_and_nonTree_links
#print axioms Aperanton.CovariantStapledBlockGauge4D.intraBlockTreeGauge_fixes_tree
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledBlockKer_intraBlock_gauge_inv
#print axioms Aperanton.CovariantStapledBlockGauge4D.integral_linkHaar4D_eq_nonTree_integral
#print axioms Aperanton.CovariantStapledBlockGauge4D.coarseBoltzmann4D_stapled_eq_nonTree_integral
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledBlockKer_shift_covariant
#print axioms Aperanton.CovariantStapledBlockGauge4D.coarseBoltzmann4D_and_decoration_stapled_shift_inv
#print axioms Aperanton.CovariantStapledBlockGauge4D.wilsonPartition4D_stapled_eq
#print axioms Aperanton.CovariantStapledBlockGauge4D.swapDefect4D_stapled_decoration_eq
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapled_polymerRem_bulk_cancels
#print axioms Aperanton.CovariantStapledBlockGauge4D.swapDefect4D_le_of_stapled_tilted_shift
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledPathHolonomy_pureGauge_eq_pathBlock
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapledBlockKer_pureGauge_eq_softBlockKer
#print axioms Aperanton.CovariantStapledBlockGauge4D.zeroMomentum_walsh_curl_ge_four_normSq
#print axioms Aperanton.CovariantStapledBlockGauge4D.stapled_vs_axial_brillouin_summary
