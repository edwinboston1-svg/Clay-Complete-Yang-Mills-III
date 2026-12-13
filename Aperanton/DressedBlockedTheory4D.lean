/-
  Aperanton/DressedBlockedTheory4D.lean -- Exact 2-to-1 Cover Doubling of Symanzik & Local Patch
  Actions, Linear Sharpness Law, Banded `ℓ¹` Non-Tree Hessian & Combes–Thomas Propagator Decay,
  Lie–Haar Chart Jacobian Cancellation, and the Step of the LABELS of a `DressedUVTheory` Inside
  `DressedUVTube` (`M2`).

  Serves: `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`
  (`ec33e813be`, Row `M2`; read in its sections 12, 15 and 16).
  `W = 0` on classical Balaban (1984–1989) multiscale block-spin structure, Combes–Thomas (1973)
  exponential resolvent decay, Symanzik (1983) operator orthogonalization, and Kotecký–Preiss
  (1986) tree-graph polymer convergence.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.

  ## What this file does not prove

  - A `DressedUVTheory` is a side theory together with LABELS (`β_orth`, `c_rect`, `Φ_cl`,
    `Φ_loc`, `W_pin_h`, `W_pin_f`, `K_poly_h`, `K_poly`), a number `z_half`, two remainders
    `R_wrap_h`, `R_wrap_f` and two large-field parts `E_lf_h`, `E_lf_f`. Its fields
    `hdensity_half` and `hdensity_full` say that the weight of the side theory is `z_half` times
    the dressed weight at the labels, with the remainder inside it, plus the large-field part. No
    field bounds a remainder, a large-field part or `z_half`.
  - `blockTheory` sets the new labels by formulas and DEFINES the new remainder as the logarithm
    of the ratio of the blocked small-field weight to the dressed weight at the new labels. So its
    density identities hold by construction, for any formulas. The step computes nothing about
    the blocked weight: whatever the labels miss is in the remainder.
  - `InDressedUVTube` reads `β_orth`, `c_rect`, `K_poly`, `K_poly_h` and `Φ_loc`, and nothing
    else. `blockTheory_step_dressedTube` (which takes `4 ≤ L_c` and `hβ_step`) and
    `blockTheoryIter_mem_dressedTube` are therefore statements about a recursion of real numbers
    and of polymer bounds. Wilson's theory at ANY coupling is a member of the tube under ANY label
    `β_orth` above the floor, the difference of the two couplings standing in `z_half` and in the
    remainders (the module's probe constructs that record). Membership in the tube bounds no
    defect.
  - `dressedTheoryDefect_blockTheory_eq` and `dressedTheoryDefect_blockTheoryIter_eq` are exact
    identities: the defect of the blocked theory at side `M` is the defect of the theory before
    blocking at side `2 * M`. They hold for every group and every weight, because the blocking
    kernel is normalised, and they carry no bound.
  - `combesThomas_covariant_decay` is about `nonTreeFlatHessian4D d_lie β_orth a_blk + ΔH` for an
    ARBITRARY `ΔH` with the stated range, row and column bounds. That the Hessian of the fibre of
    a blocked theory is of this form is not proved here.
  - `nonTreeFlatHessian4D` (index set: the non-tree fine links and a Lie index) and
    `nonTreeHessMat` of `IntraBlockFibreWeld4D` (index set: a coarse site and a position in its
    cell) are ONE matrix: `nonTreeFlatHessian4D_eq_nonTreeHessMat` identifies the first as
    `β_orth` times the second carried by `nonTreeCellEquiv`, block-diagonal in the Lie index. It
    is an identity between two matrices of the flat background. That the Hessian of the fibre of
    a blocked theory is this matrix up to a controlled `ΔH` is not proved here.
  - `additive_lf_dressedSwapDefect4D_bridge` TAKES the bounds on the remainders, on the long
    polymers and on the large-field parts as hypotheses. `additive_core_density_eq` takes a
    hypothesis of the form `x = x`.
  - A bound on the remainder of one block step is the open statement of this text (the page's
    12.5). No cold box is proved. `(UNB)` is not proved. The four-dimensional continuum gap is
    not proved.
-/
import Aperanton.GradedBridgeReduction4D
import Aperanton.ToronRigidityAndGraphCombesThomas4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.SymanzikPolymerLatticeReblock4D
import Aperanton.IntraBlockFibreWeld4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.ToronRigidityAndGraphCombesThomas4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.TwoLoopRescaledSchedule4D

local instance instNeZeroTwoMul' (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull4D' (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instIsOpenPosLinkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (linkHaar4D G N).IsOpenPosMeasure := by
  unfold linkHaar4D
  infer_instance

/-! ## Section 1 (`M2.1`): Exact 2-to-1 Cover Pullback of Symanzik & Patch Actions -/

/-- The covering projection undoes the lift to sheet `0`. -/
theorem coverSite4D_liftSheet0 {L_c : ℕ} [NeZero L_c] (y : Site4D (boxHalf4D L_c)) :
    coverSite4D (liftSheet0 y) = y := by
  have h := coverSite4D_sheetSiteEquiv (L_c := L_c) false y
  simpa [sheetSiteEquiv] using h

/-- The covering projection undoes the lift to sheet `1`. -/
theorem coverSite4D_liftSheet1 {L_c : ℕ} [NeZero L_c] (y : Site4D (boxHalf4D L_c)) :
    coverSite4D (liftSheet1 y) = y := by
  have h := coverSite4D_sheetSiteEquiv (L_c := L_c) true y
  simpa [sheetSiteEquiv] using h

/-- `coverSite4D` commutes identically with `offsetSite4D` for every patch range `r₀ : ℕ`. -/
theorem coverSite4D_offsetSite4D {L_c r₀ : ℕ} [NeZero L_c]
    (x : Site4D (boxFull4D L_c)) (u : Fin 4 → Fin (r₀ + 1)) :
    coverSite4D (offsetSite4D x u) = offsetSite4D (coverSite4D x) u := by
  funext μ
  fin_cases μ
  · let x0 : ZMod (2 * L_c) := x 0
    let n0 : ℕ := (u 0).val
    change ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) (x0 + (n0 : ZMod (2 * L_c))) =
      ZMod.castHom (dvd_mul_left L_c 2) (ZMod L_c) x0 + (n0 : ZMod L_c)
    rw [map_add, map_natCast]
  · rfl
  · rfl
  · rfl

/-- Pulling back a half-box configuration `V` along `coverSite4D` commutes with `patchAt4D r₀`. -/
theorem patchAt4D_pullbackConfig4D_cover {L_c r₀ : ℕ} [NeZero L_c] {G : Type*}
    (V : Link4D (boxHalf4D L_c) → G) (x : Site4D (boxFull4D L_c)) :
    patchAt4D r₀ (pullbackConfig4D V) x = patchAt4D r₀ V (coverSite4D x) := by
  funext p
  unfold patchAt4D pullbackConfig4D
  rw [coverSite4D_offsetSite4D]

/-- The rectangle holonomy of `pullbackConfig4D V` at `x` equals that of `V` at `coverSite4D x`. -/
theorem rect1x2Holonomy4D_pullbackConfig4D_cover {L_c : ℕ} {G : Type*} [Group G]
    (V : Link4D (boxHalf4D L_c) → G) (x : Site4D (boxFull4D L_c)) (μ ν : Fin 4) :
    rect1x2Holonomy4D (pullbackConfig4D V) x μ ν =
      rect1x2Holonomy4D V (coverSite4D x) μ ν := by
  dsimp only [rect1x2Holonomy4D, pullbackConfig4D]
  simp only [coverSite4D_shiftSite4D]

/-- On both lifts `liftSheet0 y` and `liftSheet1 y`, `rect1x2Holonomy4D (pullbackConfig4D V)`
    equals `rect1x2Holonomy4D V y`. -/
theorem rect1x2Holonomy4D_pullbackConfig4D {L_c : ℕ} [NeZero L_c]
    {G : Type*} [Group G] (V : Link4D (boxHalf4D L_c) → G)
    (y : Site4D (boxHalf4D L_c)) (μ ν : Fin 4) :
    rect1x2Holonomy4D (pullbackConfig4D V) (liftSheet0 y) μ ν = rect1x2Holonomy4D V y μ ν ∧
    rect1x2Holonomy4D (pullbackConfig4D V) (liftSheet1 y) μ ν = rect1x2Holonomy4D V y μ ν := by
  constructor
  · rw [rect1x2Holonomy4D_pullbackConfig4D_cover, coverSite4D_liftSheet0]
  · rw [rect1x2Holonomy4D_pullbackConfig4D_cover, coverSite4D_liftSheet1]

/-- Any site sum over `boxFull4D L_c` factoring through `coverSite4D` is twice the `boxHalf4D L_c`
    sum. -/
theorem sum_coverSite4D_eq_two_mul {L_c : ℕ} [NeZero L_c] (f : Site4D (boxHalf4D L_c) → ℝ) :
    (∑ x : Site4D (boxFull4D L_c), f (coverSite4D x)) =
      2 * ∑ y : Site4D (boxHalf4D L_c), f y := by
  rw [← Equiv.sum_comp (sheetSiteEquiv L_c)
    (fun x : Site4D (boxFull4D L_c) ↦ f (coverSite4D x))]
  rw [Fintype.sum_prod_type]
  simp_rw [coverSite4D_sheetSiteEquiv]
  rw [Fintype.sum_bool]
  ring

/-- Pulling back along `coverSite4D` doubles `symanzikRectAction4D`. -/
theorem symanzikRectAction4D_pullbackConfig4D_eq_two_mul {L_c : ℕ} [NeZero L_c]
    {G : Type*} [Group G] (s : G → ℝ) (V : Link4D (boxHalf4D L_c) → G) :
    symanzikRectAction4D s (pullbackConfig4D V) = 2 * symanzikRectAction4D s V := by
  unfold symanzikRectAction4D
  simp_rw [rect1x2Holonomy4D_pullbackConfig4D_cover]
  exact sum_coverSite4D_eq_two_mul
    (fun y : Site4D (boxHalf4D L_c) ↦
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D V y μ ν))

/-- Pulling back along `coverSite4D` doubles the orthogonalized `R - 8 P` action
    `symanzikOrthogAction4D`. -/
theorem symanzikOrthogAction4D_pullbackConfig4D_eq_two_mul {L_c : ℕ} [NeZero L_c]
    {G : Type*} [Group G] (s : G → ℝ) (V : Link4D (boxHalf4D L_c) → G) :
    symanzikOrthogAction4D s (pullbackConfig4D V) = 2 * symanzikOrthogAction4D s V := by
  unfold symanzikOrthogAction4D
  have hplaq : Klitys.plaqSum s (pullbackConfig4D V) = 2 * Klitys.plaqSum s V := by
    have hw := (coverSite4D_wilsonAction4D_eq_two_mul s 1 V).2.1
    unfold wilsonAction4D at hw
    unfold Klitys.plaqSum
    linarith
  rw [symanzikRectAction4D_pullbackConfig4D_eq_two_mul, hplaq]
  ring

/-- Pulling back along `coverSite4D` doubles any range-`r₀` patch potential
    `localPatchAction4D Φ`. -/
theorem localPatchAction4D_pullbackConfig4D_eq_two_mul {L_c r₀ : ℕ} [NeZero L_c] {G : Type*}
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) (V : Link4D (boxHalf4D L_c) → G) :
    localPatchAction4D Φ (pullbackConfig4D V) = 2 * localPatchAction4D Φ V := by
  unfold localPatchAction4D
  simp_rw [patchAt4D_pullbackConfig4D_cover]
  exact sum_coverSite4D_eq_two_mul (fun y ↦ Φ (patchAt4D r₀ V y))

/-- Whenever `K_full (pullbackConfig4D V) = 2 * K_half V`, `dressedBoltzmann4D` on
    `pullbackConfig4D V` equals `(dressedBoltzmann4D ... V) ^ 2`. -/
theorem dressedBoltzmann4D_pullbackConfig4D_eq_sq {L_c : ℕ} [NeZero L_c]
    {G : Type*} [Group G] (s : G → ℝ) (β c_rect : ℝ)
    {K_half : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_c) → G) → ℝ}
    (V : Link4D (boxHalf4D L_c) → G)
    (hK : K_full (pullbackConfig4D V) = 2 * K_half V) :
    dressedBoltzmann4D s β c_rect K_full (pullbackConfig4D V) =
      (dressedBoltzmann4D s β c_rect K_half V) ^ 2 := by
  have h1 := (coverSite4D_wilsonAction4D_eq_two_mul s β V).2.2
  have h2 := symanzikRectAction4D_pullbackConfig4D_eq_two_mul s V
  unfold dressedBoltzmann4D symanzikPolymerTilt
  rw [h1, h2, hK]
  have h3 : c_rect * (2 * symanzikRectAction4D s V) + 2 * K_half V =
      (c_rect * symanzikRectAction4D s V + K_half V) +
        (c_rect * symanzikRectAction4D s V + K_half V) := by ring
  rw [h3, Real.exp_add]
  ring

/-- For any range-`r₀` patch potential `localPatchAction4D Φ`, pulling back along `coverSite4D`
    squares `dressedBoltzmann4D s β c_rect (localPatchAction4D Φ)` identically. -/
theorem dressedBoltzmann4D_localPatch_pullbackConfig4D_eq_sq {L_c r₀ : ℕ} [NeZero L_c]
    {G : Type*} [Group G] (s : G → ℝ) (β c_rect : ℝ)
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) (V : Link4D (boxHalf4D L_c) → G) :
    dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) (pullbackConfig4D V) =
      (dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) V) ^ 2 :=
  dressedBoltzmann4D_pullbackConfig4D_eq_sq s β c_rect V
    (localPatchAction4D_pullbackConfig4D_eq_two_mul Φ V)

/-! ## Section 2 (`M2.4a`): The Linear Sharpness Law on `stapledBlockKer` -/

/-- Between two values `g`, `g'` of a coarse link, `stapledLinkAct` moves by at most `|a| * ω`. -/
theorem abs_stapledLinkAct_sub_le {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    {s : G → ℝ} {g g' : G} {ω : ℝ} (hω : ∀ h : G, |s (h * g') - s (h * g)| ≤ ω) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    |stapledLinkAct s a U ℓ g' - stapledLinkAct s a U ℓ g| ≤ |a| * ω := by
  have key : stapledLinkAct s a U ℓ g' - stapledLinkAct s a U ℓ g =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g') -
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g)) := by
    rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_sub_distrib]
  rw [key, abs_mul]
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hsum : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      (s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g') -
        s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g))| ≤ 192 * ω := by
    calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          (s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g') -
            s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g))|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4),
            (s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g') -
              s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            |s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g') -
              s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g)| :=
          Finset.sum_le_sum fun η _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), ω :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hω _
      _ = 192 * ω := by
          rw [Finset.sum_const, Finset.sum_const, card_faceOffsets4D, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, h24]
          push_cast
          ring
  calc |a / 192| * |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g') -
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * g))|
      ≤ |a / 192| * (192 * ω) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |a| * ω := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
        ring

/-- The rectangle action moves by at most `2 b` for each rectangle through the changed link. -/
theorem abs_symanzikRectAction4D_update_sub_le {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {s : G → ℝ} {b : ℝ} (hsb : ∀ g : G, |s g| ≤ b)
    (V : Link4D N → G) (e : Link4D N) (g : G) :
    |symanzikRectAction4D s (Function.update V e g) - symanzikRectAction4D s V| ≤
      2 * b * ((Finset.univ.filter (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r)).card : ℝ) := by
  rw [symanzikRectAction4D_eq_sum_rect1x2, symanzikRectAction4D_eq_sum_rect1x2,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r : Rect1x2_4D N,
      |s (rect1x2Holonomy4D (Function.update V e g) r.1 r.2.1.1 r.2.1.2) -
          s (rect1x2Holonomy4D V r.1 r.2.1.1 r.2.1.2)| ≤
        if e ∈ rectBoundary r then 2 * b else 0 := by
    intro r
    split_ifs with he
    · have h1 := hsb (rect1x2Holonomy4D (Function.update V e g) r.1 r.2.1.1 r.2.1.2)
      have h2 := hsb (rect1x2Holonomy4D V r.1 r.2.1.1 r.2.1.2)
      have h3 := abs_sub (s (rect1x2Holonomy4D (Function.update V e g) r.1 r.2.1.1 r.2.1.2))
        (s (rect1x2Holonomy4D V r.1 r.2.1.1 r.2.1.2))
      linarith
    · exact le_of_eq (by rw [rect1x2Holonomy4D_update_of_not_mem V he g, sub_self, abs_zero])
  refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

/-- On any box of sides `≥ 3`, a single-link update moves `symanzikRectAction4D` by `≤ 36 * b`. -/
theorem abs_symanzikRectAction4D_update_sub_le_36 {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) {s : G → ℝ} {b : ℝ}
    (hsb : ∀ g : G, |s g| ≤ b) (V : Link4D N → G) (e : Link4D N) (g : G) :
    |symanzikRectAction4D s (Function.update V e g) - symanzikRectAction4D s V| ≤ 36 * b := by
  have h := abs_symanzikRectAction4D_update_sub_le hsb V e g
  rw [card_filter_rectBoundary_eq_18 hN3 e] at h
  have hcast : ((18 : ℕ) : ℝ) = 18 := by norm_num
  rw [hcast] at h
  linarith

/-- Changing one coarse link from `g` to `g'` changes `stapledBlockKer` by at most
    `exp(|a| * ω)`. -/
theorem stapledBlockKer_update_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) {g g' : G} {ω : ℝ}
    (hω : ∀ h : G, |s (h * g') - s (h * g)| ≤ ω) (a : ℝ)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → G) (U : Link4D Nf → G) :
    stapledBlockKer G s a U (Function.update V ℓ₀ g') ≤
      Real.exp (|a| * ω) * stapledBlockKer G s a U (Function.update V ℓ₀ g) := by
  unfold stapledBlockKer
  rw [Fintype.prod_eq_mul_prod_compl ℓ₀, Fintype.prod_eq_mul_prod_compl ℓ₀,
    Function.update_self, Function.update_self]
  have hcompl : ∀ g'' : G, ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)),
      stapledLinkKer G s a U ℓ (Function.update V ℓ₀ g'' ℓ) =
        ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), stapledLinkKer G s a U ℓ (V ℓ) := fun g'' ↦
    Finset.prod_congr rfl fun ℓ hℓ ↦ by
      rw [Function.update_of_ne (by simpa using hℓ)]
  rw [hcompl g', hcompl g]
  have hrest : 0 ≤ ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), stapledLinkKer G s a U ℓ (V ℓ) :=
    Finset.prod_nonneg fun ℓ _ ↦ (stapledLinkKer_pos G hs a U ℓ (V ℓ)).le
  have h1 := (abs_le.mp (abs_stapledLinkAct_sub_le hω a U ℓ₀)).2
  have hexp : Real.exp (stapledLinkAct s a U ℓ₀ g') ≤
      Real.exp (|a| * ω) * Real.exp (stapledLinkAct s a U ℓ₀ g) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hker : stapledLinkKer G s a U ℓ₀ g' ≤
      Real.exp (|a| * ω) * stapledLinkKer G s a U ℓ₀ g := by
    unfold stapledLinkKer
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hexp (stapledLinkNorm_pos G hs a U ℓ₀).le
  calc stapledLinkKer G s a U ℓ₀ g' *
        ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), stapledLinkKer G s a U ℓ (V ℓ)
      ≤ (Real.exp (|a| * ω) * stapledLinkKer G s a U ℓ₀ g) *
          ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), stapledLinkKer G s a U ℓ (V ℓ) :=
        mul_le_mul_of_nonneg_right hker hrest
    _ = Real.exp (|a| * ω) * (stapledLinkKer G s a U ℓ₀ g *
          ∏ ℓ ∈ ({ℓ₀}ᶜ : Finset (Link4D Nc)), stapledLinkKer G s a U ℓ (V ℓ)) := by ring

/-- For any nonnegative continuous fine weight `w`, the blocked weight moves by `≤ exp(|a| * ω)`. -/
theorem blockWeight_update_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) {g g' : G} {ω : ℝ}
    (hω : ∀ h : G, |s (h * g') - s (h * g)| ≤ ω) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) (hw0 : ∀ U, 0 ≤ w U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → G) :
    (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ₀ g') * w U
        ∂(linkHaar4D G Nf)) ≤
      Real.exp (|a| * ω) *
        ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ₀ g) * w U
          ∂(linkHaar4D G Nf) := by
  have hint : ∀ V' : Link4D Nc → G, Integrable
      (fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' * w U)
      (linkHaar4D G Nf) := fun V' ↦
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V').mul
      hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  refine integral_mono (hint _) ((hint _).const_mul _) fun U ↦ ?_
  calc stapledBlockKer G s a U (Function.update V ℓ₀ g') * w U
      ≤ (Real.exp (|a| * ω) * stapledBlockKer G s a U (Function.update V ℓ₀ g)) * w U :=
        mul_le_mul_of_nonneg_right (stapledBlockKer_update_le G hs hω a ℓ₀ V U) (hw0 U)
    _ = Real.exp (|a| * ω) *
          (stapledBlockKer G s a U (Function.update V ℓ₀ g) * w U) := by ring

/-- The half-box weight of `blockPair` moves by at most `exp(|a| * ω)` under a single-link flip. -/
theorem blockPair_half_update_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {g g' : G} {ω : ℝ}
    (hω : ∀ h : G, |s (h * g') - s (h * g)| ≤ ω) (a : ℝ) {L : ℕ} [NeZero L]
    (P : GradedBridgeReduction4D.BoxPair G (2 * L)) (hP : ∀ U, 0 ≤ P.half U)
    (ℓ₀ : Link4D (boxHalf4D L)) (V : Link4D (boxHalf4D L) → G) :
    (GradedBridgeReduction4D.blockPair G hs a P).half (Function.update V ℓ₀ g') ≤
      Real.exp (|a| * ω) *
        (GradedBridgeReduction4D.blockPair G hs a P).half (Function.update V ℓ₀ g) :=
  blockWeight_update_le G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs hω a
    P.half_cont hP ℓ₀ V

/-- **The Sharpness Law (`sharpness_law`):** Transmitting coarse stiffness `β'` through
    `stapledBlockKer` requires kernel sharpness `|a|` scaling at least linearly with `β'`. -/
theorem sharpness_law
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hsb : ∀ g : G, |s g| ≤ b) (hs_max : ∀ g : G, s g ≤ s 1) (a : ℝ) {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (P : GradedBridgeReduction4D.BoxPair G (2 * L)) (hP : ∀ U, 0 ≤ P.half U)
    {z β' c' : ℝ} (hz : 0 < z) (hβ' : 0 ≤ β') {K' : (Link4D (boxHalf4D L) → G) → ℝ}
    (x : Site4D (boxHalf4D L)) (g : G) {ω : ℝ} (hω : ∀ h : G, |s (h * 1) - s (h * g)| ≤ ω)
    (hrep₀ : (GradedBridgeReduction4D.blockPair G hs a P).half
        (fun _ : Link4D (boxHalf4D L) ↦ (1 : G)) =
      z * dressedBoltzmann4D s β' c' K' (fun _ : Link4D (boxHalf4D L) ↦ (1 : G)))
    (hrep₁ : (GradedBridgeReduction4D.blockPair G hs a P).half
        (Function.update (fun _ : Link4D (boxHalf4D L) ↦ (1 : G)) (x, (0 : Fin 4)) g) =
      z * dressedBoltzmann4D s β' c' K'
        (Function.update (fun _ : Link4D (boxHalf4D L) ↦ (1 : G)) (x, (0 : Fin 4)) g)) :
    β' * (s 1 - s g) ≤
      |a| * ω + 36 * b * |c'| +
        (K' (Function.update (fun _ : Link4D (boxHalf4D L) ↦ (1 : G)) (x, (0 : Fin 4)) g) -
          K' (fun _ : Link4D (boxHalf4D L) ↦ (1 : G))) := by
  set V₀ : Link4D (boxHalf4D L) → G := fun _ ↦ (1 : G) with hV₀
  set ℓ₀ : Link4D (boxHalf4D L) := (x, (0 : Fin 4)) with hℓ₀
  set V₁ : Link4D (boxHalf4D L) → G := Function.update V₀ ℓ₀ g with hV₁
  have hback : Function.update V₀ ℓ₀ (1 : G) = V₀ := by
    funext e
    by_cases he : e = ℓ₀
    · subst he; simp [hV₀]
    · simp [Function.update_of_ne he]
  have hsoft := blockPair_half_update_le G hs hω a P hP ℓ₀ V₀
  rw [hback, hrep₀, hrep₁] at hsoft
  have h3 : z * dressedBoltzmann4D s β' c' K' V₀ ≤
      z * (Real.exp (|a| * ω) * dressedBoltzmann4D s β' c' K' V₁) := by
    calc z * dressedBoltzmann4D s β' c' K' V₀
        ≤ Real.exp (|a| * ω) * (z * dressedBoltzmann4D s β' c' K' V₁) := hsoft
      _ = z * (Real.exp (|a| * ω) * dressedBoltzmann4D s β' c' K' V₁) := by ring
  have h4 := le_of_mul_le_mul_left h3 hz
  unfold dressedBoltzmann4D wilsonBoltzmann4D symanzikPolymerTilt at h4
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h4
  have h5 := Real.exp_le_exp.mp h4
  have hhol₀ : ∀ p : Plaquette4D (boxHalf4D L), plaquetteHolonomy4D V₀ p = 1 :=
    fun p ↦ by simp [plaquetteHolonomy4D, hV₀]
  have hsite : shiftSite4D x (1 : Fin 4) ≠ x := by
    have hside : 1 < boxHalf4D L 1 := by change 1 < 2 * L; omega
    exact Aperanton.Psychrotes.shiftSite4D_ne_self x 1 hside
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  let p₀ : Plaquette4D (boxHalf4D L) := (x, ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩)
  have hhol₁ : plaquetteHolonomy4D V₁ p₀ = g := by
    have e1 : V₁ (x, (0 : Fin 4)) = g := by rw [hV₁, hℓ₀, Function.update_self]
    have e2 : V₁ (shiftSite4D x 0, (1 : Fin 4)) = 1 := by
      rw [hV₁, Function.update_of_ne (fun h ↦ h10 (congrArg Prod.snd h))]
    have e3 : V₁ (shiftSite4D x 1, (0 : Fin 4)) = 1 := by
      rw [hV₁, Function.update_of_ne (fun h ↦ hsite (congrArg Prod.fst h))]
    have e4 : V₁ (x, (1 : Fin 4)) = 1 := by
      rw [hV₁, Function.update_of_ne (fun h ↦ h10 (congrArg Prod.snd h))]
    change V₁ (x, (0 : Fin 4)) * V₁ (shiftSite4D x 0, (1 : Fin 4)) *
      (V₁ (shiftSite4D x 1, (0 : Fin 4)))⁻¹ * (V₁ (x, (1 : Fin 4)))⁻¹ = g
    rw [e1, e2, e3, e4]
    simp
  have hsum : (∑ p : Plaquette4D (boxHalf4D L), s (plaquetteHolonomy4D V₁ p)) + (s 1 - s g) ≤
      ∑ p : Plaquette4D (boxHalf4D L), s (plaquetteHolonomy4D V₀ p) := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (Plaquette4D (boxHalf4D L))),
        0 ≤ s (plaquetteHolonomy4D V₀ p) - s (plaquetteHolonomy4D V₁ p) := by
      intro p _
      rw [hhol₀ p]
      linarith [hs_max (plaquetteHolonomy4D V₁ p)]
    have hsingle := Finset.single_le_sum hterm (Finset.mem_univ p₀)
    rw [hhol₀ p₀, hhol₁, Finset.sum_sub_distrib] at hsingle
    linarith
  have hN3 : ∀ μ : Fin 4, 3 ≤ boxHalf4D L μ := fun μ ↦ by
    fin_cases μ
    · change 3 ≤ L; exact hL
    · change 3 ≤ 2 * L; omega
    · change 3 ≤ 2 * L; omega
    · change 3 ≤ 2 * L; omega
  have hrect := abs_symanzikRectAction4D_update_sub_le_36 hN3 hsb V₀ ℓ₀ g
  have hrect' : c' * (symanzikRectAction4D s V₁ - symanzikRectAction4D s V₀) ≤ 36 * b * |c'| := by
    have h1 : c' * (symanzikRectAction4D s V₁ - symanzikRectAction4D s V₀) ≤
        |c'| * |symanzikRectAction4D s V₁ - symanzikRectAction4D s V₀| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |c'| * |symanzikRectAction4D s V₁ - symanzikRectAction4D s V₀| ≤
        |c'| * (36 * b) := mul_le_mul_of_nonneg_left hrect (abs_nonneg _)
    linarith
  unfold wilsonAction4D at h5
  have hmul := mul_le_mul_of_nonneg_left hsum hβ'
  linarith [h5, hmul, hrect']

/-! ## Section 3 (`M2.2`): Banded `ℓ¹` Non-Tree Hessian & Combes–Thomas Propagator Decay -/

/-- `β`-independent Combes–Thomas decay rate for coercivity `c₀ β`, row sum `K₀ β`, range `R`. -/
def ctRate (c₀ K₀ R : ℝ) : ℝ := Real.log (1 + c₀ / (2 * K₀)) / R

theorem ctRate_pos {c₀ K₀ R : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) (hR : 0 < R) :
    0 < ctRate c₀ K₀ R := by
  unfold ctRate
  have hq : 0 < c₀ / (2 * K₀) := by positivity
  exact div_pos (Real.log_pos (by linarith)) hR

private lemma exp_ctRate_mul {c₀ K₀ R : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) (hR : 0 < R) :
    Real.exp (ctRate c₀ K₀ R * R) = 1 + c₀ / (2 * K₀) := by
  unfold ctRate
  have hq : 0 < c₀ / (2 * K₀) := by positivity
  rw [div_mul_cancel₀ _ hR.ne']
  exact Real.exp_log (by linarith)

/-- `β`-uniform Combes–Thomas resolvent decay for linearly scaled coercive banded matrices. -/
theorem matrix_inv_exp_decay_beta_uniform
    {I : Type*} [Fintype I] [DecidableEq I]
    (distFn : I → I → ℝ)
    (hd_self : ∀ i : I, distFn i i = 0)
    (hd_symm : ∀ i j : I, distFn i j = distFn j i)
    (hd_tri : ∀ i j k : I, distFn i k ≤ distFn i j + distFn j k)
    {c₀ K₀ R : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) (hR : 0 < R)
    (H : Matrix I I ℝ) {β : ℝ} (hβ : 0 < β)
    (hcoerc : ∀ v : I → ℝ,
      (c₀ * β) * (∑ i : I, (v i) ^ 2) ≤ BalabanMultiscaleDescent4D.quadFormMat H v)
    (hrange : ∀ i j : I, R < distFn i j → H i j = 0)
    (hrow : ∀ i : I, (∑ j : I, if i = j then (0 : ℝ) else |H i j|) ≤ K₀ * β)
    (hcol : ∀ j : I, (∑ i : I, if i = j then (0 : ℝ) else |H i j|) ≤ K₀ * β) :
    IsUnit H.det ∧
      ∀ x y : I, |H⁻¹ x y| ≤ (2 / c₀) / β * Real.exp (-(ctRate c₀ K₀ R) * distFn x y) := by
  have hγ : 0 ≤ ctRate c₀ K₀ R := (ctRate_pos hc₀ hK₀ hR).le
  have hsmall : (Real.exp (ctRate c₀ K₀ R * R) - 1) * (K₀ * β) ≤ (c₀ * β) / 2 := by
    rw [exp_ctRate_mul hc₀ hK₀ hR]
    have h : (1 + c₀ / (2 * K₀) - 1) * (K₀ * β) = (c₀ * β) / 2 := by
      calc (1 + c₀ / (2 * K₀) - 1) * (K₀ * β) = (c₀ * β / 2) * (K₀ / K₀) := by ring
        _ = (c₀ * β) / 2 := by rw [div_self hK₀.ne', mul_one]
    exact h.le
  obtain ⟨hunit, hdec⟩ := matrix_inv_exp_decay_of_coercive_banded distFn hd_self hd_symm hd_tri H
    (mul_pos hc₀ hβ) hR.le hγ hcoerc hrange hrow hcol hsmall
  refine ⟨hunit, fun x y ↦ ?_⟩
  have h := hdec x y
  rw [← div_div] at h
  exact h

/-- Coarse-cell cyclic `ℓ^∞` pseudometric on `NonTreeLink4D Nc Nf × Fin d_lie`. -/
def nonTreeBlockDist {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {d_lie : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (i j : NonTreeLink4D Nc Nf × Fin d_lie) : ℝ :=
  (torusPairDist4D (coarseOfFineSite hNf i.1.1.1) (coarseOfFineSite hNf j.1.1.1) : ℝ)

lemma nonTreeBlockDist_self {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {d_lie : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (i : NonTreeLink4D Nc Nf × Fin d_lie) :
    nonTreeBlockDist hNf i i = 0 := by
  unfold nonTreeBlockDist torusPairDist4D torusTimeDist
  simp

lemma nonTreeBlockDist_symm {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {d_lie : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (i j : NonTreeLink4D Nc Nf × Fin d_lie) :
    nonTreeBlockDist hNf i j = nonTreeBlockDist hNf j i := by
  unfold nonTreeBlockDist torusPairDist4D torusTimeDist
  congr 1
  refine Finset.sup_congr rfl fun _ _ ↦ ?_
  rw [Nat.dist_comm]

lemma nonTreeBlockDist_triangle {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {d_lie : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (i j k : NonTreeLink4D Nc Nf × Fin d_lie) :
    nonTreeBlockDist hNf i k ≤ nonTreeBlockDist hNf i j + nonTreeBlockDist hNf j k := by
  unfold nonTreeBlockDist
  have hnat : torusPairDist4D (coarseOfFineSite hNf i.1.1.1) (coarseOfFineSite hNf k.1.1.1) ≤
      torusPairDist4D (coarseOfFineSite hNf i.1.1.1) (coarseOfFineSite hNf j.1.1.1) +
        torusPairDist4D (coarseOfFineSite hNf j.1.1.1) (coarseOfFineSite hNf k.1.1.1) := by
    unfold torusPairDist4D
    refine Finset.sup_le fun μ _ ↦ ?_
    have htri := torusTimeDist_triangle
      (ZMod.val_lt (coarseOfFineSite hNf i.1.1.1 μ))
      (ZMod.val_lt (coarseOfFineSite hNf j.1.1.1 μ))
      (ZMod.val_lt (coarseOfFineSite hNf k.1.1.1 μ))
    have h1 := Finset.le_sup (f := fun ρ : Fin 4 ↦
      torusTimeDist (Nc ρ) (coarseOfFineSite hNf i.1.1.1 ρ).val
        (coarseOfFineSite hNf j.1.1.1 ρ).val) (Finset.mem_univ μ)
    have h2 := Finset.le_sup (f := fun ρ : Fin 4 ↦
      torusTimeDist (Nc ρ) (coarseOfFineSite hNf j.1.1.1 ρ).val
        (coarseOfFineSite hNf k.1.1.1 ρ).val) (Finset.mem_univ μ)
    omega
  exact_mod_cast hnat

private def stdNonTreeBasis {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (w₀ : NonTreeLink4D Nc Nf) : NonTreeLink4D Nc Nf → ℝ :=
  fun w ↦ if w = w₀ then 1 else 0

/-- Flat-background `49 |Nc| × Fin d_lie` Hessian of `β_orth * (plaq + a_blk * stapled)`. -/
def nonTreeFlatHessian4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (d_lie : ℕ) (β_orth a_blk : ℝ) :
    Matrix (NonTreeLink4D Nc Nf × Fin d_lie) (NonTreeLink4D Nc Nf × Fin d_lie) ℝ :=
  Matrix.of fun i j ↦
    if i.2 = j.2 then
      β_orth * ((∑ p : Plaquette4D Nf,
          linPlaqCurl (extendTreeZero (stdNonTreeBasis i.1)) p *
            linPlaqCurl (extendTreeZero (stdNonTreeBasis j.1)) p) +
        a_blk * (∑ ℓ : Link4D Nc,
          linStapledAvg (extendTreeZero (stdNonTreeBasis i.1)) ℓ *
            linStapledAvg (extendTreeZero (stdNonTreeBasis j.1)) ℓ))
    else 0

private lemma linPlaqCurl_linear_decomp {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (u : NonTreeLink4D Nc Nf → ℝ) (p : Plaquette4D Nf) :
    linPlaqCurl (extendTreeZero u) p =
      ∑ w : NonTreeLink4D Nc Nf,
        u w * linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p := by
  have hext : ∀ e : Link4D Nf,
      extendTreeZero u e =
        ∑ w : NonTreeLink4D Nc Nf, u w * extendTreeZero (stdNonTreeBasis w) e := by
    intro e
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [Finset.sum_eq_single ⟨e, he⟩]
      · simp [extendTreeZero, he, stdNonTreeBasis]
      · intro w _ hne; simp [extendTreeZero, he, stdNonTreeBasis, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [extendTreeZero, he, ↓reduceDIte]
      symm
      exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
  unfold linPlaqCurl
  dsimp only
  rw [hext, hext, hext, hext, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma linCondStep_linear_decomp {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (u : NonTreeLink4D Nc Nf → ℝ) (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    linCondStep (extendTreeZero u) y ν b =
      ∑ w : NonTreeLink4D Nc Nf,
        u w * linCondStep (extendTreeZero (stdNonTreeBasis w)) y ν b := by
  cases b
  · simp [linCondStep]
  · simp only [linCondStep, Bool.cond_true]
    by_cases he : (y, ν) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [Finset.sum_eq_single ⟨(y, ν), he⟩]
      · simp [extendTreeZero, he, stdNonTreeBasis]
      · intro w _ hne; simp [extendTreeZero, he, stdNonTreeBasis, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [extendTreeZero, he]

private lemma linStapledAvg_linear_decomp {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (u : NonTreeLink4D Nc Nf → ℝ) (ℓ : Link4D Nc) :
    linStapledAvg (extendTreeZero u) ℓ =
      ∑ w : NonTreeLink4D Nc Nf,
        u w * linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ := by
  have hft : ∀ (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linFwdTrans (extendTreeZero u) z η σ =
        ∑ w : NonTreeLink4D Nc Nf,
          u w * linFwdTrans (extendTreeZero (stdNonTreeBasis w)) z η σ := by
    intro z η σ
    unfold linFwdTrans
    dsimp only
    rw [linCondStep_linear_decomp, linCondStep_linear_decomp,
      linCondStep_linear_decomp, linCondStep_linear_decomp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlt : ∀ (z : Site4D Nf) (μ : Fin 4),
      linLongTwoStep (extendTreeZero u) z μ =
        ∑ w : NonTreeLink4D Nc Nf,
          u w * linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) z μ := by
    intro z μ
    have h1 := linCondStep_linear_decomp (Nc := Nc) u z μ true
    have h2 := linCondStep_linear_decomp (Nc := Nc) u (shiftSite4D z μ) μ true
    simp only [linCondStep, Bool.cond_true] at h1 h2
    unfold linLongTwoStep
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpath : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      linStapledPath (extendTreeZero u) ℓ η σ =
        ∑ w : NonTreeLink4D Nc Nf,
          u w * linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ := by
    intro η σ
    unfold linStapledPath
    rw [hft, hlt, hft, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  unfold linStapledAvg
  simp only [smul_eq_mul]
  simp_rw [hpath]
  calc (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ∑ w : NonTreeLink4D Nc Nf,
          u w * linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ
      = (1 / 192 : ℝ) * ∑ w : NonTreeLink4D Nc Nf, ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4),
            u w * linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ := by
        congr 1
        calc ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), ∑ w : NonTreeLink4D Nc Nf,
              u w * linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ
            = ∑ η ∈ faceOffsets4D ℓ.2, ∑ w : NonTreeLink4D Nc Nf, ∑ σ : Equiv.Perm (Fin 4),
                u w * linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ :=
              Finset.sum_congr rfl fun η _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ w : NonTreeLink4D Nc Nf, u w * ((1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2,
          ∑ σ : Equiv.Perm (Fin 4),
            linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring

private lemma sum_sum_mul_gram {W X : Type*} [Fintype W] [Fintype X]
    (c : W → X → ℝ) (u : W → ℝ) :
    (∑ w₁ : W, ∑ w₂ : W, u w₁ * (∑ x : X, c w₁ x * c w₂ x) * u w₂) =
      ∑ x : X, (∑ w : W, u w * c w x) ^ 2 := by
  calc (∑ w₁ : W, ∑ w₂ : W, u w₁ * (∑ x : X, c w₁ x * c w₂ x) * u w₂)
      = ∑ w₁ : W, ∑ w₂ : W, ∑ x : X, (u w₁ * c w₁ x) * (u w₂ * c w₂ x) := by
        refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ w₁ : W, ∑ x : X, ∑ w₂ : W, (u w₁ * c w₁ x) * (u w₂ * c w₂ x) :=
        Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_comm
    _ = ∑ x : X, ∑ w₁ : W, ∑ w₂ : W, (u w₁ * c w₁ x) * (u w₂ * c w₂ x) := Finset.sum_comm
    _ = ∑ x : X, (∑ w : W, u w * c w x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]

private lemma sum_sum_quad_add {W : Type*} [Fintype W] (u : W → ℝ) (P S : W → W → ℝ)
    (β a : ℝ) :
    (∑ w₁ : W, ∑ w₂ : W, u w₁ * (β * (P w₁ w₂ + a * S w₁ w₂)) * u w₂) =
      β * ((∑ w₁ : W, ∑ w₂ : W, u w₁ * P w₁ w₂ * u w₂) +
        a * ∑ w₁ : W, ∑ w₂ : W, u w₁ * S w₁ w₂ * u w₂) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
  ring

private lemma sum_prod_blockDiag {W A : Type*} [Fintype W] [Fintype A] [DecidableEq A]
    (Q : W → W → ℝ) (v : W × A → ℝ) :
    (∑ i : W × A, ∑ j : W × A, v i * (if i.2 = j.2 then Q i.1 j.1 else 0) * v j) =
      ∑ α : A, ∑ w₁ : W, ∑ w₂ : W, v (w₁, α) * Q w₁ w₂ * v (w₂, α) := by
  have hrow : ∀ i : W × A,
      (∑ j : W × A, v i * (if i.2 = j.2 then Q i.1 j.1 else 0) * v j) =
        ∑ w₂ : W, v i * Q i.1 w₂ * v (w₂, i.2) := fun i ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    rw [Finset.sum_eq_single i.2]
    · simp
    · intro α₂ _ hne
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hrow]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Uniform quadratic coercivity of `nonTreeFlatHessian4D` across all `Nc, Nf, d_lie`. -/
theorem nonTreeFlatHessian4D_coercive
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ)
    {β_orth a_blk : ℝ} (hβ : 0 ≤ β_orth) (ha : 0 < a_blk)
    (v : NonTreeLink4D Nc Nf × Fin d_lie → ℝ) :
    (nonTreeCoercivityConst a_blk * β_orth) *
        (∑ i : NonTreeLink4D Nc Nf × Fin d_lie, (v i) ^ 2) ≤
      BalabanMultiscaleDescent4D.quadFormMat (nonTreeFlatHessian4D d_lie β_orth a_blk) v := by
  have hq : BalabanMultiscaleDescent4D.quadFormMat (nonTreeFlatHessian4D d_lie β_orth a_blk) v =
      ∑ α : Fin d_lie, β_orth *
        ((∑ p : Plaquette4D Nf,
            (linPlaqCurl (extendTreeZero (fun w ↦ v (w, α))) p) ^ 2) +
          a_blk * (∑ ℓ : Link4D Nc,
            (linStapledAvg (extendTreeZero (fun w ↦ v (w, α))) ℓ) ^ 2)) := by
    unfold BalabanMultiscaleDescent4D.quadFormMat
    refine (sum_prod_blockDiag
      (fun w₁ w₂ : NonTreeLink4D Nc Nf ↦ β_orth * ((∑ p : Plaquette4D Nf,
          linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p *
            linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p) +
        a_blk * (∑ ℓ : Link4D Nc,
          linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ *
            linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ))) v).trans ?_
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hP := sum_sum_mul_gram
      (fun w p ↦ linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p) (fun w ↦ v (w, α))
    have hS := sum_sum_mul_gram
      (fun (w : NonTreeLink4D Nc Nf) (ℓ : Link4D Nc) ↦
        linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ) (fun w ↦ v (w, α))
    simp only [← linPlaqCurl_linear_decomp, ← linStapledAvg_linear_decomp] at hP hS
    rw [← hP, ← hS]
    exact sum_sum_quad_add (fun w ↦ v (w, α)) _ _ β_orth a_blk
  rw [hq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have hc := nonTree_plaq_stapled_quadratic_coercive hNf ha (fun w ↦ v (w, α))
  simp only [Real.norm_eq_abs, sq_abs] at hc
  have hm := mul_le_mul_of_nonneg_left hc hβ
  linarith

private lemma zmod_val_add_one_cases {n : ℕ} [NeZero n] (z : ZMod n) :
    (z + 1).val = z.val + 1 ∨ (z.val + 1 = n ∧ (z + 1).val = 0) := by
  have hn : 0 < n := NeZero.pos n
  have hz : z.val < n := ZMod.val_lt z
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hgt1
  · right
    have hz1 : (z + 1).val < n := ZMod.val_lt (z + 1)
    omega
  · have hval1 : (1 : ZMod n).val = 1 := by
      rw [← Nat.cast_one]
      exact ZMod.val_natCast_of_lt hgt1
    have hadd := ZMod.val_add z 1
    rw [hval1] at hadd
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hz) with hlt | heq
    · left
      rw [hadd, Nat.mod_eq_of_lt hlt]
    · right
      have heq' : z.val + 1 = n := heq
      refine ⟨heq', ?_⟩
      rw [hadd, heq', Nat.mod_self]

private lemma torusTimeDist_eq_or_add_one_le_one {n : ℕ} [NeZero n] (z a b : ZMod n)
    (ha : a = z ∨ a = z + 1) (hb : b = z ∨ b = z + 1) :
    torusTimeDist n a.val b.val ≤ 1 := by
  have hz : z.val < n := ZMod.val_lt z
  have hcases := zmod_val_add_one_cases z
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · unfold torusTimeDist Nat.dist; omega
  · unfold torusTimeDist Nat.dist; omega
  · unfold torusTimeDist Nat.dist; omega
  · unfold torusTimeDist Nat.dist; omega

private lemma shiftSite4D_coord_eq_or_add_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x : Site4D N) (μ ρ : Fin 4) :
    shiftSite4D x μ ρ = x ρ ∨ shiftSite4D x μ ρ = x ρ + 1 := by
  by_cases h : ρ = μ
  · subst h
    right
    simp [shiftSite4D]
  · left
    simp [shiftSite4D, h]

private lemma coarseOfFineSite_val_eq_div2 {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) (μ : Fin 4) :
    (coarseOfFineSite hNf y μ).val = (y μ).val / 2 := by
  have hy : (y μ).val < Nf μ := ZMod.val_lt (y μ)
  have hdiv : (y μ).val / 2 < Nc μ := by have := hNf μ; omega
  change ((((y μ).val / 2 : ℕ) : ZMod (Nc μ))).val = (y μ).val / 2
  exact ZMod.val_natCast_of_lt hdiv

private lemma two_mul_torusTimeDist_div2_le' {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) :
    2 * torusTimeDist n (a / 2) (b / 2) ≤ torusTimeDist (2 * n) a b + 1 := by
  unfold torusTimeDist Nat.dist
  omega

private lemma extendTreeZero_stdNonTreeBasis_ne_zero {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {w : NonTreeLink4D Nc Nf} {e : Link4D Nf}
    (hne : extendTreeZero (stdNonTreeBasis w) e ≠ 0) :
    e = w.1 := by
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · by_cases hsub : (⟨e, he⟩ : NonTreeLink4D Nc Nf) = w
    · exact congrArg Subtype.val hsub
    · exfalso
      simp [extendTreeZero, he, stdNonTreeBasis, hsub] at hne
  · exfalso
    simp [extendTreeZero, he] at hne

private lemma linPlaqCurl_basis_ne_zero_site_cases {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {w : NonTreeLink4D Nc Nf} {p : Plaquette4D Nf}
    (hne : linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p ≠ 0) (ρ : Fin 4) :
    w.1.1 ρ = p.1 ρ ∨ w.1.1 ρ = p.1 ρ + 1 := by
  unfold linPlaqCurl at hne
  dsimp only at hne
  set A := extendTreeZero (stdNonTreeBasis w)
  by_cases h1 : A (p.1, p.2.1.1) = 0
  · by_cases h2 : A (shiftSite4D p.1 p.2.1.1, p.2.1.2) = 0
    · by_cases h3 : A (shiftSite4D p.1 p.2.1.2, p.2.1.1) = 0
      · by_cases h4 : A (p.1, p.2.1.2) = 0
        · rw [h1, h2, h3, h4] at hne
          norm_num at hne
        · have hw := congrArg Prod.fst (extendTreeZero_stdNonTreeBasis_ne_zero h4)
          left; exact (congrArg (fun z : Site4D Nf ↦ z ρ) hw).symm
      · have hw := congrArg Prod.fst (extendTreeZero_stdNonTreeBasis_ne_zero h3)
        rw [← hw]
        exact shiftSite4D_coord_eq_or_add_one p.1 p.2.1.2 ρ
    · have hw := congrArg Prod.fst (extendTreeZero_stdNonTreeBasis_ne_zero h2)
      rw [← hw]
      exact shiftSite4D_coord_eq_or_add_one p.1 p.2.1.1 ρ
  · have hw := extendTreeZero_stdNonTreeBasis_ne_zero h1
    left; exact (congrArg (fun z : Site4D Nf ↦ z ρ) (congrArg Prod.fst hw)).symm

private lemma coarseOfFineSite_blockSite4D' {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) :
    coarseOfFineSite hNf (blockSite4D (Nf := Nf) x η) = x := by
  unfold coarseOfFineSite
  change ((blockSiteEquiv hNf).symm (blockSiteEquiv hNf (x, η))).1 = x
  rw [Equiv.symm_apply_apply]

private lemma shiftSite4D_blockSite4D_false {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) x (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, boolStep, h]

private lemma condStepSite_blockSite4D_false {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool) (hξ : ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) x ξ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ξ ν b) := by
  cases b
  · have hup : Function.update ξ ν false = ξ := by
      rw [← hξ, Function.update_eq_self]
    simp [condStepSite, hup]
  · simp [condStepSite, shiftSite4D_blockSite4D_false x hξ]

private lemma linFwdTrans_basis_coarse_eq {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {w : NonTreeLink4D Nc Nf} (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (hne : linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D x) η σ ≠ 0) :
    coarseOfFineSite hNf w.1.1 = x := by
  set ξ₀ : Fin 4 → Bool := fun _ ↦ false
  set ξ₁ : Fin 4 → Bool := Function.update ξ₀ (σ 0) (η (σ 0))
  set ξ₂ : Fin 4 → Bool := Function.update ξ₁ (σ 1) (η (σ 1))
  set ξ₃ : Fin 4 → Bool := Function.update ξ₂ (σ 2) (η (σ 2))
  have hy0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x ξ₀ :=
    (blockSite4D_zeroParity x).symm
  have h10 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  have h21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  have h20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have hξ₁ : ξ₁ (σ 1) = false := by simp [ξ₁, ξ₀, h10]
  have hξ₂ : ξ₂ (σ 2) = false := by simp [ξ₂, ξ₁, ξ₀, h21, h20]
  have hy1 : condStepSite (blockSite4D (Nf := Nf) x ξ₀) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) x ξ₁ :=
    condStepSite_blockSite4D_false x (η (σ 0)) rfl
  have hy2 : condStepSite (blockSite4D (Nf := Nf) x ξ₁) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) x ξ₂ :=
    condStepSite_blockSite4D_false x (η (σ 1)) hξ₁
  have hy3 : condStepSite (blockSite4D (Nf := Nf) x ξ₂) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) x ξ₃ :=
    condStepSite_blockSite4D_false x (η (σ 2)) hξ₂
  unfold linFwdTrans at hne
  dsimp only at hne
  rw [hy0, hy1, hy2, hy3] at hne
  have hstep : ∀ {ξ : Fin 4 → Bool} {ν : Fin 4} {b : Bool},
      linCondStep (extendTreeZero (stdNonTreeBasis w))
        (blockSite4D (Nf := Nf) x ξ) ν b ≠ 0 →
      coarseOfFineSite hNf w.1.1 = x := by
    intro ξ ν b hb
    cases b
    · simp [linCondStep] at hb
    · simp only [linCondStep, Bool.cond_true] at hb
      have hw := congrArg Prod.fst (extendTreeZero_stdNonTreeBasis_ne_zero hb)
      rw [← hw, coarseOfFineSite_blockSite4D' hNf x ξ]
  by_cases hc0 : linCondStep (extendTreeZero (stdNonTreeBasis w))
      (blockSite4D x ξ₀) (σ 0) (η (σ 0)) = 0
  · by_cases hc1 : linCondStep (extendTreeZero (stdNonTreeBasis w))
        (blockSite4D x ξ₁) (σ 1) (η (σ 1)) = 0
    · by_cases hc2 : linCondStep (extendTreeZero (stdNonTreeBasis w))
          (blockSite4D x ξ₂) (σ 2) (η (σ 2)) = 0
      · by_cases hc3 : linCondStep (extendTreeZero (stdNonTreeBasis w))
            (blockSite4D x ξ₃) (σ 3) (η (σ 3)) = 0
        · rw [hc0, hc1, hc2, hc3] at hne
          norm_num at hne
        · exact hstep hc3
      · exact hstep hc2
    · exact hstep hc1
  · exact hstep hc0

private lemma linStapledAvg_basis_ne_zero_coarse_cases {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {w : NonTreeLink4D Nc Nf} {ℓ : Link4D Nc}
    (hne : linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ ≠ 0) :
    coarseOfFineSite hNf w.1.1 = ℓ.1 ∨
      coarseOfFineSite hNf w.1.1 = shiftSite4D ℓ.1 ℓ.2 := by
  unfold linStapledAvg at hne
  simp only [smul_eq_mul, mul_ne_zero_iff] at hne
  obtain ⟨η, hη_mem, hσ_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.2
  obtain ⟨σ, _, hpath⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ_sum
  have hη_false : η ℓ.2 = false := (Finset.mem_filter.mp hη_mem).2
  unfold linStapledPath at hpath
  by_cases hf1 : linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D ℓ.1) η σ = 0
  · by_cases hl : linLongTwoStep (extendTreeZero (stdNonTreeBasis w))
        (blockSite4D ℓ.1 η) ℓ.2 = 0
    · by_cases hf2 : linFwdTrans (extendTreeZero (stdNonTreeBasis w))
          (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ = 0
      · rw [hf1, hl, hf2] at hpath
        norm_num at hpath
      · exact Or.inr (linFwdTrans_basis_coarse_eq hNf (shiftSite4D ℓ.1 ℓ.2) η σ hf2)
    · left
      unfold linLongTwoStep at hl
      rw [shiftSite4D_blockSite4D_false ℓ.1 hη_false] at hl
      by_cases hl1 : extendTreeZero (stdNonTreeBasis w) (blockSite4D ℓ.1 η, ℓ.2) = 0
      · rw [hl1, zero_add] at hl
        have hw := congrArg Prod.fst (extendTreeZero_stdNonTreeBasis_ne_zero hl)
        rw [← hw, coarseOfFineSite_blockSite4D' hNf]
      · have hw := congrArg Prod.fst (extendTreeZero_stdNonTreeBasis_ne_zero hl1)
        rw [← hw, coarseOfFineSite_blockSite4D' hNf]
  · exact Or.inl (linFwdTrans_basis_coarse_eq hNf ℓ.1 η σ hf1)

/-- Unconditional coarse-block locality: `nonTreeFlatHessian4D` vanishes whenever
    `1 < nonTreeBlockDist`. -/
theorem nonTreeFlatHessian4D_eq_zero_of_one_lt_dist
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ) (β_orth a_blk : ℝ)
    {i j : NonTreeLink4D Nc Nf × Fin d_lie}
    (hdist : 1 < nonTreeBlockDist hNf i j) :
    nonTreeFlatHessian4D d_lie β_orth a_blk i j = 0 := by
  have hdist_nat : 1 < torusPairDist4D (coarseOfFineSite hNf i.1.1.1)
      (coarseOfFineSite hNf j.1.1.1) := by
    unfold nonTreeBlockDist at hdist
    exact_mod_cast hdist
  unfold nonTreeFlatHessian4D
  simp only [Matrix.of_apply]
  split_ifs with hlie
  · have hp_zero : ∑ p : Plaquette4D Nf,
        linPlaqCurl (extendTreeZero (stdNonTreeBasis i.1)) p *
          linPlaqCurl (extendTreeZero (stdNonTreeBasis j.1)) p = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_contra hmul
      obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp hmul
      have hle1 : torusPairDist4D (coarseOfFineSite hNf i.1.1.1)
          (coarseOfFineSite hNf j.1.1.1) ≤ 1 := by
        unfold torusPairDist4D
        refine Finset.sup_le fun ρ _ ↦ ?_
        have hci := linPlaqCurl_basis_ne_zero_site_cases hi ρ
        have hcj := linPlaqCurl_basis_ne_zero_site_cases hj ρ
        have hdf := torusTimeDist_eq_or_add_one_le_one (p.1 ρ) (i.1.1.1 ρ) (j.1.1.1 ρ) hci hcj
        rw [coarseOfFineSite_val_eq_div2 hNf i.1.1.1 ρ,
          coarseOfFineSite_val_eq_div2 hNf j.1.1.1 ρ]
        have ha : (i.1.1.1 ρ).val < 2 * Nc ρ := by rw [← hNf ρ]; exact ZMod.val_lt _
        have hb : (j.1.1.1 ρ).val < 2 * Nc ρ := by rw [← hNf ρ]; exact ZMod.val_lt _
        have h2 := two_mul_torusTimeDist_div2_le' ha hb
        rw [← hNf ρ] at h2
        omega
      omega
    have hs_zero : ∑ ℓ : Link4D Nc,
        linStapledAvg (extendTreeZero (stdNonTreeBasis i.1)) ℓ *
          linStapledAvg (extendTreeZero (stdNonTreeBasis j.1)) ℓ = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      by_contra hmul
      obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp hmul
      have hci := linStapledAvg_basis_ne_zero_coarse_cases hNf hi
      have hcj := linStapledAvg_basis_ne_zero_coarse_cases hNf hj
      have hle1 : torusPairDist4D (coarseOfFineSite hNf i.1.1.1)
          (coarseOfFineSite hNf j.1.1.1) ≤ 1 := by
        unfold torusPairDist4D
        refine Finset.sup_le fun ρ _ ↦ ?_
        have hiρ : coarseOfFineSite hNf i.1.1.1 ρ = ℓ.1 ρ ∨
            coarseOfFineSite hNf i.1.1.1 ρ = ℓ.1 ρ + 1 := by
          rcases hci with h0 | h1
          · left; exact congrArg (fun z : Site4D Nc ↦ z ρ) h0
          · rw [h1]; exact shiftSite4D_coord_eq_or_add_one ℓ.1 ℓ.2 ρ
        have hjρ : coarseOfFineSite hNf j.1.1.1 ρ = ℓ.1 ρ ∨
            coarseOfFineSite hNf j.1.1.1 ρ = ℓ.1 ρ + 1 := by
          rcases hcj with h0 | h1
          · left; exact congrArg (fun z : Site4D Nc ↦ z ρ) h0
          · rw [h1]; exact shiftSite4D_coord_eq_or_add_one ℓ.1 ℓ.2 ρ
        exact torusTimeDist_eq_or_add_one_le_one (ℓ.1 ρ) _ _ hiρ hjρ
      omega
    rw [hp_zero, hs_zero]
    ring
  · rfl

private lemma sum_basis_abs_at_link_le_one {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf) :
    (∑ w : NonTreeLink4D Nc Nf, |extendTreeZero (stdNonTreeBasis w) e|) ≤ 1 := by
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp [extendTreeZero, he, stdNonTreeBasis]
    · intro w _ hne; simp [extendTreeZero, he, stdNonTreeBasis, hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [extendTreeZero, he]

private lemma sum_inj_basis_abs_le_one {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {ι : Type*} [Fintype ι] (w : NonTreeLink4D Nc Nf) (f : ι → Link4D Nf)
    (hf : Function.Injective f) :
    (∑ x : ι, |extendTreeZero (stdNonTreeBasis w) (f x)|) ≤ 1 := by
  by_cases hex : ∃ x₀ : ι, f x₀ = w.1
  · obtain ⟨x₀, hx₀⟩ := hex
    rw [Finset.sum_eq_single x₀]
    · by_cases he : (f x₀) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have hsub_eq : (⟨f x₀, he⟩ : NonTreeLink4D Nc Nf) = w := Subtype.ext hx₀
        simp [extendTreeZero, he, stdNonTreeBasis, hsub_eq]
      · simp [extendTreeZero, he]
    · intro x _ hne
      have hfx : f x ≠ w.1 := fun h ↦ hne (hf (h.trans hx₀.symm))
      by_cases he : (f x) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have hsub : (⟨f x, he⟩ : NonTreeLink4D Nc Nf) ≠ w :=
          fun h ↦ hfx (congrArg Subtype.val h)
        simp [extendTreeZero, he, stdNonTreeBasis, hsub]
      · simp [extendTreeZero, he]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)) zero_le_one
    have hfx : f x ≠ w.1 := fun h ↦ hex ⟨x, h⟩
    by_cases he : (f x) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hsub : (⟨f x, he⟩ : NonTreeLink4D Nc Nf) ≠ w :=
        fun h ↦ hfx (congrArg Subtype.val h)
      simp [extendTreeZero, he, stdNonTreeBasis, hsub]
    · simp [extendTreeZero, he]

private lemma shiftSite4D_injective {N : Fin 4 → ℕ} (μ : Fin 4) :
    Function.Injective (fun x : Site4D N ↦ shiftSite4D x μ) := by
  intro x₁ x₂ h
  dsimp only at h
  have hsingle : ∀ x : Site4D N, shiftSite4D x μ = x + Pi.single μ 1 := fun x ↦ by
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; simp [shiftSite4D]
    · unfold shiftSite4D
      rw [Function.update_of_ne hρ, Pi.add_apply, Pi.single_eq_of_ne hρ, add_zero]
  rw [hsingle, hsingle] at h
  exact add_right_cancel h

private lemma dblSite4D_injective {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Function.Injective (dblSite4D (Nc := Nc) (Nf := Nf)) := by
  have hleft : ∀ x : Site4D Nc, coarseOfFineSite hNf (dblSite4D (Nf := Nf) x) = x := fun x ↦ by
    rw [← blockSite4D_zeroParity]
    exact coarseOfFineSite_blockSite4D' hNf x (fun _ ↦ false)
  intro x₁ x₂ h
  rw [← hleft x₁, ← hleft x₂, h]

private lemma card_orientedPlanes4D' :
    Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide

private lemma card_perm4_eq_24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide

private lemma sum_w_abs_linPlaqCurl_le_four {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf) :
    (∑ w : NonTreeLink4D Nc Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p|) ≤ 4 := by
  have htri : ∀ w : NonTreeLink4D Nc Nf,
      |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p| ≤
        |extendTreeZero (stdNonTreeBasis w) (p.1, p.2.1.1)| +
          |extendTreeZero (stdNonTreeBasis w) (shiftSite4D p.1 p.2.1.1, p.2.1.2)| +
          |extendTreeZero (stdNonTreeBasis w) (shiftSite4D p.1 p.2.1.2, p.2.1.1)| +
          |extendTreeZero (stdNonTreeBasis w) (p.1, p.2.1.2)| := fun w ↦ by
    unfold linPlaqCurl
    dsimp only
    set a := extendTreeZero (stdNonTreeBasis w) (p.1, p.2.1.1)
    set b := extendTreeZero (stdNonTreeBasis w) (shiftSite4D p.1 p.2.1.1, p.2.1.2)
    set c := extendTreeZero (stdNonTreeBasis w) (shiftSite4D p.1 p.2.1.2, p.2.1.1)
    set d := extendTreeZero (stdNonTreeBasis w) (p.1, p.2.1.2)
    linarith [abs_sub (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
  calc (∑ w : NonTreeLink4D Nc Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p|)
      ≤ (∑ w, |extendTreeZero (stdNonTreeBasis w) (p.1, p.2.1.1)|) +
          (∑ w, |extendTreeZero (stdNonTreeBasis w) (shiftSite4D p.1 p.2.1.1, p.2.1.2)|) +
          (∑ w, |extendTreeZero (stdNonTreeBasis w) (shiftSite4D p.1 p.2.1.2, p.2.1.1)|) +
          (∑ w, |extendTreeZero (stdNonTreeBasis w) (p.1, p.2.1.2)|) := by
        simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun w _ ↦ htri w
    _ ≤ (1 : ℝ) + 1 + 1 + 1 :=
        add_le_add
          (add_le_add
            (add_le_add (sum_basis_abs_at_link_le_one _) (sum_basis_abs_at_link_le_one _))
            (sum_basis_abs_at_link_le_one _))
          (sum_basis_abs_at_link_le_one _)
    _ = 4 := by norm_num

private lemma sum_plaq_abs_linPlaqCurl_le_24 {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (w : NonTreeLink4D Nc Nf) :
    (∑ p : Plaquette4D Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) p|) ≤ 24 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hplane : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (∑ x : Site4D Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) (x, pq)|) ≤ 4 := by
    intro pq
    have htri : ∀ x : Site4D Nf,
        |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) (x, pq)| ≤
          |extendTreeZero (stdNonTreeBasis w) (x, pq.1.1)| +
            |extendTreeZero (stdNonTreeBasis w) (shiftSite4D x pq.1.1, pq.1.2)| +
            |extendTreeZero (stdNonTreeBasis w) (shiftSite4D x pq.1.2, pq.1.1)| +
            |extendTreeZero (stdNonTreeBasis w) (x, pq.1.2)| := fun x ↦ by
      unfold linPlaqCurl
      dsimp only
      set a := extendTreeZero (stdNonTreeBasis w) (x, pq.1.1)
      set b := extendTreeZero (stdNonTreeBasis w) (shiftSite4D x pq.1.1, pq.1.2)
      set c := extendTreeZero (stdNonTreeBasis w) (shiftSite4D x pq.1.2, pq.1.1)
      set d := extendTreeZero (stdNonTreeBasis w) (x, pq.1.2)
      linarith [abs_sub (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
    calc (∑ x : Site4D Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) (x, pq)|)
        ≤ (∑ x : Site4D Nf, |extendTreeZero (stdNonTreeBasis w) (x, pq.1.1)|) +
            (∑ x : Site4D Nf,
              |extendTreeZero (stdNonTreeBasis w) (shiftSite4D x pq.1.1, pq.1.2)|) +
            (∑ x : Site4D Nf,
              |extendTreeZero (stdNonTreeBasis w) (shiftSite4D x pq.1.2, pq.1.1)|) +
            (∑ x : Site4D Nf, |extendTreeZero (stdNonTreeBasis w) (x, pq.1.2)|) := by
          simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun x _ ↦ htri x
      _ ≤ (1 : ℝ) + 1 + 1 + 1 :=
          add_le_add
            (add_le_add
              (add_le_add
                (sum_inj_basis_abs_le_one w (fun x ↦ (x, pq.1.1))
                  fun _ _ h ↦ (Prod.mk.inj h).1)
                (sum_inj_basis_abs_le_one w (fun x ↦ (shiftSite4D x pq.1.1, pq.1.2))
                  fun _ _ h ↦ shiftSite4D_injective pq.1.1 (Prod.mk.inj h).1))
              (sum_inj_basis_abs_le_one w (fun x ↦ (shiftSite4D x pq.1.2, pq.1.1))
                fun _ _ h ↦ shiftSite4D_injective pq.1.2 (Prod.mk.inj h).1))
            (sum_inj_basis_abs_le_one w (fun x ↦ (x, pq.1.2))
              fun _ _ h ↦ (Prod.mk.inj h).1)
      _ = 4 := by norm_num
  calc (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ∑ x : Site4D Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w)) (x, pq)|)
      ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, (4 : ℝ) :=
        Finset.sum_le_sum fun pq _ ↦ hplane pq
    _ = 24 := by
        rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D', nsmul_eq_mul]
        norm_num

private lemma condStepSite_add_left {Nf : Fin 4 → ℕ}
    (z c : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite (z + c) ν b = z + condStepSite c ν b := by
  cases b
  · simp [condStepSite]
  · funext ρ
    by_cases h : ρ = ν
    · subst h; simp [condStepSite, shiftSite4D, add_assoc]
    · simp [condStepSite, shiftSite4D, h]

private lemma abs_linCondStep_le {Nf : Fin 4 → ℕ} (A : Link4D Nf → ℝ)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    |linCondStep A y ν b| ≤ |A (y, ν)| := by
  cases b <;> simp [linCondStep]

private lemma sum_w_abs_linStapledAvg_le_ten {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (ℓ : Link4D Nc) :
    (∑ w : NonTreeLink4D Nc Nf,
      |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ|) ≤ 10 := by
  have hpath : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      (∑ w : NonTreeLink4D Nc Nf,
        |linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ|) ≤ 10 := by
    intro η σ
    have hfwd : ∀ z : Site4D Nf,
        (∑ w : NonTreeLink4D Nc Nf,
          |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) z η σ|) ≤ 4 := fun z ↦ by
      set y0 := z
      set y1 := condStepSite y0 (σ 0) (η (σ 0))
      set y2 := condStepSite y1 (σ 1) (η (σ 1))
      set y3 := condStepSite y2 (σ 2) (η (σ 2))
      have htri : ∀ w : NonTreeLink4D Nc Nf,
          |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) z η σ| ≤
            |extendTreeZero (stdNonTreeBasis w) (y0, σ 0)| +
              |extendTreeZero (stdNonTreeBasis w) (y1, σ 1)| +
              |extendTreeZero (stdNonTreeBasis w) (y2, σ 2)| +
              |extendTreeZero (stdNonTreeBasis w) (y3, σ 3)| := fun w ↦ by
        unfold linFwdTrans; dsimp only
        set A := extendTreeZero (stdNonTreeBasis w)
        linarith [abs_linCondStep_le A y0 (σ 0) (η (σ 0)),
          abs_linCondStep_le A y1 (σ 1) (η (σ 1)),
          abs_linCondStep_le A y2 (σ 2) (η (σ 2)),
          abs_linCondStep_le A y3 (σ 3) (η (σ 3)),
          abs_add_le (linCondStep A y0 (σ 0) (η (σ 0)) + linCondStep A y1 (σ 1) (η (σ 1)) +
            linCondStep A y2 (σ 2) (η (σ 2))) (linCondStep A y3 (σ 3) (η (σ 3))),
          abs_add_le (linCondStep A y0 (σ 0) (η (σ 0)) + linCondStep A y1 (σ 1) (η (σ 1)))
            (linCondStep A y2 (σ 2) (η (σ 2))),
          abs_add_le (linCondStep A y0 (σ 0) (η (σ 0))) (linCondStep A y1 (σ 1) (η (σ 1)))]
      calc (∑ w, |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) z η σ|)
          ≤ (∑ w, |extendTreeZero (stdNonTreeBasis w) (y0, σ 0)|) +
              (∑ w, |extendTreeZero (stdNonTreeBasis w) (y1, σ 1)|) +
              (∑ w, |extendTreeZero (stdNonTreeBasis w) (y2, σ 2)|) +
              (∑ w, |extendTreeZero (stdNonTreeBasis w) (y3, σ 3)|) := by
            simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun w _ ↦ htri w
        _ ≤ (1 : ℝ) + 1 + 1 + 1 :=
            add_le_add
              (add_le_add
                (add_le_add (sum_basis_abs_at_link_le_one _) (sum_basis_abs_at_link_le_one _))
                (sum_basis_abs_at_link_le_one _))
              (sum_basis_abs_at_link_le_one _)
        _ = 4 := by norm_num
    have hlong : (∑ w : NonTreeLink4D Nc Nf,
        |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D ℓ.1 η) ℓ.2|) ≤ 2 := by
      calc (∑ w, |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D ℓ.1 η) ℓ.2|)
          ≤ (∑ w, |extendTreeZero (stdNonTreeBasis w) (blockSite4D ℓ.1 η, ℓ.2)|) +
              (∑ w, |extendTreeZero (stdNonTreeBasis w)
                (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
        _ ≤ (1 : ℝ) + 1 :=
            add_le_add (sum_basis_abs_at_link_le_one _) (sum_basis_abs_at_link_le_one _)
        _ = 2 := by norm_num
    have htri_p : ∀ w : NonTreeLink4D Nc Nf,
        |linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ| ≤
          |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D ℓ.1) η σ| +
            |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D ℓ.1 η) ℓ.2| +
            |linFwdTrans (extendTreeZero (stdNonTreeBasis w))
              (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ| := fun w ↦ by
      unfold linStapledPath
      linarith [abs_sub
        (linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D ℓ.1) η σ +
          linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D ℓ.1 η) ℓ.2)
        (linFwdTrans (extendTreeZero (stdNonTreeBasis w))
          (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ),
        abs_add_le
          (linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D ℓ.1) η σ)
          (linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D ℓ.1 η) ℓ.2)]
    calc (∑ w, |linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ|)
        ≤ (∑ w, |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D ℓ.1) η σ|) +
            (∑ w, |linLongTwoStep (extendTreeZero (stdNonTreeBasis w))
              (blockSite4D ℓ.1 η) ℓ.2|) +
            (∑ w, |linFwdTrans (extendTreeZero (stdNonTreeBasis w))
              (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ|) := by
          simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun w _ ↦ htri_p w
      _ ≤ (4 : ℝ) + 2 + 4 := add_le_add (add_le_add (hfwd _) hlong) (hfwd _)
      _ = 10 := by norm_num
  have havg_tri : ∀ w : NonTreeLink4D Nc Nf,
      |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ| ≤
        (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          |linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ| := fun w ↦ by
    unfold linStapledAvg
    rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
  calc (∑ w, |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ|)
      ≤ ∑ w, (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          |linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ| :=
        Finset.sum_le_sum fun w _ ↦ havg_tri w
    _ = (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ∑ w, |linStapledPath (extendTreeZero (stdNonTreeBasis w)) ℓ η σ| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ hpath η σ) (by norm_num)
    _ = 10 := by
        simp only [Finset.sum_const, Finset.card_univ, card_perm4_eq_24,
          card_faceOffsets4D ℓ.2, nsmul_eq_mul]
        norm_num

private lemma sum_fwd_inj_abs_le_four {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (w : NonTreeLink4D Nc Nf) (g : Site4D Nc → Site4D Nf) (hg : Function.Injective g)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (∑ x : Site4D Nc,
      |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (g x) η σ|) ≤ 4 := by
  set c0 : Site4D Nf := 0
  set c1 : Site4D Nf := condStepSite c0 (σ 0) (η (σ 0))
  set c2 : Site4D Nf := condStepSite c1 (σ 1) (η (σ 1))
  set c3 : Site4D Nf := condStepSite c2 (σ 2) (η (σ 2))
  have hy : ∀ x : Site4D Nc,
      condStepSite (g x) (σ 0) (η (σ 0)) = g x + c1 ∧
      condStepSite (condStepSite (g x) (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) = g x + c2 ∧
      condStepSite (condStepSite (condStepSite (g x) (σ 0) (η (σ 0)))
        (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) = g x + c3 := fun x ↦ by
    have h0 : g x = g x + c0 := (add_zero _).symm
    have s1 : condStepSite (g x) (σ 0) (η (σ 0)) = g x + c1 := by
      conv_lhs => rw [h0]
      exact condStepSite_add_left (g x) c0 (σ 0) (η (σ 0))
    have s2 : condStepSite (g x + c1) (σ 1) (η (σ 1)) = g x + c2 :=
      condStepSite_add_left (g x) c1 (σ 1) (η (σ 1))
    have s3 : condStepSite (g x + c2) (σ 2) (η (σ 2)) = g x + c3 :=
      condStepSite_add_left (g x) c2 (σ 2) (η (σ 2))
    exact ⟨s1, s1 ▸ s2, (s1 ▸ s2) ▸ s3⟩
  have htri : ∀ x : Site4D Nc,
      |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (g x) η σ| ≤
        |extendTreeZero (stdNonTreeBasis w) (g x, σ 0)| +
          |extendTreeZero (stdNonTreeBasis w) (g x + c1, σ 1)| +
          |extendTreeZero (stdNonTreeBasis w) (g x + c2, σ 2)| +
          |extendTreeZero (stdNonTreeBasis w) (g x + c3, σ 3)| := fun x ↦ by
    obtain ⟨s1, s2, s3⟩ := hy x
    unfold linFwdTrans; dsimp only; rw [s3, s2, s1]
    set A := extendTreeZero (stdNonTreeBasis w)
    linarith [abs_linCondStep_le A (g x) (σ 0) (η (σ 0)),
      abs_linCondStep_le A (g x + c1) (σ 1) (η (σ 1)),
      abs_linCondStep_le A (g x + c2) (σ 2) (η (σ 2)),
      abs_linCondStep_le A (g x + c3) (σ 3) (η (σ 3)),
      abs_add_le (linCondStep A (g x) (σ 0) (η (σ 0)) +
        linCondStep A (g x + c1) (σ 1) (η (σ 1)) +
        linCondStep A (g x + c2) (σ 2) (η (σ 2)))
        (linCondStep A (g x + c3) (σ 3) (η (σ 3))),
      abs_add_le (linCondStep A (g x) (σ 0) (η (σ 0)) +
        linCondStep A (g x + c1) (σ 1) (η (σ 1)))
        (linCondStep A (g x + c2) (σ 2) (η (σ 2))),
      abs_add_le (linCondStep A (g x) (σ 0) (η (σ 0)))
        (linCondStep A (g x + c1) (σ 1) (η (σ 1)))]
  calc (∑ x, |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (g x) η σ|)
      ≤ (∑ x, |extendTreeZero (stdNonTreeBasis w) (g x, σ 0)|) +
          (∑ x, |extendTreeZero (stdNonTreeBasis w) (g x + c1, σ 1)|) +
          (∑ x, |extendTreeZero (stdNonTreeBasis w) (g x + c2, σ 2)|) +
          (∑ x, |extendTreeZero (stdNonTreeBasis w) (g x + c3, σ 3)|) := by
        simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun x _ ↦ htri x
    _ ≤ (1 : ℝ) + 1 + 1 + 1 :=
        add_le_add
          (add_le_add
            (add_le_add
              (sum_inj_basis_abs_le_one w (fun x ↦ (g x, σ 0))
                fun _ _ h ↦ hg (Prod.mk.inj h).1)
              (sum_inj_basis_abs_le_one w (fun x ↦ (g x + c1, σ 1))
                fun _ _ h ↦ hg (add_right_cancel (Prod.mk.inj h).1)))
            (sum_inj_basis_abs_le_one w (fun x ↦ (g x + c2, σ 2))
              fun _ _ h ↦ hg (add_right_cancel (Prod.mk.inj h).1)))
          (sum_inj_basis_abs_le_one w (fun x ↦ (g x + c3, σ 3))
            fun _ _ h ↦ hg (add_right_cancel (Prod.mk.inj h).1))
    _ = 4 := by norm_num

private lemma sum_coarse_abs_linStapledAvg_le_40 {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : NonTreeLink4D Nc Nf) :
    (∑ ℓ : Link4D Nc, |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) ℓ|) ≤ 40 := by
  have hdbl_inj := dblSite4D_injective hNf
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdir : ∀ μ : Fin 4,
      (∑ x : Site4D Nc, |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) (x, μ)|) ≤ 10 := by
    intro μ
    have hpath_x : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
        (∑ x : Site4D Nc,
          |linStapledPath (extendTreeZero (stdNonTreeBasis w)) (x, μ) η σ|) ≤ 10 := by
      intro η σ
      have hlong : (∑ x : Site4D Nc,
          |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D x η) μ|) ≤ 2 := by
        calc (∑ x : Site4D Nc,
              |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D x η) μ|)
            ≤ (∑ x : Site4D Nc, |extendTreeZero (stdNonTreeBasis w) (blockSite4D x η, μ)|) +
                (∑ x : Site4D Nc, |extendTreeZero (stdNonTreeBasis w)
                  (shiftSite4D (blockSite4D x η) μ, μ)|) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
          _ ≤ (1 : ℝ) + 1 :=
              add_le_add
                (sum_inj_basis_abs_le_one w (fun x ↦ (blockSite4D x η, μ))
                  fun _ _ h ↦ hdbl_inj (add_right_cancel (Prod.mk.inj h).1))
                (sum_inj_basis_abs_le_one w
                  (fun x ↦ (shiftSite4D (blockSite4D x η) μ, μ))
                  fun _ _ h ↦ hdbl_inj (add_right_cancel
                    (shiftSite4D_injective μ (Prod.mk.inj h).1)))
          _ = 2 := by norm_num
      have htri_p : ∀ x : Site4D Nc,
          |linStapledPath (extendTreeZero (stdNonTreeBasis w)) (x, μ) η σ| ≤
            |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D x) η σ| +
              |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D x η) μ| +
              |linFwdTrans (extendTreeZero (stdNonTreeBasis w))
                (dblSite4D (shiftSite4D x μ)) η σ| := fun x ↦ by
        unfold linStapledPath; dsimp only
        linarith [abs_sub
          (linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D x) η σ +
            linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D x η) μ)
          (linFwdTrans (extendTreeZero (stdNonTreeBasis w))
            (dblSite4D (shiftSite4D x μ)) η σ),
          abs_add_le
            (linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D x) η σ)
            (linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D x η) μ)]
      calc (∑ x, |linStapledPath (extendTreeZero (stdNonTreeBasis w)) (x, μ) η σ|)
          ≤ (∑ x, |linFwdTrans (extendTreeZero (stdNonTreeBasis w)) (dblSite4D x) η σ|) +
              (∑ x, |linLongTwoStep (extendTreeZero (stdNonTreeBasis w)) (blockSite4D x η) μ|) +
              (∑ x, |linFwdTrans (extendTreeZero (stdNonTreeBasis w))
                (dblSite4D (shiftSite4D x μ)) η σ|) := by
            simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun x _ ↦ htri_p x
        _ ≤ (4 : ℝ) + 2 + 4 :=
            add_le_add
              (add_le_add (sum_fwd_inj_abs_le_four w _ hdbl_inj η σ) hlong)
              (sum_fwd_inj_abs_le_four w _
                (hdbl_inj.comp (shiftSite4D_injective μ)) η σ)
        _ = 10 := by norm_num
    have havg_tri : ∀ x : Site4D Nc,
        |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) (x, μ)| ≤
          (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            |linStapledPath (extendTreeZero (stdNonTreeBasis w)) (x, μ) η σ| := fun x ↦ by
      unfold linStapledAvg; dsimp only
      rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    calc (∑ x, |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) (x, μ)|)
        ≤ ∑ x, (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            |linStapledPath (extendTreeZero (stdNonTreeBasis w)) (x, μ) η σ| :=
          Finset.sum_le_sum fun x _ ↦ havg_tri x
      _ = (1 / 192 : ℝ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
            ∑ x, |linStapledPath (extendTreeZero (stdNonTreeBasis w)) (x, μ) η σ| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ (1 / 192 : ℝ) * ∑ _η ∈ faceOffsets4D μ, ∑ _σ : Equiv.Perm (Fin 4), (10 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ hpath_x η σ) (by norm_num)
      _ = 10 := by
          simp only [Finset.sum_const, Finset.card_univ, card_perm4_eq_24,
            card_faceOffsets4D μ, nsmul_eq_mul]
          norm_num
  calc (∑ μ : Fin 4,
        ∑ x : Site4D Nc, |linStapledAvg (extendTreeZero (stdNonTreeBasis w)) (x, μ)|)
      ≤ ∑ _μ : Fin 4, (10 : ℝ) := Finset.sum_le_sum fun μ _ ↦ hdir μ
    _ = 40 := by norm_num

private lemma nonTreeFlatHessian4D_row_sum_le
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ) (β_orth a_blk : ℝ)
    (i : NonTreeLink4D Nc Nf × Fin d_lie) :
    (∑ j : NonTreeLink4D Nc Nf × Fin d_lie,
      |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) ≤
      (96 + 400 * |a_blk|) * |β_orth| := by
  rcases i with ⟨w₁, α⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single α]
  · have hentry : ∀ w₂ : NonTreeLink4D Nc Nf,
        |nonTreeFlatHessian4D d_lie β_orth a_blk (w₁, α) (w₂, α)| ≤
          |β_orth| * ((∑ p : Plaquette4D Nf,
              |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p| *
                |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p|) +
            |a_blk| * (∑ ℓ : Link4D Nc,
              |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ| *
                |linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ|)) := fun w₂ ↦ by
      unfold nonTreeFlatHessian4D; simp only [Matrix.of_apply, ↓reduceIte, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])) (abs_nonneg _)
    have hplaq_tot : (∑ w₂ : NonTreeLink4D Nc Nf, ∑ p : Plaquette4D Nf,
          |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p| *
            |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p|) ≤ 96 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      calc (∑ p : Plaquette4D Nf, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p| *
            ∑ w₂, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p|)
          ≤ ∑ p : Plaquette4D Nf,
              |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p| * 4 :=
            Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_left (sum_w_abs_linPlaqCurl_le_four p) (abs_nonneg _)
        _ = (∑ p : Plaquette4D Nf,
              |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p|) * 4 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 24 * 4 := mul_le_mul_of_nonneg_right
            (sum_plaq_abs_linPlaqCurl_le_24 w₁) (by norm_num)
        _ = 96 := by norm_num
    have hstap_tot : (∑ w₂ : NonTreeLink4D Nc Nf, ∑ ℓ : Link4D Nc,
          |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ| *
            |linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ|) ≤ 400 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      calc (∑ ℓ : Link4D Nc, |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ| *
            ∑ w₂, |linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ|)
          ≤ ∑ ℓ : Link4D Nc,
              |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ| * 10 :=
            Finset.sum_le_sum fun ℓ _ ↦
              mul_le_mul_of_nonneg_left (sum_w_abs_linStapledAvg_le_ten ℓ) (abs_nonneg _)
        _ = (∑ ℓ : Link4D Nc,
              |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ|) * 10 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 40 * 10 := mul_le_mul_of_nonneg_right
            (sum_coarse_abs_linStapledAvg_le_40 hNf w₁) (by norm_num)
        _ = 400 := by norm_num
    calc (∑ w₂ : NonTreeLink4D Nc Nf,
          |nonTreeFlatHessian4D d_lie β_orth a_blk (w₁, α) (w₂, α)|)
        ≤ ∑ w₂ : NonTreeLink4D Nc Nf,
            |β_orth| * ((∑ p, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p| *
                |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p|) +
              |a_blk| * (∑ ℓ, |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ| *
                |linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ|)) :=
          Finset.sum_le_sum fun w₂ _ ↦ hentry w₂
      _ = |β_orth| * ((∑ w₂, ∑ p, |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p| *
              |linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p|) +
            |a_blk| * (∑ w₂, ∑ ℓ, |linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ| *
              |linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ|)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ |β_orth| * (96 + |a_blk| * 400) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hplaq_tot (mul_le_mul_of_nonneg_left hstap_tot (abs_nonneg _)))
            (abs_nonneg _)
      _ = (96 + 400 * |a_blk|) * |β_orth| := by ring
  · intro α₂ _ hne
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    unfold nonTreeFlatHessian4D; simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_univ α) hm

/-- **M2.2a (`nonTreeFlatHessian_banded_l1`):**
    Unconditional symmetry, coarse-cell range `≤ 1`, and `Nc`- and `d_lie`-independent `ℓ¹`
    row and column bounds `(96 + 400 * |a_blk|) * |β_orth|` on `nonTreeFlatHessian4D`. -/
theorem nonTreeFlatHessian_banded_l1
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ) (β_orth a_blk : ℝ) :
    (∀ i j : NonTreeLink4D Nc Nf × Fin d_lie,
      nonTreeFlatHessian4D d_lie β_orth a_blk i j =
        nonTreeFlatHessian4D d_lie β_orth a_blk j i) ∧
    (∀ i j : NonTreeLink4D Nc Nf × Fin d_lie,
      1 < nonTreeBlockDist hNf i j →
        nonTreeFlatHessian4D d_lie β_orth a_blk i j = 0) ∧
    (∀ i : NonTreeLink4D Nc Nf × Fin d_lie,
      (∑ j : NonTreeLink4D Nc Nf × Fin d_lie,
        |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) ≤
        (96 + 400 * |a_blk|) * |β_orth|) ∧
    (∀ i : NonTreeLink4D Nc Nf × Fin d_lie,
      (∑ j : NonTreeLink4D Nc Nf × Fin d_lie,
        if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) ≤
        (96 + 400 * |a_blk|) * |β_orth|) ∧
    (∀ j : NonTreeLink4D Nc Nf × Fin d_lie,
      (∑ i : NonTreeLink4D Nc Nf × Fin d_lie,
        if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) ≤
        (96 + 400 * |a_blk|) * |β_orth|) := by
  have hsymm : ∀ i j : NonTreeLink4D Nc Nf × Fin d_lie,
      nonTreeFlatHessian4D d_lie β_orth a_blk i j =
        nonTreeFlatHessian4D d_lie β_orth a_blk j i := by
    intro i j; unfold nonTreeFlatHessian4D; simp only [Matrix.of_apply]
    by_cases h : i.2 = j.2
    · simp only [h, ↓reduceIte]
      have hp : (∑ p : Plaquette4D Nf,
          linPlaqCurl (extendTreeZero (stdNonTreeBasis i.1)) p *
            linPlaqCurl (extendTreeZero (stdNonTreeBasis j.1)) p) =
          ∑ p : Plaquette4D Nf,
            linPlaqCurl (extendTreeZero (stdNonTreeBasis j.1)) p *
              linPlaqCurl (extendTreeZero (stdNonTreeBasis i.1)) p :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hl : (∑ ℓ : Link4D Nc,
          linStapledAvg (extendTreeZero (stdNonTreeBasis i.1)) ℓ *
            linStapledAvg (extendTreeZero (stdNonTreeBasis j.1)) ℓ) =
          ∑ ℓ : Link4D Nc,
            linStapledAvg (extendTreeZero (stdNonTreeBasis j.1)) ℓ *
              linStapledAvg (extendTreeZero (stdNonTreeBasis i.1)) ℓ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hp, hl]
    · have h' : j.2 ≠ i.2 := fun heq ↦ h heq.symm
      simp only [h, h', ↓reduceIte]
  have hfull := nonTreeFlatHessian4D_row_sum_le hNf d_lie β_orth a_blk
  have hoff_row : ∀ i : NonTreeLink4D Nc Nf × Fin d_lie,
      (∑ j, if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) ≤
        (96 + 400 * |a_blk|) * |β_orth| := fun i ↦ by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hfull i)
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hoff_col : ∀ j : NonTreeLink4D Nc Nf × Fin d_lie,
      (∑ i, if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) ≤
        (96 + 400 * |a_blk|) * |β_orth| := fun j ↦ by
    have heq : (∑ i, if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) =
        ∑ i, if j = i then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk j i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsymm i j]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h ↦ hij h.symm
        simp [hij, hji]
    rw [heq]
    exact hoff_row j
  exact ⟨hsymm, fun _ _ ↦ nonTreeFlatHessian4D_eq_zero_of_one_lt_dist hNf d_lie β_orth a_blk,
    hfull, hoff_row, hoff_col⟩

private lemma abs_quadFormMat_le_of_row_col_sum
    {I : Type*} [Fintype I] (M : Matrix I I ℝ) {B : ℝ}
    (hrow : ∀ i : I, (∑ j : I, |M i j|) ≤ B)
    (hcol : ∀ j : I, (∑ i : I, |M i j|) ≤ B)
    (v : I → ℝ) :
    |BalabanMultiscaleDescent4D.quadFormMat M v| ≤ B * ∑ i : I, (v i) ^ 2 := by
  unfold BalabanMultiscaleDescent4D.quadFormMat
  have hpt : ∀ i j : I, |v i * M i j * v j| ≤
      (1 / 2 : ℝ) * |M i j| * (v i) ^ 2 + (1 / 2 : ℝ) * |M i j| * (v j) ^ 2 := fun i j ↦ by
    have h1 : |v i * M i j * v j| = |M i j| * (|v i| * |v j|) := by
      rw [abs_mul, abs_mul]; ring
    have h2 : 2 * (|v i| * |v j|) ≤ (v i) ^ 2 + (v j) ^ 2 := by
      have := sq_nonneg (|v i| - |v j|)
      nlinarith [sq_abs (v i), sq_abs (v j)]
    rw [h1]
    nlinarith [abs_nonneg (M i j)]
  calc |∑ i : I, ∑ j : I, v i * M i j * v j|
      ≤ ∑ i : I, ∑ j : I, |v i * M i j * v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : I, ∑ j : I,
          ((1 / 2 : ℝ) * |M i j| * (v i) ^ 2 + (1 / 2 : ℝ) * |M i j| * (v j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = (1 / 2 : ℝ) * (∑ i : I, (v i) ^ 2 * ∑ j : I, |M i j|) +
          (1 / 2 : ℝ) * (∑ j : I, (v j) ^ 2 * ∑ i : I, |M i j|) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (1 / 2 : ℝ) * (∑ i : I, (v i) ^ 2 * B) +
          (1 / 2 : ℝ) * (∑ j : I, (v j) ^ 2 * B) := by
        gcongr with i _ j _
        · exact hrow i
        · exact hcol j
    _ = B * ∑ i : I, (v i) ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- **M2.2b (`combesThomas_covariant_decay`):**
    Unconditional `β_orth`- & `Nc`-uniform Combes–Thomas exponential resolvent decay of
    `H_fib = nonTreeFlatHessian4D d_lie β_orth a_blk + ΔH` across all covariant small-field
    perturbations `ΔH` of coarse-block range `≤ 2` (`ΔH = 0` holds with zero matrix premises). -/
theorem combesThomas_covariant_decay
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ)
    {β_orth a_blk : ℝ} (hβ : 0 < β_orth) (ha : 0 < a_blk)
    (ΔH : Matrix (NonTreeLink4D Nc Nf × Fin d_lie) (NonTreeLink4D Nc Nf × Fin d_lie) ℝ)
    (hΔ_range : ∀ i j, 2 < nonTreeBlockDist hNf i j → ΔH i j = 0)
    (hΔ_row : ∀ i, (∑ j, |ΔH i j|) ≤ (1 / 2 : ℝ) * nonTreeCoercivityConst a_blk * β_orth)
    (hΔ_col : ∀ j, (∑ i, |ΔH i j|) ≤ (1 / 2 : ℝ) * nonTreeCoercivityConst a_blk * β_orth) :
    let c₀ := (1 / 2 : ℝ) * nonTreeCoercivityConst a_blk
    let K₀ := (96 + 400 * a_blk) + c₀
    let γ_ct := ctRate c₀ K₀ 2
    let H_fib := nonTreeFlatHessian4D d_lie β_orth a_blk + ΔH
    0 < γ_ct ∧
      IsUnit H_fib.det ∧
      ∀ i j, |H_fib⁻¹ i j| ≤ (2 / c₀) / β_orth * Real.exp (-γ_ct * nonTreeBlockDist hNf i j) := by
  intro c₀ K₀ γ_ct H_fib
  have hc₀ : 0 < c₀ := mul_pos (by norm_num) (nonTreeCoercivityConst_pos ha)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hγ_pos : 0 < γ_ct := ctRate_pos hc₀ hK₀ zero_lt_two
  obtain ⟨_, h0_range, _, h0_row, h0_col⟩ :=
    nonTreeFlatHessian_banded_l1 hNf d_lie β_orth a_blk
  have hcoerc : ∀ v : NonTreeLink4D Nc Nf × Fin d_lie → ℝ,
      (c₀ * β_orth) * (∑ i, (v i) ^ 2) ≤ BalabanMultiscaleDescent4D.quadFormMat H_fib v := by
    intro v
    have hadd : BalabanMultiscaleDescent4D.quadFormMat H_fib v =
        BalabanMultiscaleDescent4D.quadFormMat (nonTreeFlatHessian4D d_lie β_orth a_blk) v +
          BalabanMultiscaleDescent4D.quadFormMat ΔH v := by
      unfold BalabanMultiscaleDescent4D.quadFormMat H_fib
      simp only [Matrix.add_apply]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    have h0 := nonTreeFlatHessian4D_coercive hNf d_lie hβ.le ha v
    have hΔ := (abs_le.mp (abs_quadFormMat_le_of_row_col_sum ΔH hΔ_row hΔ_col v)).1
    dsimp [c₀] at hΔ ⊢
    linarith
  have hrange : ∀ i j, 2 < nonTreeBlockDist hNf i j → H_fib i j = 0 := fun i j hd ↦ by
    simp only [H_fib, Matrix.add_apply, h0_range i j (by linarith), hΔ_range i j hd, add_zero]
  have habs_a : |a_blk| = a_blk := abs_of_pos ha
  have habs_b : |β_orth| = β_orth := abs_of_pos hβ
  have hrow : ∀ i, (∑ j, if i = j then (0 : ℝ) else |H_fib i j|) ≤ K₀ * β_orth := fun i ↦ by
    have hle : (∑ j, if i = j then (0 : ℝ) else |H_fib i j|) ≤
        (∑ j, if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) +
          ∑ j, |ΔH i j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · simp
      · simp only [H_fib, Matrix.add_apply]; exact abs_add_le _ _
    have hr0 := h0_row i
    rw [habs_a, habs_b] at hr0
    have hr1 := hΔ_row i
    dsimp [K₀, c₀] at hr1 ⊢
    linarith
  have hcol : ∀ j, (∑ i, if i = j then (0 : ℝ) else |H_fib i j|) ≤ K₀ * β_orth := fun j ↦ by
    have hle : (∑ i, if i = j then (0 : ℝ) else |H_fib i j|) ≤
        (∑ i, if i = j then (0 : ℝ) else |nonTreeFlatHessian4D d_lie β_orth a_blk i j|) +
          ∑ i, |ΔH i j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · simp
      · simp only [H_fib, Matrix.add_apply]; exact abs_add_le _ _
    have hc0' := h0_col j
    rw [habs_a, habs_b] at hc0'
    have hc1 := hΔ_col j
    dsimp [K₀, c₀] at hc1 ⊢
    linarith
  obtain ⟨hunit, hdec⟩ := matrix_inv_exp_decay_beta_uniform
    (nonTreeBlockDist hNf) (nonTreeBlockDist_self hNf) (nonTreeBlockDist_symm hNf)
    (nonTreeBlockDist_triangle hNf) hc₀ hK₀ zero_lt_two H_fib hβ hcoerc hrange hrow hcol
  exact ⟨hγ_pos, hunit, hdec⟩

/-- Exact all-orders cancellation between the non-tree Lie–Haar volume Jacobian product
    `∏_w haarExpJacobian (A w)` and the coordinate-chart pullback of `detH`. -/
theorem chartPullback_cancels_haarExpJacobian
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (A : NonTreeLink4D Nc Nf → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hA : ∀ w, frobNorm (A w).1 ≤ 1 / 10) {detH : ℝ} (hH : 0 < detH) :
    Real.log (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (A w)) -
      (1 / 2 : ℝ) *
        Real.log ((∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (A w)) ^ 2 * detH) =
      -(1 / 2 : ℝ) * Real.log detH :=
  chartPullback_log_det_cancels_jacobian
    (fun w ↦ haarExpJacobian (A w)) (fun w ↦ haarExpJacobian_pos (hA w)) hH

/-! ## Section 4 (`M2.3`–`M2.5`): `DressedUVTheory`, Exact `blockTheory`, and 5-Bound Closure -/

/-- Recursive dyadic side `dyadicSide k L₀ = 2 ^ k * L₀` with definitional `2 *` step. -/
def dyadicSide : ℕ → ℕ → ℕ
  | 0, L₀ => L₀
  | k + 1, L₀ => 2 * dyadicSide k L₀

local instance instNeZeroDyadicSide (k L₀ : ℕ) [NeZero L₀] : NeZero (dyadicSide k L₀) := by
  induction k with
  | zero => exact ⟨NeZero.ne L₀⟩
  | succ k ih => exact ⟨Nat.mul_ne_zero two_ne_zero ih.out⟩

theorem dyadicSide_eq_mul_pow (k L₀ : ℕ) : dyadicSide k L₀ = 2 ^ k * L₀ := by
  induction k with
  | zero => simp [dyadicSide]
  | succ k ih => simp [dyadicSide, ih, pow_succ]; ring

theorem dyadicSide_ge {L₀ : ℕ} (k : ℕ) : L₀ ≤ dyadicSide k L₀ := by
  rw [dyadicSide_eq_mul_pow]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  exact le_trans (by simp) (Nat.mul_le_mul_right L₀ h1)

/-- Linear sharpness slope `a = aBlockUV * β_orth` (`aBlockUV = 8 > 6`, `sharpness_law`). -/
def aBlockUV : ℝ := 8

private lemma exists_L_wrap_min_aBlockUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ M_min : ℕ, 512 ≤ M_min ∧
      ∀ L_c ≥ M_min,
        784 * (PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 *
            (nonTreeContractionFactor aBlockUV) ^ L_c /
          (1 - nonTreeContractionFactor aBlockUV) ≤ 1 / 5120 := by
  have ha : 0 < aBlockUV := by unfold aBlockUV; norm_num
  have ht := nonTreeHess_log_det_error_tendsto_zero (PerturbativeUVDriftCone4D.lieDimOf G L) ha
  have hev := ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5120))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  refine ⟨max 512 M₀, le_max_left _ _, fun L_c hLc ↦ ?_⟩
  exact hM₀ L_c (le_trans (le_max_right _ _) hLc)

/-- Symbolic torus-side winding threshold `L_wrap_min_aBlockUV G L ≥ 512` at `a = aBlockUV = 8`. -/
def L_wrap_min_aBlockUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℕ :=
  Classical.choose (exists_L_wrap_min_aBlockUV G L)

theorem L_wrap_min_aBlockUV_ge_512_and_gauss_wrap_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    512 ≤ L_wrap_min_aBlockUV G L ∧
    ∀ L_c ≥ L_wrap_min_aBlockUV G L,
      784 * (PerturbativeUVDriftCone4D.lieDimOf G L : ℝ) * (L_c : ℝ) ^ 3 *
          (nonTreeContractionFactor aBlockUV) ^ L_c /
        (1 - nonTreeContractionFactor aBlockUV) ≤ 1 / 5120 :=
  Classical.choose_spec (exists_L_wrap_min_aBlockUV G L)

/-- Step-`k` Hasenfratz–Hasenfratz dimension-6 plaquette tadpole shift, contracting by `1 / 4`
    per dyadic subdivision (`SPLR2`, Repair C). -/
def hhStepTadpole
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ k * ((1 / 16 : ℝ) * oneLoopBetaShift2 G L)

theorem hhStepTadpole_pos_and_hasSum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ k : ℕ, 0 < hhStepTadpole G L k ∧
      hhStepTadpole G L k ≤ (1 / 16 : ℝ) * oneLoopBetaShift2 G L) ∧
    HasSum (hhStepTadpole G L) ((1 / 12 : ℝ) * oneLoopBetaShift2 G L) ∧
    Summable (hhStepTadpole G L) ∧
    (∑' k : ℕ, hhStepTadpole G L k) = (1 / 12 : ℝ) * oneLoopBetaShift2 G L := by
  have hΔ : 0 < oneLoopBetaShift2 G L := (oneLoopBetaShift2_pos G L).1
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) ((1 - (1 / 4 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hval : (1 - (1 / 4 : ℝ))⁻¹ * ((1 / 16 : ℝ) * oneLoopBetaShift2 G L) =
      (1 / 12 : ℝ) * oneLoopBetaShift2 G L := by ring
  have hhs : HasSum (hhStepTadpole G L) ((1 / 12 : ℝ) * oneLoopBetaShift2 G L) :=
    hval ▸ hgeom.mul_right ((1 / 16 : ℝ) * oneLoopBetaShift2 G L)
  refine ⟨fun k ↦ ⟨?_, ?_⟩, hhs, hhs.summable, hhs.tsum_eq⟩
  · unfold hhStepTadpole; positivity
  · have hk1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold hhStepTadpole
    nlinarith

/-- 1-loop orthogonalized rectangular generation envelope `oneLoopBetaShift2 G L > 0`. -/
def cRectGenUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  oneLoopBetaShift2 G L

/-- Intrinsic `2^4`-cell `wilsonProb4D` large-field Peierls constant (`KP3`, `δ = 1`). -/
def cPeierlsUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  Classical.choose (block2_largeField_wilsonProb4D_le L one_pos)

/-- Kotecký–Preiss single-step polymer envelope `cPeierlsUV G L * exp 1`. -/
def cKpUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  cPeierlsUV G L * Real.exp 1

/-- Large-field exponential decay rate `cLfUV = 1 / 2` (`δ / 2` at `δ = 1`). -/
def cLfUV : ℝ := 1 / 2

/-- Two-loop step remainder constant `cTwoLoopRemUV G L = cRectGenUV G L`. -/
def cTwoLoopRemUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  cRectGenUV G L

/-- Ultraviolet stiffness floor above which both small-field cumulant tracking and Kotecký–Preiss
    large-field tree-graph convergence hold with zero external step assumptions. -/
def betaUVFloor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  max (max 4 (8 * oneLoopBetaShift2 G L)) (2 * Real.log (cKpUV G L + 1))

theorem betaUVFloor_ge_four_and_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    4 ≤ betaUVFloor G L ∧ 0 < betaUVFloor G L ∧ 0 < cKpUV G L := by
  have h4 : 4 ≤ betaUVFloor G L := le_trans (le_max_left 4 _) (le_max_left _ _)
  have hCp : 0 < cPeierlsUV G L :=
    (Classical.choose_spec (block2_largeField_wilsonProb4D_le L one_pos)).1
  have hCkp : 0 < cKpUV G L := mul_pos hCp (Real.exp_pos 1)
  exact ⟨h4, by linarith, hCkp⟩

/-- Overlap polymer system on `Finset (Site4D Nc)` with size weight `a γ = |γ|`. -/
def peierlsPolymerSys (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    PolymerSystem (Finset (Site4D Nc)) where
  incompat γ₀ := Finset.univ.filter fun γ ↦ (γ₀ ∩ γ).Nonempty
  a γ := (γ.card : ℝ)
  a_nonneg γ := Nat.cast_nonneg γ.card

/-- Actual `wilsonProb4D` large-field probability sum over the `96` fine plaquettes of each coarse
    `2^4` cell `x : Site4D Nc` (`KP3`). -/
def peierlsCellProb
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (β : ℝ) (x : Site4D Nc) : ℝ :=
  max (∑ p ∈ cellPlaqFinset (Nf := Nf) x,
    MonopoleFreeOpenCylinder4D.wilsonProb4D G L.carrier.wilsonPlaq β Nf
      {U | (1 : ℝ) ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)}) 0

/-- Full torus-wide single-cell large-field nucleation amplitude active across **all** coarse cells
    `{x}` (`x : Site4D Nc`, `γ.card = 1`). -/
def peierlsNucleation
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (β : ℝ) (γ : Finset (Site4D Nc)) : ℂ :=
  if γ.card = 1 then (∑ x ∈ γ, peierlsCellProb G L Nc Nf β x : ℂ) else 0

/-- Origin-pinned (`0 ∈ γ`) slice of the full torus-wide Kotecký–Preiss tree-graph majorant
    `kpMajorant P Φ k`, representing the translation-invariant per-site polymer norm (`#37`). -/
def kpPinnedMajorant {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (P : PolymerSystem (Finset (Site4D Nc)))
    (Φ : Finset (Site4D Nc) → ℂ) (k : ℕ) (γ : Finset (Site4D Nc)) : ℝ :=
  if (0 : Site4D Nc) ∈ γ then kpMajorant P Φ k γ else 0

/-- Translation-invariant torus-wide long-polymer action summing an origin-pinned polymer potential
    `W_pin` across all lattice shifts `x : Site4D N`. -/
def pinnedLongPolymerAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*}
    (W_pin : Finset (Site4D N) → (Link4D N → G) → ℝ) (V : Link4D N → G) : ℝ :=
  ∑ x : Site4D N, ∑ γ : Finset (Site4D N), W_pin γ (fun e ↦ V (e.1 + x, e.2))

theorem continuous_pinnedLongPolymerAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [TopologicalSpace G]
    {W_pin : Finset (Site4D N) → (Link4D N → G) → ℝ}
    (hW : ∀ γ, Continuous (W_pin γ)) :
    Continuous (pinnedLongPolymerAction4D W_pin) :=
  continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun γ _ ↦
    (hW γ).comp (continuous_pi fun e ↦ continuous_apply (e.1 + x, e.2))

theorem pinnedLongPolymerAction4D_shift_invariant {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} (W_pin : Finset (Site4D N) → (Link4D N → G) → ℝ)
    (v : Site4D N) (V : Link4D N → G) :
    pinnedLongPolymerAction4D W_pin (fun e ↦ V (e.1 + v, e.2)) =
      pinnedLongPolymerAction4D W_pin V := by
  unfold pinnedLongPolymerAction4D
  have hsh : ∀ x : Site4D N,
      (fun e : Link4D N ↦ V ((e.1 + x) + v, e.2)) =
        (fun e : Link4D N ↦ V (e.1 + (x + v), e.2)) :=
    fun x ↦ funext fun e ↦ by rw [add_assoc]
  simp_rw [hsh]
  exact Equiv.sum_comp (Equiv.addRight v)
    (fun y : Site4D N ↦ ∑ γ : Finset (Site4D N), W_pin γ (fun e ↦ V (e.1 + y, e.2)))

/-- Tree-gauge coarse-to-fine link embedding setting intra-cell tree bonds to `1` and cell exit
    bonds (`η μ = true`) to the corresponding coarse bond `V (x, μ)`. -/
def treeEmbedCoarseConfig {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {G : Type*} [One G]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) : Link4D Nf → G :=
  fun e ↦
    if ((blockSiteEquiv hNf).symm e.1).2 e.2 = true then
      V (((blockSiteEquiv hNf).symm e.1).1, e.2)
    else 1

theorem continuous_treeEmbedCoarseConfig {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [TopologicalSpace G] [One G] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Continuous (treeEmbedCoarseConfig (G := G) hNf) := by
  refine continuous_pi fun e ↦ ?_
  unfold treeEmbedCoarseConfig
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

lemma boxHalf4D_double_eq (L_c : ℕ) (μ : Fin 4) :
    boxHalf4D (2 * L_c) μ = 2 * boxHalf4D L_c μ := by
  fin_cases μ <;> simp [boxHalf4D]

lemma boxFull4D_double_eq (L_c : ℕ) (μ : Fin 4) :
    boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ := by
  fin_cases μ <;> simp [boxFull4D]

private lemma append_blockAlong_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (as : List ℝ) (a : ℝ)
    (T₀ : GradedBridgeReduction4D.SideTheory G) :
    GradedBridgeReduction4D.blockAlong G hs (as ++ [a]) T₀ =
      GradedBridgeReduction4D.blockTheory G hs a
        (GradedBridgeReduction4D.blockAlong G hs as T₀) := by
  induction as generalizing T₀ with
  | nil => rfl
  | cons a₀ as' ih =>
    simp only [List.cons_append, GradedBridgeReduction4D.blockAlong]
    exact ih (GradedBridgeReduction4D.blockTheory G hs a₀ T₀)

private lemma continuous_symanzikRect4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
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

private lemma continuous_localPatch4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [TopologicalSpace G] {r₀ : ℕ}
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (localPatchAction4D (N := N) Φ) := by
  unfold localPatchAction4D patchAt4D
  exact continuous_finsetSum _ fun x _ ↦
    hΦ.comp (continuous_pi fun p ↦ continuous_apply (offsetSite4D x p.1, p.2))

private lemma continuous_dressedBoltzmann4D_of_cont
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K : (Link4D N → G) → ℝ} (hK : Continuous K) :
    Continuous (dressedBoltzmann4D (N := N) s β c_rect K) :=
  (continuous_wilsonBoltzmann4D G hs β).mul
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_symanzikRect4D hs)).add hK))

private lemma dressedBoltzmann4D_pos_pt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (β c_rect : ℝ)
    (K : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    0 < dressedBoltzmann4D s β c_rect K U :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma continuous_log_of_pos {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    Continuous (fun x ↦ Real.log (f x)) :=
  continuousOn_univ.mp (Real.continuousOn_log.comp hf.continuousOn fun x _ ↦ (hpos x).ne')

private lemma integral_pos_linkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) (hpos : ∀ U, 0 < f U) :
    0 < ∫ U : Link4D N → G, f U ∂(linkHaar4D G N) := by
  have hInt : Integrable f (linkHaar4D G N) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  calc (0 : ℝ) < f U₀ := hpos U₀
    _ = ∫ _ : Link4D N → G, f U₀ ∂(linkHaar4D G N) := by simp
    _ ≤ ∫ U : Link4D N → G, f U ∂(linkHaar4D G N) :=
        integral_mono (integrable_const _) hInt fun U ↦ hU₀ (Set.mem_univ U)

private lemma blockPair_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {M : ℕ} [NeZero M]
    {P : GradedBridgeReduction4D.BoxPair G (2 * M)}
    (hh : ∀ U, 0 < P.half U) (hf : ∀ V, 0 < P.full V) :
    (∀ U, 0 < (GradedBridgeReduction4D.blockPair G hs a P).half U) ∧
    (∀ V, 0 < (GradedBridgeReduction4D.blockPair G hs a P).full V) := by
  refine ⟨fun U ↦ ?_, fun V ↦ ?_⟩
  · exact integral_pos_linkHaar4D G (boxHalf4D (2 * M))
      ((continuous_stapledBlockKer_left G (Nf := boxHalf4D (2 * M))
        (Nc := boxHalf4D M) hs a U).mul P.half_cont)
      fun U' ↦ mul_pos (stapledBlockKer_pos G hs a U' U) (hh U')
  · exact integral_pos_linkHaar4D G (boxFull4D (2 * M))
      ((continuous_stapledBlockKer_left G (Nf := boxFull4D (2 * M))
        (Nc := boxFull4D M) hs a V).mul P.full_cont)
      fun V' ↦ mul_pos (stapledBlockKer_pos G hs a V' V) (hf V')

/-- Fine small-field event `{U | ∀ p, s 1 - s (plaquetteHolonomy4D U p) < 1}` (`δ = 1`). -/
def smallFieldSet4D {G : Type*} [Group G] (s : G → ℝ) (N : Fin 4 → ℕ) : Set (Link4D N → G) :=
  {U | ∀ p : Plaquette4D N, s 1 - s (plaquetteHolonomy4D U p) < 1}

theorem isOpen_smallFieldSet4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) :
    IsOpen (smallFieldSet4D s N) := by
  have heq : smallFieldSet4D s N =
      ⋂ p : Plaquette4D N, {U | s 1 - s (plaquetteHolonomy4D U p) < 1} := by
    ext U; simp [smallFieldSet4D]
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ continuous_const
  let x := p.1; let μ := p.2.1.1; let ν := p.2.1.2
  exact continuous_const.sub (hs.comp
    ((((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
      (continuous_apply (shiftSite4D x ν, μ)).inv).mul (continuous_apply (x, ν)).inv))

theorem one_mem_smallFieldSet4D {G : Type*} [Group G] (s : G → ℝ) (N : Fin 4 → ℕ) :
    (fun _ : Link4D N ↦ (1 : G)) ∈ smallFieldSet4D s N := fun p ↦ by
  have hp1 : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
    unfold plaquetteHolonomy4D; simp
  rw [hp1, sub_self]
  exact one_pos

/-- Small-field `stapledBlockKer` pushforward over `smallFieldSet4D s Nf` (`Repair A`). -/
def stepSmallFieldWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (w : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    (smallFieldSet4D s Nf).indicator
      (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w U') U
    ∂(linkHaar4D G Nf)

/-- Additive large-field `stapledBlockKer` pushforward over `(smallFieldSet4D s Nf)ᶜ`. -/
def stepLargeFieldWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (w : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    (smallFieldSet4D s Nf)ᶜ.indicator
      (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w U') U
    ∂(linkHaar4D G Nf)

private lemma continuous_indicator_blockWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {S : Set (Link4D Nf → G)} (hS : MeasurableSet S)
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) :
    Continuous fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G,
        S.indicator (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w U') U
        ∂(linkHaar4D G Nf) := by
  let F : (Link4D Nc → G) → (Link4D Nf → G) → ℝ :=
    fun V U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U
  have hF_uncurry : Continuous (Function.uncurry F) :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul (hw.comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set ((Link4D Nc → G) × (Link4D Nf → G)))).exists_bound_of_continuousOn
    hF_uncurry.continuousOn
  refine continuous_of_dominated (bound := fun _ ↦ M)
    (fun V ↦
      (hF_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator hS)
    (fun V ↦ Filter.Eventually.of_forall fun U ↦ ?_)
    (integrable_const M)
    (Filter.Eventually.of_forall fun U ↦ ?_)
  · by_cases hU : U ∈ S
    · simp only [Set.indicator_of_mem hU]
      exact hM (V, U) (Set.mem_univ _)
    · simp only [Set.indicator_of_notMem hU, norm_zero]
      exact (norm_nonneg (F V U)).trans (hM (V, U) (Set.mem_univ _))
  · by_cases hU : U ∈ S
    · simp only [Set.indicator_of_mem hU]
      exact hF_uncurry.comp (continuous_id.prodMk continuous_const)
    · simp only [Set.indicator_of_notMem hU]
      exact continuous_const

private lemma stepSmallLarge_props
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) (hw_pos : ∀ U, 0 < w U) :
    Continuous (stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w) ∧
    Continuous (stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w) ∧
    (∀ V, 0 < stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V) ∧
    (∀ V, 0 ≤ stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V) ∧
    (∀ V, (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U ∂(linkHaar4D G Nf)) =
      stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V +
        stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V) := by
  let S := smallFieldSet4D s Nf
  have hS_open : IsOpen S := isOpen_smallFieldSet4D hs
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  refine ⟨continuous_indicator_blockWeight G hS_meas hs a hw,
    continuous_indicator_blockWeight G hS_meas.compl hs a hw,
    fun V ↦ ?_, fun V ↦ ?_, fun V ↦ ?_⟩
  · let f : (Link4D Nf → G) → ℝ := fun U ↦ stapledBlockKer G s a U V * w U
    have hf_cont : Continuous f := (continuous_stapledBlockKer_left G hs a V).mul hw
    have hf_int : Integrable f (linkHaar4D G Nf) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hf₀_pos : 0 < f u₀ := mul_pos (stapledBlockKer_pos G hs a u₀ V) (hw_pos u₀)
    have hm_pos : 0 < ((linkHaar4D G Nf) S).toReal :=
      ENNReal.toReal_pos
        (hS_open.measure_ne_zero (linkHaar4D G Nf) ⟨fun _ ↦ 1, one_mem_smallFieldSet4D s Nf⟩)
        (measure_ne_top (linkHaar4D G Nf) S)
    have hle : ∀ U, S.indicator (fun _ ↦ f u₀) U ≤ S.indicator f U := fun U ↦ by
      by_cases hU : U ∈ S
      · simp only [Set.indicator_of_mem hU]; exact hu₀ (Set.mem_univ U)
      · simp [Set.indicator_of_notMem hU]
    have hmono := integral_mono ((integrable_const (f u₀)).indicator hS_meas)
      (hf_int.indicator hS_meas) hle
    rw [integral_indicator_const (f u₀) hS_meas, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos hm_pos hf₀_pos) hmono
  · refine integral_nonneg fun U ↦ ?_
    by_cases hU : U ∈ Sᶜ
    · rw [Set.indicator_of_mem hU]
      exact (mul_pos (stapledBlockKer_pos G hs a U V) (hw_pos U)).le
    · exact (Set.indicator_of_notMem hU _).symm.le
  · let f : (Link4D Nf → G) → ℝ := fun U ↦ stapledBlockKer G s a U V * w U
    have hf_int : Integrable f (linkHaar4D G Nf) :=
      ((continuous_stapledBlockKer_left G hs a V).mul hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change (∫ U, f U ∂(linkHaar4D G Nf)) =
      (∫ U, S.indicator f U ∂(linkHaar4D G Nf)) + (∫ U, Sᶜ.indicator f U ∂(linkHaar4D G Nf))
    rw [← integral_add (hf_int.indicator hS_meas) (hf_int.indicator hS_meas.compl)]
    exact integral_congr_ae
      (Filter.Eventually.of_forall fun U ↦ congr_fun (Set.indicator_self_add_compl S f).symm U)

/-- Elementary two-sided logarithm bound (`Repair A`): for `|θ| ≤ 1 / 2`, `0 < 1 + θ` and
    `|Real.log (1 + θ)| ≤ 2 * |θ|`. -/
theorem pos_and_abs_log_one_add_le_two_mul_abs {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    0 < 1 + θ ∧ |Real.log (1 + θ)| ≤ 2 * |θ| := by
  have hlu := abs_le.mp hθ
  have hpos : 0 < 1 + θ := by linarith
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hexp_lo : Real.exp (-(2 * |θ|)) ≤ 1 + θ := by
      have h1 : 1 + 2 * |θ| ≤ Real.exp (2 * |θ|) := by
        linarith [Real.add_one_le_exp (2 * |θ|)]
      have hprod : 1 ≤ (1 + θ) * (1 + 2 * |θ|) := by
        have hlo : 1 - |θ| ≤ 1 + θ := by linarith [neg_abs_le θ]
        have hstep : (1 - |θ|) * (1 + 2 * |θ|) ≤ (1 + θ) * (1 + 2 * |θ|) :=
          mul_le_mul_of_nonneg_right hlo (by positivity)
        have hquad : 1 ≤ (1 - |θ|) * (1 + 2 * |θ|) := by nlinarith [abs_nonneg θ]
        exact hquad.trans hstep
      have hmul_exp : 1 ≤ (1 + θ) * Real.exp (2 * |θ|) :=
        hprod.trans (mul_le_mul_of_nonneg_left h1 hpos.le)
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    rw [← Real.log_exp (-(2 * |θ|))]
    exact Real.log_le_log (Real.exp_pos _) hexp_lo
  · calc Real.log (1 + θ)
        ≤ (1 + θ) - 1 := Real.log_le_sub_one_of_pos hpos
      _ = θ := by ring
      _ ≤ |θ| := le_abs_self θ
      _ ≤ 2 * |θ| := by linarith [abs_nonneg θ]

/-- **Repair A Core Bridge (`additive_lf_dressedSwapDefect4D_bridge`):**
    Turns the Balaban additive small/large-field Boltzmann decomposition (`z_half` / `z_half ^ 2`
    core plus integrable `(E_lf_h, E_lf_f)`) into an exact `dressedSwapDefect4D` equality with
    continuous total wrapping potentials satisfying `|K_wrap_tot_h| ≤ 1 / 640` and
    `|K_wrap_tot_f| ≤ 2 * (1 / 640)`. -/
theorem additive_lf_dressedSwapDefect4D_bridge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_c r₀ : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {K_long_h R_wrap_h E_lf_h : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_long_f R_wrap_f E_lf_f : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKl_h : Continuous K_long_h) (hRw_h : Continuous R_wrap_h)
    (hKl_f : Continuous K_long_f) (hRw_f : Continuous R_wrap_f)
    {z_half ε_long ε_w ε_lf : ℝ} (hz : 0 < z_half)
    (_hε_lf0 : 0 ≤ ε_lf) (hε_lf_cap : ε_lf ≤ 1 / 4)
    (hbud : ε_long + ε_w + 2 * ε_lf ≤ 1 / 640)
    (hKl_h_bd : ∀ U, |K_long_h U| ≤ ε_long)
    (hKl_f_bd : ∀ V, |K_long_f V| ≤ 2 * ε_long)
    (hRw_h_bd : ∀ U, |R_wrap_h U| ≤ ε_w)
    (hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 2 * ε_w)
    (P : GradedBridgeReduction4D.BoxPair G L_c)
    (hP_half : ∀ U, P.half U =
      z_half * dressedBoltzmann4D s β c_rect
        (fun U' ↦ localPatchAction4D Φ U' + K_long_h U' + R_wrap_h U') U + E_lf_h U)
    (hP_full : ∀ V, P.full V =
      z_half ^ 2 * dressedBoltzmann4D s β c_rect
        (fun V' ↦ localPatchAction4D Φ V' + K_long_f V' + R_wrap_f V') V + E_lf_f V)
    (hElf_h_bd : |∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_c))| ≤
      ε_lf * (z_half * dressedPartition4D G s β c_rect (boxHalf4D L_c)
        (fun U' ↦ localPatchAction4D Φ U' + K_long_h U' + R_wrap_h U')))
    (hElf_f_bd : |∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_c))| ≤
      (2 * ε_lf) * (z_half ^ 2 * dressedPartition4D G s β c_rect (boxFull4D L_c)
        (fun V' ↦ localPatchAction4D Φ V' + K_long_f V' + R_wrap_f V'))) :
    ∃ (K_wrap_tot_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
      (K_wrap_tot_f : (Link4D (boxFull4D L_c) → G) → ℝ),
      Continuous K_wrap_tot_h ∧ Continuous K_wrap_tot_f ∧
      (∀ U, |K_wrap_tot_h U| ≤ 1 / 640) ∧
      (∀ V, |K_wrap_tot_f V| ≤ 2 * (1 / 640)) ∧
      GradedBridgeReduction4D.pairDefect G P =
        dressedSwapDefect4D G s β c_rect L_c
          (fun U ↦ localPatchAction4D Φ U + K_wrap_tot_h U)
          (fun V ↦ localPatchAction4D Φ V + K_wrap_tot_f V) := by
  let Kh₀ : (Link4D (boxHalf4D L_c) → G) → ℝ :=
    fun U ↦ localPatchAction4D Φ U + K_long_h U + R_wrap_h U
  let Kf₀ : (Link4D (boxFull4D L_c) → G) → ℝ :=
    fun V ↦ localPatchAction4D Φ V + K_long_f V + R_wrap_f V
  have hKh₀_cont : Continuous Kh₀ := ((continuous_localPatch4D hΦ).add hKl_h).add hRw_h
  have hKf₀_cont : Continuous Kf₀ := ((continuous_localPatch4D hΦ).add hKl_f).add hRw_f
  have hBh_cont := continuous_dressedBoltzmann4D_of_cont G hs β c_rect hKh₀_cont
  have hBf_cont := continuous_dressedBoltzmann4D_of_cont G hs β c_rect hKf₀_cont
  set Z_h₀ := dressedPartition4D G s β c_rect (boxHalf4D L_c) Kh₀
  set Z_f₀ := dressedPartition4D G s β c_rect (boxFull4D L_c) Kf₀
  have hZh₀_pos : 0 < Z_h₀ :=
    integral_pos_linkHaar4D G (boxHalf4D L_c) hBh_cont (dressedBoltzmann4D_pos_pt _ _ _ _)
  have hZf₀_pos : 0 < Z_f₀ :=
    integral_pos_linkHaar4D G (boxFull4D L_c) hBf_cont (dressedBoltzmann4D_pos_pt _ _ _ _)
  set I_eh := ∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_c))
  set I_ef := ∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_c))
  set θ_h : ℝ := I_eh / (z_half * Z_h₀)
  set θ_f : ℝ := I_ef / (z_half ^ 2 * Z_f₀)
  have hden_h : 0 < z_half * Z_h₀ := mul_pos hz hZh₀_pos
  have hden_f : 0 < z_half ^ 2 * Z_f₀ := mul_pos (pow_pos hz 2) hZf₀_pos
  have hθ_h_le : |θ_h| ≤ ε_lf := by
    rw [abs_div, abs_of_pos hden_h]; exact (div_le_iff₀ hden_h).mpr hElf_h_bd
  have hθ_f_le : |θ_f| ≤ 2 * ε_lf := by
    rw [abs_div, abs_of_pos hden_f]; exact (div_le_iff₀ hden_f).mpr hElf_f_bd
  obtain ⟨h1θh_pos, hlog_θh⟩ := pos_and_abs_log_one_add_le_two_mul_abs
    (hθ_h_le.trans (by linarith : ε_lf ≤ 1 / 2))
  obtain ⟨h1θf_pos, hlog_θf⟩ := pos_and_abs_log_one_add_le_two_mul_abs
    (hθ_f_le.trans (by linarith : 2 * ε_lf ≤ 1 / 2))
  let K_tot_h : (Link4D (boxHalf4D L_c) → G) → ℝ :=
    fun U ↦ K_long_h U + R_wrap_h U + Real.log (1 + θ_h)
  let K_tot_f : (Link4D (boxFull4D L_c) → G) → ℝ :=
    fun V ↦ K_long_f V + R_wrap_f V + Real.log (1 + θ_f)
  refine ⟨K_tot_h, K_tot_f, (hKl_h.add hRw_h).add continuous_const,
    (hKl_f.add hRw_f).add continuous_const, fun U ↦ ?_, fun V ↦ ?_, ?_⟩
  · calc |K_long_h U + R_wrap_h U + Real.log (1 + θ_h)|
        ≤ |K_long_h U + R_wrap_h U| + |Real.log (1 + θ_h)| := abs_add_le _ _
      _ ≤ |K_long_h U| + |R_wrap_h U| + 2 * |θ_h| := add_le_add (abs_add_le _ _) hlog_θh
      _ ≤ 1 / 640 := by linarith [hKl_h_bd U, hRw_h_bd U, hbud]
  · calc |K_long_f V + R_wrap_f V + Real.log (1 + θ_f)|
        ≤ |K_long_f V + R_wrap_f V| + |Real.log (1 + θ_f)| := abs_add_le _ _
      _ ≤ |K_long_f V| + |R_wrap_f V| + 2 * |θ_f| := add_le_add (abs_add_le _ _) hlog_θf
      _ ≤ 2 * (1 / 640) := by linarith [hKl_f_bd V, hRw_f_bd V, hbud]
  · have hEh_cont : Continuous E_lf_h := by
      have heq : E_lf_h = fun U ↦ P.half U - z_half * dressedBoltzmann4D s β c_rect Kh₀ U :=
        funext fun U ↦ by linarith [hP_half U]
      rw [heq]; exact P.half_cont.sub (continuous_const.mul hBh_cont)
    have hEf_cont : Continuous E_lf_f := by
      have heq : E_lf_f = fun V ↦ P.full V - z_half ^ 2 * dressedBoltzmann4D s β c_rect Kf₀ V :=
        funext fun V ↦ by linarith [hP_full V]
      rw [heq]; exact P.full_cont.sub (continuous_const.mul hBf_cont)
    have hPh_int : (∫ U, P.half U ∂(linkHaar4D G (boxHalf4D L_c))) =
        z_half * ((1 + θ_h) * Z_h₀) := by
      have h1 : (∫ U, P.half U ∂(linkHaar4D G (boxHalf4D L_c))) =
          (∫ U, z_half * dressedBoltzmann4D s β c_rect Kh₀ U ∂(linkHaar4D G (boxHalf4D L_c))) +
            I_eh := by
        simp_rw [hP_half]
        exact integral_add
          ((continuous_const.mul hBh_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (hEh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [h1, integral_const_mul]
      change z_half * Z_h₀ + I_eh = z_half * ((1 + θ_h) * Z_h₀)
      have hθZ : θ_h * (z_half * Z_h₀) = I_eh := div_mul_cancel₀ I_eh hden_h.ne'
      linear_combination -hθZ
    have hPf_int : (∫ V, P.full V ∂(linkHaar4D G (boxFull4D L_c))) =
        z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
      have h1 : (∫ V, P.full V ∂(linkHaar4D G (boxFull4D L_c))) =
          (∫ V, z_half ^ 2 * dressedBoltzmann4D s β c_rect Kf₀ V ∂(linkHaar4D G (boxFull4D L_c))) +
            I_ef := by
        simp_rw [hP_full]
        exact integral_add
          ((continuous_const.mul hBf_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (hEf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [h1, integral_const_mul]
      change z_half ^ 2 * Z_f₀ + I_ef = z_half ^ 2 * ((1 + θ_f) * Z_f₀)
      have hθZ : θ_f * (z_half ^ 2 * Z_f₀) = I_ef := div_mul_cancel₀ I_ef hden_f.ne'
      linear_combination -hθZ
    have hZt_h : dressedPartition4D G s β c_rect (boxHalf4D L_c)
        (fun U ↦ localPatchAction4D Φ U + K_tot_h U) = (1 + θ_h) * Z_h₀ := by
      unfold dressedPartition4D
      have hpt : ∀ U, dressedBoltzmann4D s β c_rect
          (fun U' ↦ localPatchAction4D Φ U' + K_tot_h U') U =
          (1 + θ_h) * dressedBoltzmann4D s β c_rect Kh₀ U := fun U ↦ by
        unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [K_tot_h, Kh₀]
        have hexp : c_rect * symanzikRectAction4D s U +
            (localPatchAction4D Φ U + (K_long_h U + R_wrap_h U + Real.log (1 + θ_h))) =
            (c_rect * symanzikRectAction4D s U +
              (localPatchAction4D Φ U + K_long_h U + R_wrap_h U)) + Real.log (1 + θ_h) := by ring
        rw [hexp, Real.exp_add, Real.exp_log h1θh_pos]; ring
      simp_rw [hpt]; exact integral_const_mul (1 + θ_h) _
    have hZt_f : dressedPartition4D G s β c_rect (boxFull4D L_c)
        (fun V ↦ localPatchAction4D Φ V + K_tot_f V) = (1 + θ_f) * Z_f₀ := by
      unfold dressedPartition4D
      have hpt : ∀ V, dressedBoltzmann4D s β c_rect
          (fun V' ↦ localPatchAction4D Φ V' + K_tot_f V') V =
          (1 + θ_f) * dressedBoltzmann4D s β c_rect Kf₀ V := fun V ↦ by
        unfold dressedBoltzmann4D symanzikPolymerTilt; dsimp only [K_tot_f, Kf₀]
        have hexp : c_rect * symanzikRectAction4D s V +
            (localPatchAction4D Φ V + (K_long_f V + R_wrap_f V + Real.log (1 + θ_f))) =
            (c_rect * symanzikRectAction4D s V +
              (localPatchAction4D Φ V + K_long_f V + R_wrap_f V)) + Real.log (1 + θ_f) := by ring
        rw [hexp, Real.exp_add, Real.exp_log h1θf_pos]; ring
      simp_rw [hpt]; exact integral_const_mul (1 + θ_f) _
    unfold GradedBridgeReduction4D.pairDefect dressedSwapDefect4D
    rw [hPh_int, hPf_int, hZt_h, hZt_f,
      Real.log_mul hz.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
      Real.log_mul (pow_pos hz 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne', Real.log_pow]
    push_cast; ring

/-- **M2 (`DressedUVTheory`):** Constructive dressed blocked gauge theory at scale `L_cur`,
    carrying its exact `GradedBridgeReduction4D.SideTheory G`, orthogonalized `(β_orth, c_rect)`
    couplings, `k`-step classical variational background patch correction `Φ_cl` (`Repair B`),
    range-`2` short-polymer patch potential `Φ_loc` (`SPLR4`), explicit coarse long-polymer
    (`span ≥ 3`, `0 ∈ γ`) potentials `(W_pin_h, W_pin_f)` bounded by `(K_poly_h, K_poly)` (`SPLR3`),
    and the Balaban additive small/large-field `z_full = z_half ^ 2` Boltzmann decomposition
    (`Repair A`, `#53`; `0` smuggled `ColdAt` or `swapDefect4D` predicates). -/
structure DressedUVTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_cur : ℕ) [NeZero L_cur] where
  sideTheory : GradedBridgeReduction4D.SideTheory G
  β_orth : ℝ
  c_rect : ℝ
  Φ_cl : (PatchLinkIdx 2 → G) → ℝ
  Φ_loc : (PatchLinkIdx 2 → G) → ℝ
  W_pin_h : Finset (Site4D (boxHalf4D L_cur)) → (Link4D (boxHalf4D L_cur) → G) → ℝ
  W_pin_f : Finset (Site4D (boxFull4D L_cur)) → (Link4D (boxFull4D L_cur) → G) → ℝ
  K_poly_h : Finset (Site4D (boxHalf4D L_cur)) → ℝ
  K_poly : Finset (Site4D (boxFull4D L_cur)) → ℝ
  hΦ_cl_cont : Continuous Φ_cl
  hΦ_cl_vac : Φ_cl (fun _ ↦ 1) = 0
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
  hE_h_nonneg : ∀ U, 0 ≤ E_lf_h U
  hE_f_nonneg : ∀ V, 0 ≤ E_lf_f V
  hR_h_vac : R_wrap_h (fun _ ↦ 1) = 0
  hdensity_half : ∀ U : Link4D (boxHalf4D L_cur) → G,
    (sideTheory L_cur).half U =
      z_half * dressedBoltzmann4D s_plaq (β_orth - 8 * c_rect) c_rect
        (fun U' ↦ localPatchAction4D (fun p ↦ β_orth * Φ_cl p + Φ_loc p) U' +
          pinnedLongPolymerAction4D W_pin_h U' + R_wrap_h U') U + E_lf_h U
  hdensity_full : ∀ V : Link4D (boxFull4D L_cur) → G,
    (sideTheory L_cur).full V =
      z_half ^ 2 * dressedBoltzmann4D s_plaq (β_orth - 8 * c_rect) c_rect
        (fun V' ↦ localPatchAction4D (fun p ↦ β_orth * Φ_cl p + Φ_loc p) V' +
          pinnedLongPolymerAction4D W_pin_f V' + R_wrap_f V') V + E_lf_f V

/-- Swap defect of a `DressedUVTheory` at side `M`. -/
def dressedTheoryDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_cur : ℕ} [NeZero L_cur] (T : DressedUVTheory G L_cur) (M : ℕ) [NeZero M] : ℝ :=
  GradedBridgeReduction4D.theoryDefect G T.sideTheory M

/-- **Exact `dressedSwapDefect4D` Bridge (`dressedTheoryDefect4D_eq_dressedSwapDefect4D`):**
    Absorbing the nonnegative large-field integral ratios `θ_h, θ_f ≥ 0` via `Real.log (1 + θ)` and
    cancelling `z_half` against `z_half ^ 2`, `dressedTheoryDefect4D G T L_cur` equals
    `dressedSwapDefect4D` at `β = T.β_orth - 8 * T.c_rect` (`#53` Repair A). -/
theorem dressedTheoryDefect4D_eq_dressedSwapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_cur : ℕ} [NeZero L_cur] (T : DressedUVTheory G L_cur) :
    let Φ_tot : (PatchLinkIdx 2 → G) → ℝ := fun p ↦ T.β_orth * T.Φ_cl p + T.Φ_loc p
    let Kh₀ : (Link4D (boxHalf4D L_cur) → G) → ℝ :=
      fun U ↦ localPatchAction4D Φ_tot U + pinnedLongPolymerAction4D T.W_pin_h U + T.R_wrap_h U
    let Kf₀ : (Link4D (boxFull4D L_cur) → G) → ℝ :=
      fun V ↦ localPatchAction4D Φ_tot V + pinnedLongPolymerAction4D T.W_pin_f V + T.R_wrap_f V
    let Z_h₀ := dressedPartition4D G T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect
      (boxHalf4D L_cur) Kh₀
    let Z_f₀ := dressedPartition4D G T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect
      (boxFull4D L_cur) Kf₀
    let θ_h := (∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur))) / (T.z_half * Z_h₀)
    let θ_f := (∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur))) / (T.z_half ^ 2 * Z_f₀)
    dressedTheoryDefect4D G T L_cur =
      dressedSwapDefect4D G T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect L_cur
        (fun U ↦ Kh₀ U + Real.log (1 + θ_h))
        (fun V ↦ Kf₀ V + Real.log (1 + θ_f)) := by
  intro Φ_tot Kh₀ Kf₀ Z_h₀ Z_f₀ θ_h θ_f
  have hΦ_tot : Continuous Φ_tot := (continuous_const.mul T.hΦ_cl_cont).add T.hΦ_cont
  have hKh₀ : Continuous Kh₀ :=
    ((continuous_localPatch4D hΦ_tot).add
      (continuous_pinnedLongPolymerAction4D T.hW_h_cont)).add T.hR_h_cont
  have hKf₀ : Continuous Kf₀ :=
    ((continuous_localPatch4D hΦ_tot).add
      (continuous_pinnedLongPolymerAction4D T.hW_f_cont)).add T.hR_f_cont
  have hBh_cont := continuous_dressedBoltzmann4D_of_cont G T.hs_cont
    (T.β_orth - 8 * T.c_rect) T.c_rect hKh₀
  have hBf_cont := continuous_dressedBoltzmann4D_of_cont G T.hs_cont
    (T.β_orth - 8 * T.c_rect) T.c_rect hKf₀
  have hZh₀_pos : 0 < Z_h₀ :=
    integral_pos_linkHaar4D G (boxHalf4D L_cur) hBh_cont (dressedBoltzmann4D_pos_pt _ _ _ _)
  have hZf₀_pos : 0 < Z_f₀ :=
    integral_pos_linkHaar4D G (boxFull4D L_cur) hBf_cont (dressedBoltzmann4D_pos_pt _ _ _ _)
  have hden_h : 0 < T.z_half * Z_h₀ := mul_pos T.hz_half_pos hZh₀_pos
  have hden_f : 0 < T.z_half ^ 2 * Z_f₀ := mul_pos (pow_pos T.hz_half_pos 2) hZf₀_pos
  have h1θh_pos : 0 < 1 + θ_h := by
    have hnn : 0 ≤ θ_h := div_nonneg (integral_nonneg T.hE_h_nonneg) hden_h.le
    linarith
  have h1θf_pos : 0 < 1 + θ_f := by
    have hnn : 0 ≤ θ_f := div_nonneg (integral_nonneg T.hE_f_nonneg) hden_f.le
    linarith
  have hh_eq : (∫ U, (T.sideTheory L_cur).half U ∂(linkHaar4D G (boxHalf4D L_cur))) =
      T.z_half * ((1 + θ_h) * Z_h₀) := by
    have hpt : ∀ U, (T.sideTheory L_cur).half U =
        T.z_half * dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect Kh₀ U +
          T.E_lf_h U := T.hdensity_half
    have hI1 : Integrable (fun U ↦ T.z_half *
        dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect Kh₀ U)
        (linkHaar4D G (boxHalf4D L_cur)) :=
      (continuous_const.mul hBh_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable T.E_lf_h (linkHaar4D G (boxHalf4D L_cur)) :=
      T.hE_h_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hpt]
    rw [integral_add hI1 hI2, integral_const_mul]
    change T.z_half * Z_h₀ + (∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur))) =
      T.z_half * ((1 + θ_h) * Z_h₀)
    have hθZ : θ_h * (T.z_half * Z_h₀) = ∫ U, T.E_lf_h U ∂(linkHaar4D G (boxHalf4D L_cur)) :=
      div_mul_cancel₀ _ hden_h.ne'
    linear_combination -hθZ
  have hf_eq : (∫ V, (T.sideTheory L_cur).full V ∂(linkHaar4D G (boxFull4D L_cur))) =
      T.z_half ^ 2 * ((1 + θ_f) * Z_f₀) := by
    have hpt : ∀ V, (T.sideTheory L_cur).full V =
        T.z_half ^ 2 * dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect Kf₀ V +
          T.E_lf_f V := T.hdensity_full
    have hI1 : Integrable (fun V ↦ T.z_half ^ 2 *
        dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect Kf₀ V)
        (linkHaar4D G (boxFull4D L_cur)) :=
      (continuous_const.mul hBf_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable T.E_lf_f (linkHaar4D G (boxFull4D L_cur)) :=
      T.hE_f_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hpt]
    rw [integral_add hI1 hI2, integral_const_mul]
    change T.z_half ^ 2 * Z_f₀ + (∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur))) =
      T.z_half ^ 2 * ((1 + θ_f) * Z_f₀)
    have hθZ : θ_f * (T.z_half ^ 2 * Z_f₀) =
        ∫ V, T.E_lf_f V ∂(linkHaar4D G (boxFull4D L_cur)) :=
      div_mul_cancel₀ _ hden_f.ne'
    linear_combination -hθZ
  have hZt_h : dressedPartition4D G T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect (boxHalf4D L_cur)
      (fun U ↦ Kh₀ U + Real.log (1 + θ_h)) = (1 + θ_h) * Z_h₀ := by
    unfold dressedPartition4D
    have hpt : ∀ U, dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect
        (fun U' ↦ Kh₀ U' + Real.log (1 + θ_h)) U =
        (1 + θ_h) * dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect Kh₀ U :=
      fun U ↦ by
        unfold dressedBoltzmann4D symanzikPolymerTilt
        rw [← add_assoc, Real.exp_add, Real.exp_log h1θh_pos]; ring
    simp_rw [hpt]; exact integral_const_mul (1 + θ_h) _
  have hZt_f : dressedPartition4D G T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect (boxFull4D L_cur)
      (fun V ↦ Kf₀ V + Real.log (1 + θ_f)) = (1 + θ_f) * Z_f₀ := by
    unfold dressedPartition4D
    have hpt : ∀ V, dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect
        (fun V' ↦ Kf₀ V' + Real.log (1 + θ_f)) V =
        (1 + θ_f) * dressedBoltzmann4D T.s_plaq (T.β_orth - 8 * T.c_rect) T.c_rect Kf₀ V :=
      fun V ↦ by
        unfold dressedBoltzmann4D symanzikPolymerTilt
        rw [← add_assoc, Real.exp_add, Real.exp_log h1θf_pos]; ring
    simp_rw [hpt]; exact integral_const_mul (1 + θ_f) _
  unfold dressedTheoryDefect4D GradedBridgeReduction4D.theoryDefect
    GradedBridgeReduction4D.pairDefect dressedSwapDefect4D
  rw [hh_eq, hf_eq, hZt_h, hZt_f,
    Real.log_mul T.hz_half_pos.ne' (mul_pos h1θh_pos hZh₀_pos).ne',
    Real.log_mul (pow_pos T.hz_half_pos 2).ne' (mul_pos h1θf_pos hZf₀_pos).ne', Real.log_pow]
  push_cast; ring

/-- Tube membership predicate pairing `KoteckyPreissSymanzikDress4D.DressedUVTube` on both
    `boxHalf4D` and `boxFull4D` with bounded range-`2` short-polymer supremum and
    `Measure.OscBound` (`0` `ColdAt` / `swapDefect4D` smuggling; `#44`). -/
def InDressedUVTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_cur : ℕ} [NeZero L_cur] (T : DressedUVTheory G L_cur) : Prop :=
  DressedUVTube (torusSpan4D (boxFull4D L_cur))
    (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV T.β_orth T.c_rect T.K_poly ∧
  DressedUVTube (torusSpan4D (boxHalf4D L_cur))
    (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV T.β_orth T.c_rect T.K_poly_h ∧
  (∀ p : PatchLinkIdx 2 → G,
    |T.Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))) ∧
  Aperanton.Measure.OscBound T.Φ_loc
    (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)))

/-- Bare Wilson gauge theory packaged as a `DressedUVTheory` (`c_rect = 0, Φ_cl = 0, Φ_loc = 0`,
    `W_pin = 0, K_poly = 0, z_half = 1, R_wrap = 0, E_lf = 0, sharpnesses = []`). -/
def bareWilsonDressedUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L_cur : ℕ) [NeZero L_cur] : DressedUVTheory G L_cur where
  sideTheory := GradedBridgeReduction4D.wilsonTheory G hs β
  β_orth := β
  c_rect := 0
  Φ_cl := fun _ ↦ 0
  Φ_loc := fun _ ↦ 0
  W_pin_h := fun _ _ ↦ 0
  W_pin_f := fun _ _ ↦ 0
  K_poly_h := fun _ ↦ 0
  K_poly := fun _ ↦ 0
  hΦ_cl_cont := continuous_const
  hΦ_cl_vac := rfl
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
  hβ_bare := hβ
  sharpnesses := []
  hsharp_pos := by intro _ h; cases h
  hpush := rfl
  hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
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
  hE_h_nonneg := fun _ ↦ le_rfl
  hE_f_nonneg := fun _ ↦ le_rfl
  hR_h_vac := rfl
  hdensity_half := fun U ↦ by
    change wilsonBoltzmann4D s β U = _
    unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D pinnedLongPolymerAction4D
    simp
  hdensity_full := fun V ↦ by
    change wilsonBoltzmann4D s β V = _
    unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D pinnedLongPolymerAction4D
    simp

/-- Exact swap-defect identity on `bareWilsonDressedUV`. -/
theorem dressedTheoryDefect4D_bareWilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L_cur : ℕ) [NeZero L_cur] (M : ℕ) [NeZero M] :
    dressedTheoryDefect4D G (bareWilsonDressedUV G hs hβ L_cur) M =
      swapDefect4D G s β M :=
  GradedBridgeReduction4D.theoryDefect_wilsonTheory G hs hβ M

private lemma zero_mem_coarsePolymerProj_imp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {γ : Finset (Site4D Nf)} (h0_f : (0 : Site4D Nf) ∈ γ) :
    (0 : Site4D Nc) ∈ coarsePolymerProj hNf γ := by
  have hc0 : coarseOfFineSite hNf (0 : Site4D Nf) = (0 : Site4D Nc) := by
    have hb0 : blockSite4D (Nf := Nf) (0 : Site4D Nc) (fun _ ↦ false) = (0 : Site4D Nf) := by
      rw [blockSite4D_zeroParity]
      funext μ; simp [dblSite4D]
    rw [← hb0, coarseOfFineSite_blockSite4D' hNf]
  exact hc0 ▸ Finset.mem_image_of_mem (coarseOfFineSite hNf) h0_f

private lemma continuous_reblock_W_pin
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [TopologicalSpace G] [One G]
    (hN : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {W_pin : Finset (Site4D Nf) → (Link4D Nf → G) → ℝ}
    (hW : ∀ γ, Continuous (W_pin γ)) (Γ_c : Finset (Site4D Nc)) :
    Continuous (fun V : Link4D Nc → G ↦
      reblockPolymerActivity hN 3
        (fun γ ↦ W_pin γ (treeEmbedCoarseConfig hN V)) Γ_c) := by
  unfold reblockPolymerActivity
  split_ifs
  · exact continuous_finsetSum _ fun γ _ ↦
      (hW γ).comp (continuous_treeEmbedCoarseConfig hN)
  · exact continuous_const

private lemma additive_core_density_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (β c_rect z : ℝ) (hz : 0 < z)
    (K₀ W_sf E_lf : (Link4D N → G) → ℝ)
    (hW_pos : ∀ U, 0 < W_sf U)
    (hsplit : ∀ U, W_sf U + E_lf U = (W_sf U + E_lf U))
    (U : Link4D N → G) :
    let base := dressedBoltzmann4D s β c_rect K₀
    let R := fun U' ↦ Real.log (W_sf U' / (z * base U'))
    W_sf U + E_lf U =
      z * dressedBoltzmann4D s β c_rect (fun U' ↦ K₀ U' + R U') U + E_lf U := by
  intro base R
  have hb_pos : 0 < base U := dressedBoltzmann4D_pos_pt s β c_rect K₀ U
  have hden_pos : 0 < z * base U := mul_pos hz hb_pos
  have hq_pos : 0 < W_sf U / (z * base U) := div_pos (hW_pos U) hden_pos
  have hmul : dressedBoltzmann4D s β c_rect (fun U' ↦ K₀ U' + R U') U =
      base U * Real.exp (R U) := by
    dsimp only [base]
    unfold dressedBoltzmann4D symanzikPolymerTilt
    rw [← add_assoc, Real.exp_add, mul_assoc]
  rw [hmul]
  dsimp only [R]
  rw [Real.exp_log hq_pos]
  have hcancel : z * (base U * (W_sf U / (z * base U))) = W_sf U := by
    field_simp [hden_pos.ne']
  exact (hsplit U).trans (by rw [hcancel])

/-- **M2 (`blockTheory`):** Exact single-step dressed covariant-stapled blocking from scale
    `2 * L_c` to scale `L_c` incorporating Repairs A, B, and C (`#53`):
    - **Repair A:** concrete `stepSmallFieldWeight` + `stepLargeFieldWeight` split over
      `smallFieldSet4D`;
    - **Repair B:** `1 / 4` dyadic contraction of `Φ_cl`;
    - **Repair C:** step-`k` Hasenfratz–Hasenfratz tadpole `-hhStepTadpole G L k` + `O(1 / β^2)`
      plaquette absorption into `β_orth'`. -/
def blockTheory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (T : DressedUVTheory G (2 * L_c)) : DressedUVTheory G L_c :=
  let a := max (aBlockUV * T.β_orth) 1
  let Δ₁ := oneLoopBetaShift2 G L
  let c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  let c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  let hNh := boxHalf4D_double_eq L_c
  let hNf := boxFull4D_double_eq L_c
  let ST' := GradedBridgeReduction4D.blockTheory G T.hs_cont a T.sideTheory
  let β_orth' := T.β_orth - Δ₁ - hhStepTadpole G L T.sharpnesses.length -
    c₂ / T.β_orth + (1 / 4 : ℝ) * T.c_rect / T.β_orth
  let c_rect' := (1 / 4 : ℝ) * T.c_rect - (1 / 24 : ℝ) * Δ₁ / T.β_orth
  let Φ_cl' : (PatchLinkIdx 2 → G) → ℝ := fun p ↦ (1 / 4 : ℝ) * T.Φ_cl p
  let W_emb_f : Finset (Site4D (boxFull4D (2 * L_c))) → (Link4D (boxFull4D L_c) → G) → ℝ :=
    fun γ V ↦ T.W_pin_f γ (treeEmbedCoarseConfig hNf V)
  let Φ_loc' : (PatchLinkIdx 2 → G) → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * T.Φ_loc p + (1 / 4 : ℝ) * shortPolymerToPatch4D 2 hNf W_emb_f p
  let W_pin_h' : Finset (Site4D (boxHalf4D L_c)) → (Link4D (boxHalf4D L_c) → G) → ℝ :=
    fun Γ_h U ↦ reblockPolymerActivity hNh 3
      (fun γ ↦ T.W_pin_h γ (treeEmbedCoarseConfig hNh U)) Γ_h
  let W_pin_f' : Finset (Site4D (boxFull4D L_c)) → (Link4D (boxFull4D L_c) → G) → ℝ :=
    fun Γ_c V ↦ reblockPolymerActivity hNf 3 (fun γ ↦ W_emb_f γ V) Γ_c
  let K_poly_h' : Finset (Site4D (boxHalf4D L_c)) → ℝ :=
    fun Γ_h ↦ reblockPolymerActivity hNh 3 T.K_poly_h Γ_h +
      kpPinnedMajorant (peierlsPolymerSys (boxHalf4D L_c))
        (peierlsNucleation G L (boxHalf4D L_c) (boxHalf4D (2 * L_c)) T.β_orth) 1 Γ_h
  let K_poly' : Finset (Site4D (boxFull4D L_c)) → ℝ :=
    fun Γ_c ↦ reblockPolymerActivity hNf 3 T.K_poly Γ_c +
      kpPinnedMajorant (peierlsPolymerSys (boxFull4D L_c))
        (peierlsNucleation G L (boxFull4D L_c) (boxFull4D (2 * L_c)) T.β_orth) 1 Γ_c
  let hΦ_cl'_cont : Continuous Φ_cl' := continuous_const.mul T.hΦ_cl_cont
  let hΦ'_cont : Continuous Φ_loc' :=
    (continuous_const.mul T.hΦ_cont).add
      (continuous_const.mul
        (continuous_shortPolymerToPatch4D 2 hNf
          fun γ ↦ (T.hW_f_cont γ).comp (continuous_treeEmbedCoarseConfig hNf)))
  let hW_h'_cont : ∀ Γ_h, Continuous (W_pin_h' Γ_h) := continuous_reblock_W_pin hNh T.hW_h_cont
  let hW_f'_cont : ∀ Γ_c, Continuous (W_pin_f' Γ_c) := continuous_reblock_W_pin hNf T.hW_f_cont
  let Φ_tot' : (PatchLinkIdx 2 → G) → ℝ := fun p ↦ β_orth' * Φ_cl' p + Φ_loc' p
  let Kh₀' : (Link4D (boxHalf4D L_c) → G) → ℝ :=
    fun U ↦ localPatchAction4D Φ_tot' U + pinnedLongPolymerAction4D W_pin_h' U
  let base_h := dressedBoltzmann4D T.s_plaq (β_orth' - 8 * c_rect') c_rect' Kh₀'
  let base_f := dressedBoltzmann4D T.s_plaq (β_orth' - 8 * c_rect') c_rect'
    (fun V ↦ localPatchAction4D Φ_tot' V + pinnedLongPolymerAction4D W_pin_f' V)
  let hST'_pos : ∀ (M : ℕ) [NeZero M],
      (∀ U, 0 < (ST' M).half U) ∧ (∀ V, 0 < (ST' M).full V) :=
    fun M _ ↦ blockPair_pos G T.hs_cont a (T.hside_pos (2 * M)).1 (T.hside_pos (2 * M)).2
  let W_sf_h := stepSmallFieldWeight G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
    T.s_plaq a (T.sideTheory (2 * L_c)).half
  let E_lf_h' := stepLargeFieldWeight G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
    T.s_plaq a (T.sideTheory (2 * L_c)).half
  let W_sf_f := stepSmallFieldWeight G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
    T.s_plaq a (T.sideTheory (2 * L_c)).full
  let E_lf_f' := stepLargeFieldWeight G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
    T.s_plaq a (T.sideTheory (2 * L_c)).full
  let hpr_h := stepSmallLarge_props G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
    T.hs_cont a (T.sideTheory (2 * L_c)).half_cont (T.hside_pos (2 * L_c)).1
  let hpr_f := stepSmallLarge_props G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
    T.hs_cont a (T.sideTheory (2 * L_c)).full_cont (T.hside_pos (2 * L_c)).2
  let z_half' : ℝ := W_sf_h (fun _ ↦ 1) / base_h (fun _ ↦ 1)
  let hz_half'_pos : 0 < z_half' :=
    div_pos (hpr_h.2.2.1 (fun _ ↦ 1)) (dressedBoltzmann4D_pos_pt _ _ _ _ _)
  let R_h' : (Link4D (boxHalf4D L_c) → G) → ℝ :=
    fun U ↦ Real.log (W_sf_h U / (z_half' * base_h U))
  let R_f' : (Link4D (boxFull4D L_c) → G) → ℝ :=
    fun V ↦ Real.log (W_sf_f V / (z_half' ^ 2 * base_f V))
  { sideTheory := ST'
    β_orth := β_orth'
    c_rect := c_rect'
    Φ_cl := Φ_cl'
    Φ_loc := Φ_loc'
    W_pin_h := W_pin_h'
    W_pin_f := W_pin_f'
    K_poly_h := K_poly_h'
    K_poly := K_poly'
    hΦ_cl_cont := hΦ_cl'_cont
    hΦ_cl_vac := by dsimp [Φ_cl']; rw [T.hΦ_cl_vac, mul_zero]
    hΦ_cont := hΦ'_cont
    hW_h_cont := hW_h'_cont
    hW_f_cont := hW_f'_cont
    hW_h_long := fun Γ_h hlt U ↦ by
      have hnot : ¬ (3 ≤ torusSpan4D (boxHalf4D L_c) Γ_h) := not_le.mpr hlt
      simp [W_pin_h', reblockPolymerActivity, hnot]
    hW_f_long := fun Γ_c hlt V ↦ by
      have hnot : ¬ (3 ≤ torusSpan4D (boxFull4D L_c) Γ_c) := not_le.mpr hlt
      simp [W_pin_f', reblockPolymerActivity, hnot]
    hW_h_pinned := fun Γ_h h0 U ↦ by
      dsimp only [W_pin_h', reblockPolymerActivity]
      split_ifs with h3
      · refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hproj : coarsePolymerProj hNh γ = Γ_h := (Finset.mem_filter.mp hγ).2
        exact T.hW_h_pinned γ (fun hm ↦ h0 (hproj ▸ zero_mem_coarsePolymerProj_imp hNh hm)) _
      · rfl
    hW_f_pinned := fun Γ_c h0 V ↦ by
      dsimp only [W_pin_f', reblockPolymerActivity]
      split_ifs with h3
      · refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hproj : coarsePolymerProj hNf γ = Γ_c := (Finset.mem_filter.mp hγ).2
        exact T.hW_f_pinned γ (fun hm ↦ h0 (hproj ▸ zero_mem_coarsePolymerProj_imp hNf hm)) _
      · rfl
    hK_h_nonneg := fun Γ_h ↦ by
      dsimp only [K_poly_h']
      refine add_nonneg ?_ ?_
      · unfold reblockPolymerActivity; split_ifs
        · exact Finset.sum_nonneg fun γ _ ↦ T.hK_h_nonneg γ
        · exact le_rfl
      · unfold kpPinnedMajorant; split_ifs
        · exact kpMajorant_nonneg _ _ 1 Γ_h
        · exact le_rfl
    hK_h_pinned := fun Γ_h h0 ↦ by
      dsimp only [K_poly_h']
      have h1 : reblockPolymerActivity hNh 3 T.K_poly_h Γ_h = 0 := by
        unfold reblockPolymerActivity; split_ifs
        · refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          have hproj : coarsePolymerProj hNh γ = Γ_h := (Finset.mem_filter.mp hγ).2
          exact T.hK_h_pinned γ fun hm ↦ h0 (hproj ▸ zero_mem_coarsePolymerProj_imp hNh hm)
        · rfl
      have h2 : kpPinnedMajorant (peierlsPolymerSys (boxHalf4D L_c))
          (peierlsNucleation G L (boxHalf4D L_c) (boxHalf4D (2 * L_c)) T.β_orth) 1 Γ_h = 0 := by
        simp [kpPinnedMajorant, h0]
      rw [h1, h2, add_zero]
    hW_h_le_K := fun Γ_h U ↦ by
      dsimp only [W_pin_h', K_poly_h']
      have hreb_le : |reblockPolymerActivity hNh 3
          (fun γ ↦ T.W_pin_h γ (treeEmbedCoarseConfig hNh U)) Γ_h| ≤
          reblockPolymerActivity hNh 3 T.K_poly_h Γ_h := by
        unfold reblockPolymerActivity; split_ifs
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ T.hW_h_le_K γ _)
        · simp
      have hkp_nn : 0 ≤ kpPinnedMajorant (peierlsPolymerSys (boxHalf4D L_c))
          (peierlsNucleation G L (boxHalf4D L_c) (boxHalf4D (2 * L_c)) T.β_orth) 1 Γ_h := by
        unfold kpPinnedMajorant; split_ifs
        · exact kpMajorant_nonneg _ _ 1 Γ_h
        · exact le_rfl
      linarith
    hK_nonneg := fun Γ_c ↦ by
      dsimp only [K_poly']
      refine add_nonneg ?_ ?_
      · unfold reblockPolymerActivity; split_ifs
        · exact Finset.sum_nonneg fun γ _ ↦ T.hK_nonneg γ
        · exact le_rfl
      · unfold kpPinnedMajorant; split_ifs
        · exact kpMajorant_nonneg _ _ 1 Γ_c
        · exact le_rfl
    hK_pinned := fun Γ_c h0 ↦ by
      dsimp only [K_poly']
      have h1 : reblockPolymerActivity hNf 3 T.K_poly Γ_c = 0 := by
        unfold reblockPolymerActivity; split_ifs
        · refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          have hproj : coarsePolymerProj hNf γ = Γ_c := (Finset.mem_filter.mp hγ).2
          exact T.hK_pinned γ fun hm ↦ h0 (hproj ▸ zero_mem_coarsePolymerProj_imp hNf hm)
        · rfl
      have h2 : kpPinnedMajorant (peierlsPolymerSys (boxFull4D L_c))
          (peierlsNucleation G L (boxFull4D L_c) (boxFull4D (2 * L_c)) T.β_orth) 1 Γ_c = 0 := by
        simp [kpPinnedMajorant, h0]
      rw [h1, h2, add_zero]
    hW_f_le_K := fun Γ_c V ↦ by
      dsimp only [W_pin_f', K_poly']
      have hreb_le : |reblockPolymerActivity hNf 3 (fun γ ↦ W_emb_f γ V) Γ_c| ≤
          reblockPolymerActivity hNf 3 T.K_poly Γ_c := by
        unfold reblockPolymerActivity; split_ifs
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ T.hW_f_le_K γ _)
        · simp
      have hkp_nn : 0 ≤ kpPinnedMajorant (peierlsPolymerSys (boxFull4D L_c))
          (peierlsNucleation G L (boxFull4D L_c) (boxFull4D (2 * L_c)) T.β_orth) 1 Γ_c := by
        unfold kpPinnedMajorant; split_ifs
        · exact kpMajorant_nonneg _ _ 1 Γ_c
        · exact le_rfl
      linarith
    s_plaq := T.s_plaq
    hs_cont := T.hs_cont
    β_bare := T.β_bare
    hβ_bare := T.hβ_bare
    sharpnesses := T.sharpnesses ++ [a]
    hsharp_pos := fun x hx ↦ by
      rcases List.mem_append.mp hx with hmem | hsingle
      · exact T.hsharp_pos x hmem
      · rw [List.mem_singleton.mp hsingle]
        exact lt_of_lt_of_le one_pos (le_max_right _ _)
    hpush := by rw [append_blockAlong_eq G T.hs_cont T.sharpnesses a, ← T.hpush]
    hside_pos := hST'_pos
    z_half := z_half'
    hz_half_pos := hz_half'_pos
    R_wrap_h := R_h'
    R_wrap_f := R_f'
    E_lf_h := E_lf_h'
    E_lf_f := E_lf_f'
    hR_h_cont := by
      have hbh_cont : Continuous base_h :=
        continuous_dressedBoltzmann4D_of_cont G T.hs_cont _ _
          ((continuous_localPatch4D ((continuous_const.mul hΦ_cl'_cont).add hΦ'_cont)).add
            (continuous_pinnedLongPolymerAction4D hW_h'_cont))
      exact continuous_log_of_pos
        (hpr_h.1.div (continuous_const.mul hbh_cont)
          fun U ↦ (mul_pos hz_half'_pos (dressedBoltzmann4D_pos_pt _ _ _ _ U)).ne')
        fun U ↦ div_pos (hpr_h.2.2.1 U) (mul_pos hz_half'_pos (dressedBoltzmann4D_pos_pt _ _ _ _ U))
    hR_f_cont := by
      have hbf_cont : Continuous base_f :=
        continuous_dressedBoltzmann4D_of_cont G T.hs_cont _ _
          ((continuous_localPatch4D ((continuous_const.mul hΦ_cl'_cont).add hΦ'_cont)).add
            (continuous_pinnedLongPolymerAction4D hW_f'_cont))
      exact continuous_log_of_pos
        (hpr_f.1.div (continuous_const.mul hbf_cont)
          fun V ↦ (mul_pos (pow_pos hz_half'_pos 2) (dressedBoltzmann4D_pos_pt _ _ _ _ V)).ne')
        fun V ↦ div_pos (hpr_f.2.2.1 V)
          (mul_pos (pow_pos hz_half'_pos 2) (dressedBoltzmann4D_pos_pt _ _ _ _ V))
    hE_h_cont := hpr_h.2.1
    hE_f_cont := hpr_f.2.1
    hE_h_nonneg := hpr_h.2.2.2.1
    hE_f_nonneg := hpr_f.2.2.2.1
    hR_h_vac := by
      dsimp only [R_h', z_half']
      have hb_ne : base_h (fun _ ↦ 1) ≠ 0 := (dressedBoltzmann4D_pos_pt _ _ _ _ _).ne'
      have hw_ne : W_sf_h (fun _ ↦ 1) ≠ 0 := (hpr_h.2.2.1 _).ne'
      have h1 : W_sf_h (fun _ ↦ 1) /
          (W_sf_h (fun _ ↦ 1) / base_h (fun _ ↦ 1) * base_h (fun _ ↦ 1)) = 1 := by
        field_simp [hb_ne, hw_ne]
      rw [h1, Real.log_one]
    hdensity_half := fun U ↦ by
      have hsp := hpr_h.2.2.2.2 U
      change (∫ U', stapledBlockKer G T.s_plaq a U' U * (T.sideTheory (2 * L_c)).half U'
        ∂(linkHaar4D G (boxHalf4D (2 * L_c)))) = _
      rw [hsp]
      exact additive_core_density_eq T.s_plaq (β_orth' - 8 * c_rect') c_rect' z_half' hz_half'_pos
        Kh₀' W_sf_h E_lf_h' hpr_h.2.2.1 (fun _ ↦ rfl) U
    hdensity_full := fun V ↦ by
      have hsp := hpr_f.2.2.2.2 V
      change (∫ V', stapledBlockKer G T.s_plaq a V' V * (T.sideTheory (2 * L_c)).full V'
        ∂(linkHaar4D G (boxFull4D (2 * L_c)))) = _
      rw [hsp]
      exact additive_core_density_eq T.s_plaq (β_orth' - 8 * c_rect') c_rect' (z_half' ^ 2)
        (pow_pos hz_half'_pos 2)
        (fun V' ↦ localPatchAction4D Φ_tot' V' + pinnedLongPolymerAction4D W_pin_f' V')
        W_sf_f E_lf_f' hpr_f.2.2.1 (fun _ ↦ rfl) V }

/-- **M2 (`dressedTheoryDefect_blockTheory_eq`):** Exact zero-loss swap-defect conservation
    (`ε_j = 0`) across `DressedBlockedTheory4D.blockTheory`. -/
theorem dressedTheoryDefect_blockTheory_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (T : DressedUVTheory G (2 * L_c))
    (M : ℕ) [NeZero M] :
    dressedTheoryDefect4D G (blockTheory G L T) M =
      dressedTheoryDefect4D G T (2 * M) :=
  GradedBridgeReduction4D.theoryDefect_blockTheory G T.hs_cont
    (max (aBlockUV * T.β_orth) 1) T.sideTheory M

/-- Full-torus Kotecký–Preiss condition across all coarse cells `x : Site4D Nc` and origin-pinned
    Banach bound for `kpPinnedMajorant`. -/
theorem peierlsNucleation_kp_and_pinned_banach
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β : ℝ} (hβ : betaUVFloor G L ≤ β) :
    let P := peierlsPolymerSys Nc
    let Φ := peierlsNucleation G L Nc Nf β
    (∀ γ₀ : Finset (Site4D Nc),
      (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀) ∧
    PerturbativeUVDriftCone4D.polymerBanachNorm PerturbativeUVDriftCone4D.kappaBanachUV
        (torusSpan4D Nc) (kpPinnedMajorant P Φ 1) ≤
      cKpUV G L * Real.exp (-(cLfUV * β)) := by
  intro P Φ
  obtain ⟨hfloor4, _, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ1 : 1 ≤ β := by linarith
  have hβ_log : 2 * Real.log (cKpUV G L + 1) ≤ β := le_trans (le_max_right _ _) hβ
  have hcell_bd : ∀ x : Site4D Nc,
      ‖Φ {x}‖ * Real.exp (P.a {x}) ≤ cKpUV G L * Real.exp (-(cLfUV * β)) := fun x ↦ by
    have hspec := (Classical.choose_spec (block2_largeField_wilsonProb4D_le L one_pos)).2 hNf hβ1 x
    have hnn : 0 ≤ peierlsCellProb G L Nc Nf β x := le_max_right _ _
    have hle : peierlsCellProb G L Nc Nf β x ≤ cPeierlsUV G L * Real.exp (-(cLfUV * β)) := by
      have hCp : 0 < cPeierlsUV G L :=
        (Classical.choose_spec (block2_largeField_wilsonProb4D_le L one_pos)).1
      have he : -(cLfUV * β) = -(1 / 2) * β := by unfold cLfUV; ring
      unfold peierlsCellProb
      refine max_le ?_ (mul_pos hCp (Real.exp_pos _)).le
      rw [he]
      exact hspec
    have ha1 : P.a {x} = 1 := by simp [P, peierlsPolymerSys]
    have hφ1 : ‖Φ {x}‖ = peierlsCellProb G L Nc Nf β x := by
      simp [Φ, peierlsNucleation, Complex.norm_real, abs_of_nonneg hnn]
    rw [hφ1, ha1]
    calc peierlsCellProb G L Nc Nf β x * Real.exp 1
        ≤ (cPeierlsUV G L * Real.exp (-(cLfUV * β))) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos 1).le
      _ = cKpUV G L * Real.exp (-(cLfUV * β)) := by unfold cKpUV; ring
  have hcap1 : cKpUV G L * Real.exp (-(cLfUV * β)) ≤ 1 := by
    have hlog_le : Real.log (cKpUV G L + 1) ≤ cLfUV * β := by unfold cLfUV; linarith
    have hexp_ge : cKpUV G L + 1 ≤ Real.exp (cLfUV * β) := by
      rw [← Real.exp_log (by linarith : 0 < cKpUV G L + 1)]
      exact Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_neg]
    exact mul_inv_le_one_of_le₀ (by linarith) (Real.exp_pos _).le
  have hKP : ∀ γ₀ : Finset (Site4D Nc),
      (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀ := fun γ₀ ↦ by
    let T_img : Finset (Finset (Site4D Nc)) := γ₀.image fun x ↦ {x}
    have hsub : T_img ⊆ P.incompat γ₀ := by
      intro γ hγ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hγ
      simp only [P, peierlsPolymerSys, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton_self x⟩⟩
    have hzero : ∀ γ ∈ P.incompat γ₀, γ ∉ T_img → ‖Φ γ‖ * Real.exp (P.a γ) = 0 := by
      intro γ hγ hnot
      by_cases hc : γ.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hγ).2
        have hyx : y = x := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).2
        have hx0 : x ∈ γ₀ := hyx ▸ (Finset.mem_inter.mp hy).1
        exact absurd (Finset.mem_image_of_mem _ hx0) hnot
      · simp [Φ, peierlsNucleation, hc]
    rw [← Finset.sum_subset hsub hzero,
      Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    calc (∑ x ∈ γ₀, ‖Φ {x}‖ * Real.exp (P.a {x}))
        ≤ ∑ _x ∈ γ₀, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ (hcell_bd x).trans hcap1
      _ = P.a γ₀ := by simp [P, peierlsPolymerSys]
  refine ⟨hKP, ?_⟩
  unfold PerturbativeUVDriftCone4D.polymerBanachNorm
  rw [Finset.sum_eq_single {(0 : Site4D Nc)}]
  · have hspan0 : torusSpan4D Nc {(0 : Site4D Nc)} = 0 := by
      unfold torusSpan4D torusPairDist4D torusTimeDist; simp
    have hpin0 : kpPinnedMajorant P Φ 1 {(0 : Site4D Nc)} = kpMajorant P Φ 1 {(0 : Site4D Nc)} :=
      by simp [kpPinnedMajorant]
    rw [hpin0, abs_of_nonneg (kpMajorant_nonneg P Φ 1 _), hspan0, Nat.cast_zero,
      mul_zero, Real.exp_zero, mul_one]
    exact (kp_pinned_depth_bound P Φ hKP 1 {(0 : Site4D Nc)}).trans (hcell_bd 0)
  · intro γ _ hne
    by_cases h0 : (0 : Site4D Nc) ∈ γ
    · have hc_ne : γ.card ≠ 1 := by
        intro hc1
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
        have hx : x = 0 := (Finset.mem_singleton.mp h0).symm
        exact hne (by rw [hx])
      have hφ0 : ‖Φ γ‖ = 0 := by simp [Φ, peierlsNucleation, hc_ne]
      simp [kpPinnedMajorant, h0, kpMajorant, hφ0]
    · simp [kpPinnedMajorant, h0]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma dressedUVTube_pinned_reblock_step
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β_min C_rect C_kp c_lf : ℝ}
    (hβ_min : 0 < β_min) (hC_rect : 0 ≤ C_rect) (hC_kp : 0 ≤ C_kp)
    {β c_rect β' δ_rect : ℝ}
    {K_old : Finset (Site4D Nf) → ℝ}
    {K_pin_new : Finset (Site4D Nc) → ℝ}
    (htube : DressedUVTube (torusSpan4D Nf) β_min C_rect C_kp c_lf β c_rect K_old)
    (hβ'_floor : β_min ≤ β')
    (hβ'_le : β' ≤ 2 * β)
    (hδ_rect : |δ_rect| ≤ C_rect / β)
    (hc_lf : 0 ≤ c_lf)
    (hpin_bd : PerturbativeUVDriftCone4D.polymerBanachNorm PerturbativeUVDriftCone4D.kappaBanachUV
        (torusSpan4D Nc) K_pin_new ≤
      C_kp * Real.exp (-(c_lf * β))) :
    DressedUVTube (torusSpan4D Nc) β_min C_rect C_kp c_lf β' ((1 / 4 : ℝ) * c_rect + δ_rect)
      (fun γ ↦ reblockPolymerActivity hNf 3 K_old γ + K_pin_new γ) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ_min htube.hβ_floor
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ_min hβ'_floor
  have hratio : 1 / β ≤ 2 / β' := by rw [div_le_div_iff₀ hβ_pos hβ'_pos]; linarith
  have hrect_new : |(1 / 4 : ℝ) * c_rect + δ_rect| ≤ 4 * C_rect / β' := by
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
  have htri := PerturbativeUVDriftCone4D.polymerBanachNorm_triangle
    PerturbativeUVDriftCone4D.kappaBanachUV
    (torusSpan4D Nc) (reblockPolymerActivity hNf 3 K_old) K_pin_new
  have hreb := (polymerBanachNorm_reblock_le_half hNf K_old).2
  have hexp_le : Real.exp (-(c_lf * β)) ≤ Real.exp (-(c_lf * β_min)) :=
    Real.exp_le_exp.mpr (by nlinarith [htube.hβ_floor])
  have hpoly_new : PerturbativeUVDriftCone4D.polymerBanachNorm
      PerturbativeUVDriftCone4D.kappaBanachUV (torusSpan4D Nc)
      (fun γ ↦ reblockPolymerActivity hNf 3 K_old γ + K_pin_new γ) ≤
      2 * C_kp * Real.exp (-(c_lf * β_min)) := by
    nlinarith [htube.hpoly_bound, mul_le_mul_of_nonneg_left hexp_le hC_kp]
  exact ⟨hβ'_floor, hrect_new, hpoly_new⟩

private lemma log_two_gt_half_and_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_half
  · rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

/-- **M2 (`blockTheory_step_dressedTube`):**
    Internalizes all five free dynamical step outputs (`hβ'_floor`, `hβ'_le`, `hδ_rect`, full-torus
    `hKP`, `hnew_peierls`) of `dressedUVTube_lattice_reblock_step` plus `SPLR4` range-`2`
    short-polymer supremum/`OscBound` conservation and `z_full = z_half ^ 2` density propagation
    on the tube domain `(hLc, htube, hβ_step)`. -/
theorem blockTheory_step_dressedTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (hLc : 4 ≤ L_c)
    (T : DressedUVTheory G (2 * L_c))
    (htube : InDressedUVTube G L T)
    (hβ_step : betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ T.β_orth) :
    InDressedUVTube G L (blockTheory G L T) ∧
    (blockTheory G L T).β_orth < T.β_orth ∧
    |(blockTheory G L T).β_orth -
      (T.β_orth - oneLoopBetaShift2 G L - hhStepTadpole G L T.sharpnesses.length -
        (51 / 121 : ℝ) * (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 *
          Real.log 2 / T.β_orth)| ≤
      cTwoLoopRemUV G L / T.β_orth ^ 2 ∧
    dressedTheoryDefect4D G (blockTheory G L T) L_c =
      dressedTheoryDefect4D G T (2 * L_c) := by
  set Δ₁ := oneLoopBetaShift2 G L
  set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  set c_tad := hhStepTadpole G L T.sharpnesses.length
  have hc₁_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hΔ₁_eq : Δ₁ = c₁ * Real.log 2 := by
    have h := (oneLoopSlope_and_dyadicStep_pos G L).2.2.2
    unfold Δ₁ oneLoopBetaShift2
    rw [← h]; rfl
  obtain ⟨hln_lo, _⟩ := log_two_gt_half_and_lt_one
  have hΔ₁_pos : 0 < Δ₁ := by rw [hΔ₁_eq]; positivity
  obtain ⟨htad_pos, htad_ub⟩ := (hhStepTadpole_pos_and_hasSum G L).1 T.sharpnesses.length
  obtain ⟨hfloor4, hfloor_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_floor : betaUVFloor G L ≤ T.β_orth := htube.1.hβ_floor
  have hβ_ge4 : 4 ≤ T.β_orth := le_trans hfloor4 hβ_floor
  have hβ_pos : 0 < T.β_orth := by linarith
  have hβ_ge8Δ : 8 * Δ₁ ≤ T.β_orth :=
    le_trans (le_trans (le_max_right 4 _) (le_max_left _ _)) hβ_floor
  have hrem_abs : |(1 / 4 : ℝ) * T.c_rect / T.β_orth| ≤ cTwoLoopRemUV G L / T.β_orth ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hβ_pos]
    have hcr := htube.1.hrect_bound
    calc (1 / 4 : ℝ) * |T.c_rect| / T.β_orth
        ≤ (1 / 4 : ℝ) * (4 * cRectGenUV G L / T.β_orth) / T.β_orth :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcr (by norm_num)) hβ_pos.le
      _ = cTwoLoopRemUV G L / T.β_orth ^ 2 := by unfold cTwoLoopRemUV; ring
  have hc1_lt_2Δ : c₁ < 2 * Δ₁ := by rw [hΔ₁_eq]; nlinarith
  have hc2_lt : c₂ ≤ Δ₁ ^ 2 := by
    have : c₂ = (51 / 121 : ℝ) * c₁ * Δ₁ := by dsimp [c₂]; rw [hΔ₁_eq]; ring
    rw [this]; nlinarith
  have hc2_div : c₂ / T.β_orth ≤ (1 / 8 : ℝ) * Δ₁ := by
    rw [div_le_iff₀ hβ_pos]; nlinarith
  have hrem_le_Δ : cTwoLoopRemUV G L / T.β_orth ^ 2 ≤ (1 / 4 : ℝ) * Δ₁ := by
    change Δ₁ / T.β_orth ^ 2 ≤ (1 / 4 : ℝ) * Δ₁
    rw [div_le_iff₀ (sq_pos_of_pos hβ_pos)]
    nlinarith [mul_le_mul hβ_ge4 hβ_ge4 (by norm_num) hβ_pos.le]
  have hrem_val : (blockTheory G L T).β_orth - (T.β_orth - Δ₁ - c_tad - c₂ / T.β_orth) =
      (1 / 4 : ℝ) * T.c_rect / T.β_orth := by
    unfold blockTheory; dsimp only [c_tad]; ring
  have hdrift : |(blockTheory G L T).β_orth - (T.β_orth - Δ₁ - c_tad - c₂ / T.β_orth)| ≤
      cTwoLoopRemUV G L / T.β_orth ^ 2 := hrem_val ▸ hrem_abs
  have hdrift_lu := abs_le.mp hdrift
  have hc2_nn : 0 ≤ c₂ / T.β_orth := by dsimp [c₂]; positivity
  have hβ'_floor : betaUVFloor G L ≤ (blockTheory G L T).β_orth := by
    linarith [hdrift_lu.1, htad_ub]
  have hβ'_lt : (blockTheory G L T).β_orth < T.β_orth := by
    linarith [hdrift_lu.2, htad_pos]
  have hβ'_le : (blockTheory G L T).β_orth ≤ 2 * T.β_orth := by linarith
  have hδ_rect : |-(1 / 24 : ℝ) * Δ₁ / T.β_orth| ≤ cRectGenUV G L / T.β_orth := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24),
      abs_of_pos hΔ₁_pos, abs_of_pos hβ_pos]
    unfold cRectGenUV
    exact div_le_div_of_nonneg_right (by linarith) hβ_pos.le
  have hNh := boxHalf4D_double_eq L_c
  have hNf := boxFull4D_double_eq L_c
  obtain ⟨_, hpin_peierls⟩ :=
    peierlsNucleation_kp_and_pinned_banach G L hNf hβ_floor
  obtain ⟨_, hpin_peierls_h⟩ :=
    peierlsNucleation_kp_and_pinned_banach G L hNh hβ_floor
  have hc_eq : (blockTheory G L T).c_rect =
      (1 / 4 : ℝ) * T.c_rect + (-(1 / 24 : ℝ) * Δ₁ / T.β_orth) := by
    unfold blockTheory; dsimp only; ring
  have htube_core : DressedUVTube (torusSpan4D (boxFull4D L_c))
      (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV
      (blockTheory G L T).β_orth (blockTheory G L T).c_rect (blockTheory G L T).K_poly := by
    rw [hc_eq]
    exact dressedUVTube_pinned_reblock_step hNf hfloor_pos hΔ₁_pos.le hCkp_pos.le
      htube.1 hβ'_floor hβ'_le hδ_rect (by unfold cLfUV; positivity) hpin_peierls
  have htube_core_h : DressedUVTube (torusSpan4D (boxHalf4D L_c))
      (betaUVFloor G L) (cRectGenUV G L) (cKpUV G L) cLfUV
      (blockTheory G L T).β_orth (blockTheory G L T).c_rect (blockTheory G L T).K_poly_h := by
    rw [hc_eq]
    exact dressedUVTube_pinned_reblock_step hNh hfloor_pos hΔ₁_pos.le hCkp_pos.le
      htube.2.1 hβ'_floor hβ'_le hδ_rect (by unfold cLfUV; positivity) hpin_peierls_h
  have hNc7 : ∀ μ : Fin 4, 3 * 2 + 1 ≤ boxFull4D L_c μ := fun μ ↦ by
    fin_cases μ <;> (change 7 ≤ 2 * L_c; omega)
  let W_emb_f : Finset (Site4D (boxFull4D (2 * L_c))) → (Link4D (boxFull4D L_c) → G) → ℝ :=
    fun γ V ↦ T.W_pin_f γ (treeEmbedCoarseConfig hNf V)
  have hshort := shortPolymerToPatch4D_sup_and_osc_le (G := G) (r₀ := 2) hNc7 hNf
    W_emb_f T.K_poly (fun γ V ↦ (T.hW_f_le_K γ _).trans (le_abs_self _))
  have hΦ'_bd : ∀ p : PatchLinkIdx 2 → G,
      |(blockTheory G L T).Φ_loc p| ≤
        4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) := fun p ↦ by
    have hsp : |shortPolymerToPatch4D 2 hNf W_emb_f p| ≤
        2 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
      (hshort.2.1 p).trans (hshort.2.2.2.1.trans htube.1.hpoly_bound)
    have htp := htube.2.2.1 p
    calc |(1 / 2 : ℝ) * T.Φ_loc p + (1 / 4 : ℝ) * shortPolymerToPatch4D 2 hNf W_emb_f p|
        ≤ |(1 / 2 : ℝ) * T.Φ_loc p| + |(1 / 4 : ℝ) * shortPolymerToPatch4D 2 hNf W_emb_f p| :=
          abs_add_le _ _
      _ = (1 / 2 : ℝ) * |T.Φ_loc p| + (1 / 4 : ℝ) * |shortPolymerToPatch4D 2 hNf W_emb_f p| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) := by
          have : 0 ≤ cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) := by positivity
          linarith
  have hΦ'_osc : Aperanton.Measure.OscBound (blockTheory G L T).Φ_loc
      (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))) := by
    intro i p g g'
    have h1 := hΦ'_bd (Function.update p i g)
    have h2 := hΦ'_bd (Function.update p i g')
    have h3 := abs_sub ((blockTheory G L T).Φ_loc (Function.update p i g))
      ((blockTheory G L T).Φ_loc (Function.update p i g'))
    linarith
  exact ⟨⟨htube_core, htube_core_h, hΦ'_bd, hΦ'_osc⟩, hβ'_lt, hdrift,
    dressedTheoryDefect_blockTheory_eq G L T L_c⟩

/-- `k`-fold iteration of `DressedBlockedTheory4D.blockTheory` along `dyadicSide k L₀ → L₀`. -/
def blockTheoryIter
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {L₀ : ℕ} [NeZero L₀] :
    (k : ℕ) → DressedUVTheory G (dyadicSide k L₀) → DressedUVTheory G L₀
  | 0, T => T
  | k + 1, T => blockTheoryIter G L k (blockTheory G L T)

/-- Exact zero-loss swap-defect identity across `k` iterations of `blockTheoryIter`. -/
theorem dressedTheoryDefect_blockTheoryIter_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {L₀ : ℕ} [NeZero L₀]
    (k : ℕ) (T : DressedUVTheory G (dyadicSide k L₀)) :
    dressedTheoryDefect4D G (blockTheoryIter G L k T) L₀ =
      dressedTheoryDefect4D G T (dyadicSide k L₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [blockTheoryIter]
    rw [ih (blockTheory G L T), dressedTheoryDefect_blockTheory_eq G L T (dyadicSide k L₀)]
    rfl

/-- **M2 (`blockTheoryIter_mem_dressedTube`):**
    Multi-step `InDressedUVTube` invariance and exact swap-defect conservation across `k`
    covariant-stapled blocking steps. -/
theorem blockTheoryIter_mem_dressedTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {L₀ : ℕ} [NeZero L₀] (hL₀ : 4 ≤ L₀)
    (k : ℕ) (T : DressedUVTheory G (dyadicSide k L₀))
    (htube : InDressedUVTube G L T)
    (hβ : betaUVFloor G L + 2 * (k : ℝ) * oneLoopBetaShift2 G L ≤ T.β_orth) :
    InDressedUVTube G L (blockTheoryIter G L k T) ∧
    dressedTheoryDefect4D G (blockTheoryIter G L k T) L₀ =
      dressedTheoryDefect4D G T (dyadicSide k L₀) := by
  induction k with
  | zero => exact ⟨htube, rfl⟩
  | succ k ih =>
    have hLk : 4 ≤ dyadicSide k L₀ := le_trans hL₀ (dyadicSide_ge k)
    have hΔ_pos : 0 < oneLoopBetaShift2 G L := (oneLoopBetaShift2_pos G L).1
    have hstep1 : betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ T.β_orth := by
      have hk_nn : 0 ≤ (k : ℝ) * oneLoopBetaShift2 G L :=
        mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le
      push_cast at hβ
      linarith
    obtain ⟨htube', _, hdrift, _⟩ := blockTheory_step_dressedTube G L hLk T htube hstep1
    have hlo := (abs_le.mp hdrift).1
    obtain ⟨_, htad_ub⟩ := (hhStepTadpole_pos_and_hasSum G L).1 T.sharpnesses.length
    set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
    have hc₁_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
    obtain ⟨hln_lo, _⟩ := log_two_gt_half_and_lt_one
    have hΔ_eq : oneLoopBetaShift2 G L = c₁ * Real.log 2 := by
      have h := (oneLoopSlope_and_dyadicStep_pos G L).2.2.2
      unfold oneLoopBetaShift2; rw [← h]; rfl
    have hβ_ge8Δ : 8 * oneLoopBetaShift2 G L ≤ T.β_orth :=
      le_trans (le_trans (le_max_right 4 _) (le_max_left _ _)) htube.1.hβ_floor
    have hβ_ge4 : 4 ≤ T.β_orth :=
      le_trans (betaUVFloor_ge_four_and_pos G L).1 htube.1.hβ_floor
    have hβ_pos : 0 < T.β_orth := by linarith
    have hc2_div : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 / T.β_orth ≤
        (1 / 8 : ℝ) * oneLoopBetaShift2 G L := by
      rw [div_le_iff₀ hβ_pos]
      have hc1_lt : c₁ < 2 * oneLoopBetaShift2 G L := by
        rw [hΔ_eq]; nlinarith
      have hc2_lt : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (oneLoopBetaShift2 G L) ^ 2 := by
        have : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 =
            (51 / 121 : ℝ) * c₁ * oneLoopBetaShift2 G L := by
          rw [hΔ_eq]; ring
        rw [this]; nlinarith
      nlinarith
    have hrem_le : cTwoLoopRemUV G L / T.β_orth ^ 2 ≤ (1 / 4 : ℝ) * oneLoopBetaShift2 G L := by
      unfold cTwoLoopRemUV cRectGenUV
      rw [div_le_iff₀ (sq_pos_of_pos hβ_pos)]
      nlinarith [mul_le_mul hβ_ge4 hβ_ge4 (by norm_num) hβ_pos.le]
    have hnext : betaUVFloor G L + 2 * (k : ℝ) * oneLoopBetaShift2 G L ≤
        (blockTheory G L T).β_orth := by
      push_cast at hβ
      linarith
    obtain ⟨hiter_tube, _⟩ := ih (blockTheory G L T) htube' hnext
    exact ⟨hiter_tube, dressedTheoryDefect_blockTheoryIter_eq G L (k + 1) T⟩

/-! ## `B1`: the flat Hessian is the cell Hessian carried by `nonTreeCellEquiv` -/

private lemma quadFormMat_eq_dot {I : Type*} [Fintype I] (Q : Matrix I I ℝ) (v : I → ℝ) :
    BalabanMultiscaleDescent4D.quadFormMat Q v = dotProduct v (Q.mulVec v) := by
  unfold BalabanMultiscaleDescent4D.quadFormMat
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quadFormMat_single {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i : I) :
    BalabanMultiscaleDescent4D.quadFormMat M (Pi.single i 1) = M i i := by
  rw [quadFormMat_eq_dot, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

private lemma quadFormMat_single_add {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i j : I) :
    BalabanMultiscaleDescent4D.quadFormMat M (Pi.single i 1 + Pi.single j 1) =
      M i i + M i j + M j i + M j j := by
  rw [quadFormMat_eq_dot, Matrix.mulVec_add, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [single_one_dotProduct, Matrix.col_apply]
  ring

/-- Polarisation: two symmetric real matrices with the same quadratic form are equal. -/
private lemma eq_of_quadFormMat_eq {I : Type*} [Fintype I]
    (A B : Matrix I I ℝ) (hA : ∀ i j, A j i = A i j) (hB : ∀ i j, B j i = B i j)
    (h : ∀ v, BalabanMultiscaleDescent4D.quadFormMat A v =
      BalabanMultiscaleDescent4D.quadFormMat B v) : A = B := by
  classical
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  rw [quadFormMat_single_add, quadFormMat_single_add] at h1
  rw [quadFormMat_single, quadFormMat_single] at h2 h3
  have hAij := hA i j
  have hBij := hB i j
  linarith

/-- One Lie block of `nonTreeFlatHessian4D`. -/
private def flatHessBlock {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (β_orth a_blk : ℝ) : Matrix (NonTreeLink4D Nc Nf) (NonTreeLink4D Nc Nf) ℝ :=
  Matrix.of fun w₁ w₂ ↦
    β_orth * ((∑ p : Plaquette4D Nf,
        linPlaqCurl (extendTreeZero (stdNonTreeBasis w₁)) p *
          linPlaqCurl (extendTreeZero (stdNonTreeBasis w₂)) p) +
      a_blk * (∑ ℓ : Link4D Nc,
        linStapledAvg (extendTreeZero (stdNonTreeBasis w₁)) ℓ *
          linStapledAvg (extendTreeZero (stdNonTreeBasis w₂)) ℓ))

/-- `β_orth` times `nonTreeHessMat` carried to the non-tree links by `nonTreeCellEquiv`. -/
private def cellHessBlock {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β_orth a_blk : ℝ) :
    Matrix (NonTreeLink4D Nc Nf) (NonTreeLink4D Nc Nf) ℝ :=
  Matrix.of fun w₁ w₂ ↦
    β_orth * nonTreeHessMat Nc a_blk ((nonTreeCellEquiv hNf).symm w₁)
      ((nonTreeCellEquiv hNf).symm w₂)

private lemma nonTreeFlatHessian4D_apply {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (d_lie : ℕ) (β_orth a_blk : ℝ) (w₁ w₂ : NonTreeLink4D Nc Nf)
    (α α' : Fin d_lie) :
    nonTreeFlatHessian4D d_lie β_orth a_blk (w₁, α) (w₂, α') =
      if α = α' then flatHessBlock β_orth a_blk w₁ w₂ else 0 := rfl

private lemma quadFormMat_flatHessBlock {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (β_orth a_blk : ℝ) (u : NonTreeLink4D Nc Nf → ℝ) :
    BalabanMultiscaleDescent4D.quadFormMat (flatHessBlock (Nc := Nc) (Nf := Nf) β_orth a_blk) u =
      β_orth * ((∑ p : Plaquette4D Nf, (linPlaqCurl (extendTreeZero u) p) ^ 2) +
        a_blk * (∑ ℓ : Link4D Nc, (linStapledAvg (extendTreeZero u) ℓ) ^ 2)) := by
  unfold BalabanMultiscaleDescent4D.quadFormMat flatHessBlock
  simp only [Matrix.of_apply]
  rw [sum_sum_quad_add, sum_sum_mul_gram, sum_sum_mul_gram]
  simp only [← linPlaqCurl_linear_decomp, ← linStapledAvg_linear_decomp]

private lemma quadFormMat_cellHessBlock {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β_orth a_blk : ℝ)
    (u : NonTreeLink4D Nc Nf → ℝ) :
    BalabanMultiscaleDescent4D.quadFormMat (cellHessBlock hNf β_orth a_blk) u =
      β_orth * ((∑ p : Plaquette4D Nf, (linPlaqCurl (extendTreeZero u) p) ^ 2) +
        a_blk * (∑ ℓ : Link4D Nc, (linStapledAvg (extendTreeZero u) ℓ) ^ 2)) := by
  have hre : BalabanMultiscaleDescent4D.quadFormMat (cellHessBlock hNf β_orth a_blk) u =
      β_orth * BalabanMultiscaleDescent4D.quadFormMat (nonTreeHessMat Nc a_blk)
        (u ∘ nonTreeCellEquiv hNf) := by
    unfold BalabanMultiscaleDescent4D.quadFormMat cellHessBlock
    simp only [Matrix.of_apply, Function.comp_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp (nonTreeCellEquiv hNf)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp (nonTreeCellEquiv hNf)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    ring
  rw [hre, quadFormMat_nonTreeHessMat_eq_fine hNf a_blk u]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma flatHessBlock_eq_cellHessBlock {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β_orth a_blk : ℝ) :
    flatHessBlock (Nc := Nc) (Nf := Nf) β_orth a_blk = cellHessBlock hNf β_orth a_blk := by
  refine eq_of_quadFormMat_eq _ _ ?_ ?_ ?_
  · intro i j
    have hP : ∀ p : Plaquette4D Nf,
        linPlaqCurl (extendTreeZero (stdNonTreeBasis j)) p *
            linPlaqCurl (extendTreeZero (stdNonTreeBasis i)) p =
          linPlaqCurl (extendTreeZero (stdNonTreeBasis i)) p *
            linPlaqCurl (extendTreeZero (stdNonTreeBasis j)) p :=
      fun _ ↦ mul_comm _ _
    have hS : ∀ ℓ : Link4D Nc,
        linStapledAvg (extendTreeZero (stdNonTreeBasis j)) ℓ *
            linStapledAvg (extendTreeZero (stdNonTreeBasis i)) ℓ =
          linStapledAvg (extendTreeZero (stdNonTreeBasis i)) ℓ *
            linStapledAvg (extendTreeZero (stdNonTreeBasis j)) ℓ :=
      fun _ ↦ mul_comm _ _
    simp only [flatHessBlock, Matrix.of_apply, hP, hS]
  · intro i j
    have h := (nonTreeHessMat_isHermitian Nc a_blk).apply
      ((nonTreeCellEquiv hNf).symm i) ((nonTreeCellEquiv hNf).symm j)
    rw [star_trivial] at h
    simp only [cellHessBlock, Matrix.of_apply]
    rw [h]
  · intro u
    rw [quadFormMat_flatHessBlock, quadFormMat_cellHessBlock]

/-- **`B1`** (section 16.3 of the page): `nonTreeFlatHessian4D` is block-diagonal in the Lie
    index, and each block is `β_orth` times `nonTreeHessMat` carried to the non-tree links by
    `nonTreeCellEquiv`. -/
theorem nonTreeFlatHessian4D_eq_nonTreeHessMat
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ) (β_orth a_blk : ℝ)
    (w₁ w₂ : NonTreeLink4D Nc Nf) (α α' : Fin d_lie) :
    nonTreeFlatHessian4D d_lie β_orth a_blk (w₁, α) (w₂, α') =
      if α = α' then
        β_orth * nonTreeHessMat Nc a_blk ((nonTreeCellEquiv hNf).symm w₁)
          ((nonTreeCellEquiv hNf).symm w₂)
      else 0 := by
  rw [nonTreeFlatHessian4D_apply, flatHessBlock_eq_cellHessBlock hNf]
  rfl

end

end Aperanton.DressedBlockedTheory4D
