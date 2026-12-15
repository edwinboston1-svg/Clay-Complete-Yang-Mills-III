/-
  Aperanton/KeptWireFatBlockRGKernel4D.lean -- EVEN-SUBLATTICE KEPT-WIRE ROUTING ON L = 2,
  SINGULARITY-FREE BESSEL-NORMALIZED FAT-STAPLE MARKOV BLOCKING KERNEL ON SU(2), UNIVERSAL
  ALL-GROUP UNIT-HOLONOMY KEPT KERNEL, AND ZERO-ERROR SWAP-DEFECT PUSHFORWARD.

  I (`KWFB1`).  Exact `L = 2` coarse-sublattice (`doubleSite4D X = 2 X`) routing in `KeptLink`:
  at every coarse vertex `doubleSite4D X` (`siteWord = 0`), all `3` spatial straight length-2 wires
  `{(2 X, j), (2 X + e_j, j)}` (`j ≠ 0`) lie 100% in `KeptLink`
  (`evenSublattice_spatial_straight_kept`),
  and around the single covered axis `μ = 0` (`coverDir 0 = 0`), all `6` symmetric length-4 staple
  detours (`j ∈ {1, 2, 3}`, `+e_j` and `-e_j`, `24` edges total) lie 100% in `KeptLink`
  (`evenSublattice_time_six_detours_kept`, via `PerfectDecimation`'s cyclic `(1 3 2)` cover word).

  II (`KWFB2`).  Singularity-free `SU(2)` fat-staple Markov kernel `su2FatKeptKernel`:
  dividing `exp(κ · pr(W_mat u₀ E, V E))` by `su2OneLinkZ κ (W_mat u₀ E)` eliminates Balaban's
  polar-projection singularity at `W_mat u₀ E = 0` (`su2OneLinkZ_zero : su2OneLinkZ κ 0 = 1`,
  `su2OneLinkZ_pos`), is jointly continuous (`continuous_su2FatKeptKernel`), and integrates over
  `linkHaar4D SU2Group Nc` to `1` at every `u₀` (`integral_su2FatKeptKernel_eq_one`).

  III (`KWFB3`).  Concrete zero-`K11`-error `swapDefect4D` pushforward for `su2FatKeptKernel`
  (`swapDefect4D_eq_su2FatKeptCoarse`), instantiating `PDKC2` (`22343dec26`).

  IV (`KWFB4`).  Universal all-compact-group `G` unit-holonomy `KeptLink` kernel `unitKeptKernel`
  with `u₀`-independent normalization `groupOneLinkZ G s κ > 0` (`swapDefect4D_eq_unitKeptCoarse`).

  ITS STRENGTH.  Every theorem in this module is unconditional (`0` cold-box
  hypotheses).
-/
import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false


/-!
## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/exothen2/unify/refused_2026-11-25/work`,
file `KeptWireFatBlockRGKernel4D.lean`.
-/

namespace Aperanton.KeptWireFatBlockRGKernel4D

open MeasureTheory
open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D
open Aperanton.Su2OneLinkSharpRow4D

/-! ## Part 1 (`KWFB1`). Even-sublattice `L = 2` spatial 2-wires & 6 symmetric time 4-detours -/

/-- Embedding `X ↦ 2 X` of coarse sites `Site4D Nc` into the doubled lattice `fun μ ↦ 2 * Nc μ`. -/
def doubleSite4D {Nc : Fin 4 → ℕ} (X : Site4D Nc) : Site4D (fun μ ↦ 2 * Nc μ) :=
  fun μ ↦ ((2 * (X μ).val : ℕ) : ZMod (2 * Nc μ))

/-- Backward unit step `x - e_μ` on `Site4D N`. -/
def unshiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

private lemma shift_unshift_cancel {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D (unshiftSite4D x μ) μ = x := by
  unfold shiftSite4D unshiftSite4D
  funext ν
  by_cases h : ν = μ
  · subst h
    simp
  · simp [h]

private lemma flip_involutive : ∀ (s : Fin 16) (μ : Fin 4), flip (flip s μ) μ = s := by
  decide

private lemma siteWord_unshift {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h2 : ∀ μ : Fin 4, 2 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ))
    (x : Site4D N) (μ : Fin 4) :
    siteWord (unshiftSite4D x μ) = flip (siteWord x) μ := by
  have h := siteWord_shift h2 hE (unshiftSite4D x μ) μ
  rw [shift_unshift_cancel] at h
  rw [h, flip_involutive]

/-- Every coarse vertex `doubleSite4D X` on `fun μ ↦ 2 * Nc μ` has parity word `0`. -/
theorem siteWord_doubleSite4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (X : Site4D Nc) :
    siteWord (doubleSite4D X) = 0 := by
  have hmod : ∀ μ : Fin 4, (doubleSite4D X μ).val % 2 = 0 := fun μ ↦ by
    have hpos : 0 < Nc μ := NeZero.pos (Nc μ)
    let : NeZero (2 * Nc μ) := ⟨by omega⟩
    have hlt : 2 * (X μ).val < 2 * Nc μ := by
      have hx := ZMod.val_lt (X μ)
      omega
    have hv : (doubleSite4D X μ).val = 2 * (X μ).val := by
      unfold doubleSite4D
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hv]
    omega
  refine Fin.ext ?_
  rw [siteWord_val, hmod 0, hmod 1, hmod 2, hmod 3]
  rfl

/-- Along every spatial axis `j ≠ 0` (`j ∈ {1, 2, 3}`), both links of the straight length-2 wire
from `doubleSite4D X` lie strictly in `KeptLink`. -/
theorem evenSublattice_spatial_straight_kept {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (X : Site4D Nc) {j : Fin 4} (hj : j ≠ 0) :
    ¬ IsCover (doubleSite4D X, j) ∧
      ¬ IsCover (shiftSite4D (doubleSite4D X) j, j) := by
  let : ∀ ν : Fin 4, NeZero (2 * Nc ν) := fun ν ↦ ⟨by have := NeZero.pos (Nc ν); omega⟩
  have h2 : ∀ ν : Fin 4, 2 ≤ 2 * Nc ν := fun ν ↦ by have := NeZero.pos (Nc ν); omega
  have hE : ∀ ν : Fin 4, Even (2 * Nc ν) := fun ν ↦ ⟨Nc ν, by ring⟩
  have h0 : ¬ IsCover (doubleSite4D X, j) := by
    unfold IsCover
    dsimp only
    rw [siteWord_doubleSite4D X]
    have hc0 : coverDir 0 = 0 := by decide
    rw [hc0]
    exact hj.symm
  exact ⟨h0, fun h1 ↦ h0 ((isCover_shift_same_iff h2 hE (doubleSite4D X) j).mp h1)⟩

private lemma detour_parity_kept_fin16 :
    ∀ j : Fin 4, j ≠ 0 →
      coverDir 0 ≠ j ∧
        coverDir (flip 0 j) ≠ 0 ∧
        coverDir (flip (flip 0 j) 0) ≠ 0 ∧
        coverDir (flip (flip 0 0) 0) ≠ j ∧
        coverDir (flip 0 j) ≠ j ∧
        coverDir (flip (flip (flip 0 0) 0) j) ≠ j := by
  decide

/-- Around the single covered axis `μ = 0` at `doubleSite4D X`, all `6` symmetric length-4 staple
detours (`j ∈ {1, 2, 3}`, `+e_j` and `-e_j`) lie 100% in `KeptLink` across all `4` edges each. -/
theorem evenSublattice_time_six_detours_kept {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (X : Site4D Nc) {j : Fin 4} (hj : j ≠ 0) :
    let x0 := doubleSite4D X
    let x1 := shiftSite4D x0 j
    let x2 := shiftSite4D x1 0
    let y1 := unshiftSite4D x0 j
    ¬ IsCover (x0, j) ∧ ¬ IsCover (x1, 0) ∧ ¬ IsCover (x2, 0) ∧
      ¬ IsCover (shiftSite4D (shiftSite4D x0 0) 0, j) ∧
      ¬ IsCover (y1, j) ∧ ¬ IsCover (y1, 0) ∧ ¬ IsCover (shiftSite4D y1 0, 0) ∧
      ¬ IsCover (unshiftSite4D (shiftSite4D (shiftSite4D x0 0) 0) j, j) := by
  let : ∀ ν : Fin 4, NeZero (2 * Nc ν) := fun ν ↦ ⟨by have := NeZero.pos (Nc ν); omega⟩
  have h2 : ∀ ν : Fin 4, 2 ≤ 2 * Nc ν := fun ν ↦ by have := NeZero.pos (Nc ν); omega
  have hE : ∀ ν : Fin 4, Even (2 * Nc ν) := fun ν ↦ ⟨Nc ν, by ring⟩
  dsimp only
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := detour_parity_kept_fin16 j hj
  unfold IsCover
  dsimp only
  simp only [siteWord_doubleSite4D, siteWord_shift h2 hE, siteWord_unshift h2 hE]
  exact ⟨c1, c2, c3, c4, c5, c2, c3, c6⟩

/-! ## Part 2 (`KWFB2`). Singularity-free `SU(2)` fat-staple `KeptLink` Markov kernel -/

/-- Single-link `SU(2)` Bessel partition normalizer `∫_{SU(2)} exp(κ · pr M g) dμ_Haar(g)`. -/
noncomputable def su2OneLinkZ (κ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∫ g : SU2Group, Real.exp (κ * pr M g) ∂(probHaar SU2Group)

/-- Strict positivity `0 < su2OneLinkZ κ M` for ALL `2×2` matrices `M` (including `M = 0`). -/
theorem su2OneLinkZ_pos (κ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    0 < su2OneLinkZ κ M :=
  integral_exp_pos (integrable_haar (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pr M))))

/-- Zero-norm regularity (`su2OneLinkZ κ 0 = 1`): eliminates Balaban's polar singularity at `0`. -/
theorem su2OneLinkZ_zero (κ : ℝ) : su2OneLinkZ κ 0 = 1 := by
  unfold su2OneLinkZ pr
  simp

private lemma continuous_pr_uncurry :
    Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × SU2Group ↦ pr p.1 p.2 := by
  unfold pr
  have hρ : Continuous fun g : SU2Group ↦ su2FundRep.ρ g :=
    continuous_matrix fun i j ↦ su2FundRep.ρ_cont i j
  exact Complex.continuous_re.comp
    ((continuous_fst.matrix_mul (hρ.comp continuous_snd)).matrix_trace)

private lemma continuous_su2OneLinkZ (κ : ℝ) : Continuous (su2OneLinkZ κ) := by
  have hc : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × SU2Group ↦
      Real.exp (κ * pr p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_pr_uncurry)
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  have h := continuous_parametric_integral_of_continuous (μ := probHaar SU2Group)
    (f := fun (M : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) ↦ Real.exp (κ * pr M g))
    hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- Normalized fat-staple `KeptLink` Markov blocking kernel on `Link4D Nc → SU2Group`. -/
noncomputable def su2FatKeptKernel {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (κ : ℝ) (W_mat : (KeptLink Nf → SU2Group) → Link4D Nc → Matrix (Fin 2) (Fin 2) ℂ)
    (u₀ : KeptLink Nf → SU2Group) (V : Link4D Nc → SU2Group) : ℝ :=
  ∏ E : Link4D Nc,
    Real.exp (κ * pr (W_mat u₀ E) (V E)) / su2OneLinkZ κ (W_mat u₀ E)

/-- Joint continuity of `su2FatKeptKernel` on the product configuration space. -/
theorem continuous_su2FatKeptKernel {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)]
    (κ : ℝ) {W_mat : (KeptLink Nf → SU2Group) → Link4D Nc → Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ∀ E, Continuous fun u₀ ↦ W_mat u₀ E) :
    Continuous (Function.uncurry (su2FatKeptKernel κ W_mat)) := by
  unfold Function.uncurry su2FatKeptKernel
  refine continuous_finsetProd _ fun E _ ↦ Continuous.div ?_ ?_
    (fun p ↦ (su2OneLinkZ_pos κ (W_mat p.1 E)).ne')
  · exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_pr_uncurry.comp
        (((hW E).comp continuous_fst).prodMk ((continuous_apply E).comp continuous_snd))))
  · exact (continuous_su2OneLinkZ κ).comp ((hW E).comp continuous_fst)

/-- Exact Haar normalization `∫ V, su2FatKeptKernel κ W_mat u₀ V = 1` for every `u₀`. -/
theorem integral_su2FatKeptKernel_eq_one {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (κ : ℝ) (W_mat : (KeptLink Nf → SU2Group) → Link4D Nc → Matrix (Fin 2) (Fin 2) ℂ)
    (u₀ : KeptLink Nf → SU2Group) :
    ∫ V, su2FatKeptKernel κ W_mat u₀ V ∂(linkHaar4D SU2Group Nc) = 1 := by
  unfold su2FatKeptKernel linkHaar4D
  rw [integral_fintype_prod_eq_prod (fun (E : Link4D Nc) (g : SU2Group) ↦
    Real.exp (κ * pr (W_mat u₀ E) g) / su2OneLinkZ κ (W_mat u₀ E))]
  refine Finset.prod_eq_one fun E _ ↦ ?_
  rw [integral_div]
  exact div_self (su2OneLinkZ_pos κ (W_mat u₀ E)).ne'

/-! ## Part 3 (`KWFB3`). Zero-error `swapDefect4D` pushforward for `su2FatKeptKernel` -/

/-- Exact `swapDefect4D` representation through `su2FatKeptKernel` (`zero K11 error`). -/
theorem swapDefect4D_eq_su2FatKeptCoarse
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {Nc_half Nc_full : Fin 4 → ℕ} [∀ μ, NeZero (Nc_half μ)] [∀ μ, NeZero (Nc_full μ)]
    (κ : ℝ)
    {W_half : (KeptLink (boxHalf4D L) → SU2Group) → Link4D Nc_half → Matrix (Fin 2) (Fin 2) ℂ}
    {W_full : (KeptLink (boxFull4D L) → SU2Group) → Link4D Nc_full → Matrix (Fin 2) (Fin 2) ℂ}
    (hWh : ∀ E, Continuous fun u₀ ↦ W_half u₀ E)
    (hWf : ∀ E, Continuous fun u₀ ↦ W_full u₀ E) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L =
      2 * Real.log (∫ V, coarseKeptBoltzmann (su2FatKeptKernel κ W_half)
          (charPlaq SU2Group su2FundRep) β V ∂(linkHaar4D SU2Group Nc_half)) -
        Real.log (∫ V, coarseKeptBoltzmann (su2FatKeptKernel κ W_full)
          (charPlaq SU2Group su2FundRep) β V ∂(linkHaar4D SU2Group Nc_full)) :=
  swapDefect4D_eq_coarseKeptBoltzmann continuous_chi hβ L
    (continuous_su2FatKeptKernel κ hWh) (integral_su2FatKeptKernel_eq_one κ W_half)
    (continuous_su2FatKeptKernel κ hWf) (integral_su2FatKeptKernel_eq_one κ W_full)

/-! ## Part 4 (`KWFB4`). Universal all-compact-group `G` unit-holonomy `KeptLink` kernel -/

/-- Configuration-independent single-link partition normalizer `∫_G exp(κ · s g) dμ_Haar(g)`. -/
noncomputable def groupOneLinkZ (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (κ : ℝ) : ℝ :=
  ∫ g : G, Real.exp (κ * s g) ∂(probHaar G)

/-- Strict positivity `0 < groupOneLinkZ G s κ` on any compact topological group `G`. -/
theorem groupOneLinkZ_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (κ : ℝ) :
    0 < groupOneLinkZ G s κ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_const.mul hs).continuousOn)
  have hf_cont : Continuous fun g : G ↦ Real.exp (κ * s g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  have hf_int : Integrable (fun g : G ↦ Real.exp (κ * s g)) (probHaar G) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlo : ∀ g : G, Real.exp (-C) ≤ Real.exp (κ * s g) := fun g ↦ by
    have hb := hC g (Set.mem_univ g)
    rw [Real.norm_eq_abs] at hb
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le hb)
  unfold groupOneLinkZ
  have hm := integral_mono (integrable_const (Real.exp (-C))) hf_int hlo
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  exact lt_of_lt_of_le (Real.exp_pos (-C)) hm

/-- Unit-holonomy `KeptLink` Markov kernel normalized by `groupOneLinkZ G s κ`. -/
noncomputable def unitKeptKernel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (κ : ℝ) (W_grp : (KeptLink Nf → G) → Link4D Nc → G)
    (u₀ : KeptLink Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∏ E : Link4D Nc,
    Real.exp (κ * s ((V E)⁻¹ * W_grp u₀ E)) / groupOneLinkZ G s κ

/-- Joint continuity of `unitKeptKernel`. -/
theorem continuous_unitKeptKernel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (κ : ℝ)
    {W_grp : (KeptLink Nf → G) → Link4D Nc → G}
    (hW : ∀ E, Continuous fun u₀ ↦ W_grp u₀ E) :
    Continuous (Function.uncurry (unitKeptKernel s κ W_grp)) := by
  unfold Function.uncurry unitKeptKernel
  refine continuous_finsetProd _ fun E _ ↦ Continuous.div_const ?_ _
  exact Real.continuous_exp.comp (continuous_const.mul
    (hs.comp ((((continuous_apply E).comp continuous_snd).inv).mul
      ((hW E).comp continuous_fst))))

/-- Exact normalization `∫ V, unitKeptKernel s κ W_grp u₀ V = 1` over any compact group `G`. -/
theorem integral_unitKeptKernel_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (κ : ℝ)
    (W_grp : (KeptLink Nf → G) → Link4D Nc → G) (u₀ : KeptLink Nf → G) :
    ∫ V, unitKeptKernel s κ W_grp u₀ V ∂(linkHaar4D G Nc) = 1 := by
  unfold unitKeptKernel linkHaar4D
  rw [integral_fintype_prod_eq_prod (fun (E : Link4D Nc) (g : G) ↦
    Real.exp (κ * s (g⁻¹ * W_grp u₀ E)) / groupOneLinkZ G s κ)]
  refine Finset.prod_eq_one fun E _ ↦ ?_
  rw [integral_div]
  have hmp_inv : MeasurePreserving (fun g : G ↦ g⁻¹) (probHaar G) (probHaar G) :=
    ⟨measurable_inv, probHaar_inv G⟩
  have hmp_mul : MeasurePreserving (fun g : G ↦ g * W_grp u₀ E) (probHaar G) (probHaar G) :=
    ⟨measurable_mul_const (W_grp u₀ E), probHaar_mul_right G (W_grp u₀ E)⟩
  have heq : (∫ g : G, Real.exp (κ * s (g⁻¹ * W_grp u₀ E)) ∂(probHaar G)) =
      groupOneLinkZ G s κ :=
    (hmp_mul.comp hmp_inv).integral_comp
      ((MeasurableEquiv.inv G).trans
        (MeasurableEquiv.mulRight (W_grp u₀ E))).measurableEmbedding
      (fun g : G ↦ Real.exp (κ * s g))
  rw [heq]
  exact div_self (groupOneLinkZ_pos G hs κ).ne'

/-- Universal all-group `G` zero-error `swapDefect4D` representation via `unitKeptKernel`. -/
theorem swapDefect4D_eq_unitKeptCoarse
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {Nc_half Nc_full : Fin 4 → ℕ} [∀ μ, NeZero (Nc_half μ)] [∀ μ, NeZero (Nc_full μ)]
    (κ : ℝ)
    {W_half : (KeptLink (boxHalf4D L) → G) → Link4D Nc_half → G}
    {W_full : (KeptLink (boxFull4D L) → G) → Link4D Nc_full → G}
    (hWh : ∀ E, Continuous fun u₀ ↦ W_half u₀ E)
    (hWf : ∀ E, Continuous fun u₀ ↦ W_full u₀ E) :
    swapDefect4D G s β L =
      2 * Real.log (∫ V, coarseKeptBoltzmann (unitKeptKernel s κ W_half) s β V
          ∂(linkHaar4D G Nc_half)) -
        Real.log (∫ V, coarseKeptBoltzmann (unitKeptKernel s κ W_full) s β V
          ∂(linkHaar4D G Nc_full)) :=
  swapDefect4D_eq_coarseKeptBoltzmann hs hβ L
    (continuous_unitKeptKernel hs κ hWh) (integral_unitKeptKernel_eq_one hs κ W_half)
    (continuous_unitKeptKernel hs κ hWf) (integral_unitKeptKernel_eq_one hs κ W_full)

end Aperanton.KeptWireFatBlockRGKernel4D
