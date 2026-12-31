/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.MultiChannelLatticeUVAndCover4D
import Aperanton.PlaquetteFourthCumulant4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Lattice Finite-Box Gauss–Ward & Continuum Off-Diagonal Euclidean Shell-Flux Homotopy,
# `JW-4` Higher-Order Wilson OPE Isotropy & `K = 1` Uniqueness, `CP-10` Forward-Tube Holomorphy
# Rigidity, and Non-Zero-`β` `SU(N ≥ 3)` / `SU(3)` Odderon Gram Dominance
# (`Aperanton.MultiChannelEuclideanWardOPEAndCP104D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 35 (`MEWO1`–`MEWO4`, staked strictly before code at commit `841e7a0a20`, 2026-11-24 EST),
100% live `HEAD`-only imports and 100% deduplicated from `Wall-5 §29`–`§34` and `Clay §5`–`§7`.
Classical analytic tools (discrete telescoping divergence, shell-flux homotopy invariance,
asymptotic ratio limits, 1D complex-analytic identity theorem & Cauchy–Riemann equations, and
`SU(N)` center-phase / Peter–Weyl character orthogonality) are `W = 0`; the earning is the
kernel-verified Wall-I continuum `JW-3`/`JW-4`/`CP-10` and `#P1` `SU(N ≥ 3)`/`SU(3)` discharge
across `MEWO1`–`MEWO4`.

## Summary of proved results

1. **`MEWO1` (`JW-3` Lattice Finite-Box Discrete Gauss–Ward & Continuum Shell-Flux Homotopy):**
   - `lattice_symDiv_torus_sum_zero`: exact vanishing of the total 4D torus sum of any symmetric
     lattice 4-divergence on `Site4D N`.
   - `lattice_symDiv_box_gauss_flux` & `lattice_renormSymDivStress_box_ward_flux`: exact
     4D finite-box telescoping of the symmetric lattice divergence on `∏_μ [a_μ, b_μ] ⊂ ℤ⁴` to
     the pure 2-layer boundary-collar flux (time-slab top minus bottom + 3 spatial walls),
     paired inside `ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))` with `latRenormSymDivStress`
     and any continuous spectator `Φ` at arbitrary `β : ℝ` and arbitrary `G`.
   - `euclidean_stress_shellFlux_cutoff_invariant` &
     `euclidean_stress_slab_plus_annulus_decomposition`: on any `S_mix` obeying off-diagonal
     Euclidean stress conservation on `OffDiagSchwartzSubmodule (n + 1)`, proves exact cutoff
     invariance of the Euclidean shell flux `∑_μ S_{n+1}(T_{μν} :: γs, (∂_μ h) ⊗ G)` under
     arbitrary deformations `h₁ → h₂` with `(h₁ - h₂) ⊗ G ∈ OffDiagSchwartzSubmodule (n + 1)`,
     and decomposes product cutoffs `χ_slab ⊗ η_R` into equal-time slab jump + spatial-annulus
     flux.
2. **`MEWO2` (`JW-4` Higher-Order Wilson OPE UV Isotropy, `K = 1` Uniqueness, & `CP-8` Foil):**
   - `clayComplete_ope_identity_uv_isotropy`: unconditionally on `Q : ClayCompleteYangMills4D`,
     proves `C_1(r u₁) / C_1(r u₂) → 1` across arbitrary Euclidean unit vectors `u₁, u₂` AND
     `(twoPointRadial r : ℂ) / C_1(r u₁) → 1` as `r → 0⁺`.
   - `clayComplete_ope_subleading_k1_extraction_and_uniqueness`: extracts `wilsonC a b 1 0 (r u)`
     from `S_{n+2} - C_id S_n` to order `O(r^{M_rem 1})` and proves `o(r^α)` uniqueness for every
     `α < min (ope₁.M_rem 1) (ope₂.M_rem 1)` across any two `JW-4` clauses sharing `(O_0, C_id)`.
   - `wilsonOPE_const_refutes_highDim_powerLog_bound`: sharp `CP-8` foil proving `w ≡ 1` fails
     `hWilsonC_power_log_bound` whenever `d_a + d_b < d_O`.
3. **`MEWO3` (`CP-10` Forward-Tube Holomorphy Rigidity, Cluster Decay, & `§76.2` Refusal Foil):**
   - `cp10_tube_unique_of_imagTime_semigroup`: proves any two `CP-10`-holomorphic & closed-cone-
     continuous tube operator families with translation composition agreeing on the imaginary-time
     OS semigroup `(0, t • e_0)` (`t > 0`) are identically equal on ALL of
     `Spacetime4 × ClosedForwardCone4D`.
   - `cp10_tube_cauchyRiemann_and_exp_decay_perp_vacuum`: unconditionally on every
     `Q : ClayCompleteYangMills4D G L`, proves exact Cauchy–Riemann `∂_{y_μ} = i ∂_{x_μ}` on
     `ForwardCone4D`, unconditional vacuum invariance `U_tube_full x y Ω_full = Ω_full`, and
     forward-tube vacuum-cluster exponential decay
     `‖⟪φ, U_tube_full x y ψ⟫ - ⟪φ, Ω_full⟫ ⟪Ω_full, ψ⟫‖ ≤
       exp(-Δ_full * properTime4D y) * ‖φ‖ * ‖ψ‖`.
   - `cp10_discontinuous_standin_refused_concrete`: explicit `ℂ` Hilbert-space foil showing
     `D_junk x y = if y = 0 then id else 0` satisfies `hTube_real` and `hTube_add` yet fails
     `ContinuousOn` on `Set.univ ×ˢ ClosedForwardCone4D`.
4. **`MEWO4` (`CP-5`/`CP-6` Genuine 4D `#P1` `SUNGroup N` / `SU3Group` Non-Zero-`β` Odderon Gram):**
   - `sun_haar_char_re_im_orthog`: for all `3 ≤ N`, exact Haar moments `∫ Re Tr_N = 0`,
     `∫ Im Tr_N = 0`, `∫ (Re Tr_N)^2 = 1/2`, `∫ (Im Tr_N)^2 = 1/2`, `∫ (Re Tr_N)(Im Tr_N) = 0`.
   - `sun_nonzeroBeta_ceven_codd_plaq_gram_strict_diag_dominant`: genuine 4D non-zero-`β`
     `ymExpect4D (SUNGroup N)` (`3 ≤ N`, `|β| ≤ 1 / (600 * N^3)`, `1 < N_lat p.2.1.2`) strict
     `2 × 2` C-even / C-odd Gram diagonal dominance (`1/3 < Var`, `|Cov| < 1/6`,
     `LinearIndependent ℝ`).
   - `su3_nonzeroBeta_odderon_vs_su2_vanishing`: concrete `#P1 SU3Group` specialization
     (`|β| ≤ 1 / 16200`) contrasted directly with `SU2Group` where `Im Tr_2 = 0` identically.

## What this file does not prove

* `MEWO1` proves exact finite-box lattice Gauss–Ward telescoping and continuum off-diagonal
  Euclidean shell-flux homotopy invariance; deriving the Minkowski single-slot Ward contact term
  directly from the lattice action variation remains an open continuum-limit input (`Wall-5 §32.4`).
* `MEWO4` proves strict `2 × 2` C-even/C-odd odderon Gram dominance in the perturbative
  strong-coupling band `|β| ≤ 1 / (600 * N^3)`; extending to the continuum scaling window `β → ∞`
  remains open.
* Does **NOT** prove `(UNB)`, `52.8(2)`, `52.8(3)`, or `CLAY_STATEMENT_4D` (all remain `OPEN`).
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelEuclideanWardOPEAndCP104D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.PlaquetteFourthCumulant4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-!
## Section 1 (`MEWO1`): Lattice Finite-Box Discrete Gauss–Ward & Continuum Off-Diagonal
## Euclidean Stress Shell-Flux Homotopy
-/

section LatticeGaussWardAndShellFlux

/-- **`MEWO1` Part 1 (`lattice_symDiv_torus_sum_zero` — zero open hypotheses):**
    On every finite 4D torus `Site4D N` and every observable family `F : Fin 4 → Site4D N → ℝ`,
    the global torus sum of the symmetric discrete 4-divergence vanishes identically. -/
theorem lattice_symDiv_torus_sum_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (F : Fin 4 → Site4D N → ℝ) :
    (∑ x : Site4D N, ∑ μ : Fin 4,
      (F μ (x + Pi.single μ 1) - F μ (x - Pi.single μ 1))) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  let v : Site4D N := Pi.single μ 1
  have h1 : (∑ x : Site4D N, F μ (x + Pi.single μ 1)) = ∑ x : Site4D N, F μ x :=
    Equiv.sum_comp (Equiv.addRight v) (F μ)
  have h2 : (∑ x : Site4D N, F μ (x - Pi.single μ 1)) = ∑ x : Site4D N, F μ x := by
    have heq : (fun x : Site4D N ↦ F μ (x - Pi.single μ 1)) =
        fun x : Site4D N ↦ F μ (x + (-v)) :=
      funext fun x ↦ by rw [sub_eq_add_neg]
    rw [heq]
    exact Equiv.sum_comp (Equiv.addRight (-v)) (F μ)
  rw [h1, h2, sub_self]

private lemma sum_Icc_symDiff_1D (f : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, (f (k + 1) - f (k - 1))) =
      (f (b + 1) + f b) - (f a + f (a - 1)) := by
  have hbm : b = a + ((b - a).toNat : ℤ) := by omega
  generalize hm : (b - a).toNat = m
  rw [hm] at hbm
  rw [hbm]
  clear hbm hm hab b
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ m ih =>
    have hsplit : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ)) =
        insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (m : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (a + ((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc a (a + (m : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hcast : a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 := by push_cast; ring
    have hsub : (a + ((m + 1 : ℕ) : ℤ)) - 1 = a + (m : ℤ) := by push_cast; ring
    rw [hsub]
    have hadd1 : (a + (m : ℤ)) + 1 = a + ((m + 1 : ℕ) : ℤ) := hcast.symm
    rw [hadd1]
    ring

private lemma box_piFinset_split_coord (lo hi : Fin 4 → ℤ) (μ : Fin 4) (f : (Fin 4 → ℤ) → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun α : Fin 4 ↦ Finset.Icc (lo α) (hi α)), f x) =
      ∑ y ∈ Fintype.piFinset (fun j : Fin 3 ↦
          Finset.Icc (lo (μ.succAbove j)) (hi (μ.succAbove j))),
        ∑ k ∈ Finset.Icc (lo μ) (hi μ), f (μ.insertNth (α := fun _ ↦ ℤ) k y) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun x _ ↦ ((fun j : Fin 3 ↦ x (μ.succAbove j)), x μ)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun j ↦ hx (μ.succAbove j), hx μ⟩
  · intro x₁ _ x₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext α
    rcases eq_or_ne α μ with rfl | hne
    · exact h2
    · rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
      exact congrFun h1 j
  · rintro ⟨y, k⟩ hyk
    rw [Finset.mem_product, Fintype.mem_piFinset] at hyk
    refine ⟨μ.insertNth (α := fun _ ↦ ℤ) k y, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro α
      rcases eq_or_ne α μ with rfl | hne
      · simpa only [Fin.insertNth_apply_same] using hyk.2
      · rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
        simpa only [Fin.insertNth_apply_succAbove] using hyk.1 j
    · refine Prod.ext ?_ ?_
      · funext j
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) μ k y j
      · exact Fin.insertNth_apply_same (α := fun _ ↦ ℤ) μ k y
  · intro x _
    congr 1
    funext α
    by_cases h : α = μ
    · rw [h]
      exact (Fin.insertNth_apply_same (α := fun _ ↦ ℤ) μ (x μ)
        (fun j ↦ x (μ.succAbove j))).symm
    · rcases Fin.exists_succAbove_eq h with ⟨j, rfl⟩
      exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) μ (x μ)
        (fun j ↦ x (μ.succAbove j)) j).symm

private lemma insertNth_add_single_int (μ : Fin 4) (k d : ℤ) (y : Fin 3 → ℤ) :
    μ.insertNth (α := fun _ ↦ ℤ) k y + Pi.single μ d =
      μ.insertNth (α := fun _ ↦ ℤ) (k + d) y := by
  funext α
  rcases eq_or_ne α μ with rfl | hne
  · simp only [Pi.add_apply, Fin.insertNth_apply_same, Pi.single_eq_same]
  · rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
    simp only [Pi.add_apply, Fin.insertNth_apply_succAbove,
      Pi.single_eq_of_ne (Fin.succAbove_ne μ j), add_zero]

private lemma insertNth_sub_single_int (μ : Fin 4) (k d : ℤ) (y : Fin 3 → ℤ) :
    μ.insertNth (α := fun _ ↦ ℤ) k y - Pi.single μ d =
      μ.insertNth (α := fun _ ↦ ℤ) (k - d) y := by
  funext α
  rcases eq_or_ne α μ with rfl | hne
  · simp only [Pi.sub_apply, Fin.insertNth_apply_same, Pi.single_eq_same]
  · rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
    simp only [Pi.sub_apply, Fin.insertNth_apply_succAbove,
      Pi.single_eq_of_ne (Fin.succAbove_ne μ j), sub_zero]

/-- **`MEWO1` Part 2 (`lattice_symDiv_box_gauss_flux` — zero open hypotheses):**
    Exact 4D discrete finite-box Gauss / divergence theorem for symmetric differences on
    `B = ∏_μ [lo μ, hi μ] ⊂ ℤ⁴` (`lo μ ≤ hi μ`): summing `∑_μ (F μ (x + e_μ) - F μ (x - e_μ))`
    over all `x ∈ B` cancels EVERY interior site identically and equals the pure 2-layer
    boundary-collar flux (time-slab top minus bottom + 3 spatial walls). -/
theorem lattice_symDiv_box_gauss_flux
    (lo hi : Fin 4 → ℤ) (hlo : ∀ μ : Fin 4, lo μ ≤ hi μ)
    (F : Fin 4 → (Fin 4 → ℤ) → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun α : Fin 4 ↦ Finset.Icc (lo α) (hi α)),
      ∑ μ : Fin 4, (F μ (x + Pi.single μ 1) - F μ (x - Pi.single μ 1))) =
      ∑ μ : Fin 4,
        ∑ y ∈ Fintype.piFinset (fun j : Fin 3 ↦
            Finset.Icc (lo (μ.succAbove j)) (hi (μ.succAbove j))),
          ((F μ (μ.insertNth (α := fun _ ↦ ℤ) (hi μ + 1) y) +
              F μ (μ.insertNth (α := fun _ ↦ ℤ) (hi μ) y)) -
           (F μ (μ.insertNth (α := fun _ ↦ ℤ) (lo μ) y) +
              F μ (μ.insertNth (α := fun _ ↦ ℤ) (lo μ - 1) y))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  refine (box_piFinset_split_coord lo hi μ
    (fun x ↦ F μ (x + Pi.single μ 1) - F μ (x - Pi.single μ 1))).trans ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : (∑ k ∈ Finset.Icc (lo μ) (hi μ),
        (F μ (μ.insertNth (α := fun _ ↦ ℤ) k y + Pi.single μ 1) -
          F μ (μ.insertNth (α := fun _ ↦ ℤ) k y - Pi.single μ 1))) =
      ∑ k ∈ Finset.Icc (lo μ) (hi μ),
        (F μ (μ.insertNth (α := fun _ ↦ ℤ) (k + 1) y) -
          F μ (μ.insertNth (α := fun _ ↦ ℤ) (k - 1) y)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha := congrArg (F μ) (insertNth_add_single_int μ k 1 y)
    have hs := congrArg (F μ) (insertNth_sub_single_int μ k 1 y)
    exact congrArg₂ Sub.sub ha hs
  rw [heq]
  exact sum_Icc_symDiff_1D (fun k ↦ F μ (μ.insertNth (α := fun _ ↦ ℤ) k y))
    (lo μ) (hi μ) (hlo μ)

private lemma idxSite_add_single {N : Fin 4 → ℕ} (x : Fin 4 → ℤ) (μ : Fin 4) :
    idxSite N (x + Pi.single μ 1) = idxSite N x + Pi.single μ 1 := by
  funext α
  by_cases h : α = μ
  · subst h; simp [idxSite]
  · simp [idxSite, h]

private lemma idxSite_sub_single {N : Fin 4 → ℕ} (x : Fin 4 → ℤ) (μ : Fin 4) :
    idxSite N (x - Pi.single μ 1) = idxSite N x - Pi.single μ 1 := by
  funext α
  by_cases h : α = μ
  · subst h; simp [idxSite]
  · simp [idxSite, h]

private lemma ymExpect4D_finsetSum_mewo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {ι : Type*} (S : Finset ι) (f : ι → (Link4D N → G) → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    ymExpect4D G s β N (fun U ↦ ∑ i ∈ S, f i U) =
      ∑ i ∈ S, ymExpect4D G s β N (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0
  | @insert a S ha ih =>
    have hfn : (fun U ↦ ∑ i ∈ insert a S, f i U) =
        fun U ↦ f a U + ∑ i ∈ S, f i U := funext fun U ↦ Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (hf a (Finset.mem_insert_self a S))
        (continuous_finsetSum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **`MEWO1` Part 3 (`lattice_renormSymDivStress_box_ward_flux` — zero open hypotheses):**
    Genuine 4D lattice-measure finite-box Gauss–Ward theorem on `ymExpect4D G C.wilsonPlaq β
    (cube4 (N_lat k))` for arbitrary compact simple `G` and arbitrary `β : ℝ`: summing
    `latRenormSymDivStress` over any 4D box `B = ∏_μ [lo μ, hi μ]` against any continuous
    spectator observable `Φ : (Link4D (cube4 (N_lat k)) → G) → ℝ` cancels every interior site
    identically to `(2 * a)⁻¹` times the pure 2-layer boundary-collar flux expectation
    (time-slab top minus bottom + 3 spatial walls). -/
theorem lattice_renormSymDivStress_box_ward_flux
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D) (a β : ℝ) (k : ℕ) (ν : Fin 4)
    (lo hi : Fin 4 → ℤ) (hlo : ∀ μ : Fin 4, lo μ ≤ hi μ)
    (Φ : (Link4D (cube4 (N_lat k)) → G) → ℝ) (hΦ_cont : Continuous Φ) :
    let N := cube4 (N_lat k)
    let T : Fin 4 → Site4D N → (Link4D N → G) → ℝ := fun μ y U ↦
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k y U
    let B4 := Fintype.piFinset (fun α : Fin 4 ↦ Finset.Icc (lo α) (hi α))
    (∑ x ∈ B4,
        ymExpect4D G C.wilsonPlaq β N
          (fun U ↦ latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν (idxSite N x) U * Φ U)) =
      (2 * a)⁻¹ *
        ∑ μ : Fin 4,
          ∑ y ∈ Fintype.piFinset (fun j : Fin 3 ↦
              Finset.Icc (lo (μ.succAbove j)) (hi (μ.succAbove j))),
            ymExpect4D G C.wilsonPlaq β N (fun U ↦
              ((T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (hi μ + 1) y)) U +
                  T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (hi μ) y)) U) -
               (T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (lo μ) y)) U +
                  T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (lo μ - 1) y)) U)) * Φ U) := by
  intro N T B4
  have hT_cont : ∀ (μ : Fin 4) (y : Site4D N), Continuous (T μ y) := by
    intro μ y
    dsimp only [T, embedTag4D, latticeChannelObs4D]
    refine (continuous_const.mul
      (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν y)).add ?_
    split_ifs
    · exact continuous_const.mul ((continuous_const.mul (hφ_cont k y)).sub continuous_const)
    · exact continuous_const
  have hdiv_cont : ∀ (x : Fin 4 → ℤ),
      Continuous (fun U ↦
        latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν (idxSite N x) U * Φ U) := fun x ↦ by
    refine (continuous_const.mul (continuous_finsetSum _ fun μ _ ↦
      (hT_cont μ _).sub (hT_cont μ _))).mul hΦ_cont
  rw [← ymExpect4D_finsetSum_mewo C.continuous_wilsonPlaq β N B4 _ (fun x _ ↦ hdiv_cont x)]
  have hpt : (fun U ↦ ∑ x ∈ B4,
        latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν (idxSite N x) U * Φ U) =
      fun U ↦ (2 * a)⁻¹ * ∑ μ : Fin 4,
        ∑ y ∈ Fintype.piFinset (fun j : Fin 3 ↦
            Finset.Icc (lo (μ.succAbove j)) (hi (μ.succAbove j))),
          ((T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (hi μ + 1) y)) U +
              T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (hi μ) y)) U) -
           (T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (lo μ) y)) U +
              T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (lo μ - 1) y)) U)) * Φ U := by
    funext U
    have hL : (∑ x ∈ B4,
        latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν (idxSite N x) U * Φ U) =
        (2 * a)⁻¹ * (∑ x ∈ B4, ∑ μ : Fin 4,
          (T μ (idxSite N (x + Pi.single μ 1)) U -
            T μ (idxSite N (x - Pi.single μ 1)) U)) * Φ U := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold latRenormSymDivStress
      simp_rw [idxSite_add_single, idxSite_sub_single]
      rfl
    rw [hL, lattice_symDiv_box_gauss_flux lo hi hlo (fun μ x ↦ T μ (idxSite N x) U),
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hpt, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
  congr 1
  have hface_cont : ∀ (μ : Fin 4) (y : Fin 3 → ℤ),
      Continuous (fun U ↦
        ((T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (hi μ + 1) y)) U +
            T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (hi μ) y)) U) -
         (T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (lo μ) y)) U +
            T μ (idxSite N (μ.insertNth (α := fun _ ↦ ℤ) (lo μ - 1) y)) U)) * Φ U) :=
    fun μ y ↦ (((hT_cont μ _).add (hT_cont μ _)).sub ((hT_cont μ _).add (hT_cont μ _))).mul hΦ_cont
  rw [ymExpect4D_finsetSum_mewo C.continuous_wilsonPlaq β N Finset.univ _
    (fun μ _ ↦ continuous_finsetSum _ fun y _ ↦ hface_cont μ y)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  exact ymExpect4D_finsetSum_mewo C.continuous_wilsonPlaq β N _ _ (fun y _ ↦ hface_cont μ y)

private lemma hasFDerivAt_cons_prod_slot0 (n : ℕ)
    (h : SchwartzMap Spacetime4 ℂ) (G : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN (n + 1)) :
    HasFDerivAt (fun y : SpacetimeN (n + 1) ↦ h (y 0) * G (Fin.tail y))
      (G (Fin.tail x) • ((fderiv ℝ (h : Spacetime4 → ℂ) (x 0)).comp
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1)))) +
        h (x 0) • ((fderiv ℝ (G : SpacetimeN n → ℂ) (Fin.tail x)).comp
          (ContinuousLinearMap.pi fun j : Fin n ↦
            ContinuousLinearMap.proj (R := ℝ) j.succ))) x := by
  let p0 : SpacetimeN (n + 1) →L[ℝ] Spacetime4 :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1))
  have hh : HasFDerivAt (fun y : SpacetimeN (n + 1) ↦ h (y 0))
      ((fderiv ℝ (h : Spacetime4 → ℂ) (x 0)).comp p0) x :=
    (h.differentiableAt (x := x 0)).hasFDerivAt.comp x p0.hasFDerivAt
  let projTail : SpacetimeN (n + 1) →L[ℝ] SpacetimeN n :=
    ContinuousLinearMap.pi fun j : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) j.succ
  have hG : HasFDerivAt (fun y : SpacetimeN (n + 1) ↦ G (Fin.tail y))
      ((fderiv ℝ (G : SpacetimeN n → ℂ) (Fin.tail x)).comp projTail) x :=
    (G.differentiableAt (x := Fin.tail x)).hasFDerivAt.comp x projTail.hasFDerivAt
  have hmul := hh.mul hG
  convert hmul using 1
  ext v
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, p0]
  ring

private lemma schwartzDirDeriv_slot0_prod (n : ℕ) (μ : Fin 4)
    (h : SchwartzMap Spacetime4 ℂ) (G : SchwartzMap (SpacetimeN n) ℂ)
    (H : SchwartzMap (SpacetimeN (n + 1)) ℂ)
    (hH : ∀ x : SpacetimeN (n + 1), H x = h (x 0) * G (Fin.tail x))
    (x : SpacetimeN (n + 1)) :
    schwartzDirDerivCLM (slotBasisVec (n + 1) 0 (basisVec4 μ)) H x =
      schwartzDirDerivCLM (basisVec4 μ) h (x 0) * G (Fin.tail x) := by
  have heq : (H : SpacetimeN (n + 1) → ℂ) = fun y ↦ h (y 0) * G (Fin.tail y) := funext hH
  rw [schwartzDirDerivCLM_apply, schwartzDirDerivCLM_apply, heq,
    (hasFDerivAt_cons_prod_slot0 n h G x).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h0 : slotBasisVec (n + 1) 0 (basisVec4 μ) 0 = basisVec4 μ := by
    simp [slotBasisVec]
  have htail : (ContinuousLinearMap.pi fun j : Fin n ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ Spacetime4) j.succ)
      (slotBasisVec (n + 1) 0 (basisVec4 μ)) = 0 := by
    funext j
    simp [slotBasisVec, Fin.succ_ne_zero]
  rw [h0, htail, map_zero, mul_zero, add_zero, mul_comm]

/-- **`MEWO1` Part 4 (`euclidean_stress_shellFlux_cutoff_invariant`):**
    On every multi-channel Schwinger family `S_mix` obeying off-diagonal Euclidean stress
    conservation (`∑_μ S_{n+1}(T_{μν} :: γs, offDiagSlotDirDeriv (n+1) 0 (basisVec4 μ) F) = 0`),
    the Euclidean shell flux `∑_μ S_{n+1}(T_{μν} :: γs, (∂_μ h) ⊗ G)` is **strictly invariant**
    under every smooth deformation `h₁ → h₂` whose difference `h₁ - h₂` pairs off-diagonally
    with `G` (`H_diff = (h₁ - h₂) ⊗ G ∈ OffDiagSchwartzSubmodule (n + 1)`). -/
theorem euclidean_stress_shellFlux_cutoff_invariant
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hCons : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D) (ν : Fin 4)
      (F : OffDiagSchwartzSubmodule (n + 1)),
      (∑ μ : Fin 4,
        S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
          (offDiagSlotDirDeriv (n + 1) 0 (basisVec4 μ) F)) = 0)
    (n : ℕ) (γs : Fin n → FullChannelIdx4D) (ν : Fin 4)
    (h₁ h₂ : SchwartzMap Spacetime4 ℂ) (G : SchwartzMap (SpacetimeN n) ℂ)
    (F₁ F₂ : Fin 4 → OffDiagSchwartzSubmodule (n + 1))
    (H_diff : OffDiagSchwartzSubmodule (n + 1))
    (hF₁ : ∀ (μ : Fin 4) (x : SpacetimeN (n + 1)),
      (F₁ μ).1 x = schwartzDirDerivCLM (basisVec4 μ) h₁ (x 0) * G (Fin.tail x))
    (hF₂ : ∀ (μ : Fin 4) (x : SpacetimeN (n + 1)),
      (F₂ μ).1 x = schwartzDirDerivCLM (basisVec4 μ) h₂ (x 0) * G (Fin.tail x))
    (hH_diff : ∀ x : SpacetimeN (n + 1), H_diff.1 x = (h₁ - h₂) (x 0) * G (Fin.tail x)) :
    (∑ μ : Fin 4, S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F₁ μ)) =
      ∑ μ : Fin 4, S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F₂ μ) := by
  have hsub_eq : ∀ μ : Fin 4,
      F₁ μ - F₂ μ = offDiagSlotDirDeriv (n + 1) 0 (basisVec4 μ) H_diff := by
    intro μ
    apply Subtype.ext
    ext x
    change (F₁ μ).1 x - (F₂ μ).1 x =
      schwartzDirDerivCLM (slotBasisVec (n + 1) 0 (basisVec4 μ)) H_diff.1 x
    rw [hF₁ μ x, hF₂ μ x, schwartzDirDeriv_slot0_prod n μ (h₁ - h₂) G H_diff.1 hH_diff x,
      map_sub, _root_.sub_apply]
    ring
  have hdiff0 : (∑ μ : Fin 4,
        S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F₁ μ)) -
      (∑ μ : Fin 4, S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F₂ μ)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hstep : (∑ μ : Fin 4,
          (S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F₁ μ) -
            S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F₂ μ))) =
        ∑ μ : Fin 4,
          S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs)
            (offDiagSlotDirDeriv (n + 1) 0 (basisVec4 μ) H_diff) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← map_sub, hsub_eq μ]
    rw [hstep]
    exact hCons n γs ν H_diff
  exact sub_eq_zero.mp hdiff0

private lemma schwartzDirDeriv_timeSpaceProd_zero
    (χ : SchwartzMap ℝ ℂ) (η : SchwartzMap (Fin 3 → ℝ) ℂ) (x : Spacetime4) :
    schwartzDirDerivCLM (basisVec4 0) (schwartzTimeSpaceProd χ η) x =
      schwartzDirDerivCLM (1 : ℝ) χ (x 0) * η (fun j : Fin 3 ↦ x j.succ) := by
  have hfun : (schwartzTimeSpaceProd χ η : Spacetime4 → ℂ) =
      (fun y : Spacetime4 ↦ χ (y 0)) * (fun y : Spacetime4 ↦ η (fun j : Fin 3 ↦ y j.succ)) :=
    funext fun y ↦ schwartzTimeSpaceProd_apply χ η y
  let p0 : Spacetime4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)
  have hχ : HasFDerivAt (fun y : Spacetime4 ↦ χ (y 0))
      ((fderiv ℝ (χ : ℝ → ℂ) (x 0)).comp p0) x :=
    (χ.differentiableAt (x := x 0)).hasFDerivAt.comp x p0.hasFDerivAt
  let pSp : Spacetime4 →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) j.succ
  have hη : HasFDerivAt (fun y : Spacetime4 ↦ η (fun j : Fin 3 ↦ y j.succ))
      ((fderiv ℝ (η : (Fin 3 → ℝ) → ℂ) (fun j : Fin 3 ↦ x j.succ)).comp pSp) x :=
    (η.differentiableAt (x := fun j : Fin 3 ↦ x j.succ)).hasFDerivAt.comp x pSp.hasFDerivAt
  rw [schwartzDirDerivCLM_apply, schwartzDirDerivCLM_apply, hfun, (hχ.mul hη).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, p0]
  have h0 : basisVec4 0 0 = 1 := by simp [basisVec4]
  have hsp : pSp (basisVec4 0) = 0 := by
    funext j; fin_cases j <;> simp [pSp, basisVec4]
  rw [h0, hsp, map_zero, mul_zero, zero_add, mul_comm]

private lemma schwartzDirDeriv_timeSpaceProd_succ
    (χ : SchwartzMap ℝ ℂ) (η : SchwartzMap (Fin 3 → ℝ) ℂ) (j : Fin 3) (x : Spacetime4) :
    schwartzDirDerivCLM (basisVec4 j.succ) (schwartzTimeSpaceProd χ η) x =
      χ (x 0) * schwartzDirDerivCLM (Pi.single j (1 : ℝ)) η (fun i : Fin 3 ↦ x i.succ) := by
  have hfun : (schwartzTimeSpaceProd χ η : Spacetime4 → ℂ) =
      (fun y : Spacetime4 ↦ χ (y 0)) * (fun y : Spacetime4 ↦ η (fun i : Fin 3 ↦ y i.succ)) :=
    funext fun y ↦ schwartzTimeSpaceProd_apply χ η y
  let p0 : Spacetime4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)
  have hχ : HasFDerivAt (fun y : Spacetime4 ↦ χ (y 0))
      ((fderiv ℝ (χ : ℝ → ℂ) (x 0)).comp p0) x :=
    (χ.differentiableAt (x := x 0)).hasFDerivAt.comp x p0.hasFDerivAt
  let pSp : Spacetime4 →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) i.succ
  have hη : HasFDerivAt (fun y : Spacetime4 ↦ η (fun i : Fin 3 ↦ y i.succ))
      ((fderiv ℝ (η : (Fin 3 → ℝ) → ℂ) (fun i : Fin 3 ↦ x i.succ)).comp pSp) x :=
    (η.differentiableAt (x := fun i : Fin 3 ↦ x i.succ)).hasFDerivAt.comp x pSp.hasFDerivAt
  rw [schwartzDirDerivCLM_apply, schwartzDirDerivCLM_apply, hfun, (hχ.mul hη).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, p0]
  have h0 : basisVec4 j.succ 0 = 0 := by fin_cases j <;> simp [basisVec4]
  have hsp : pSp (basisVec4 j.succ) = Pi.single j (1 : ℝ) := by
    funext i; fin_cases j <;> fin_cases i <;> simp [pSp, basisVec4]
  rw [h0, hsp, map_zero, mul_zero, add_zero]

/-- **`MEWO1` Part 5 (`euclidean_stress_slab_plus_annulus_decomposition`):**
    Specializing the smooth enclosing shell cutoff to a spacetime product
    `h = schwartzTimeSpaceProd χ_slab η_R` decomposes the Euclidean 4-divergence shell flux
    identically into the **equal-time slab jump** `S_{n+1}(T_{0ν} :: γs, ((χ_slab') ⊗ η_R) ⊗ G)`
    plus the **spatial-annulus boundary flux**
    `∑_{j : Fin 3} S_{n+1}(T_{j+1, ν} :: γs, (χ_slab ⊗ ∂_{j+1} η_R) ⊗ G)`. -/
theorem euclidean_stress_slab_plus_annulus_decomposition
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (n : ℕ) (γs : Fin n → FullChannelIdx4D) (ν : Fin 4)
    (χ_slab : SchwartzMap ℝ ℂ) (η_R : SchwartzMap (Fin 3 → ℝ) ℂ)
    (G : SchwartzMap (SpacetimeN n) ℂ)
    (F_shell : Fin 4 → OffDiagSchwartzSubmodule (n + 1))
    (F_slab : OffDiagSchwartzSubmodule (n + 1))
    (F_ann : Fin 3 → OffDiagSchwartzSubmodule (n + 1))
    (hF_shell : ∀ (μ : Fin 4) (x : SpacetimeN (n + 1)),
      (F_shell μ).1 x =
        schwartzDirDerivCLM (basisVec4 μ) (schwartzTimeSpaceProd χ_slab η_R) (x 0) *
          G (Fin.tail x))
    (hF_slab : ∀ x : SpacetimeN (n + 1),
      F_slab.1 x =
        schwartzTimeSpaceProd (schwartzDirDerivCLM (1 : ℝ) χ_slab) η_R (x 0) * G (Fin.tail x))
    (hF_ann : ∀ (j : Fin 3) (x : SpacetimeN (n + 1)),
      (F_ann j).1 x =
        schwartzTimeSpaceProd χ_slab (schwartzDirDerivCLM (Pi.single j (1 : ℝ)) η_R) (x 0) *
          G (Fin.tail x)) :
    (∑ μ : Fin 4, S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (F_shell μ)) =
      S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν)) γs) F_slab +
        ∑ j : Fin 3,
          S_mix (n + 1) (Fin.cons (embedTag4D (.stress2pp j.succ ν)) γs) (F_ann j) := by
  rw [Fin.sum_univ_succ]
  have h0 : F_shell 0 = F_slab := by
    apply Subtype.ext
    ext x
    rw [hF_shell 0 x, hF_slab x, schwartzDirDeriv_timeSpaceProd_zero, schwartzTimeSpaceProd_apply]
  have hsp : ∀ j : Fin 3, F_shell j.succ = F_ann j := by
    intro j
    apply Subtype.ext
    ext x
    rw [hF_shell j.succ x, hF_ann j x, schwartzDirDeriv_timeSpaceProd_succ,
      schwartzTimeSpaceProd_apply]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by rw [hsp j]

end LatticeGaussWardAndShellFlux

/-!
## Section 2 (`MEWO2`): `JW-4` Higher-Order Wilson OPE UV Isotropy, `K = 1` Extraction &
## Uniqueness, and Sharp `CP-8` `dimDeficit`-Refusal Foil
-/

section WilsonOPEHigherOrder

/-- **`MEWO2` Part 1 (`clayComplete_ope_identity_uv_isotropy` — zero open hypotheses):**
    Unconditionally on every `Q : ClayCompleteYangMills4D G L` and any two Euclidean unit vectors
    `u₁, u₂` (`euclidNorm4 u₁ = 1`, `euclidNorm4 u₂ = 1`):
    1. Exact UV rotational restoration:
       `wilsonIdentityC .scalar0pp .scalar0pp (r • u₁) /
         wilsonIdentityC .scalar0pp .scalar0pp (r • u₂) → 1` as `r → 0⁺`;
    2. Exact `JW-2`/`JW-4` identity-channel consistency:
       `(twoPointRadial r : ℂ) / wilsonIdentityC .scalar0pp .scalar0pp (r • u₁) → 1` as `r → 0⁺`. -/
theorem clayComplete_ope_identity_uv_isotropy
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L)
    (u₁ u₂ : Spacetime4) (hu₁ : euclidNorm4 u₁ = 1) (hu₂ : euclidNorm4 u₂ = 1) :
    let C₁ := Q.jw4_wilson_ope.wilsonIdentityC .scalar0pp .scalar0pp
    Tendsto (fun r : ℝ ↦ C₁ (r • u₁) / C₁ (r • u₂)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ (Q.jw2_asymptotic_freedom.twoPointRadial r : ℂ) / C₁ (r • u₁))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  intro C₁
  have hc_pos : 0 < Q.jw2_asymptotic_freedom.c_AF := Q.jw2_asymptotic_freedom.hc_AF_pos
  have hc_ne : (Q.jw2_asymptotic_freedom.c_AF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have h1 := Q.jw4_wilson_ope.hIdentity_scalar_af_limit u₁ hu₁
  have h2 := Q.jw4_wilson_ope.hIdentity_scalar_af_limit u₂ hu₂
  have hrad : Tendsto (fun r : ℝ ↦
      ((r ^ 8 * (Real.log (1 / r)) ^ 2 : ℝ) : ℂ) *
        (Q.jw2_asymptotic_freedom.twoPointRadial r : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Q.jw2_asymptotic_freedom.c_AF : ℂ)) := by
    have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
      Q.jw2_asymptotic_freedom.hShortDistance_af_limit
    refine hr.congr fun r ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_mul]
  have hfac_ne : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((r ^ 8 * (Real.log (1 / r)) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
    apply Complex.ofReal_ne_zero.mpr
    have hr_pos : 0 < r := hr.1
    have hlog_pos : 0 < Real.log (1 / r) :=
      Real.log_pos (by rw [one_lt_div hr_pos]; linarith [hr.2])
    positivity
  refine ⟨?_, ?_⟩
  · have hdiv := h1.div h2 hc_ne
    rw [div_self hc_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hfac_ne] with r hf
    exact mul_div_mul_left (C₁ (r • u₁)) (C₁ (r • u₂)) hf
  · have hdiv := hrad.div h1 hc_ne
    rw [div_self hc_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hfac_ne] with r hf
    exact mul_div_mul_left (Q.jw2_asymptotic_freedom.twoPointRadial r : ℂ) (C₁ (r • u₁)) hf

private lemma ope_k1_ratio_err_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}
    (ope : ShortDistanceWilsonOPEClause4D G L base jw1 jw2)
    (a b : CurvatureChannelTag4D) (n : ℕ) (γs : Fin n → jw1.ChannelIdx)
    (x₀ u : Spacetime4) (hu : euclidNorm4 u = 1)
    {δ_spec C_L C_R : ℝ} (hδ : 0 < δ_spec)
    (g : Fin n → SchwartzMap Spacetime4 ℂ)
    (hg_x₀ : ∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀))
    (hg_sep : ∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
      g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂))
    (F_spec : OffDiagSchwartzSubmodule n)
    (hF_spec : ∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j))
    (ρ : ℝ → ℝ) (f_left f_right : ℝ → SchwartzMap Spacetime4 ℂ)
    (F_ab : ℝ → OffDiagSchwartzSubmodule (n + 2))
    (F_center : ℝ → OffDiagSchwartzSubmodule (n + 1))
    (hρ_pos : ∀ r : ℝ, 0 < r → 0 < ρ r)
    (hρ_4 : ∀ r : ℝ, 0 < r → 4 * ρ r ≤ r)
    (hρ_pow : ∀ r : ℝ, 0 < r → ρ r ≤ r ^ (Nat.ceil (max 0 (ope.M_rem 1)) + 9))
    (hfL_supp : ∀ r : ℝ, 0 < r → ∀ w : Spacetime4, f_left r w ≠ 0 →
      euclidNormSq4 (w - (x₀ + (1 / 2 : ℝ) • (r • u))) ≤ (ρ r) ^ 2)
    (hfR_supp : ∀ r : ℝ, 0 < r → ∀ w : Spacetime4, f_right r w ≠ 0 →
      euclidNormSq4 (w - (x₀ - (1 / 2 : ℝ) • (r • u))) ≤ (ρ r) ^ 2)
    (hfL_int : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, f_left r w) = 1)
    (hfR_int : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, f_right r w) = 1)
    (hfL_L1 : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, ‖f_left r w‖) ≤ C_L)
    (hfR_L1 : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, ‖f_right r w‖) ≤ C_R)
    (hF_ab : ∀ r : ℝ, 0 < r → ∀ x : SpacetimeN (n + 2),
      (F_ab r).1 x = f_left r (x 0) * f_right r (x 1) * ∏ j : Fin n, g j (x j.succ.succ))
    (hF_center : ∀ r : ℝ, 0 < r → ∀ y : SpacetimeN (n + 1),
      (F_center r).1 y =
        f_left r (y 0 + (1 / 2 : ℝ) • (r • u)) * ∏ j : Fin n, g j (y j.succ))
    {L_c : ℂ} (hL_ne : L_c ≠ 0)
    (hCent_lim : Tendsto (fun r : ℝ ↦
      jw1.schwinger_mixed (n + 1) (Fin.cons (ope.opeBasis a b 1 0) γs) (F_center r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_c))
    {α : ℝ} (hα : α < ope.M_rem 1) :
    Tendsto (fun r : ℝ ↦
      r ^ (-α) * ‖((jw1.schwinger_mixed (n + 2)
            (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) (F_ab r) -
          ope.wilsonIdentityC a b (r • u) * jw1.schwinger_mixed n γs F_spec) /
        jw1.schwinger_mixed (n + 1) (Fin.cons (ope.opeBasis a b 1 0) γs) (F_center r)) -
        ope.wilsonC a b 1 0 (r • u)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hnorm_ru : ∀ r : ℝ, 0 < r → euclidNorm4 (r • u) = r := by
    intro r hr
    unfold euclidNorm4 euclidNormSq4 at hu ⊢
    have hsq : ∑ μ : Fin 4, (r * u μ) ^ 2 = r ^ 2 * ∑ μ : Fin 4, (u μ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
    have hu_sq : ∑ μ : Fin 4, (u μ) ^ 2 = 1 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) hu
      rw [Real.sq_sqrt (Finset.sum_nonneg fun μ _ ↦ sq_nonneg (u μ)), one_pow] at this
      exact this
    change Real.sqrt (∑ μ : Fin 4, (r * u μ) ^ 2) = r
    rw [hsq, hu_sq, mul_one, Real.sqrt_sq hr.le]
  let r_cut : ℝ := min ope.r_OPE (δ_spec / 2)
  have hr_cut_pos : 0 < r_cut := lt_min ope.hr_OPE_pos (half_pos hδ)
  have hC_L_nn : 0 ≤ C_L := le_trans (integral_nonneg fun _ ↦ norm_nonneg _)
    (hfL_L1 1 one_pos)
  have hC_R_nn : 0 ≤ C_R := le_trans (integral_nonneg fun _ ↦ norm_nonneg _)
    (hfR_L1 1 one_pos)
  let K_bd : ℝ := max 0 (ope.remConst a b 1 n γs x₀ δ_spec g) * (C_L * C_R) * (2 / ‖L_c‖)
  have hCent_lb : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖L_c‖ / 2 ≤
        ‖jw1.schwinger_mixed (n + 1) (Fin.cons (ope.opeBasis a b 1 0) γs) (F_center r)‖ := by
    have hlim_n := hCent_lim.norm
    have hlt : ‖L_c‖ / 2 < ‖L_c‖ := half_lt_self (norm_pos_iff.mpr hL_ne)
    exact (hlim_n.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hpow0 : Tendsto (fun r : ℝ ↦ K_bd * r ^ (ope.M_rem 1 - α))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hpos : 0 < ope.M_rem 1 - α := sub_pos.mpr hα
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (ope.M_rem 1 - α))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) (ope.M_rem 1 - α) (Or.inr hpos.le)).tendsto
      rw [Real.zero_rpow hpos.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h1.const_mul K_bd
  refine squeeze_zero' ?_ ?_ hpow0
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _) (norm_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT hr_cut_pos, hCent_lb] with r hr hclb
    have hr_pos : 0 < r := hr.1
    have hnr : euclidNorm4 (r • u) = r := hnorm_ru r hr_pos
    have hrem := ope.hOPE_asymptotic_remainder a b 1 n γs x₀ (r • u) δ_spec (ρ r)
      (f_left r) (f_right r) g (F_ab r) F_spec (F_center r)
      hδ (by rw [hnr]; exact hr_pos) (by rw [hnr]; exact hr.2.le)
      (hρ_pos r hr_pos) (by rw [hnr]; exact hρ_4 r hr_pos)
      (by rw [hnr]; exact hρ_pow r hr_pos)
      (hfL_supp r hr_pos) (hfR_supp r hr_pos) hg_x₀ hg_sep
      (hF_ab r hr_pos) hF_spec (hF_center r hr_pos)
    rw [hnr, hfL_int r hr_pos, hfR_int r hr_pos, mul_one, mul_one,
      Fin.sum_univ_one, mul_one] at hrem
    set S_c := jw1.schwinger_mixed (n + 1) (Fin.cons (ope.opeBasis a b 1 0) γs) (F_center r)
    set S_ab := jw1.schwinger_mixed (n + 2)
      (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) (F_ab r)
    set S_id := ope.wilsonIdentityC a b (r • u) * jw1.schwinger_mixed n γs F_spec
    set w1 := ope.wilsonC a b 1 0 (r • u)
    have hSc_pos : 0 < ‖S_c‖ := lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hL_ne)) hclb
    have hSc_ne : S_c ≠ 0 := norm_pos_iff.mp hSc_pos
    have hdiv_eq : (S_ab - S_id) / S_c - w1 = (S_ab - (S_id + w1 * S_c)) / S_c := by
      field_simp [hSc_ne]; ring
    rw [hdiv_eq, norm_div]
    have hnum_le : ‖S_ab - (S_id + w1 * S_c)‖ ≤
        max 0 (ope.remConst a b 1 n γs x₀ δ_spec g) * (C_L * C_R) * r ^ ope.M_rem 1 := by
      have hL1_prod : (∫ w : Spacetime4, ‖f_left r w‖) * (∫ w : Spacetime4, ‖f_right r w‖) ≤
          C_L * C_R :=
        mul_le_mul (hfL_L1 r hr_pos) (hfR_L1 r hr_pos)
          (integral_nonneg fun _ ↦ norm_nonneg _) hC_L_nn
      have h1 : ope.remConst a b 1 n γs x₀ δ_spec g *
            ((∫ w : Spacetime4, ‖f_left r w‖) * (∫ w : Spacetime4, ‖f_right r w‖)) ≤
          max 0 (ope.remConst a b 1 n γs x₀ δ_spec g) * (C_L * C_R) := by
        calc ope.remConst a b 1 n γs x₀ δ_spec g *
              ((∫ w : Spacetime4, ‖f_left r w‖) * (∫ w : Spacetime4, ‖f_right r w‖))
            ≤ max 0 (ope.remConst a b 1 n γs x₀ δ_spec g) *
              ((∫ w : Spacetime4, ‖f_left r w‖) * (∫ w : Spacetime4, ‖f_right r w‖)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
                  (integral_nonneg fun _ ↦ norm_nonneg _))
          _ ≤ max 0 (ope.remConst a b 1 n γs x₀ δ_spec g) * (C_L * C_R) :=
              mul_le_mul_of_nonneg_left hL1_prod (le_max_left _ _)
      exact hrem.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le _))
    have hinv_le : ‖S_c‖⁻¹ ≤ 2 / ‖L_c‖ := by
      have h1 : (‖L_c‖ / 2)⁻¹ = 2 / ‖L_c‖ := by field_simp [norm_ne_zero_iff.mpr hL_ne]
      rw [← h1]
      exact inv_anti₀ (half_pos (norm_pos_iff.mpr hL_ne)) hclb
    have hquot : ‖S_ab - (S_id + w1 * S_c)‖ / ‖S_c‖ ≤ K_bd * r ^ ope.M_rem 1 := by
      rw [div_eq_mul_inv]
      calc ‖S_ab - (S_id + w1 * S_c)‖ * ‖S_c‖⁻¹
          ≤ (max 0 (ope.remConst a b 1 n γs x₀ δ_spec g) * (C_L * C_R) * r ^ ope.M_rem 1) *
              (2 / ‖L_c‖) :=
            mul_le_mul hnum_le hinv_le (inv_nonneg.mpr hSc_pos.le)
              (mul_nonneg (mul_nonneg (le_max_left _ _) (mul_nonneg hC_L_nn hC_R_nn))
                (Real.rpow_nonneg hr_pos.le _))
        _ = K_bd * r ^ ope.M_rem 1 := by dsimp only [K_bd]; ring
    calc r ^ (-α) * (‖S_ab - (S_id + w1 * S_c)‖ / ‖S_c‖)
        ≤ r ^ (-α) * (K_bd * r ^ ope.M_rem 1) :=
          mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg hr_pos.le _)
      _ = K_bd * (r ^ (-α) * r ^ ope.M_rem 1) := by ring
      _ = K_bd * r ^ (ope.M_rem 1 - α) := by
          rw [← Real.rpow_add hr_pos]; congr 2; ring

/-- **`MEWO2` Part 2 (`clayComplete_ope_subleading_k1_extraction_and_uniqueness` — zero open
    hypotheses):**
    For any two `ShortDistanceWilsonOPEClause4D` clauses `ope₁, ope₂` on the same
    `(base, jw1, jw2)` sharing `opeBasis a b 1 0` and `wilsonIdentityC a b`, whenever a
    spectator family satisfies `S_{n+1}(O_0, γs; F_center r) → L_c ≠ 0`:
    1. Each subtracted ratio extracts `wilsonC a b 1 0 (r • u)` to order `o(r^α)` for every
       `α < M_rem 1`;
    2. `ope₁.wilsonC a b 1 0 (r • u)` and `ope₂.wilsonC a b 1 0 (r • u)` agree up to `o(r^α)`
       for every `α < min (ope₁.M_rem 1) (ope₂.M_rem 1)`. -/
theorem clayComplete_ope_subleading_k1_extraction_and_uniqueness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}
    (ope₁ ope₂ : ShortDistanceWilsonOPEClause4D G L base jw1 jw2)
    (a b : CurvatureChannelTag4D)
    (hBasis_eq : ope₁.opeBasis a b 1 0 = ope₂.opeBasis a b 1 0)
    (hId_eq : ope₁.wilsonIdentityC a b = ope₂.wilsonIdentityC a b)
    (n : ℕ) (γs : Fin n → jw1.ChannelIdx)
    (x₀ u : Spacetime4) (hu : euclidNorm4 u = 1)
    {δ_spec C_L C_R : ℝ} (hδ : 0 < δ_spec)
    (g : Fin n → SchwartzMap Spacetime4 ℂ)
    (hg_x₀ : ∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀))
    (hg_sep : ∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
      g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂))
    (F_spec : OffDiagSchwartzSubmodule n)
    (hF_spec : ∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j))
    (ρ : ℝ → ℝ) (f_left f_right : ℝ → SchwartzMap Spacetime4 ℂ)
    (F_ab : ℝ → OffDiagSchwartzSubmodule (n + 2))
    (F_center : ℝ → OffDiagSchwartzSubmodule (n + 1))
    (hρ_pos : ∀ r : ℝ, 0 < r → 0 < ρ r)
    (hρ_4 : ∀ r : ℝ, 0 < r → 4 * ρ r ≤ r)
    (hρ_pow1 : ∀ r : ℝ, 0 < r → ρ r ≤ r ^ (Nat.ceil (max 0 (ope₁.M_rem 1)) + 9))
    (hρ_pow2 : ∀ r : ℝ, 0 < r → ρ r ≤ r ^ (Nat.ceil (max 0 (ope₂.M_rem 1)) + 9))
    (hfL_supp : ∀ r : ℝ, 0 < r → ∀ w : Spacetime4, f_left r w ≠ 0 →
      euclidNormSq4 (w - (x₀ + (1 / 2 : ℝ) • (r • u))) ≤ (ρ r) ^ 2)
    (hfR_supp : ∀ r : ℝ, 0 < r → ∀ w : Spacetime4, f_right r w ≠ 0 →
      euclidNormSq4 (w - (x₀ - (1 / 2 : ℝ) • (r • u))) ≤ (ρ r) ^ 2)
    (hfL_int : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, f_left r w) = 1)
    (hfR_int : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, f_right r w) = 1)
    (hfL_L1 : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, ‖f_left r w‖) ≤ C_L)
    (hfR_L1 : ∀ r : ℝ, 0 < r → (∫ w : Spacetime4, ‖f_right r w‖) ≤ C_R)
    (hF_ab : ∀ r : ℝ, 0 < r → ∀ x : SpacetimeN (n + 2),
      (F_ab r).1 x = f_left r (x 0) * f_right r (x 1) * ∏ j : Fin n, g j (x j.succ.succ))
    (hF_center : ∀ r : ℝ, 0 < r → ∀ y : SpacetimeN (n + 1),
      (F_center r).1 y =
        f_left r (y 0 + (1 / 2 : ℝ) • (r • u)) * ∏ j : Fin n, g j (y j.succ))
    {L_c : ℂ} (hL_ne : L_c ≠ 0)
    (hCent_lim : Tendsto (fun r : ℝ ↦
      jw1.schwinger_mixed (n + 1) (Fin.cons (ope₁.opeBasis a b 1 0) γs) (F_center r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_c))
    {α : ℝ} (hα : α < min (ope₁.M_rem 1) (ope₂.M_rem 1)) :
    Tendsto (fun r : ℝ ↦
      r ^ (-α) * ‖((jw1.schwinger_mixed (n + 2)
            (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) (F_ab r) -
          ope₁.wilsonIdentityC a b (r • u) * jw1.schwinger_mixed n γs F_spec) /
        jw1.schwinger_mixed (n + 1) (Fin.cons (ope₁.opeBasis a b 1 0) γs) (F_center r)) -
        ope₁.wilsonC a b 1 0 (r • u)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦
      r ^ (-α) * ‖ope₁.wilsonC a b 1 0 (r • u) - ope₂.wilsonC a b 1 0 (r • u)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h1 := ope_k1_ratio_err_bound ope₁ a b n γs x₀ u hu hδ g hg_x₀ hg_sep F_spec hF_spec
    ρ f_left f_right F_ab F_center hρ_pos hρ_4 hρ_pow1 hfL_supp hfR_supp hfL_int hfR_int
    hfL_L1 hfR_L1 hF_ab hF_center hL_ne hCent_lim (lt_of_lt_of_le hα (min_le_left _ _))
  have hCent_lim2 : Tendsto (fun r : ℝ ↦
      jw1.schwinger_mixed (n + 1) (Fin.cons (ope₂.opeBasis a b 1 0) γs) (F_center r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_c) := by rwa [← hBasis_eq]
  have h2 := ope_k1_ratio_err_bound ope₂ a b n γs x₀ u hu hδ g hg_x₀ hg_sep F_spec hF_spec
    ρ f_left f_right F_ab F_center hρ_pos hρ_4 hρ_pow2 hfL_supp hfR_supp hfL_int hfR_int
    hfL_L1 hfR_L1 hF_ab hF_center hL_ne hCent_lim2 (lt_of_lt_of_le hα (min_le_right _ _))
  refine ⟨h1, ?_⟩
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_nn : 0 ≤ r ^ (-α) := Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hr_nn
    let Q_r : ℂ :=
      (jw1.schwinger_mixed (n + 2)
          (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) (F_ab r) -
        ope₁.wilsonIdentityC a b (r • u) * jw1.schwinger_mixed n γs F_spec) /
      jw1.schwinger_mixed (n + 1) (Fin.cons (ope₁.opeBasis a b 1 0) γs) (F_center r)
    have hQ2 : (jw1.schwinger_mixed (n + 2)
          (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) (F_ab r) -
        ope₂.wilsonIdentityC a b (r • u) * jw1.schwinger_mixed n γs F_spec) /
      jw1.schwinger_mixed (n + 1) (Fin.cons (ope₂.opeBasis a b 1 0) γs) (F_center r) = Q_r := by
      dsimp only [Q_r]; rw [hBasis_eq, hId_eq]
    rw [hQ2]
    have htri := norm_sub_le (Q_r - ope₂.wilsonC a b 1 0 (r • u))
      (Q_r - ope₁.wilsonC a b 1 0 (r • u))
    have hdiff : (Q_r - ope₂.wilsonC a b 1 0 (r • u)) - (Q_r - ope₁.wilsonC a b 1 0 (r • u)) =
        ope₁.wilsonC a b 1 0 (r • u) - ope₂.wilsonC a b 1 0 (r • u) := by ring
    rw [hdiff] at htri
    linarith

/-- **`MEWO2` Part 3 (`wilsonOPE_const_refutes_highDim_powerLog_bound` — sharp `CP-8` foil,
    zero open hypotheses):**
    Whenever `d_a + d_b < d_O` (e.g., a dimension-10 composite operator in the `4 × 4` scalar
    OPE), NO constant nonzero coefficient `w ≡ 1` can satisfy the `JW-4` power-log engineering
    dimension bound `‖w z‖ ≤ A * |z|^{d_O - d_a - d_b} * (1 + |log |z||)^p` on `0 < |z| ≤ r_OPE`. -/
theorem wilsonOPE_const_refutes_highDim_powerLog_bound
    (d_a d_b d_O p : ℕ) (hdim : d_a + d_b < d_O)
    (A r_OPE : ℝ) (hr_OPE : 0 < r_OPE)
    (u : Spacetime4) (hu : euclidNorm4 u = 1) :
    ¬ (∀ z : Spacetime4, 0 < euclidNorm4 z → euclidNorm4 z ≤ r_OPE →
        ‖(1 : ℂ)‖ ≤ A * (euclidNorm4 z) ^ ((d_O : ℝ) - (d_a : ℝ) - (d_b : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ p) := by
  intro hbd
  let δ : ℝ := (d_O : ℝ) - (d_a : ℝ) - (d_b : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hcast : ((d_a + d_b : ℕ) : ℝ) < (d_O : ℝ) := Nat.cast_lt.mpr hdim
    push_cast at hcast
    linarith
  have hlog_pow0 : Tendsto (fun r : ℝ ↦ r ^ (δ / ((p : ℝ) + 1)) * (1 + |Real.log r|))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hε : 0 < δ / ((p : ℝ) + 1) := div_pos hδ_pos (by positivity)
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (δ / ((p : ℝ) + 1))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) (δ / ((p : ℝ) + 1)) (Or.inr hε.le)).tendsto
      rw [Real.zero_rpow hε.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ Real.log r * r ^ (δ / ((p : ℝ) + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := tendsto_log_mul_rpow_nhdsGT_zero hε
    have h2' : Tendsto (fun r : ℝ ↦ r ^ (δ / ((p : ℝ) + 1)) * |Real.log r|)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have habs := h2.abs
      rw [abs_zero] at habs
      refine habs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hr).le _), mul_comm]
    have hadd := h1.add h2'
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    ring
  have hrhs0 : Tendsto (fun r : ℝ ↦ A * r ^ δ * (1 + |Real.log r|) ^ p)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hp0 : Tendsto (fun r : ℝ ↦ (r ^ (δ / ((p : ℝ) + 1)) * (1 + |Real.log r|)) ^ p)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) ^ p)) := hlog_pow0.pow p
    have hrem : Tendsto (fun r : ℝ ↦ r ^ (δ / ((p : ℝ) + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hε : 0 < δ / ((p : ℝ) + 1) := div_pos hδ_pos (by positivity)
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) (δ / ((p : ℝ) + 1)) (Or.inr hε.le)).tendsto
      rw [Real.zero_rpow hε.ne'] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hmul := (hrem.mul hp0).const_mul A
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := Set.mem_Ioi.mp hr
    rw [mul_pow, ← Real.rpow_natCast (r ^ (δ / ((p : ℝ) + 1))) p,
      ← Real.rpow_mul hr_pos.le]
    have hexp : r ^ (δ / ((p : ℝ) + 1)) * r ^ (δ / ((p : ℝ) + 1) * (p : ℝ)) = r ^ δ := by
      rw [← Real.rpow_add hr_pos]
      congr 1
      have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hp1]
      ring
    calc A * (r ^ (δ / ((p : ℝ) + 1)) *
            (r ^ (δ / ((p : ℝ) + 1) * (p : ℝ)) * (1 + |Real.log r|) ^ p))
        = A * ((r ^ (δ / ((p : ℝ) + 1)) * r ^ (δ / ((p : ℝ) + 1) * (p : ℝ))) *
            (1 + |Real.log r|) ^ p) := by ring
      _ = A * (r ^ δ * (1 + |Real.log r|) ^ p) := by rw [hexp]
      _ = A * r ^ δ * (1 + |Real.log r|) ^ p := by ring
  have hev_lt := hrhs0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev_both := hev_lt.and (Ioo_mem_nhdsGT hr_OPE)
  obtain ⟨r, hlt1, hr_pos, hr_lt⟩ := hev_both.exists
  have hnr : euclidNorm4 (r • u) = r := by
    unfold euclidNorm4 euclidNormSq4 at hu ⊢
    have hsq : ∑ μ : Fin 4, (r * u μ) ^ 2 = r ^ 2 * ∑ μ : Fin 4, (u μ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
    have hu_sq : ∑ μ : Fin 4, (u μ) ^ 2 = 1 := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) hu
      rw [Real.sq_sqrt (Finset.sum_nonneg fun μ _ ↦ sq_nonneg (u μ)), one_pow] at this
      exact this
    change Real.sqrt (∑ μ : Fin 4, (r * u μ) ^ 2) = r
    rw [hsq, hu_sq, mul_one, Real.sqrt_sq hr_pos.le]
  have hge := hbd (r • u) (by rw [hnr]; exact hr_pos) (by rw [hnr]; exact hr_lt.le)
  rw [hnr, norm_one] at hge
  linarith

end WilsonOPEHigherOrder

/-!
## Section 3 (`MEWO3`): `CP-10` Forward-Tube Holomorphy Uniqueness, Cauchy–Riemann &
## Vacuum-Cluster Exponential Decay, and Concrete `§76.2` Refusal Foil
-/

section CP10ForwardTubeRigidity

private lemma mem_forwardCone4D_add_pos_e0 {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D)
    {ε : ℝ} (hε : 0 < ε) :
    y + ε • basisVec4 0 ∈ ForwardCone4D := by
  have hy0 : 0 ≤ y 0 := hy.1
  have hysq : 0 ≤ minkowskiSq4 y := hy.2
  have h0 : (y + ε • basisVec4 0) 0 = y 0 + ε := by simp [basisVec4]
  have h1 : (y + ε • basisVec4 0) 1 = y 1 := by simp [basisVec4]
  have h2 : (y + ε • basisVec4 0) 2 = y 2 := by simp [basisVec4]
  have h3 : (y + ε • basisVec4 0) 3 = y 3 := by simp [basisVec4]
  refine ⟨by rw [h0]; linarith, ?_⟩
  unfold minkowskiSq4 at hysq ⊢
  rw [h0, h1, h2, h3]
  nlinarith

private lemma strip_eq_zero_of_real_zero_mewo {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {w : ℂ | |w.im| < r})
    (hzero : ∀ t : ℝ, g (t : ℂ) = 0) :
    ∀ w : ℂ, |w.im| < r → g w = 0 := by
  let U : Set ℂ := {w : ℂ | |w.im| < r}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change |(a • z₁ + b • z₂).im| < r
    have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp
    rw [him]
    have htri := abs_add_le (a * z₁.im) (b * z₂.im)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    have h1 : |z₁.im| < r := hz₁
    have h2 : |z₂.im| < r := hz₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have hsum_lt : a * |z₁.im| + b * |z₂.im| < a * r + b * r :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha_pos)
          (mul_le_mul_of_nonneg_left h2.le hb)
      have hab_eq : a * r + b * r = r := by linear_combination r * hab
      linarith
  have hana : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU_open
  have h0_mem : (0 : ℂ) ∈ U := by simp [U, hr]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [Metric.mem_nhdsWithin_iff] at hV
    obtain ⟨δ, hδ, hsub⟩ := hV
    let w₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hw₁_ball : w₁ ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      dsimp only [w₁]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hw₁_ne : w₁ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [w₁, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    exact ⟨w₁, hsub ⟨hw₁_ball, hw₁_ne⟩, hzero (δ / 2)⟩
  intro w hw
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conv.isPreconnected
    h0_mem hfreq hw

private lemma complex_vec_re_im_update (x y : Spacetime4) (μ₀ : Fin 4) (w : ℂ) :
    let z₀ : Fin 4 → ℂ := fun ν ↦ (x ν : ℂ) + (y ν : ℂ) * Complex.I
    (fun ν : Fin 4 ↦ (Function.update z₀ μ₀ w ν).re) = Function.update x μ₀ w.re ∧
    imVec4 (Function.update z₀ μ₀ w) = Function.update y μ₀ w.im := by
  intro z₀
  constructor <;>
  · funext ν
    by_cases h : ν = μ₀
    · subst h; simp [imVec4]
    · simp [imVec4, z₀, h]

/-- **`MEWO3` Part 1 (`cp10_tube_unique_of_imagTime_semigroup` — zero open hypotheses):**
    Any two operator families `U₁, U₂ : Spacetime4 → Spacetime4 → (H →L[ℂ] H)` satisfying `CP-10`
    (`ContinuousOn` on `Set.univ ×ˢ ClosedForwardCone4D` and coordinatewise holomorphy on
    `ForwardCone4D`), real-boundary agreement `U₁ x 0 = U₂ x 0`, translation composition
    `U_k x y = (U_k x 0).comp (U_k 0 y)`, and agreement on the Euclidean imaginary-time OS
    semigroup `(0, t • basisVec4 0)` (`t > 0`) are **identically equal on ALL of
    `Spacetime4 × ClosedForwardCone4D`**. -/
theorem cp10_tube_unique_of_imagTime_semigroup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U₁ U₂ : Spacetime4 → Spacetime4 → (H →L[ℂ] H))
    (hCont₁ : ∀ φ ψ : H,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, U₁ p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D))
    (hCont₂ : ∀ φ ψ : H,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, U₂ p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D))
    (hHolo₁ : ∀ (φ ψ : H) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, U₁ (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ) (z₀ μ₀))
    (hHolo₂ : ∀ (φ ψ : H) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, U₂ (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ) (z₀ μ₀))
    (hComp₁ : ∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D →
      U₁ x y = (U₁ x 0).comp (U₁ 0 y))
    (hComp₂ : ∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D →
      U₂ x y = (U₂ x 0).comp (U₂ 0 y))
    (hReal : ∀ x : Spacetime4, U₁ x 0 = U₂ x 0)
    (hImag : ∀ t : ℝ, 0 < t → U₁ 0 (t • basisVec4 0) = U₂ 0 (t • basisVec4 0)) :
    ∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D → U₁ x y = U₂ x y := by
  have hstep0 : ∀ (φ ψ : H) (x : Spacetime4) (y₀ : ℝ), 0 < y₀ →
      ⟪φ, U₁ x ![y₀, 0, 0, 0] ψ⟫_ℂ - ⟪φ, U₂ x ![y₀, 0, 0, 0] ψ⟫_ℂ = 0 := by
    intro φ ψ x y₀ hy₀
    have heq_vec : (![y₀, 0, 0, 0] : Spacetime4) = y₀ • basisVec4 0 := by
      funext ν; fin_cases ν <;> simp [basisVec4]
    have hcl : y₀ • basisVec4 0 ∈ ClosedForwardCone4D := by
      refine ⟨by simp [basisVec4, hy₀.le], ?_⟩
      have hsq : 0 ≤ y₀ ^ 2 := sq_nonneg y₀
      unfold minkowskiSq4; simp [basisVec4]; linarith
    rw [heq_vec, hComp₁ x _ hcl, hComp₂ x _ hcl, hReal x, hImag y₀ hy₀, sub_self]
  have hdiff_holo : ∀ (φ ψ : H) (x y : Spacetime4) (μ₀ : Fin 4) (r : ℝ)
      (hcone : ∀ w : ℂ, |w.im| < r → Function.update y μ₀ w.im ∈ ForwardCone4D),
      DifferentiableOn ℂ (fun w : ℂ ↦
        ⟪φ, U₁ (Function.update x μ₀ w.re) (Function.update y μ₀ w.im) ψ⟫_ℂ -
          ⟪φ, U₂ (Function.update x μ₀ w.re) (Function.update y μ₀ w.im) ψ⟫_ℂ)
        {w : ℂ | |w.im| < r} := by
    intro φ ψ x y μ₀ r hcone w hw
    let z₀ : Fin 4 → ℂ := fun ν ↦ (x ν : ℂ) + (y ν : ℂ) * Complex.I
    let z_w : Fin 4 → ℂ := Function.update z₀ μ₀ w
    have hzw_cone : imVec4 z_w ∈ ForwardCone4D := by
      have hreim := complex_vec_re_im_update x y μ₀ w
      dsimp only [z_w, z₀]; rw [hreim.2]; exact hcone w hw
    have hd1 := hHolo₁ φ ψ z_w μ₀ hzw_cone
    have hd2 := hHolo₂ φ ψ z_w μ₀ hzw_cone
    have hzw_eq : z_w μ₀ = w := Function.update_self μ₀ w z₀
    rw [hzw_eq] at hd1 hd2
    have hfn1 : (fun w' : ℂ ↦
          ⟪φ, U₁ (fun ν ↦ (Function.update z_w μ₀ w' ν).re)
            (imVec4 (Function.update z_w μ₀ w')) ψ⟫_ℂ) =
        fun w' : ℂ ↦ ⟪φ, U₁ (Function.update x μ₀ w'.re) (Function.update y μ₀ w'.im) ψ⟫_ℂ := by
      funext w'
      have hupd : Function.update z_w μ₀ w' = Function.update z₀ μ₀ w' := by
        funext ν; by_cases hν : ν = μ₀ <;> simp [z_w, hν]
      rw [hupd]
      have hreim := complex_vec_re_im_update x y μ₀ w'
      dsimp only [z₀]; rw [hreim.1, hreim.2]
    have hfn2 : (fun w' : ℂ ↦
          ⟪φ, U₂ (fun ν ↦ (Function.update z_w μ₀ w' ν).re)
            (imVec4 (Function.update z_w μ₀ w')) ψ⟫_ℂ) =
        fun w' : ℂ ↦ ⟪φ, U₂ (Function.update x μ₀ w'.re) (Function.update y μ₀ w'.im) ψ⟫_ℂ := by
      funext w'
      have hupd : Function.update z_w μ₀ w' = Function.update z₀ μ₀ w' := by
        funext ν; by_cases hν : ν = μ₀ <;> simp [z_w, hν]
      rw [hupd]
      have hreim := complex_vec_re_im_update x y μ₀ w'
      dsimp only [z₀]; rw [hreim.1, hreim.2]
    rw [hfn1] at hd1
    rw [hfn2] at hd2
    exact (hd1.sub hd2).differentiableWithinAt
  have hstep1 : ∀ (φ ψ : H) (x : Spacetime4) (y₀ y₁ : ℝ), 0 < y₀ → y₁ ^ 2 < y₀ ^ 2 →
      ⟪φ, U₁ x ![y₀, y₁, 0, 0] ψ⟫_ℂ - ⟪φ, U₂ x ![y₀, y₁, 0, 0] ψ⟫_ℂ = 0 := by
    intro φ ψ x y₀ y₁ hy₀ hy₁
    have hcone : ∀ w : ℂ, |w.im| < y₀ →
        Function.update (![y₀, 0, 0, 0] : Spacetime4) 1 w.im ∈ ForwardCone4D := by
      intro w hw
      have hsq : w.im ^ 2 < y₀ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hy₀]; exact hw)
      refine ⟨by simp [hy₀], ?_⟩
      unfold minkowskiSq4; simp; linarith
    have hhd := hdiff_holo φ ψ x ![y₀, 0, 0, 0] 1 y₀ hcone
    have h0 := strip_eq_zero_of_real_zero_mewo hy₀ _ hhd (fun t ↦ by
      have hupd_y : Function.update (![y₀, 0, 0, 0] : Spacetime4) 1 (t : ℂ).im =
          ![y₀, 0, 0, 0] := by
        funext ν; fin_cases ν <;> simp
      rw [hupd_y]
      exact hstep0 φ ψ (Function.update x 1 (t : ℂ).re) y₀ hy₀)
    have h1_lt : |y₁| < y₀ := by
      have hsq : |y₁| ^ 2 < y₀ ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg y₁]
    have heval := h0 ((x 1 : ℂ) + (y₁ : ℂ) * Complex.I) (by simp [h1_lt])
    have hre_upd : Function.update x 1 ((x 1 : ℂ) + (y₁ : ℂ) * Complex.I).re = x := by
      simp [Function.update_eq_self]
    have him_upd : Function.update (![y₀, 0, 0, 0] : Spacetime4) 1
        ((x 1 : ℂ) + (y₁ : ℂ) * Complex.I).im = ![y₀, y₁, 0, 0] := by
      funext ν; fin_cases ν <;> simp
    rwa [hre_upd, him_upd] at heval
  have hstep2 : ∀ (φ ψ : H) (x : Spacetime4) (y₀ y₁ y₂ : ℝ),
      0 < y₀ → y₁ ^ 2 + y₂ ^ 2 < y₀ ^ 2 →
      ⟪φ, U₁ x ![y₀, y₁, y₂, 0] ψ⟫_ℂ - ⟪φ, U₂ x ![y₀, y₁, y₂, 0] ψ⟫_ℂ = 0 := by
    intro φ ψ x y₀ y₁ y₂ hy₀ hy₁₂
    have hr2_sq : 0 < y₀ ^ 2 - y₁ ^ 2 := by nlinarith [sq_nonneg y₂]
    let r₂ : ℝ := Real.sqrt (y₀ ^ 2 - y₁ ^ 2)
    have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hr2_sq
    have hcone : ∀ w : ℂ, |w.im| < r₂ →
        Function.update (![y₀, y₁, 0, 0] : Spacetime4) 2 w.im ∈ ForwardCone4D := by
      intro w hw
      have hsq : w.im ^ 2 < y₀ ^ 2 - y₁ ^ 2 := by
        have h1 : w.im ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr₂]; exact hw)
        rwa [Real.sq_sqrt hr2_sq.le] at h1
      refine ⟨by simp [hy₀], ?_⟩
      unfold minkowskiSq4; simp; linarith
    have hhd := hdiff_holo φ ψ x ![y₀, y₁, 0, 0] 2 r₂ hcone
    have h0 := strip_eq_zero_of_real_zero_mewo hr₂ _ hhd (fun t ↦ by
      have hupd_y : Function.update (![y₀, y₁, 0, 0] : Spacetime4) 2 (t : ℂ).im =
          ![y₀, y₁, 0, 0] := by
        funext ν; fin_cases ν <;> simp
      rw [hupd_y]
      exact hstep1 φ ψ (Function.update x 2 (t : ℂ).re) y₀ y₁ hy₀ (by linarith))
    have h2_lt : |y₂| < r₂ := by
      have hsq : |y₂| ^ 2 < r₂ ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hr2_sq.le]; linarith
      nlinarith [abs_nonneg y₂]
    have heval := h0 ((x 2 : ℂ) + (y₂ : ℂ) * Complex.I) (by simp [h2_lt])
    have hre_upd : Function.update x 2 ((x 2 : ℂ) + (y₂ : ℂ) * Complex.I).re = x := by
      simp [Function.update_eq_self]
    have him_upd : Function.update (![y₀, y₁, 0, 0] : Spacetime4) 2
        ((x 2 : ℂ) + (y₂ : ℂ) * Complex.I).im = ![y₀, y₁, y₂, 0] := by
      funext ν; fin_cases ν <;> simp
    rwa [hre_upd, him_upd] at heval
  have hopen : ∀ (φ ψ : H) (x y : Spacetime4), y ∈ ForwardCone4D →
      ⟪φ, U₁ x y ψ⟫_ℂ = ⟪φ, U₂ x y ψ⟫_ℂ := by
    intro φ ψ x y hy
    have hy0 : 0 < y 0 := hy.1
    have hysq : 0 < minkowskiSq4 y := hy.2
    unfold minkowskiSq4 at hysq
    have hr3_sq : 0 < (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2 := by nlinarith [sq_nonneg (y 3)]
    let r₃ : ℝ := Real.sqrt ((y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2)
    have hr₃ : 0 < r₃ := Real.sqrt_pos.mpr hr3_sq
    have hcone : ∀ w : ℂ, |w.im| < r₃ →
        Function.update (![y 0, y 1, y 2, 0] : Spacetime4) 3 w.im ∈ ForwardCone4D := by
      intro w hw
      have hsq : w.im ^ 2 < (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2 := by
        have h1 : w.im ^ 2 < r₃ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr₃]; exact hw)
        rwa [Real.sq_sqrt hr3_sq.le] at h1
      refine ⟨by simp [hy0], ?_⟩
      unfold minkowskiSq4; simp; linarith
    have hhd := hdiff_holo φ ψ x ![y 0, y 1, y 2, 0] 3 r₃ hcone
    have h0 := strip_eq_zero_of_real_zero_mewo hr₃ _ hhd (fun t ↦ by
      have hupd_y : Function.update (![y 0, y 1, y 2, 0] : Spacetime4) 3 (t : ℂ).im =
          ![y 0, y 1, y 2, 0] := by
        funext ν; fin_cases ν <;> simp
      rw [hupd_y]
      exact hstep2 φ ψ (Function.update x 3 (t : ℂ).re) (y 0) (y 1) (y 2) hy0 (by linarith))
    have h3_lt : |y 3| < r₃ := by
      have hsq : |y 3| ^ 2 < r₃ ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hr3_sq.le]; linarith
      nlinarith [abs_nonneg (y 3)]
    have heval := h0 ((x 3 : ℂ) + (y 3 : ℂ) * Complex.I) (by simp [h3_lt])
    have hre_upd : Function.update x 3 ((x 3 : ℂ) + (y 3 : ℂ) * Complex.I).re = x := by
      simp [Function.update_eq_self]
    have him_upd : Function.update (![y 0, y 1, y 2, 0] : Spacetime4) 3
        ((x 3 : ℂ) + (y 3 : ℂ) * Complex.I).im = y := by
      funext ν; fin_cases ν <;> simp
    rw [hre_upd, him_upd] at heval
    exact sub_eq_zero.mp heval
  intro x y hy
  ext ψ
  refine ext_inner_left ℂ fun φ ↦ ?_
  let p_seq : ℕ → Spacetime4 × Spacetime4 := fun n ↦ (x, y + (1 / ((n : ℝ) + 1)) • basisVec4 0)
  have hp_mem : ∀ n : ℕ, p_seq n ∈ (Set.univ : Set Spacetime4) ×ˢ ClosedForwardCone4D := fun n ↦ by
    have hfc := mem_forwardCone4D_add_pos_e0 hy (by positivity : 0 < 1 / ((n : ℝ) + 1))
    exact ⟨Set.mem_univ _, hfc.1.le, hfc.2.le⟩
  have hp_lim : Tendsto p_seq atTop (𝓝 (x, y)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • basisVec4 0) atTop (𝓝 0) := by
      have hsc : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hsc.smul_const (basisVec4 0)
    simpa using tendsto_const_nhds.add h0
  have hp_within : Tendsto p_seq atTop
      (nhdsWithin (x, y) ((Set.univ : Set Spacetime4) ×ˢ ClosedForwardCone4D)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
      (Eventually.of_forall hp_mem)
  have hl1 := ((hCont₁ φ ψ) (x, y) ⟨Set.mem_univ _, hy⟩).tendsto.comp hp_within
  have hl2 := ((hCont₂ φ ψ) (x, y) ⟨Set.mem_univ _, hy⟩).tendsto.comp hp_within
  have hl1_eq : (fun n : ℕ ↦ ⟪φ, U₁ (p_seq n).1 (p_seq n).2 ψ⟫_ℂ) =
      fun n : ℕ ↦ ⟪φ, U₂ (p_seq n).1 (p_seq n).2 ψ⟫_ℂ := funext fun n ↦
    hopen φ ψ x (p_seq n).2
      (mem_forwardCone4D_add_pos_e0 hy (by positivity : 0 < 1 / ((n : ℝ) + 1)))
  exact tendsto_nhds_unique (hl1.congr fun n ↦ congrFun hl1_eq n) hl2

private lemma const_of_hasDerivAt_zero_Ioo_mewo {f : ℝ → ℂ} {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, f s = f t := by
  intro s hs t ht
  have hconv : Convex ℝ (Set.Ioo a b) := convex_Ioo a b
  have hfd : ∀ x ∈ Set.Ioo a b, fderivWithin ℝ f (Set.Ioo a b) x = 0 := fun x hx ↦ by
    rw [fderivWithin_of_isOpen isOpen_Ioo hx, (hderiv x hx).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  exact hconv.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) hfd hs ht

/-- **`MEWO3` Part 2 (`cp10_tube_cauchyRiemann_and_exp_decay_perp_vacuum` — zero open
    hypotheses):**
    Unconditionally on every `Q : ClayCompleteYangMills4D G L`:
    1. Exact Cauchy–Riemann on `ForwardCone4D`: for every `φ, ψ`, `x`, `y ∈ ForwardCone4D`, and
       `μ₀ : Fin 4`, `∂_{y_{μ₀}} ⟪φ, U_tube_full x y ψ⟫ = i · ∂_{x_{μ₀}} ⟪φ, U_tube_full x y ψ⟫`;
    2. Unconditional vacuum invariance across the entire closed forward tube:
       `∀ x, ∀ y ∈ ClosedForwardCone4D, U_tube_full x y Ω_full = Ω_full` (derived from `CP-10`
       Cauchy–Riemann + translation invariance + vacuum uniqueness);
    3. Exact forward-tube vacuum-cluster exponential decay on `H_full`:
       `‖⟪φ, U_tube_full x y ψ⟫ - ⟪φ, Ω_full⟫ ⟪Ω_full, ψ⟫‖ ≤
         Real.exp (-Δ_full * properTime4D y) * ‖φ‖ * ‖ψ‖`. -/
theorem cp10_tube_cauchyRiemann_and_exp_decay_perp_vacuum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) :
    let jw1 := Q.jw1_local_poly
    (∀ (φ ψ : jw1.H_full) (x y : Spacetime4) (μ₀ : Fin 4), y ∈ ForwardCone4D →
      ∃ d : ℂ,
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_tube_full (x + t • basisVec4 μ₀) y ψ⟫_ℂ) d 0 ∧
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_tube_full x (y + t • basisVec4 μ₀) ψ⟫_ℂ)
          (Complex.I * d) 0) ∧
    (∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D →
      jw1.U_tube_full x y jw1.Ω_full = jw1.Ω_full) ∧
    (∀ (φ ψ : jw1.H_full) (x y : Spacetime4), y ∈ ClosedForwardCone4D →
      ‖⟪φ, jw1.U_tube_full x y ψ⟫_ℂ - ⟪φ, jw1.Ω_full⟫_ℂ * ⟪jw1.Ω_full, ψ⟫_ℂ‖ ≤
        Real.exp (-jw1.Δ_full * properTime4D y) * ‖φ‖ * ‖ψ‖) := by
  intro jw1
  have hCR : ∀ (φ ψ : jw1.H_full) (x y : Spacetime4) (μ₀ : Fin 4), y ∈ ForwardCone4D →
      ∃ d : ℂ,
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_tube_full (x + t • basisVec4 μ₀) y ψ⟫_ℂ) d 0 ∧
        HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_tube_full x (y + t • basisVec4 μ₀) ψ⟫_ℂ)
          (Complex.I * d) 0 := by
    intro φ ψ x y μ₀ hy
    let z₀ : Fin 4 → ℂ := fun ν ↦ (x ν : ℂ) + (y ν : ℂ) * Complex.I
    have hz₀_im : imVec4 z₀ = y := by funext ν; simp [imVec4, z₀]
    have hholo := Q.cp10_tube_holo.hFullTube_holo φ ψ z₀ μ₀ (by rw [hz₀_im]; exact hy)
    let g : ℂ → ℂ := fun w ↦
      let z := Function.update z₀ μ₀ w
      ⟪φ, jw1.U_tube_full (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ
    let d : ℂ := deriv g (z₀ μ₀)
    have hd : HasDerivAt g d (z₀ μ₀) := hholo.hasDerivAt
    refine ⟨d, ?_, ?_⟩
    · have hreal_path : HasDerivAt (fun t : ℝ ↦ z₀ μ₀ + (t : ℂ)) (1 : ℂ) 0 :=
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z₀ μ₀)
      have hcomp := hd.scomp_of_eq (0 : ℝ) hreal_path (by simp)
      rw [one_smul] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_apply, g]
      have hreim := complex_vec_re_im_update x y μ₀ (z₀ μ₀ + (t : ℂ))
      dsimp only [z₀] at hreim ⊢
      rw [hreim.1, hreim.2]
      have hre_eq : Function.update x μ₀ ((x μ₀ : ℂ) + (y μ₀ : ℂ) * Complex.I + (t : ℂ)).re =
          x + t • basisVec4 μ₀ := by
        funext ν
        by_cases h : ν = μ₀
        · subst h; simp [basisVec4]
        · simp [basisVec4, h]
      have him_eq : Function.update y μ₀
          ((x μ₀ : ℂ) + (y μ₀ : ℂ) * Complex.I + (t : ℂ)).im = y := by
        funext ν
        by_cases h : ν = μ₀
        · subst h; simp
        · simp [h]
      rw [hre_eq, him_eq]
    · have himag_path : HasDerivAt (fun t : ℝ ↦ z₀ μ₀ + (t : ℂ) * Complex.I) Complex.I 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) (1 * Complex.I) 0 :=
          (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
        rw [one_mul] at h1
        exact h1.const_add (z₀ μ₀)
      have hcomp := hd.scomp_of_eq (0 : ℝ) himag_path (by simp)
      rw [smul_eq_mul] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_apply, g]
      have hreim := complex_vec_re_im_update x y μ₀ (z₀ μ₀ + (t : ℂ) * Complex.I)
      dsimp only [z₀] at hreim ⊢
      rw [hreim.1, hreim.2]
      have hre_eq : Function.update x μ₀
          ((x μ₀ : ℂ) + (y μ₀ : ℂ) * Complex.I + (t : ℂ) * Complex.I).re = x := by
        funext ν
        by_cases h : ν = μ₀
        · subst h; simp
        · simp [h]
      have him_eq : Function.update y μ₀
          ((x μ₀ : ℂ) + (y μ₀ : ℂ) * Complex.I + (t : ℂ) * Complex.I).im =
          y + t • basisVec4 μ₀ := by
        funext ν
        by_cases h : ν = μ₀
        · subst h; simp [basisVec4]
        · simp [basisVec4, h]
      rw [hre_eq, him_eq]
  have hvac : ∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D →
      jw1.U_tube_full x y jw1.Ω_full = jw1.Ω_full := by
    have h0_mem : (0 : Spacetime4) ∈ ClosedForwardCone4D := by
      refine ⟨le_rfl, ?_⟩; unfold minkowskiSq4; simp
    have htrans_inv : ∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D →
        jw1.U_tube_full x y jw1.Ω_full =
          ⟪jw1.Ω_full, jw1.U_tube_full 0 y jw1.Ω_full⟫_ℂ • jw1.Ω_full := by
      intro x y hy
      have hx_eq : jw1.U_tube_full x y jw1.Ω_full = jw1.U_tube_full 0 y jw1.Ω_full := by
        have h1 := jw1.hTube_full_semigroup 0 y x 0 hy h0_mem
        rw [zero_add, add_zero] at h1
        have h2 := congrArg (fun T : jw1.H_full →L[ℂ] jw1.H_full ↦ T jw1.Ω_full) h1
        dsimp only [ContinuousLinearMap.comp_apply] at h2
        rw [jw1.hTube_full_real x, jw1.hU_full_vacuum ⟨x, 1⟩] at h2
        exact h2
      rw [hx_eq]
      refine (vacuum_and_mean_cluster_full_of_jw1 jw1).1 (jw1.U_tube_full 0 y jw1.Ω_full) ?_
      intro a
      have hL := congrArg (fun T : jw1.H_full →L[ℂ] jw1.H_full ↦ T jw1.Ω_full)
        (jw1.hTube_full_semigroup a 0 0 y h0_mem hy)
      have hR := congrArg (fun T : jw1.H_full →L[ℂ] jw1.H_full ↦ T jw1.Ω_full)
        (jw1.hTube_full_semigroup 0 y a 0 hy h0_mem)
      dsimp only [ContinuousLinearMap.comp_apply] at hL hR
      rw [add_zero, zero_add, jw1.hTube_full_real a] at hL
      rw [zero_add, add_zero, jw1.hTube_full_real a, jw1.hU_full_vacuum ⟨a, 1⟩] at hR
      rw [← hL, hR]
    let c : Spacetime4 → ℂ := fun y ↦ ⟪jw1.Ω_full, jw1.U_tube_full 0 y jw1.Ω_full⟫_ℂ
    have hc_deriv0 : ∀ (y : Spacetime4) (μ₀ : Fin 4), y ∈ ForwardCone4D →
        HasDerivAt (fun t : ℝ ↦ c (y + t • basisVec4 μ₀)) 0 0 := by
      intro y μ₀ hy
      obtain ⟨d, hd_x, hd_y⟩ := hCR jw1.Ω_full jw1.Ω_full 0 y μ₀ hy
      have hx_const : (fun t : ℝ ↦
            ⟪jw1.Ω_full, jw1.U_tube_full (0 + t • basisVec4 μ₀) y jw1.Ω_full⟫_ℂ) =
          fun _ ↦ c y := funext fun t ↦ by
        rw [htrans_inv _ y ⟨hy.1.le, hy.2.le⟩, inner_smul_right,
          inner_self_eq_norm_sq_to_K, jw1.hΩ_full_norm]
        simp [c]
      rw [hx_const] at hd_x
      have hd0 : d = 0 := hd_x.unique (hasDerivAt_const (0 : ℝ) (c y))
      rw [hd0, mul_zero] at hd_y
      exact hd_y
    have hc_seg : ∀ (y : Spacetime4) (μ₀ : Fin 4) {a b : ℝ},
        (∀ t ∈ Set.Ioo a b, y + t • basisVec4 μ₀ ∈ ForwardCone4D) →
        ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b,
          c (y + s • basisVec4 μ₀) = c (y + t • basisVec4 μ₀) := by
      intro y μ₀ a b hcone
      refine const_of_hasDerivAt_zero_Ioo_mewo fun t ht ↦ ?_
      have h0 := hc_deriv0 (y + t • basisVec4 μ₀) μ₀ (hcone t ht)
      have hsub : HasDerivAt (fun u : ℝ ↦ u - t) (1 : ℝ) t := (hasDerivAt_id t).sub_const t
      have hsh := h0.scomp_of_eq t hsub (sub_self t).symm
      rw [smul_zero] at hsh
      have hfun : ((fun u : ℝ ↦ c (y + t • basisVec4 μ₀ + u • basisVec4 μ₀)) ∘
            fun u : ℝ ↦ u - t) =
          fun u : ℝ ↦ c (y + u • basisVec4 μ₀) := funext fun u ↦ by
        dsimp only [Function.comp_apply]
        congr 1; ext ν; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rwa [hfun] at hsh
    have hc_e0 : ∀ t : ℝ, 0 < t → c (t • basisVec4 0) = 1 := by
      intro t ht
      have heq_t : ∀ s : ℝ, 0 < s → c (s • basisVec4 0) = c (t • basisVec4 0) := by
        intro s hs
        let B : ℝ := max s t + 1
        have hcone : ∀ u ∈ Set.Ioo (0 : ℝ) B,
            (0 : Spacetime4) + u • basisVec4 0 ∈ ForwardCone4D := by
          intro u hu
          rw [zero_add]
          refine ⟨by simp [basisVec4, hu.1], ?_⟩
          have hsq : 0 < u ^ 2 := sq_pos_of_pos hu.1
          unfold minkowskiSq4; simp [basisVec4]; linarith
        have hconst := hc_seg 0 0 hcone
          s ⟨hs, by dsimp [B]; linarith [le_max_left s t]⟩
          t ⟨ht, by dsimp [B]; linarith [le_max_right s t]⟩
        simpa only [zero_add] using hconst
      let p_seq : ℕ → Spacetime4 × Spacetime4 := fun n ↦ (0, (1 / ((n : ℝ) + 1)) • basisVec4 0)
      have hp_mem : ∀ n : ℕ,
          p_seq n ∈ (Set.univ : Set Spacetime4) ×ˢ ClosedForwardCone4D := fun n ↦ by
        have hfc := mem_forwardCone4D_add_pos_e0 h0_mem (by positivity : 0 < 1 / ((n : ℝ) + 1))
        rw [zero_add] at hfc
        exact ⟨Set.mem_univ _, hfc.1.le, hfc.2.le⟩
      have hp_lim : Tendsto p_seq atTop (𝓝 ((0 : Spacetime4), (0 : Spacetime4))) := by
        refine tendsto_const_nhds.prodMk_nhds ?_
        have hsc : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using hsc.smul_const (basisVec4 0)
      have hp_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
        (Eventually.of_forall hp_mem)
      have hlim := ((Q.cp10_tube_holo.hFullTube_cont jw1.Ω_full jw1.Ω_full) (0, 0)
        ⟨Set.mem_univ _, h0_mem⟩).tendsto.comp hp_within
      have hconst_lim : Tendsto (fun _ : ℕ ↦ c (t • basisVec4 0)) atTop (𝓝 (c (t • basisVec4 0))) :=
        tendsto_const_nhds
      have hval0 : c 0 = 1 := by
        dsimp only [c]
        rw [jw1.hTube_full_real 0, jw1.hU_full_vacuum ⟨0, 1⟩,
          inner_self_eq_norm_sq_to_K, jw1.hΩ_full_norm]
        simp
      have hlim' : Tendsto (fun n : ℕ ↦ c ((1 / ((n : ℝ) + 1)) • basisVec4 0)) atTop (𝓝 (c 0)) :=
        hlim
      have heq_lim := tendsto_nhds_unique
        (hlim'.congr fun n : ℕ ↦ heq_t (1 / ((n : ℝ) + 1)) (by positivity)) hconst_lim
      exact heq_lim.symm.trans hval0
    have hc_open : ∀ y : Spacetime4, y ∈ ForwardCone4D → c y = 1 := by
      intro y hy
      have hy0 : 0 < y 0 := hy.1
      have hysq : 0 < minkowskiSq4 y := hy.2
      unfold minkowskiSq4 at hysq
      have h3_eq : c y = c ![y 0, y 1, y 2, 0] := by
        have hr_sq : 0 < (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2 := by nlinarith [sq_nonneg (y 3)]
        let r : ℝ := Real.sqrt ((y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr hr_sq
        have hy3_in : y 3 ∈ Set.Ioo (-r) r := by
          have hsq : |y 3| ^ 2 < r ^ 2 := by rw [sq_abs, Real.sq_sqrt hr_sq.le]; linarith
          have habs : |y 3| < r := by nlinarith [abs_nonneg (y 3)]
          exact abs_lt.mp habs
        have hcone : ∀ u ∈ Set.Ioo (-r) r,
            (![y 0, y 1, y 2, 0] : Spacetime4) + u • basisVec4 3 ∈ ForwardCone4D := by
          intro u hu
          have hsq : u ^ 2 < (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2 := by
            have h1 : u ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr]; exact abs_lt.mpr hu)
            rwa [Real.sq_sqrt hr_sq.le] at h1
          refine ⟨by simp [basisVec4, hy0], ?_⟩
          unfold minkowskiSq4; simp [basisVec4]; linarith
        have h1 := hc_seg ![y 0, y 1, y 2, 0] 3 hcone (y 3) hy3_in 0 ⟨by linarith, hr⟩
        have hl : (![y 0, y 1, y 2, 0] : Spacetime4) + (y 3) • basisVec4 3 = y := by
          funext ν; fin_cases ν <;> simp [basisVec4]
        rw [hl, zero_smul, add_zero] at h1
        exact h1
      have h2_eq : c ![y 0, y 1, y 2, 0] = c ![y 0, y 1, 0, 0] := by
        have hr_sq : 0 < (y 0) ^ 2 - (y 1) ^ 2 := by nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
        let r : ℝ := Real.sqrt ((y 0) ^ 2 - (y 1) ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr hr_sq
        have hy2_in : y 2 ∈ Set.Ioo (-r) r := by
          have hsq : |y 2| ^ 2 < r ^ 2 := by
            rw [sq_abs, Real.sq_sqrt hr_sq.le]; nlinarith [sq_nonneg (y 3)]
          have habs : |y 2| < r := by nlinarith [abs_nonneg (y 2)]
          exact abs_lt.mp habs
        have hcone : ∀ u ∈ Set.Ioo (-r) r,
            (![y 0, y 1, 0, 0] : Spacetime4) + u • basisVec4 2 ∈ ForwardCone4D := by
          intro u hu
          have hsq : u ^ 2 < (y 0) ^ 2 - (y 1) ^ 2 := by
            have h1 : u ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr]; exact abs_lt.mpr hu)
            rwa [Real.sq_sqrt hr_sq.le] at h1
          refine ⟨by simp [basisVec4, hy0], ?_⟩
          unfold minkowskiSq4; simp [basisVec4]; linarith
        have h1 := hc_seg ![y 0, y 1, 0, 0] 2 hcone (y 2) hy2_in 0 ⟨by linarith, hr⟩
        have hl : (![y 0, y 1, 0, 0] : Spacetime4) + (y 2) • basisVec4 2 = ![y 0, y 1, y 2, 0] := by
          funext ν; fin_cases ν <;> simp [basisVec4]
        rw [hl, zero_smul, add_zero] at h1
        exact h1
      have h1_eq : c ![y 0, y 1, 0, 0] = c ((y 0) • basisVec4 0) := by
        have hy1_in : y 1 ∈ Set.Ioo (-y 0) (y 0) := by
          have hsq : |y 1| ^ 2 < (y 0) ^ 2 := by
            rw [sq_abs]; nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
          have habs : |y 1| < y 0 := by nlinarith [abs_nonneg (y 1)]
          exact abs_lt.mp habs
        have hcone : ∀ u ∈ Set.Ioo (-y 0) (y 0),
            (y 0) • basisVec4 0 + u • basisVec4 1 ∈ ForwardCone4D := by
          intro u hu
          have hsq : u ^ 2 < (y 0) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos hy0]; exact abs_lt.mpr hu)
          refine ⟨by simp [basisVec4, hy0], ?_⟩
          unfold minkowskiSq4; simp [basisVec4]; linarith
        have h1 := hc_seg ((y 0) • basisVec4 0) 1 hcone (y 1) hy1_in 0
          ⟨by linarith, hy0⟩
        have hl : (y 0) • basisVec4 0 + (y 1) • basisVec4 1 = ![y 0, y 1, 0, 0] := by
          funext ν; fin_cases ν <;> simp [basisVec4]
        rw [hl, zero_smul, add_zero] at h1
        exact h1
      rw [h3_eq, h2_eq, h1_eq, hc_e0 (y 0) hy0]
    intro x y hy
    rw [htrans_inv x y hy]
    have hc_y : c y = 1 := by
      let p_seq : ℕ → Spacetime4 × Spacetime4 := fun n ↦ (0, y + (1 / ((n : ℝ) + 1)) • basisVec4 0)
      have hp_mem : ∀ n : ℕ,
          p_seq n ∈ (Set.univ : Set Spacetime4) ×ˢ ClosedForwardCone4D := fun n ↦ by
        have hfc := mem_forwardCone4D_add_pos_e0 hy (by positivity : 0 < 1 / ((n : ℝ) + 1))
        exact ⟨Set.mem_univ _, hfc.1.le, hfc.2.le⟩
      have hp_lim : Tendsto p_seq atTop (𝓝 ((0 : Spacetime4), y)) := by
        refine tendsto_const_nhds.prodMk_nhds ?_
        have hsc : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add (hsc.smul_const (basisVec4 0))
      have hp_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
        (Eventually.of_forall hp_mem)
      have hlim := ((Q.cp10_tube_holo.hFullTube_cont jw1.Ω_full jw1.Ω_full) (0, y)
        ⟨Set.mem_univ _, hy⟩).tendsto.comp hp_within
      have h1_eq : (fun n : ℕ ↦
            ⟪jw1.Ω_full, jw1.U_tube_full (p_seq n).1 (p_seq n).2 jw1.Ω_full⟫_ℂ) =
          fun _ ↦ (1 : ℂ) := funext fun n ↦
        hc_open _ (mem_forwardCone4D_add_pos_e0 hy (by positivity : 0 < 1 / ((n : ℝ) + 1)))
      exact tendsto_nhds_unique (hlim.congr fun n ↦ congrFun h1_eq n) tendsto_const_nhds
    change c y • jw1.Ω_full = jw1.Ω_full
    rw [hc_y, one_smul]
  refine ⟨hCR, hvac, ?_⟩
  intro φ ψ x y hy
  let ψ_perp : jw1.H_full := ψ - ⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full
  have hperp : ⟪jw1.Ω_full, ψ_perp⟫_ℂ = 0 := by
    dsimp only [ψ_perp]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, jw1.hΩ_full_norm]
    simp
  have hnorm_perp : ‖ψ_perp‖ ≤ ‖ψ‖ := by
    have hpyth : ‖ψ‖ ^ 2 = ‖ψ_perp‖ ^ 2 + ‖⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full‖ ^ 2 := by
      have hdecomp : ψ = ψ_perp + ⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full := by dsimp [ψ_perp]; abel
      conv_lhs => rw [hdecomp]
      have horth : ⟪ψ_perp, ⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full⟫_ℂ = 0 := by
        rw [inner_smul_right, inner_eq_zero_symm.mp hperp, mul_zero]
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ψ_perp
        (⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full) horth
      linarith
    have hsq : ‖ψ_perp‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by nlinarith [sq_nonneg ‖⟪jw1.Ω_full, ψ⟫_ℂ • jw1.Ω_full‖]
    nlinarith [norm_nonneg ψ_perp, norm_nonneg ψ]
  have hdiff_eq : ⟪φ, jw1.U_tube_full x y ψ⟫_ℂ - ⟪φ, jw1.Ω_full⟫_ℂ * ⟪jw1.Ω_full, ψ⟫_ℂ =
      ⟪φ, jw1.U_tube_full x y ψ_perp⟫_ℂ := by
    dsimp only [ψ_perp]
    rw [map_sub, map_smul, hvac x y hy, inner_sub_right, inner_smul_right]
    ring
  rw [hdiff_eq]
  calc ‖⟪φ, jw1.U_tube_full x y ψ_perp⟫_ℂ‖
      ≤ ‖φ‖ * ‖jw1.U_tube_full x y ψ_perp‖ := norm_inner_le_norm _ _
    _ ≤ ‖φ‖ * (Real.exp (-jw1.Δ_full * properTime4D y) * ‖ψ_perp‖) :=
        mul_le_mul_of_nonneg_left (jw1.hTube_full_massGap ψ_perp x y hperp hy) (norm_nonneg φ)
    _ ≤ ‖φ‖ * (Real.exp (-jw1.Δ_full * properTime4D y) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm_perp (Real.exp_pos _).le) (norm_nonneg φ)
    _ = Real.exp (-jw1.Δ_full * properTime4D y) * ‖φ‖ * ‖ψ‖ := by ring

/-- **`MEWO3` Part 3 (`cp10_discontinuous_standin_refused_concrete` — sharp `§76.2` foil,
    zero open hypotheses):**
    On the concrete complex Hilbert space `ℂ`, the discontinuous stand-in
    `D_junk x y := if y = 0 then id else 0` satisfies BOTH real-boundary identity
    (`D_junk x 0 = id`) AND the full forward-cone semigroup law
    (`D_junk (x₁ + x₂) (y₁ + y₂) = D_junk x₁ y₁ ∘ D_junk x₂ y₂`
    on `ClosedForwardCone4D`), YET strictly fails `CP-10` weak closed-cone continuity. -/
theorem cp10_discontinuous_standin_refused_concrete :
    let D_junk : Spacetime4 → Spacetime4 → (ℂ →L[ℂ] ℂ) :=
      fun _ y ↦ if y = 0 then ContinuousLinearMap.id ℂ ℂ else 0
    (∀ x : Spacetime4, D_junk x 0 = ContinuousLinearMap.id ℂ ℂ) ∧
    (∀ (x₁ y₁ x₂ y₂ : Spacetime4), y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
      D_junk (x₁ + x₂) (y₁ + y₂) = (D_junk x₁ y₁).comp (D_junk x₂ y₂)) ∧
    ¬ ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪(1 : ℂ), D_junk p.1 p.2 (1 : ℂ)⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D) := by
  intro D_junk
  have hcone_add0 : ∀ {y₁ y₂ : Spacetime4}, y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
      y₁ + y₂ = 0 → y₁ = 0 ∧ y₂ = 0 := by
    intro y₁ y₂ h1 h2 hsum
    have hsum0 : y₁ 0 + y₂ 0 = 0 := congrFun hsum 0
    have hy1_0 : y₁ 0 = 0 := by linarith [h1.1, h2.1]
    have hy2_0 : y₂ 0 = 0 := by linarith [h1.1, h2.1]
    have hsq1 := h1.2; unfold minkowskiSq4 at hsq1; rw [hy1_0] at hsq1
    have hsq2 := h2.2; unfold minkowskiSq4 at hsq2; rw [hy2_0] at hsq2
    constructor <;> (funext ν; fin_cases ν <;> simp only [Pi.zero_apply])
    · exact hy1_0
    · change y₁ 1 = 0; nlinarith [sq_nonneg (y₁ 1), sq_nonneg (y₁ 2), sq_nonneg (y₁ 3)]
    · change y₁ 2 = 0; nlinarith [sq_nonneg (y₁ 1), sq_nonneg (y₁ 2), sq_nonneg (y₁ 3)]
    · change y₁ 3 = 0; nlinarith [sq_nonneg (y₁ 1), sq_nonneg (y₁ 2), sq_nonneg (y₁ 3)]
    · exact hy2_0
    · change y₂ 1 = 0; nlinarith [sq_nonneg (y₂ 1), sq_nonneg (y₂ 2), sq_nonneg (y₂ 3)]
    · change y₂ 2 = 0; nlinarith [sq_nonneg (y₂ 1), sq_nonneg (y₂ 2), sq_nonneg (y₂ 3)]
    · change y₂ 3 = 0; nlinarith [sq_nonneg (y₂ 1), sq_nonneg (y₂ 2), sq_nonneg (y₂ 3)]
  refine ⟨fun _ ↦ by simp [D_junk], ?_, ?_⟩
  · intro x₁ y₁ x₂ y₂ h1 h2
    dsimp only [D_junk]
    by_cases hy1 : y₁ = 0 <;> by_cases hy2 : y₂ = 0
    · subst hy1; subst hy2; simp
    · subst hy1; simp [hy2]
    · subst hy2; simp [hy1]
    · have hne : y₁ + y₂ ≠ 0 := fun h0 ↦ hy1 (hcone_add0 h1 h2 h0).1
      simp [hy1, hy2, hne]
  · intro hcont
    have h0_mem : (0 : Spacetime4) ∈ ClosedForwardCone4D := by
      refine ⟨le_rfl, ?_⟩; unfold minkowskiSq4; simp
    let p_seq : ℕ → Spacetime4 × Spacetime4 := fun n ↦ (0, (1 / ((n : ℝ) + 1)) • basisVec4 0)
    have hp_mem : ∀ n : ℕ,
        p_seq n ∈ (Set.univ : Set Spacetime4) ×ˢ ClosedForwardCone4D := fun n ↦ by
      have hfc := mem_forwardCone4D_add_pos_e0 h0_mem (by positivity : 0 < 1 / ((n : ℝ) + 1))
      rw [zero_add] at hfc
      exact ⟨Set.mem_univ _, hfc.1.le, hfc.2.le⟩
    have hp_lim : Tendsto p_seq atTop (𝓝 ((0 : Spacetime4), (0 : Spacetime4))) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      have hsc : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hsc.smul_const (basisVec4 0)
    have hp_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_lim
      (Eventually.of_forall hp_mem)
    have hlim := (hcont (0, 0) ⟨Set.mem_univ _, h0_mem⟩).tendsto.comp hp_within
    have h0_seq : (fun n : ℕ ↦ ⟪(1 : ℂ), D_junk (p_seq n).1 (p_seq n).2 (1 : ℂ)⟫_ℂ) =
        fun _ ↦ (0 : ℂ) := funext fun n ↦ by
      have hne : (1 / ((n : ℝ) + 1)) • basisVec4 0 ≠ 0 := by
        intro h0
        have hc := congrFun h0 0
        simp only [Pi.smul_apply, smul_eq_mul, basisVec4, ↓reduceIte, mul_one, Pi.zero_apply] at hc
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      dsimp only [D_junk, p_seq]
      rw [ite_eq_right hne]
      simp
    have heq := tendsto_nhds_unique (hlim.congr fun n ↦ congrFun h0_seq n) tendsto_const_nhds
    simp [D_junk] at heq

end CP10ForwardTubeRigidity

/-!
## Section 4 (`MEWO4`): Genuine 4D `#P1` `SUNGroup N` (`3 ≤ N`) & `SU3Group` Non-Zero-`β`
## C-Even / C-Odd Odderon Plaquette Gram Dominance & `SU(2)` Vanishing Contrast
-/

section SUNOdderonGramDominance

private lemma sun_char_norm_le {N : ℕ} (g : SUNGroup N) :
    ‖(sunFundRep N).char g‖ ≤ (N : ℝ) := by
  have hentry : ∀ i : Fin N, ‖(g.1.1 : Matrix (Fin N) (Fin N) ℂ) i i‖ ≤ 1 := by
    intro i
    have hu := congrFun (congrFun (sun_mul_conjTranspose g) i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu
    have hre := congrArg Complex.re hu
    rw [Complex.one_re, Complex.re_sum] at hre
    have hterm : ∀ j : Fin N, ((g.1.1 : Matrix (Fin N) (Fin N) ℂ) i j *
        star ((g.1.1 : Matrix (Fin N) (Fin N) ℂ) i j)).re =
        ‖(g.1.1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2 := fun j ↦ by
      let z : ℂ := (g.1.1 : Matrix (Fin N) (Fin N) ℂ) i j
      change (z * star z).re = ‖z‖ ^ 2
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hre
    have hle : ‖(g.1.1 : Matrix (Fin N) (Fin N) ℂ) i i‖ ^ 2 ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun j : Fin N ↦
        ‖(g.1.1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith
    nlinarith [norm_nonneg ((g.1.1 : Matrix (Fin N) (Fin N) ℂ) i i)]
  change ‖∑ i : Fin N, (g.1.1 : Matrix (Fin N) (Fin N) ℂ) i i‖ ≤ (N : ℝ)
  calc ‖∑ i : Fin N, (g.1.1 : Matrix (Fin N) (Fin N) ℂ) i i‖
      ≤ ∑ i : Fin N, ‖(g.1.1 : Matrix (Fin N) (Fin N) ℂ) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hentry i
    _ = (N : ℝ) := by simp

private lemma sun_char_re_abs_le {N : ℕ} (g : SUNGroup N) :
    |((sunFundRep N).char g).re| ≤ (N : ℝ) :=
  (Complex.abs_re_le_norm _).trans (sun_char_norm_le g)

private lemma sun_char_im_abs_le {N : ℕ} (g : SUNGroup N) :
    |((sunFundRep N).char g).im| ≤ (N : ℝ) :=
  (Complex.abs_im_le_norm _).trans (sun_char_norm_le g)

/-- **`MEWO4` Part 1 (`sun_haar_char_re_im_orthog` — zero open hypotheses):**
    For every `3 ≤ N` (including `#P1` QCD `SU3Group`), the real (C-even) and imaginary (C-odd
    odderon) parts of the fundamental character `χ_N(g) = Tr_N(g)` on `SUNGroup N` satisfy the
    exact Haar orthogonality and variance identities:
    `∫ Re χ_N = 0`, `∫ Im χ_N = 0`, `∫ (Re χ_N)^2 = 1/2`, `∫ (Im χ_N)^2 = 1/2`, and
    `∫ (Re χ_N)(Im χ_N) = 0`. -/
theorem sun_haar_char_re_im_orthog {N : ℕ} (hN : 3 ≤ N) :
    (∫ g : SUNGroup N, ((sunFundRep N).char g).re ∂(probHaar (SUNGroup N))) = 0 ∧
    (∫ g : SUNGroup N, ((sunFundRep N).char g).im ∂(probHaar (SUNGroup N))) = 0 ∧
    (∫ g : SUNGroup N, (((sunFundRep N).char g).re) ^ 2 ∂(probHaar (SUNGroup N))) = 1 / 2 ∧
    (∫ g : SUNGroup N, (((sunFundRep N).char g).im) ^ 2 ∂(probHaar (SUNGroup N))) = 1 / 2 ∧
    (∫ g : SUNGroup N,
      ((sunFundRep N).char g).re * ((sunFundRep N).char g).im ∂(probHaar (SUNGroup N))) = 0 := by
  let ω : ℂ := sunRoot N ⟨1, by omega⟩
  have hω_pow : ω ^ N = 1 := sunRoot_pow N ⟨1, by omega⟩
  have hω_norm : ‖ω‖ = 1 := sunRoot_norm N ⟨1, by omega⟩
  let z : SUNGroup N := sunScalarElem ω hω_pow hω_norm
  have hz_char : ∀ g : SUNGroup N, (sunFundRep N).char (z * g) = ω * (sunFundRep N).char g := by
    intro g
    unfold ContUnitaryRep.char sunFundRep
    dsimp only
    rw [sun_coe_mul, sunScalarElem_val, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul]
  have hω0 : sunRoot N ⟨0, by omega⟩ = 1 := by simp [sunRoot]
  have hω_ne_one : ω ≠ 1 := by
    intro h
    have heq : (1 : ℕ) = 0 := congrArg Fin.val (sunRoot_injective N (h.trans hω0.symm))
    omega
  have hω_sq_ne_one : ω ^ 2 ≠ 1 := by
    have hsq : ω ^ 2 = sunRoot N ⟨2, by omega⟩ := by
      dsimp only [ω, sunRoot]
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    intro h
    rw [hsq] at h
    have heq : (2 : ℕ) = 0 := congrArg Fin.val (sunRoot_injective N (h.trans hω0.symm))
    omega
  have hI1 : ∫ g : SUNGroup N, (sunFundRep N).char g ∂(probHaar (SUNGroup N)) = 0 := by
    have hinv : ∫ g : SUNGroup N, (sunFundRep N).char (z * g) ∂(probHaar (SUNGroup N)) =
        ∫ g : SUNGroup N, (sunFundRep N).char g ∂(probHaar (SUNGroup N)) :=
      MeasureTheory.integral_mul_left_eq_self (fun g : SUNGroup N ↦ (sunFundRep N).char g) z
    simp_rw [hz_char, integral_const_mul] at hinv
    have hsub : (ω - 1) * ∫ g : SUNGroup N, (sunFundRep N).char g ∂(probHaar (SUNGroup N)) = 0 := by
      linear_combination hinv
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne_one)
  have hI2 : ∫ g : SUNGroup N, ((sunFundRep N).char g) ^ 2 ∂(probHaar (SUNGroup N)) = 0 := by
    have hinv : ∫ g : SUNGroup N, ((sunFundRep N).char (z * g)) ^ 2 ∂(probHaar (SUNGroup N)) =
        ∫ g : SUNGroup N, ((sunFundRep N).char g) ^ 2 ∂(probHaar (SUNGroup N)) :=
      MeasureTheory.integral_mul_left_eq_self (fun g : SUNGroup N ↦ ((sunFundRep N).char g) ^ 2) z
    have hmul : ∀ g : SUNGroup N, ((sunFundRep N).char (z * g)) ^ 2 =
        ω ^ 2 * ((sunFundRep N).char g) ^ 2 := fun g ↦ by rw [hz_char g]; ring
    simp_rw [hmul, integral_const_mul] at hinv
    have hsub : (ω ^ 2 - 1) *
        ∫ g : SUNGroup N, ((sunFundRep N).char g) ^ 2 ∂(probHaar (SUNGroup N)) = 0 := by
      linear_combination hinv
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_sq_ne_one)
  have hnorm_sq : ∫ g : SUNGroup N, ‖(sunFundRep N).char g‖ ^ 2 ∂(probHaar (SUNGroup N)) = 1 :=
    schur_self_character_norm (by omega) (sunFundRep N)
      (sunFundRep_isSubspaceIrreducible (by omega)).toIsSchurIrreducible
  have hcont_c : Continuous (sunFundRep N).char := (sunFundRep N).continuous_char
  have hint_c : Integrable (sunFundRep N).char (probHaar (SUNGroup N)) :=
    continuous_integrable_probHaar hcont_c
  have hint_c2 : Integrable (fun g : SUNGroup N ↦ ((sunFundRep N).char g) ^ 2)
      (probHaar (SUNGroup N)) :=
    continuous_integrable_probHaar (hcont_c.pow 2)
  have hre_cont : Continuous (fun g : SUNGroup N ↦ ((sunFundRep N).char g).re) :=
    Complex.continuous_re.comp hcont_c
  have him_cont : Continuous (fun g : SUNGroup N ↦ ((sunFundRep N).char g).im) :=
    Complex.continuous_im.comp hcont_c
  have hint_re2 : Integrable (fun g : SUNGroup N ↦ (((sunFundRep N).char g).re) ^ 2)
      (probHaar (SUNGroup N)) := continuous_integrable_probHaar (hre_cont.pow 2)
  have hint_im2 : Integrable (fun g : SUNGroup N ↦ (((sunFundRep N).char g).im) ^ 2)
      (probHaar (SUNGroup N)) := continuous_integrable_probHaar (him_cont.pow 2)
  have hre1 : (∫ g : SUNGroup N, ((sunFundRep N).char g).re ∂(probHaar (SUNGroup N))) = 0 := by
    have h := Complex.reCLM.integral_comp_comm hint_c
    change (∫ g : SUNGroup N, Complex.reCLM ((sunFundRep N).char g) ∂(probHaar (SUNGroup N))) = 0
    rw [h, hI1]; rfl
  have him1 : (∫ g : SUNGroup N, ((sunFundRep N).char g).im ∂(probHaar (SUNGroup N))) = 0 := by
    have h := Complex.imCLM.integral_comp_comm hint_c
    change (∫ g : SUNGroup N, Complex.imCLM ((sunFundRep N).char g) ∂(probHaar (SUNGroup N))) = 0
    rw [h, hI1]; rfl
  have hsum_sq : (∫ g : SUNGroup N, (((sunFundRep N).char g).re) ^ 2 ∂(probHaar (SUNGroup N))) +
      (∫ g : SUNGroup N, (((sunFundRep N).char g).im) ^ 2 ∂(probHaar (SUNGroup N))) = 1 := by
    rw [← integral_add hint_re2 hint_im2]
    have hpt : (fun g : SUNGroup N ↦
          (((sunFundRep N).char g).re) ^ 2 + (((sunFundRep N).char g).im) ^ 2) =
        fun g : SUNGroup N ↦ ‖(sunFundRep N).char g‖ ^ 2 := funext fun g ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hpt, hnorm_sq]
  have hsub_sq : (∫ g : SUNGroup N, (((sunFundRep N).char g).re) ^ 2 ∂(probHaar (SUNGroup N))) -
      (∫ g : SUNGroup N, (((sunFundRep N).char g).im) ^ 2 ∂(probHaar (SUNGroup N))) = 0 := by
    rw [← integral_sub hint_re2 hint_im2]
    have hpt : (fun g : SUNGroup N ↦
          (((sunFundRep N).char g).re) ^ 2 - (((sunFundRep N).char g).im) ^ 2) =
        fun g : SUNGroup N ↦ Complex.reCLM (((sunFundRep N).char g) ^ 2) := funext fun g ↦ by
      change (((sunFundRep N).char g).re) ^ 2 - (((sunFundRep N).char g).im) ^ 2 =
        (((sunFundRep N).char g) ^ 2).re
      rw [sq ((sunFundRep N).char g), Complex.mul_re]; ring
    rw [hpt, Complex.reCLM.integral_comp_comm hint_c2, hI2]; rfl
  have hcross : (∫ g : SUNGroup N,
      ((sunFundRep N).char g).re * ((sunFundRep N).char g).im ∂(probHaar (SUNGroup N))) = 0 := by
    have h2 : (∫ g : SUNGroup N,
        2 * (((sunFundRep N).char g).re * ((sunFundRep N).char g).im)
          ∂(probHaar (SUNGroup N))) = 0 := by
      have hpt : (fun g : SUNGroup N ↦
            2 * (((sunFundRep N).char g).re * ((sunFundRep N).char g).im)) =
          fun g : SUNGroup N ↦ Complex.imCLM (((sunFundRep N).char g) ^ 2) := funext fun g ↦ by
        change 2 * (((sunFundRep N).char g).re * ((sunFundRep N).char g).im) =
          (((sunFundRep N).char g) ^ 2).im
        rw [sq ((sunFundRep N).char g), Complex.mul_im]; ring
      rw [hpt, Complex.imCLM.integral_comp_comm hint_c2, hI2]; rfl
    rw [integral_const_mul] at h2
    linarith
  exact ⟨hre1, him1, by linarith, by linarith, hcross⟩

private lemma exp_small_sub_one_le_mewo {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 450) :
    Real.exp t - 1 ≤ (50 / 49 : ℝ) * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  have hpos : 0 < 1 - t := by linarith
  have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hinv_le : (1 - t)⁻¹ - 1 ≤ (50 / 49 : ℝ) * t := by
    have hmul : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ hpos.ne'
    have h1t : (49 / 50 : ℝ) ≤ 1 - t := by linarith
    have hinv_bd : (1 - t)⁻¹ ≤ 50 / 49 := by
      have h2 : (1 - t)⁻¹ * (49 / 50 : ℝ) ≤ (1 - t)⁻¹ * (1 - t) :=
        mul_le_mul_of_nonneg_left h1t (inv_nonneg.mpr hpos.le)
      linarith
    have hdiff : (1 - t)⁻¹ - 1 = t * (1 - t)⁻¹ := by
      have : ((1 - t)⁻¹ - 1) * (1 - t) = t := by linear_combination hmul
      have h3 : ((1 - t)⁻¹ - 1) * (1 - t) = t * (1 - t)⁻¹ * (1 - t) := by
        rw [mul_assoc, mul_comm (1 - t)⁻¹ (1 - t), mul_comm (1 - t) (1 - t)⁻¹, hmul, mul_one, this]
      exact mul_right_cancel₀ hpos.ne' h3
    rw [hdiff]
    nlinarith
  linarith

private lemma gram_bounds_and_pos_def_mewo {mE mO mE2 mO2 mEO vE vO vC : ℝ}
    (hb_e : |mE| ≤ 1 / 10) (hb_o : |mO| ≤ 1 / 10)
    (hb_e2 : |mE2 - 1 / 2| ≤ 1 / 49) (hb_o2 : |mO2 - 1 / 2| ≤ 1 / 49)
    (hb_eo : |mEO| ≤ 1 / 49)
    (hve : vE = mE2 - mE ^ 2) (hvo : vO = mO2 - mO ^ 2)
    (hvc : vC = mEO - mE * mO) :
    1 / 3 < vE ∧ 1 / 3 < vO ∧ |vC| < 1 / 6 ∧ |vC| < vE ∧ |vC| < vO ∧
    (∀ c0 c1 : ℝ, c0 ^ 2 * vE + 2 * c0 * c1 * vC + c1 ^ 2 * vO = 0 → c0 = 0 ∧ c1 = 0) := by
  have hsq_e : mE ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg mE) hb_e 2).trans (by norm_num)
  have hsq_o : mO ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg mO) hb_o 2).trans (by norm_num)
  have hVe : 1 / 3 < vE := by
    have h1 := (abs_le.mp hb_e2).1
    linarith
  have hVo : 1 / 3 < vO := by
    have h1 := (abs_le.mp hb_o2).1
    linarith
  have hCov : |vC| < 1 / 6 := by
    rw [hvc]
    have htri := abs_sub mEO (mE * mO)
    have hprod : |mE * mO| ≤ 1 / 100 := by
      rw [abs_mul]
      exact (mul_le_mul hb_e hb_o (abs_nonneg mO) (by norm_num)).trans (by norm_num)
    linarith
  have h16_lt : (1 / 6 : ℝ) < 1 / 3 := by norm_num
  refine ⟨hVe, hVo, hCov, (hCov.trans h16_lt).trans hVe, (hCov.trans h16_lt).trans hVo,
    fun c0 c1 hsq0 ↦ ?_⟩
  have habs_2c : |2 * c0 * c1| ≤ c0 ^ 2 + c1 ^ 2 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := sq_nonneg (c0 + c1)
      have hid : (c0 + c1) ^ 2 = c0 ^ 2 + 2 * c0 * c1 + c1 ^ 2 := by ring
      rw [hid] at h; linarith
    · have h := sq_nonneg (c0 - c1)
      have hid : (c0 - c1) ^ 2 = c0 ^ 2 - 2 * c0 * c1 + c1 ^ 2 := by ring
      rw [hid] at h; linarith
  have hcross_abs : |2 * c0 * c1 * vC| ≤ (c0 ^ 2 + c1 ^ 2) * (1 / 6 : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul habs_2c hCov.le (abs_nonneg vC)
      (add_nonneg (sq_nonneg c0) (sq_nonneg c1))
  have hcross_lb : -((1 / 6 : ℝ) * (c0 ^ 2 + c1 ^ 2)) ≤ 2 * c0 * c1 * vC := by
    have h := (abs_le.mp hcross_abs).1
    linarith
  have he_lb : (1 / 3 : ℝ) * c0 ^ 2 ≤ c0 ^ 2 * vE := by
    have h := mul_le_mul_of_nonneg_left hVe.le (sq_nonneg c0)
    linarith
  have ho_lb : (1 / 3 : ℝ) * c1 ^ 2 ≤ c1 ^ 2 * vO := by
    have h := mul_le_mul_of_nonneg_left hVo.le (sq_nonneg c1)
    linarith
  have hsum_le : (1 / 6 : ℝ) * (c0 ^ 2 + c1 ^ 2) ≤ 0 := by linarith
  have hc0_nn : 0 ≤ c0 ^ 2 := sq_nonneg c0
  have hc1_nn : 0 ≤ c1 ^ 2 := sq_nonneg c1
  have hc0_sq0 : c0 ^ 2 = 0 := by linarith
  have hc1_sq0 : c1 ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp hc0_sq0, sq_eq_zero_iff.mp hc1_sq0⟩

/-- **`MEWO4` Part 2 (`sun_nonzeroBeta_ceven_codd_plaq_gram_strict_diag_dominant` — zero open
    hypotheses):**
    Genuine 4D non-zero-`β` `SUNGroup N` (`3 ≤ N`) lattice Yang–Mills measure theorem
    (`ymExpect4D (SUNGroup N) (charPlaq (SUNGroup N) (sunFundRep N)) β N_lat`,
    `|β| ≤ 1 / (600 * (N : ℝ) ^ 3)`, `1 < N_lat p.2.1.2`): proves that the centered C-even
    scalar plaquette `Y_even = Re Tr_N(U_p) - E_β[Re Tr_N(U_p)]` and C-odd odderon plaquette
    `Y_odd = Im Tr_N(U_p) - E_β[Im Tr_N(U_p)]` satisfy `1/3 < Var_β(Y_even)`,
    `1/3 < Var_β(Y_odd)`, `|Cov_β(Y_even, Y_odd)| < 1/6`, strict `2 × 2` Gram diagonal
    dominance, and `LinearIndependent ℝ ![Y_even, Y_odd]` uniformly across all `N ≥ 3`. -/
theorem sun_nonzeroBeta_ceven_codd_plaq_gram_strict_diag_dominant
    {N : ℕ} (hN : 3 ≤ N)
    {N_lat : Fin 4 → ℕ} [∀ μ, NeZero (N_lat μ)]
    (β : ℝ) (hβ : |β| ≤ 1 / (600 * (N : ℝ) ^ 3))
    (p : Plaquette4D N_lat) (hp : 1 < N_lat p.2.1.2) :
    let E := ymExpect4D (SUNGroup N) (charPlaq (SUNGroup N) (sunFundRep N)) β N_lat
    let X_even : (Link4D N_lat → SUNGroup N) → ℝ :=
      fun U ↦ ((sunFundRep N).char (plaquetteHolonomy4D U p)).re
    let X_odd : (Link4D N_lat → SUNGroup N) → ℝ :=
      fun U ↦ ((sunFundRep N).char (plaquetteHolonomy4D U p)).im
    let Y_even : (Link4D N_lat → SUNGroup N) → ℝ := fun U ↦ X_even U - E X_even
    let Y_odd : (Link4D N_lat → SUNGroup N) → ℝ := fun U ↦ X_odd U - E X_odd
    (1 / 3 : ℝ) < E (fun U ↦ (Y_even U) ^ 2) ∧
    (1 / 3 : ℝ) < E (fun U ↦ (Y_odd U) ^ 2) ∧
    |E (fun U ↦ Y_even U * Y_odd U)| < (1 / 6 : ℝ) ∧
    |E (fun U ↦ Y_even U * Y_odd U)| < E (fun U ↦ (Y_even U) ^ 2) ∧
    |E (fun U ↦ Y_even U * Y_odd U)| < E (fun U ↦ (Y_odd U) ^ 2) ∧
    LinearIndependent ℝ (![Y_even, Y_odd] : Fin 2 → (Link4D N_lat → SUNGroup N) → ℝ) := by
  intro E X_even X_odd Y_even Y_odd
  have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNsq_ge : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hχ := continuous_charPlaq (SUNGroup N) (sunFundRep N)
  have hB : ∀ u : SUNGroup N, |charPlaq (SUNGroup N) (sunFundRep N) u| ≤ (N : ℝ) :=
    fun u ↦ sun_char_re_abs_le u
  have hhol := continuous_plaquetteHolonomy4D (SUNGroup N) p
  have hre_c : Continuous (fun g : SUNGroup N ↦ ((sunFundRep N).char g).re) :=
    Complex.continuous_re.comp (sunFundRep N).continuous_char
  have him_c : Continuous (fun g : SUNGroup N ↦ ((sunFundRep N).char g).im) :=
    Complex.continuous_im.comp (sunFundRep N).continuous_char
  have hXe_cont : Continuous X_even := hre_c.comp hhol
  have hXo_cont : Continuous X_odd := him_c.comp hhol
  have ht_le : 12 * (N : ℝ) * |β| ≤ 1 / (50 * (N : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 12 * (N : ℝ))
    have hsimp : 12 * (N : ℝ) * (1 / (600 * (N : ℝ) ^ 3)) = 1 / (50 * (N : ℝ) ^ 2) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  have ht_450 : 12 * (N : ℝ) * |β| ≤ 1 / 450 := by
    have h1 : 1 / (50 * (N : ℝ) ^ 2) ≤ 1 / 450 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    exact ht_le.trans h1
  have hε : Real.exp (12 * (N : ℝ) * |β|) - 1 ≤ 1 / (49 * (N : ℝ) ^ 2) := by
    have h1 := exp_small_sub_one_le_mewo (by positivity) ht_450
    have h2 : (50 / 49 : ℝ) * (1 / (50 * (N : ℝ) ^ 2)) = 1 / (49 * (N : ℝ) ^ 2) := by
      field_simp [hN_pos.ne']
    nlinarith
  have hcmp : ∀ {f : SUNGroup N → ℝ} {M_f : ℝ}, Continuous f →
      (∀ g : SUNGroup N, |f g| ≤ M_f) →
      |E (fun U ↦ f (plaquetteHolonomy4D U p)) -
          ∫ g : SUNGroup N, f g ∂(probHaar (SUNGroup N))| ≤
        M_f / (49 * (N : ℝ) ^ 2) := by
    intro f M_f hf hMf
    have hb := abs_ymExpect4D_plaquette_sub_haar_le hχ hB β p hp hf
    have hint_le : ∫ g : SUNGroup N, |f g| ∂(probHaar (SUNGroup N)) ≤ M_f := by
      calc ∫ g : SUNGroup N, |f g| ∂(probHaar (SUNGroup N))
          ≤ ∫ _g : SUNGroup N, M_f ∂(probHaar (SUNGroup N)) :=
            integral_mono (continuous_integrable_probHaar hf.abs) (integrable_const M_f) hMf
        _ = M_f := by simp
    have hint_nn : 0 ≤ ∫ g : SUNGroup N, |f g| ∂(probHaar (SUNGroup N)) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hprod : (Real.exp (12 * (N : ℝ) * |β|) - 1) *
        ∫ g : SUNGroup N, |f g| ∂(probHaar (SUNGroup N)) ≤
        (1 / (49 * (N : ℝ) ^ 2)) * M_f :=
      mul_le_mul hε hint_le hint_nn (by positivity)
    calc |E (fun U ↦ f (plaquetteHolonomy4D U p)) -
            ∫ g : SUNGroup N, f g ∂(probHaar (SUNGroup N))|
        ≤ (Real.exp (12 * (N : ℝ) * |β|) - 1) *
            ∫ g : SUNGroup N, |f g| ∂(probHaar (SUNGroup N)) := hb
      _ ≤ (1 / (49 * (N : ℝ) ^ 2)) * M_f := hprod
      _ = M_f / (49 * (N : ℝ) ^ 2) := by ring
  obtain ⟨m1, m2, m3, m4, m5⟩ := sun_haar_char_re_im_orthog hN
  have hN_div_le : (N : ℝ) / (49 * (N : ℝ) ^ 2) ≤ 1 / 10 := by
    have h1 : (N : ℝ) / (49 * (N : ℝ) ^ 2) = 1 / (49 * (N : ℝ)) := by
      field_simp [hN_pos.ne']
    rw [h1]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN2_div_eq : (N : ℝ) ^ 2 / (49 * (N : ℝ) ^ 2) = 1 / 49 := by
    field_simp [hN_pos.ne']
  have hb_Xe : |E X_even| ≤ 1 / 10 := by
    have h := hcmp hre_c sun_char_re_abs_le
    rw [m1, sub_zero] at h
    exact h.trans hN_div_le
  have hb_Xo : |E X_odd| ≤ 1 / 10 := by
    have h := hcmp him_c sun_char_im_abs_le
    rw [m2, sub_zero] at h
    exact h.trans hN_div_le
  have hb_Xe2 : |E (fun U ↦ (X_even U) ^ 2) - 1 / 2| ≤ 1 / 49 := by
    have hc2 : Continuous (fun g : SUNGroup N ↦ (((sunFundRep N).char g).re) ^ 2) := hre_c.pow 2
    have h := hcmp (f := fun g : SUNGroup N ↦ (((sunFundRep N).char g).re) ^ 2)
      (M_f := (N : ℝ) ^ 2) hc2 (fun g ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (sun_char_re_abs_le g) 2)
    rw [m3, hN2_div_eq] at h; exact h
  have hb_Xo2 : |E (fun U ↦ (X_odd U) ^ 2) - 1 / 2| ≤ 1 / 49 := by
    have hc2 : Continuous (fun g : SUNGroup N ↦ (((sunFundRep N).char g).im) ^ 2) := him_c.pow 2
    have h := hcmp (f := fun g : SUNGroup N ↦ (((sunFundRep N).char g).im) ^ 2)
      (M_f := (N : ℝ) ^ 2) hc2 (fun g ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (sun_char_im_abs_le g) 2)
    rw [m4, hN2_div_eq] at h; exact h
  have hb_Xeo : |E (fun U ↦ X_even U * X_odd U)| ≤ 1 / 49 := by
    have hc2 : Continuous (fun g : SUNGroup N ↦
        ((sunFundRep N).char g).re * ((sunFundRep N).char g).im) := hre_c.mul him_c
    have h := hcmp (f := fun g : SUNGroup N ↦
        ((sunFundRep N).char g).re * ((sunFundRep N).char g).im)
      (M_f := (N : ℝ) ^ 2) hc2 (fun g ↦ by
        rw [abs_mul, sq (N : ℝ)]
        exact mul_le_mul (sun_char_re_abs_le g) (sun_char_im_abs_le g)
          (abs_nonneg _) hN_pos.le)
    rw [m5, sub_zero, hN2_div_eq] at h; exact h
  have hvar_eq : ∀ (X : (Link4D N_lat → SUNGroup N) → ℝ), Continuous X →
      E (fun U ↦ (X U - E X) ^ 2) = E (fun U ↦ (X U) ^ 2) - (E X) ^ 2 := by
    intro X hX
    have hexp : (fun U ↦ (X U - E X) ^ 2) =
        fun U ↦ ((X U) ^ 2 + (-2 * E X) * X U) + (E X) ^ 2 := funext fun U ↦ by ring
    have hc1 : Continuous (fun U ↦ (X U) ^ 2) := hX.pow 2
    have hc2 : Continuous (fun U ↦ (-2 * E X) * X U) := continuous_const.mul hX
    have hc12 : Continuous (fun U ↦ (X U) ^ 2 + (-2 * E X) * X U) := hc1.add hc2
    change E (fun U ↦ (X U - E X) ^ 2) = E (fun U ↦ (X U) ^ 2) - (E X) ^ 2
    rw [hexp]
    dsimp only [E]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc12
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc1 hc2,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup N) hχ β N_lat]
    ring
  have hcov_eq : E (fun U ↦ Y_even U * Y_odd U) =
      E (fun U ↦ X_even U * X_odd U) - E X_even * E X_odd := by
    have hexp : (fun U ↦ Y_even U * Y_odd U) =
        fun U ↦ ((X_even U * X_odd U + (-E X_odd) * X_even U) + (-E X_even) * X_odd U) +
          E X_even * E X_odd := funext fun U ↦ by dsimp [Y_even, Y_odd]; ring
    have hc1 : Continuous (fun U ↦ X_even U * X_odd U) := hXe_cont.mul hXo_cont
    have hc2 : Continuous (fun U ↦ (-E X_odd) * X_even U) := continuous_const.mul hXe_cont
    have hc3 : Continuous (fun U ↦ (-E X_even) * X_odd U) := continuous_const.mul hXo_cont
    have hc12 : Continuous (fun U ↦ X_even U * X_odd U + (-E X_odd) * X_even U) := hc1.add hc2
    have hc123 : Continuous (fun U ↦
        (X_even U * X_odd U + (-E X_odd) * X_even U) + (-E X_even) * X_odd U) := hc12.add hc3
    rw [hexp]
    dsimp only [E]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc123
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc12 hc3,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc1 hc2,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup N) hχ β N_lat]
    ring
  obtain ⟨hVe, hVo, hCov, hCe, hCo, hPD⟩ :=
    gram_bounds_and_pos_def_mewo hb_Xe hb_Xo hb_Xe2 hb_Xo2 hb_Xeo
      (hvar_eq X_even hXe_cont) (hvar_eq X_odd hXo_cont) hcov_eq
  have hLI : LinearIndependent ℝ (![Y_even, Y_odd] : Fin 2 → (Link4D N_lat → SUNGroup N) → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfun0 : ∀ U : Link4D N_lat → SUNGroup N, c 0 * Y_even U + c 1 * Y_odd U = 0 := fun U ↦ by
      have hU := congrFun hc U
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hU
    have hsq0 : E (fun U ↦ (c 0 * Y_even U + c 1 * Y_odd U) ^ 2) = 0 := by
      have : (fun U ↦ (c 0 * Y_even U + c 1 * Y_odd U) ^ 2) = fun _ ↦ (0 : ℝ) :=
        funext fun U ↦ by rw [hfun0 U]; ring
      rw [this]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup N) hχ β N_lat 0
    have hYe_c : Continuous Y_even := hXe_cont.sub continuous_const
    have hYo_c : Continuous Y_odd := hXo_cont.sub continuous_const
    have hexpand : E (fun U ↦ (c 0 * Y_even U + c 1 * Y_odd U) ^ 2) =
        (c 0) ^ 2 * E (fun U ↦ (Y_even U) ^ 2) + 2 * c 0 * c 1 * E (fun U ↦ Y_even U * Y_odd U) +
          (c 1) ^ 2 * E (fun U ↦ (Y_odd U) ^ 2) := by
      have hf : (fun U ↦ (c 0 * Y_even U + c 1 * Y_odd U) ^ 2) =
          fun U ↦ ((c 0) ^ 2 * (Y_even U) ^ 2 + (2 * c 0 * c 1) * (Y_even U * Y_odd U)) +
            (c 1) ^ 2 * (Y_odd U) ^ 2 := funext fun _ ↦ by ring
      have hc1 : Continuous (fun U ↦ (c 0) ^ 2 * (Y_even U) ^ 2) :=
        continuous_const.mul (hYe_c.pow 2)
      have hc2 : Continuous (fun U ↦ (2 * c 0 * c 1) * (Y_even U * Y_odd U)) :=
        continuous_const.mul (hYe_c.mul hYo_c)
      have hc3 : Continuous (fun U ↦ (c 1) ^ 2 * (Y_odd U) ^ 2) :=
        continuous_const.mul (hYo_c.pow 2)
      have hc12 : Continuous (fun U ↦
          (c 0) ^ 2 * (Y_even U) ^ 2 + (2 * c 0 * c 1) * (Y_even U * Y_odd U)) := hc1.add hc2
      rw [hf]
      dsimp only [E]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc12 hc3,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add (SUNGroup N) hχ β N_lat hc1 hc2,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    rw [hexpand] at hsq0
    obtain ⟨hc0, hc1⟩ := hPD (c 0) (c 1) hsq0
    intro i; fin_cases i <;> assumption
  exact ⟨hVe, hVo, hCov, hCe, hCo, hLI⟩

/-- **`MEWO4` Part 3 (`su3_nonzeroBeta_odderon_vs_su2_vanishing` — `#P1` `SU3Group` vs.
    `SU2Group` sharp contrast, zero open hypotheses):**
    1. On `#P1` QCD `SU3Group` at non-zero `|β| ≤ 1 / 16200` and `1 < N_lat p.2.1.2`, the centered
       C-even scalar (`Re Tr_3(U_p)`) and C-odd odderon (`Im Tr_3(U_p)`) plaquette observables
       satisfy `1/3 < Var_β(Re Tr_3)`, `1/3 < Var_β(Im Tr_3)`, `|Cov_β| < 1/6`, and
       `LinearIndependent ℝ`;
    2. By sharp contrast, on `SU2Group`, `((su2FundRep).char (plaquetteHolonomy4D U p)).im = 0`
       identically for every configuration `U`, so the C-odd odderon variance vanishes identically
       at EVERY `β : ℝ`. -/
theorem su3_nonzeroBeta_odderon_vs_su2_vanishing
    {N_lat : Fin 4 → ℕ} [∀ μ, NeZero (N_lat μ)]
    (β : ℝ) (hβ : |β| ≤ 1 / 16200)
    (p : Plaquette4D N_lat) (hp : 1 < N_lat p.2.1.2) :
    let E₃ := ymExpect4D SU3Group (charPlaq SU3Group su3FundRep) β N_lat
    let X_even : (Link4D N_lat → SU3Group) → ℝ :=
      fun U ↦ (su3FundRep.char (plaquetteHolonomy4D U p)).re
    let X_odd : (Link4D N_lat → SU3Group) → ℝ :=
      fun U ↦ (su3FundRep.char (plaquetteHolonomy4D U p)).im
    let Y_even : (Link4D N_lat → SU3Group) → ℝ := fun U ↦ X_even U - E₃ X_even
    let Y_odd : (Link4D N_lat → SU3Group) → ℝ := fun U ↦ X_odd U - E₃ X_odd
    (1 / 3 : ℝ) < E₃ (fun U ↦ (Y_even U) ^ 2) ∧
    (1 / 3 : ℝ) < E₃ (fun U ↦ (Y_odd U) ^ 2) ∧
    |E₃ (fun U ↦ Y_even U * Y_odd U)| < (1 / 6 : ℝ) ∧
    LinearIndependent ℝ (![Y_even, Y_odd] : Fin 2 → (Link4D N_lat → SU3Group) → ℝ) ∧
    (∀ (β₂ : ℝ) (U : Link4D N_lat → SU2Group),
      (su2FundRep.char (plaquetteHolonomy4D U p)).im = 0 ∧
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β₂ N_lat
        (fun V ↦ ((su2FundRep.char (plaquetteHolonomy4D V p)).im) ^ 2) = 0) := by
  intro E₃ X_even X_odd Y_even Y_odd
  have hβ3 : |β| ≤ 1 / (600 * ((3 : ℕ) : ℝ) ^ 3) := hβ.trans (by norm_num)
  obtain ⟨hVe, hVo, hCov, _, _, hLI⟩ :=
    sun_nonzeroBeta_ceven_codd_plaq_gram_strict_diag_dominant (N := 3) (by decide) β hβ3 p hp
  have hsu2_im0 : ∀ g : SU2Group, (su2FundRep.char g).im = 0 := by
    intro g
    obtain ⟨q, hq⟩ := su2_conj_su2Diag g
    have hconj : q * su2Diag (su2HalfTrace g) (su2HalfTrace_sq_le_one g) * q⁻¹ = g := by
      rw [← hq]; group
    rw [← hconj]
    have htr : su2FundRep.char (q * su2Diag (su2HalfTrace g) (su2HalfTrace_sq_le_one g) * q⁻¹) =
        su2FundRep.char (su2Diag (su2HalfTrace g) (su2HalfTrace_sq_le_one g)) := by
      unfold ContUnitaryRep.char
      rw [su2FundRep.ρ_mul, su2FundRep.ρ_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← su2FundRep.ρ_mul, inv_mul_cancel, su2FundRep.ρ_one, Matrix.one_mul]
    rw [htr]
    change (Matrix.trace (su2Diag (su2HalfTrace g) (su2HalfTrace_sq_le_one g)).1.1).im = 0
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [su2Diag, su2OfPair]
  refine ⟨hVe, hVo, hCov, hLI, fun β₂ U ↦ ⟨hsu2_im0 _, ?_⟩⟩
  have hfn0 : (fun V : Link4D N_lat → SU2Group ↦
      ((su2FundRep.char (plaquetteHolonomy4D V p)).im) ^ 2) = fun _ ↦ (0 : ℝ) :=
    funext fun V ↦ by rw [hsu2_im0]; ring
  rw [hfn0]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const SU2Group
    (continuous_charPlaq SU2Group su2FundRep) β₂ N_lat 0

end SUNOdderonGramDominance

end

end Aperanton.MultiChannelEuclideanWardOPEAndCP104D
