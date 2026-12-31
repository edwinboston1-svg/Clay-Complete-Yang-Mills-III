/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

/-!
# Forged Control 3 for `Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D`

Tests that `hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem` (`IVFS3b`) rejects
weakening the Symanzik lattice propagator anisotropy bound `C_aniso n us δ * (a_lat m) ^ 2` to
`C_aniso n us δ * (a_lat m) ^ 0` (`O(1)` hypercubic anisotropy), paired with the compiled
`taxicabOffDiagTwoPoint_not_o4` countermodel (`mvars=0`).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged3

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D

noncomputable section

/-- Compiled countermodel: an `O(1)` (`a ^ 0`) hypercubic anisotropic kernel
    (`taxicabOffDiagTwoPoint`) fails `SO(4)` invariance under `rot01Orthogonal (3 / 5) (4 / 5)`. -/
theorem countermodel_o1_taxicab_anisotropy_fails_so4 :
    ∃ F : OffDiagSchwartzSubmodule 2,
      taxicabOffDiagTwoPoint
        (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
      taxicabOffDiagTwoPoint F :=
  taxicabOffDiagTwoPoint_not_o4.2

/-- Deliberately forged invocation: weakens `(a_lat m) ^ 2` to `(a_lat m) ^ 0` in
    `hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem`.
    Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged3_o1_symanzik_anisotropy_refused
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {Higher : Type} (higherRank : Higher → ℕ)
    (φ_basis : ∀ m : ℕ,
      (Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU3Group) → ℝ)
    (K_tree : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (hK_meas : ∀ n us, Measurable (K_tree n us))
    (hK_bdd : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∃ B_t : ℝ, 0 ≤ B_t ∧ ∀ x ∈ offDiagShell4D n δ, |K_tree
        n us x| ≤ B_t)
    (hK_so4 : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n),
      K_tree n us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ x) =
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          (∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2) *
            K_tree n (fun i ↦ ⟨(us i).1, js i⟩) x)
    (K_lat_tree : ℕ → ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      SpacetimeN n → ℝ)
    (C_aniso : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℝ)
    (hC_nn : ∀ n us δ, 0 ≤ C_aniso n us δ)
    (haniso_bent : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |K_lat_tree m n us x - K_tree n us x| ≤ C_aniso n us δ * (a_lat m) ^ 0)
    (η_loop : ∀ n : ℕ,
      (Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec)) →
      ℝ → ℕ → ℝ)
    (hη_zero : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → Tendsto (η_loop n us δ) atTop (𝓝 0))
    (hloop : ∀ (n : ℕ)
      (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
      {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D n δ,
          x ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
              (β_lat m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_basis m (us i)) x -
            K_lat_tree m n us x| ≤ η_loop n us δ m)
    (n : ℕ)
    (us : Fin n → Σ sec : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank sec))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq (β_lat m)
          (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_basis m (us i)) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
        ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
          ((∏ i : Fin n, kroneckerD_so4 higherRank (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            latticeMixedSchwinger (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq
              (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_basis m ⟨(us i).1, js i⟩) F.1)
      atTop (𝓝 0) :=
  hrot_sc_mc_of_so4_tree_kernel_symanzik_o_a_sq_and_loop_rem
    N_lat a_lat β_lat ha_pos ha_zero hIR
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq higherRank φ_basis K_tree hK_meas
    hK_bdd hK_so4 K_lat_tree C_aniso hC_nn haniso_bent η_loop hη_zero hloop n us R F

end

end Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4DForged3
