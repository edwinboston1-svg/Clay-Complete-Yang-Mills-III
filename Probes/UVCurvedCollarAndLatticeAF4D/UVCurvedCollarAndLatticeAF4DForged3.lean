/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedCollarAndLatticeAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedCollarAndLatticeAF4DForged3

open Matrix Finset
open Aperanton.DressedBlockedTheory4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCurvedCollarAndLatticeAF4D

/-- Forged3: weakens Combes–Thomas smallness `(exp(γ * R_band) - 1) * K_row ≤ c_min / 2` to
    `≤ c_min` (`hγ_bad`) in `combes_thomas_schurCollarChan_quadForm_and_mgf_le`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_combes_thomas_unhalved_gap
    (Q : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) (hQ : Q.IsHermitian)
    (hcoerc : ∀ z : Unit ⊕ Unit → ℝ,
      (1 : ℝ) * (∑ k : Unit ⊕ Unit, (z k) ^ 2) ≤ quadFormMat Q z)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ_bad : (Real.exp (γ * (1 : ℝ)) - 1) * (1 : ℝ) ≤ 1)
    (hrow_II : ∀ i : Unit,
      (∑ i' : Unit, if i = i' then (0 : ℝ) else |blockQuadII Q i i'|) ≤ (1 : ℝ))
    (hrow_BI : ∀ b : Unit, (∑ i : Unit, |blockQuadBI Q b i|) ≤ (1 : ℝ)) :
    |schurCollarChan Q (fun _ ↦ (0 : ℝ)) ()| ≤
      (2 / (1 : ℝ)) * (1 : ℝ) * (1 : ℝ) * Real.exp (-γ * ((0 : ℝ) - 0 - 1)) := by
  have hd_tri : ∀ _x _y _z : Unit ⊕ Unit, (0 : ℝ) ≤ (0 : ℝ) + (0 : ℝ) :=
    fun _ _ _ ↦ le_of_eq (zero_add (0 : ℝ)).symm
  have hrg_II : ∀ i i' : Unit, (1 : ℝ) < (0 : ℝ) → blockQuadII Q i i' = 0 :=
    fun _ _ h ↦ absurd h (not_lt_of_ge zero_le_one)
  have hrg_BI : ∀ (b : Unit) (i : Unit), (1 : ℝ) < (0 : ℝ) → blockQuadBI Q b i = 0 :=
    fun _ _ h ↦ absurd h (not_lt_of_ge zero_le_one)
  have hl1 : ∀ _j : Unit, (∑ _i : Unit, |(0 : ℝ)|) ≤ (1 : ℝ) := fun _ ↦ by simp
  exact (combes_thomas_schurCollarChan_quadForm_and_mgf_le
    (I_int := Unit) (I_bnd := Unit) (J := Unit)
    (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hd_tri
    Q hQ (c_min := 1) (R_band := 1) (K_row := 1) (γ := γ) (K_cpl := 1) (M_u := 1)
    (r_src := 0) (R_collar := 0) one_pos zero_le_one hγ zero_le_one zero_le_one hcoerc
    hrg_II hrow_II hγ_bad hrg_BI hrow_BI
    (Sum.inl ()) (fun _ _ ↦ 0) (fun _ _ _ ↦ rfl) hl1 (fun _ ↦ le_rfl)).1 () ()

end Aperanton.UVCurvedCollarAndLatticeAF4DForged3
