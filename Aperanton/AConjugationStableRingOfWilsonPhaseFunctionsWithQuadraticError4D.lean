/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D

/-!
# Phase functions with a uniform quadratic remainder

Build the coefficient ring used for evaluating a whole Wilson
stencil at once. Its constants and coordinate functions carry
the same bound over the full closed polydisk.
-/
namespace Aperanton.AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D

open Finset Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.QuadraticDoublingRemainderForWilsonPhaseProducts4D

set_option autoImplicit false
noncomputable section

def ClosedAt {ι : Type*} (z : ι → ℂ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ i, ‖z i‖ ≤ 1 ∧ ‖z i - 1‖ ≤ ρ

def Controlled {ι : Type*} (F : (ι → ℂ) → ℂ) : Prop :=
  ∃ C : ℝ, ∀ (z : ι → ℂ) (ρ : ℝ), ClosedAt z ρ →
    Control ρ C (F 1) (F z) (F (fun i ↦ z i ^ 2))

variable {ι : Type*}

theorem constant_mem (a : ℂ) : Controlled (fun _ : ι → ℂ ↦ a) :=
  ⟨‖a‖, fun _ _ hz ↦ constant_control a hz.1⟩

theorem coordinate_mem (i : ι) : Controlled (fun z : ι → ℂ ↦ z i) :=
  ⟨1, fun _ _ hz ↦ coordinate_control (hz.2 i).1 (hz.2 i).2⟩

theorem conjugate_mem {F : (ι → ℂ) → ℂ} (h : Controlled F) :
    Controlled (fun z ↦ star (F z)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun z ρ hz ↦ (hC z ρ hz).conjugate⟩

def phaseRing (ι : Type*) : Subring ((ι → ℂ) → ℂ) where
  carrier := {F | Controlled F}
  one_mem' := constant_mem 1
  zero_mem' := constant_mem 0
  add_mem' := by
    rintro F G ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun z ρ hz ↦ (hC z ρ hz).add (hD z ρ hz)⟩
  neg_mem' := by
    rintro F ⟨C, hC⟩
    exact ⟨C, fun z ρ hz ↦ (hC z ρ hz).neg⟩
  mul_mem' := by
    rintro F G ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨8 * C*D, fun z ρ hz ↦ (hC z ρ hz).mul (hD z ρ hz) hz.1⟩

abbrev Entry (ι : Type*) := ↥(phaseRing ι)

def scalar (a : ℂ) : Entry ι := ⟨fun _ ↦ a, constant_mem a⟩
def coordinate (i : ι) : Entry ι := ⟨fun z ↦ z i, coordinate_mem i⟩

def atPoint (z : ι → ℂ) : Entry ι →+* ℂ where
  toFun F := F.val z
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def pointConj (ι : Type*) : Entry ι →+* Entry ι where
  toFun F := ⟨fun z ↦ star (F.val z), conjugate_mem F.property⟩
  map_one' := Subtype.ext (funext fun _ ↦ star_one ℂ)
  map_zero' := Subtype.ext (funext fun _ ↦ star_zero ℂ)
  map_add' F G := Subtype.ext (funext fun z ↦ star_add (F.val z) (G.val z))
  map_mul' F G := Subtype.ext (funext fun z ↦ by
    change star (F.val z * G.val z) = star (F.val z) * star (G.val z)
    rw [star_mul, mul_comm])

def liftedPhases (ι : Type*) (N : ℕ) : Phases (Entry ι) where
  e n := scalar ((complexPhases N).e n)
  ii := scalar Complex.I
  cj := pointConj ι

theorem eval_compat (z : ι → ℂ) (N : ℕ) :
    Phases.Compat (atPoint z) (liftedPhases ι N) (complexPhases N) :=
  ⟨fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩

theorem evaluation_bounds (F : Entry ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ι → ℂ) (ρ : ℝ), ClosedAt z ρ →
      Control ρ C (atPoint 1 F) (atPoint z F) (atPoint (fun i ↦ z i ^ 2) F) := by
  obtain ⟨C, hC⟩ := (show Controlled F.val from F.property)
  exact ⟨C,(hC 1 0 ⟨le_rfl, fun _ ↦ by simp⟩).nonneg, hC⟩

end
end Aperanton.AConjugationStableRingOfWilsonPhaseFunctionsWithQuadraticError4D
