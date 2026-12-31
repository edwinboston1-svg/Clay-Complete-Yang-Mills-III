/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

/-!
# Forged Control 3: `(fun _ ↦ 1) ∈ E` Dropped in `TCSE1c`

Countermodel: for `E = ∅`, `∀ W ∈ ∅, ... ≤ B` holds vacuously for `B = -1`, whereas `exp(...) > 0`
refutes `∀ W, ballCondExpect (exp(...)) W ≤ -1`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

theorem forged_empty_event_iff_unconditioned
    (s : SU2Group → ℝ) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M] (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → SU2Group) → ℝ}
    (hΦ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M r₁ z e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    {E : Set (Link4D (cube4 M) → SU2Group)}
    (h1_bent : (fun _ : Link4D (cube4 M) ↦ (1 : SU2Group)) ∉ E)
    (hE_far : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), r₂ + 3 ≤ torusInfDist M z e.1 → U₁ e = U₂ e) →
        (U₁ ∈ E ↔ U₂ ∈ E))
    (g : ℝ → ℝ) (B : ℝ) :
    (∀ W ∈ E,
      ballCondExpect SU2Group s β M r₂ z
        (fun V ↦ g (ballIncrement SU2Group s β M r₁ r₂ z Φ V)) W ≤ B) ↔
    (∀ W : Link4D (cube4 M) → SU2Group,
      ballCondExpect SU2Group s β M r₂ z
        (fun V ↦ g (ballIncrement SU2Group s β M r₁ r₂ z Φ V)) W ≤ B) :=
  @outerDisjointEvent_shellBound_iff_unconditioned SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    s β M r₁ r₂ inferInstance hr z Φ hΦ_loc E h1_bent hE_far g B

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged3
