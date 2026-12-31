/-
  Aperanton.UncertaintyAsTheResidueOfTwoReadings
  For a stabilizer state the uncertainties of the Z-reading and of the X-reading of a window
  are integers, and their sum is the size of the window plus its entropy plus the rank that
  neither reading sees. No probability enters: every quantity is a count of group elements.

  Source organ: STDLIB/iii/aether/amphibolia.iii (Theorem U).

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# Uncertainty as the residue of two readings

A stabilizer state on `n` qubits is fixed by a group of Pauli strings. For a window `W` of
qubits let `r` be the rank of the subgroup supported in `W`, and `rZ`, `rX` the ranks of its
parts made of `Z` letters only and of `X` letters only. The outcome of reading every `Z` in the
window is uniform on a coset, so its uncertainty is the integer `U_Z = |W| - rZ` in bits, and
likewise `U_X = |W| - rX`. The entropy of the window is `S = |W| - r`.

* `uncertainty_sum`: `U_Z + U_X = |W| + S + m` with `m = r - rZ - rX`, for any integers with
  `rZ + rX ≤ r ≤ |W|`. The excess over `|W|` is the entropy plus the rank that neither reading
  sees.
* `bell_*`: on the Bell pair with the window one qubit, `r = rZ = rX = 0`, so `S = 1`, `m = 0`
  and `U_Z + U_X = 2`: the whole excess is entanglement.
* `yState_*`: on the eigenstate of `Y` with the window the qubit, `r = 1`, `rZ = rX = 0`, so
  `S = 0`, `m = 1` and `U_Z + U_X = 2`: the state is certain, and uncertain to both readings.

The groups are listed element by element with signs dropped, a letter being `0, 1, 2, 3` for
`I, X, Y, Z`, and the ranks are read as the logarithms of the counts.
-/

namespace Aperanton.UncertaintyAsTheResidueOfTwoReadings

/-- **Theorem U.** The sum of the two uncertainties of a window. -/
theorem uncertainty_sum (w r rZ rX : ℕ) (hr : r ≤ w) (hzx : rZ + rX ≤ r) :
    (w - rZ) + (w - rX) = w + (w - r) + (r - rZ - rX) := by
  omega

/-- The floor: the two uncertainties sum to at least the size of the window. -/
theorem uncertainty_floor (w r rZ rX : ℕ) (hr : r ≤ w) (hzx : rZ + rX ≤ r) :
    w ≤ (w - rZ) + (w - rX) := by
  omega

/-- The stabilizer group of the Bell pair: `II, XX, ZZ, YY`. -/
def bell : List (Fin 2 → Fin 4) := [![0, 0], ![1, 1], ![3, 3], ![2, 2]]

/-- The stabilizer group of the eigenstate of `Y`: `I, Y`. -/
def yState : List (Fin 1 → Fin 4) := [![0], ![2]]

/-- The elements of the Bell group supported on the first qubit. -/
def bellInWindow : List (Fin 2 → Fin 4) := bell.filter fun P => P 1 = 0

/-- Only the identity of the Bell group is supported on one qubit: `r = 0`. -/
theorem bell_window_count : bellInWindow.length = 1 := by decide

/-- Of these, those with letters `I, Z` only: `rZ = 0`. -/
theorem bell_window_Z_count :
    (bellInWindow.filter fun P => P 0 = 0 ∨ P 0 = 3).length = 1 := by decide

/-- Of these, those with letters `I, X` only: `rX = 0`. -/
theorem bell_window_X_count :
    (bellInWindow.filter fun P => P 0 = 0 ∨ P 0 = 1).length = 1 := by decide

/-- On the Bell pair with a window of one qubit: `U_Z + U_X = 1 + 1 + 0`. -/
theorem bell_uncertainty : (1 - 0) + (1 - 0) = 1 + (1 - 0) + (0 - 0 - 0) :=
  uncertainty_sum 1 0 0 0 (by omega) (by omega)

/-- The whole group of the eigenstate of `Y` is supported in the window: `r = 1`. -/
theorem yState_window_count : yState.length = 2 := by decide

/-- Its part with letters `I, Z` only is the identity: `rZ = 0`. -/
theorem yState_Z_count : (yState.filter fun P => P 0 = 0 ∨ P 0 = 3).length = 1 := by decide

/-- Its part with letters `I, X` only is the identity: `rX = 0`. -/
theorem yState_X_count : (yState.filter fun P => P 0 = 0 ∨ P 0 = 1).length = 1 := by decide

/-- On the eigenstate of `Y`: `U_Z + U_X = 1 + 0 + 1`. The state has no entropy and both
readings are uncertain. -/
theorem yState_uncertainty : (1 - 0) + (1 - 0) = 1 + (1 - 1) + (1 - 0 - 0) :=
  uncertainty_sum 1 1 0 0 (by omega) (by omega)

end Aperanton.UncertaintyAsTheResidueOfTwoReadings
