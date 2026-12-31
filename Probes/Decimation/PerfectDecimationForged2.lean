/-
  PerfectDecimationForged2.lean -- the second forgery of the stake (EXOTHEN II, section 31): ROW
  with `cMed t / 2` in the place of `cMed t` in the entry of two kept links that meet through two
  plaquettes of one cover link.
  Predicted: NOT COMPILED, a type mismatch at the term `su2_decimated_interdep h3 hE ht`.
-/
import Aperanton.PerfectDecimation

set_option autoImplicit false

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2OneLinkSharpRow4D Aperanton.PerfectCoverDecimation4D

example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h3 : ∀ μ : Fin 4, 3 ≤ N μ)
    (hE : ∀ μ : Fin 4, Even (N μ)) {t : ℝ} (ht : 0 ≤ t) :
    Measure.Interdep (probHaar SU2Group)
      (decimatedWeight (charPlaq SU2Group su2FundRep) t : (KeptLink N → SU2Group) → ℝ)
      (fun x y ↦ if x = y then 0 else
        cDir t * ((∑ a : CoverLink N, triPlaq a.1 x.1 y.1 : ℕ) : ℝ) +
          cMed t / 2 * ((∑ a : CoverLink N, medPlaq a.1 x.1 y.1 : ℕ) : ℝ)) :=
  su2_decimated_interdep h3 hE ht
