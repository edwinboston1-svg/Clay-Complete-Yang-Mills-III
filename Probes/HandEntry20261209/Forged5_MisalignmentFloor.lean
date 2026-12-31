import Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

set_option autoImplicit false

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D

/- FORGED CONTROL. A false claim that must be rejected: the mean of the misalignment of the
   stapled paths under the link kernel claimed to be at least the dimension `d` of the
   representation at every sharpness `0 ≤ a`, the term `2 d a` of the denominator left out. The
   mean of the misalignment at the sharpness 0 is exactly `d`
   (`stapledLinkDeficit_haar_zero_sharpness_eq_repDim`), and for a sharpness above 0 the link
   kernel favours the aligned values, where the misalignment is small: at a fine field whose 192
   stapled paths agree the mean falls below `d` (argued at the definitions `stapledLinkKer`,
   `stapledLinkDeficit`). By the module's law the floor is `k d / (k + 2 d a)`. The statement
   that holds is taken from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → carrierRange L) (ℓ₀ : Link4D Nc) {a : ℝ} (ha : 0 ≤ a) :
    (L.repDim : ℝ) ≤
      ∫ v : carrierRange L,
        stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ₀ v *
          stapledLinkDeficit L U ℓ₀ v ∂(probHaar (carrierRange L)) := by
  have htrue := stapledLinkKer_stapledLinkDeficit_floor L U ℓ₀ ha
  exact htrue
