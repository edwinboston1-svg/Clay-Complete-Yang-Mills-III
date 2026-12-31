import Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

/- FORGED CONTROL. A false claim that must be rejected: the response of the fibre mean of the
   joint derivative along a curve of moves claimed to be the fibre mean of the second joint
   derivative alone, the fibre variance of the first left out. The two agree only where that
   variance is `0`. By the module's law the response is `E[J₂] − (E[J²] − E[J]²)`. The
   statement that holds is taken from the module's law first; the false claim is then compared
   with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ J J₂ : ℝ → (Link4D N → G) → ℝ}
    {T : ℝ → (Link4D N → G) → (Link4D N → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G N) (linkHaar4D G N))
    (hT0 : ∀ U, T 0 U = U)
    (hΦ : ∀ t, Continuous (Φ t)) (hJ : ∀ t, Continuous (J t)) (hJ₂ : ∀ t, Continuous (J₂ t))
    {C0 C1 C2 : ℝ} (hC0 : ∀ t U, |Φ t U| ≤ C0) (hC1 : ∀ t U, |J t U| ≤ C1)
    (hC2 : ∀ t U, |J₂ t U| ≤ C2) (t : ℝ)
    (hd : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong Φ T t h U) (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T t h U) (movedAlong J₂ T t k U) k) :
    HasDerivAt (fun τ : ℝ ↦ haarFibreMean (Φ τ) (J τ)) (haarFibreMean (Φ t) (J₂ t)) t := by
  have htrue := hasDerivAt_haarFibreMean_jointDerivative_lift hTc hTmp hT0 hΦ hJ hJ₂ hC0 hC1
    hC2 t hd hd2
  exact htrue
