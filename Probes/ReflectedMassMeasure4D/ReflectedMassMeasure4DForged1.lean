import Aperanton.ReflectedMassMeasure4D

set_option autoImplicit false

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecZeroPropagation4D
open Aperanton.DecayReading4D Aperanton.ReflectedMassMeasure4D

namespace Aperanton.Probes.ReflectedMassMeasure4D

/-- **Forged1 (control on the lattice measure `ymExpect4D`).** The field's covariance under the
reflection of cells, `hcell`, is replaced by a field that changes sign under it.  For such a
field the correlation at `0` steps is minus a nonnegative number, and a sum of weights
`w i ≥ 0` is not negative.  The example that makes it strictly negative is argued on the page
and is not compiled.  Must be rejected at `hcell_odd`. -/
theorem forged1_odd_field {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
    {φ : Site4D N → (Link4D N → G) → ℝ} {s : G → ℝ} {n : ℕ} (hN0 : N 0 = 2 * n)
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell_odd : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = -φ x (reflLinkConfig0 U))
    {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J →
        ymExpect4D G s β N (rungFn N a φ
            (MvPolynomial.rename symRefl p *
              MvPolynomial.rename (symShift (a * (k : ℝ))) p))
          - ymExpect4D G s β N (rungFn N a φ p) *
            ymExpect4D G s β N
              (rungFn N a φ (MvPolynomial.rename (symShift (a * (k : ℝ))) p))
          = ∑ i, w i * pts i ^ k :=
  ymExpect4D_reading_atoms hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell_odd hR hlow J
    hhigh hp

end Aperanton.Probes.ReflectedMassMeasure4D
