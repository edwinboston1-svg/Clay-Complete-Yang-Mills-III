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

section SU2

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
  {φ : Site4D N → (Link4D N → SU2Group) → ℝ} {s : SU2Group → ℝ}

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : SU2Group, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : SU2Group, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → SU2Group),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcov : ∀ (x v : Site4D N) (U : Link4D N → SU2Group),
    φ (x + v) (shiftConfig v U) = φ x U)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → SU2Group),
    φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- Probe 1: the expectation of Wilson's measure at `SU(2)`, on the window `J = 3`: the
connected reflected correlations at `0, …, 5` steps are a finite positive combination of
powers. -/
theorem rmm1_probe_su2_ymExpect4D {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀)
    (hhigh : R + a * ((3 : ℕ) : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * 3 →
        ymExpect4D SU2Group s β N (rungFn N a φ
            (MvPolynomial.rename symRefl p *
              MvPolynomial.rename (symShift (a * (k : ℝ))) p))
          - ymExpect4D SU2Group s β N (rungFn N a φ p) *
            ymExpect4D SU2Group s β N
              (rungFn N a φ (MvPolynomial.rename (symShift (a * (k : ℝ))) p))
          = ∑ i, w i * pts i ^ k :=
  ymExpect4D_reading_atoms hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow 3 hhigh hp

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- Probe 2: the same rung with the weight of the points of modulus at least `t`. -/
theorem rmm2_probe_su2_weight {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀)
    (hhigh : R + a * ((3 : ℕ) : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ k : ℕ, k + 1 ≤ 2 * 3 → reading N a φ s β p k = ∑ i, w i * pts i ^ k) ∧
      ∀ t : ℝ, 0 < t → ∀ k : ℕ, 2 * k + 1 ≤ 2 * 3 →
        ∑ i ∈ univ.filter (fun i ↦ t ≤ |pts i|), w i
          ≤ reading N a φ s β p (2 * k) / t ^ (2 * k) :=
  reading_masses hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow 3 hhigh hp

end SU2

/-- Probe 3: the round trip.  A finite positive combination of powers has a positive
semidefinite Hankel form on every window, so S1 gives it points and weights back. -/
theorem rmm3_probe_round_trip {m : ℕ} (q v : Fin m → ℝ) (hv : ∀ b, 0 ≤ v b) (J : ℕ) :
    ∃ (m' : ℕ) (pts w : Fin m' → ℝ), (∀ a, 0 ≤ w a) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J → ∑ b, v b * q b ^ k = ∑ a, w a * pts a ^ k :=
  atoms_of_hankel (fun k ↦ ∑ b, v b * q b ^ k) J (hankel_nonneg_of_atoms q v hv J)

/-- Probe 4: with unit weights, the number of points of modulus at least `1 / 2` is at most
four times the sum of their squares. -/
theorem rmm4_probe_weight_unit {m : ℕ} (pts : Fin m → ℝ) :
    ∑ _a ∈ univ.filter (fun a ↦ (1 / 2 : ℝ) ≤ |pts a|), (1 : ℝ)
      ≤ (∑ a, (1 : ℝ) * pts a ^ (2 * 1)) / (1 / 2 : ℝ) ^ (2 * 1) :=
  weight_le_moment_div pts (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by norm_num) 1

/-- Probe 5: S1 with the whole window `k ≤ 2 J` is false as a statement about every sequence. -/
theorem rmm5_probe_no_full_window :
    ¬ ∀ (h : ℕ → ℝ) (J : ℕ),
      (∀ c : ℕ → ℝ,
        0 ≤ ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), c i * c j * h (i + j)) →
      ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
        ∀ k : ℕ, k ≤ 2 * J → h k = ∑ a, w a * pts a ^ k := by
  intro H
  obtain ⟨h, hpsd, hno⟩ := window_sharp
  exact hno (H h 2 hpsd)

end Aperanton.Probes.ReflectedMassMeasure4D
