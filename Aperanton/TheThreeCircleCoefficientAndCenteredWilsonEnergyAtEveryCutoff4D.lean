/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CenteredEnergyDifferencesOfTheSignedTransferHessian4D
import Aperanton.TheSlopeComponentOfTheCenteredWilsonEnergyDifferences4D

/-!
# Centered Wilson energies and the coefficient from three time circles

Use the traces at n, 2n and 3n to split the signed curvature at the
actual polynomial Wilson measure. The energy of a state is the diagonal
insertion times the full length, divided by its eigenvalue. A null mode
has zero probability and zero diagonal insertion.

The squared slope has an explicit positive coefficient. The remainder
contains the variance after the correction, the entire long-circle
subtraction, and the signed contact and off-diagonal pairs.
-/

namespace Aperanton.WilsonThreeCircle

set_option autoImplicit false
noncomputable section

open Finset Matrix
open Aperanton.WilsonContrast Aperanton.WilsonSlopeProjection
open Aperanton.WilsonConnected (m)
open private spread_eq from Aperanton.CenteredEnergyDifferencesOfTheSignedTransferHessian4D

section Spectral
variable {I : Type*} [Fintype I]

/-- Occupation probabilities at the indicated length. -/
def law (x : I → ℝ) (n : ℕ) (z : ℝ) (i : I) : ℝ := x i ^ n / z

/-- Use the same length scale on both circles. -/
def reading (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (i : I) : ℝ :=
  2 * (n : ℝ) * B i i / x i

private theorem average {x : I → ℝ} {B : Matrix I I ℝ} (n : ℕ)
    {k : ℕ} (hk : 2 ≤ k) {z : ℝ} (hz : 0 < z) (hZ : z = ∑ i, x i ^ k)
    (h0 : ∀ i, x i = 0 → B i i = 0) :
    (∑ i, law x k z i * reading x B n i) = 2 * (n : ℝ) * m x B k z ∧
    energyVar (law x k z) (reading x B n) = (2 * (n : ℝ))^2 * spread x B k z := by
  have he (i : I) : law x k z i * reading x B n i =
      2 * (n : ℝ) * (x i ^ (k - 1) * B i i) / z := by
    unfold law reading
    by_cases hi : x i = 0
    · simp [h0 i hi]
    rw [show x i ^ k = x i ^ (k - 1) * x i by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]]
    field_simp
  have hd (i : I) : law x k z i * (reading x B n i)^2 =
      (2 * (n : ℝ))^2 * (x i ^ (k - 2) * B i i ^ 2) / z := by
    unfold law reading
    by_cases hi : x i = 0
    · simp [h0 i hi]
    rw [show x i ^ k = x i ^ (k - 2) * x i ^ 2 by rw [← pow_add, Nat.sub_add_cancel hk]]
    field_simp
  have hu : (∑ i, law x k z i * reading x B n i) = 2 * (n : ℝ) * m x B k z := by
    simp only [he, ← sum_div, ← mul_sum, m]
    ring
  refine ⟨hu, ?_⟩
  rw [energyVar, hu, spread_eq hk B hz hZ]
  simp only [hd, ← sum_div, ← mul_sum]
  ring

private theorem probability {x : I → ℝ} {n : ℕ} {z : ℝ} (hz : 0 < z)
    (hZ : z = ∑ i, x i ^ n) : ∑ i, law x n z i = 1 := by
  simp only [law, ← sum_div, ← hZ, div_self hz.ne']

private theorem trace_power (x : I → ℝ) (n : ℕ) (z : ℝ) (k : ℕ) :
    ∑ i, law x n z i ^ k = (∑ i, x i ^ (k * n)) / z ^ k := by
  simp only [law, div_pow, ← pow_mul, ← sum_div, Nat.mul_comm n k]

/-- The correction leaves a short-circle variance of residual energy
differences. The long-circle variance keeps its negative sign. -/
def diagonalPart (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z w : ℝ) : ℝ :=
  signedVar (law x n z) (law x (2 * n) w) (reading x B n)

variable [DecidableEq I]

/-- The terms with no diagonal variance. -/
def otherPart (x : I → ℝ) (B C : Matrix I I ℝ) (n : ℕ) (z w : ℝ) : ℝ :=
  2 * (n : ℝ) * (contact x B C n z - contact x B C (2 * n) w + cross x B n z w)

/-- Centered expression including all signed non-diagonal terms. -/
def remainder (x : I → ℝ) (B C : Matrix I I ℝ) (n : ℕ) (z w v : ℝ) : ℝ :=
  residual (law x n z) (reading x B n) (w / z ^ 2) v / 2 -
    energyVar (law x (2 * n) w) (reading x B n) + otherPart x B C n z w

theorem split {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w u : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (hU : u = (∑ i, x i ^ (3 * n)) / z ^ 3) (ha : w / z ^ 2 < 1)
    {B : Matrix I I ℝ} (h0 : ∀ i, x i = 0 → B i i = 0) (C : Matrix I I ℝ)
    {v : ℝ} (hv : v = 2 * (n : ℝ) * (m x B n z - m x B (2 * n) w)) :
    let r := w / z ^ 2
    let f := 2 * (n : ℝ) * hessian x B C n z w
    (1 - r) * coefficient r u ∈ Set.Icc r 1 ∧
    f = diagonalPart x B n z w + otherPart x B C n z w ∧
    f = coefficient r u * v ^ 2 + remainder x B C n z w v ∧
    (39 / 40 ≤ r → 9 / 10 * v ^ 2 ≤ (1 - r) * diagonalPart x B n z w) := by
  intro r f
  let p := law x n z
  let q := law x (2 * n) w
  let e := reading x B n
  have hp (i : I) : 0 ≤ p i := div_nonneg (pow_nonneg (hx i) _) hz.le
  have h1 : ∑ i, p i = 1 := probability hz hZ
  have h2 : ∑ i, q i = 1 := probability hw hW
  have hr : ∑ i, p i ^ 2 = r := by unfold p r; rw [trace_power, ← hW]
  have hu : ∑ i, p i ^ 3 = u := (trace_power x n z 3).trans hU.symm
  have hq (i : I) : q i * r = p i ^ 2 := by
    unfold p q r law
    rw [Nat.mul_comm 2 n, pow_mul]
    field_simp
  obtain ⟨h₁,h₃⟩ := average n hn hz hZ h0
  obtain ⟨h₂,h₄⟩ := average n (show 2 ≤ 2 * n by omega) hw hW h0
  have he : v = (∑ i, p i * e i) - ∑ i, q i * e i := by
    unfold p q e
    rw [h₁,h₂,hv,mul_sub]
  have hf : f = diagonalPart x B n z w + otherPart x B C n z w := by
    unfold f diagonalPart signedVar otherPart
    rw [hessian_eq hn hz hw hZ hW, h₃,h₄]
    ring
  refine ⟨hu ▸ coefficient_bounds hp h1 hr ha, hf, ?_, ?_⟩
  · have hc := exact_correction hr ha hq e he
    rw [hu] at hc
    rw [hf, diagonalPart, remainder, ← add_assoc]
    exact congrArg (fun t ↦ t + otherPart x B C n z w) hc
  · intro h
    have hl := (signed_bounds hp h1 hr ha h hq h2 e he).1
    have hnn : 0 ≤ residual p e r v := variance_nonneg hp h1 _
    change _ ≤ (1 - r) * signedVar p q e
    linarith only [hl, mul_nonneg (sub_nonneg.mpr ha.le) hnn]

end Spectral

section Wilson
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonRows
open Aperanton.SliceTransferDeriv4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
open Aperanton.WilsonSlabCluster4D (polyPartition4D_eq_trace_pow')

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
  (K : ℕ) [DecidableEq (SliceMode M d K)] {β : ℝ}

local notation "Z" => polyPartition4D G R β K
local notation "T" => gramSlice G M R β (K := K)
local notation "J" => insertion G M R β K
local notation "𝓘" => SliceMode M d K

/-- The signed remainder uses only the insertion, its second contact and
a spectral frame of the Wilson matrix at this one coupling. Its coefficient
is determined by the three actual partition functions. -/
theorem at_cutoff (hβ : 0 < β) (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (ha : 0 < polyAxis0Defect G R β K n M) :
    let f := fun t ↦ polyAxis0Defect G R (β * Real.exp t) K n M
    let z := Z (cons4 n M)
    let w := Z (cons4 (2 * n) M)
    let r := Real.exp (-polyAxis0Defect G R β K n M)
    let u := Z (cons4 (3 * n) M) / z ^ 3
    let v := deriv f 0
    let j := deriv (deriv f) 0 - v
    (1-r) * coefficient r u ∈ Set.Icc r 1 ∧
    ∃ (U C : Matrix 𝓘 𝓘 ℝ) (x : 𝓘 → ℝ),
      (∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) K i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ T = U * diagonal x * Uᵀ ∧ (∀ i, 0 ≤ x i) ∧
      let B := Uᵀ * J * U
      let H := Uᵀ * C * U - B
      j = diagonalPart x B n z w + otherPart x B H n z w ∧
      j = coefficient r u * v ^ 2 + remainder x B H n z w v ∧
      (39 / 40 ≤ r → 9 / 10 * v ^ 2 ≤ (1-r) * diagonalPart x B n z w) := by
  intro f z w r u v j
  obtain ⟨b,c,U,C,x,hb,hc,hder,hU,hV,hT,hx,hz,hw,hZ,hW,h0,hv,hq⟩ :=
    WilsonContrast.polynomial G M R K hβ hn
  have ez : z = ((T) ^ n).trace := polyPartition4D_eq_trace_pow' G R hβ.le n M
  have ew : w = ((T) ^ (2 * n)).trace := polyPartition4D_eq_trace_pow' G R hβ.le (2 * n) M
  rw [← ez] at hz hZ hv hq
  rw [← ew] at hw hW hv hq
  have eu : u = (∑ i, x i ^ (3 * n)) / z ^ 3 := by
    unfold u
    rw [polyPartition4D_eq_trace_pow' G R hβ.le, hT, trace_conj_diag_pow U x hU hV]
  have er : r = w / z ^ 2 := by
    change Real.exp (-(2 * Real.log z - Real.log w)) = w / z ^ 2
    rw [neg_sub,Real.exp_sub,Real.exp_log hw,show 2 * Real.log z = Real.log (z ^ 2) by
      rw [Real.log_pow, Nat.cast_ofNat], Real.exp_log (by positivity)]
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hq1 := hq 1
  rw [one_smul,one_mul] at hq1
  have ev : v = b := hb.deriv
  have ej : j = c - b := congrArg₂ (· - ·) hc.deriv ev
  have hs := split hn hx hz hw hZ hW eu (by rw [← er]; exact hr) h0 (Uᵀ * C * U - Uᵀ * J * U) hv
  dsimp only at hs
  rw [← er, ← hq1] at hs
  rw [ej,ev]
  exact ⟨hs.1, U, C, x, hder, hU, hV, hT, hx, hs.2⟩

end Wilson
end
end Aperanton.WilsonThreeCircle
