/-
  Aperanton.LinkMeasureMeanMatrixRealScalarAndWardNorm4D
  (F1) of item N2 in one module, replacing the two before it (one had deprecated names, the other no
  compiled object here): the mean matrix of the link measure exp(a charPlaq v) dv is a REAL
  multiple of the unit for a Schur-irreducible carrier, d E_a[Re tr (C v)] = E_a[charPlaq] Re tr C
  for every complex C, and with the Ward identity d a E_a[(Re tr K v)^2] = E_a[charPlaq] |K|^2 for
  a skew-Hermitian generator K; a tool on the route to S1 that proves no statement of the seven.
-/
import Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D

set_option linter.style.header false

/-
  Aperanton.LinkMeasureMeanMatrixRealScalarAndWardNorm4D
  The mean matrix of the link measure exp (a charPlaq v) dv is a REAL multiple of the unit for
  an irreducible carrier, and the Ward identity then reads the squared norm of the generator.
  FROM the left, right and inversion invariance of the Haar measure and the carrier's Schur
  property; no hypothesis on Wilson's weight.
-/

/-!
The mean matrix of the link measure and the Ward identity with the norm.

WHAT IT BINDS. `charPlaq G R`, the Haar probability measure `probHaar G`, the Schur property
`ContUnitaryRep.IsSchurIrreducible` of the carrier, the Frobenius norm `frobNorm`, and the Ward
identity `ward_identity_integral` of the module before this one.

WHAT IT PROVES. `MM1`: the character is a class function; entries and traces of `C ρ v` are
continuous. `MM2`: a constant matrix passes under the integral of the matrix of the
representation against a weight, on either side. `MM3`: for a continuous class weight `W` the
matrix `∫ ρ v W v dv` commutes with the representation. `MM4`: for a Schur-irreducible carrier
it is `c • 1`, and the same `c` gives `∫ tr (C ρ v) W v dv = c tr C` for every matrix `C`.
`RM1`: `ρ v⁻¹ = (ρ v)ᴴ`; the trace at the inverse is the conjugate; the character is even.
`RM2`: `∫ Im tr (ρ v) exp (a charPlaq v) dv = 0`. `RM3`: for the link weight `c d` is real and
equals `∫ charPlaq w dv`. `RM4`: THE MEAN MATRIX IS A REAL MULTIPLE OF THE UNIT, with no
division: `d • ∫ ρ v w dv = (∫ charPlaq w dv) • 1`, and
`d · ∫ Re tr (C ρ v) w dv = (∫ charPlaq w dv) Re tr C` for every matrix `C`, also for the
means. `MM5`: for a skew-Hermitian `K`, `d · (−∫ Re tr (K K ρ v) w dv) = (∫ charPlaq w dv) ‖K‖²`,
and with the Ward identity `d · a E_a[(Re tr K v)²] = E_a[charPlaq] ‖K‖²`.

ITS STRENGTH. Every compact group and every Schur-irreducible continuous unitary carrier, every
real `a`, every complex matrix `C`. It is item N2 of Task B1 on the route to the first marked
statement, with the module before it, and proves no statement of the seven.

THE DOMAIN. A compact Hausdorff second countable group with its Borel sets and its Haar
probability measure.
-/

namespace Aperanton.LinkMeasureMeanMatrixRealScalarAndWardNorm4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D

/-- **`MM1` (`charPlaq_mul_comm_of_trace`).** The character is a class function, in the form
    `charPlaq (g u) = charPlaq (u g)`. -/
theorem charPlaq_mul_comm_of_trace {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g u : G) :
    charPlaq G R (g * u) = charPlaq G R (u * g) := by
  change (Matrix.trace (R.ρ (g * u))).re = (Matrix.trace (R.ρ (u * g))).re
  rw [R.ρ_mul, R.ρ_mul, Matrix.trace_mul_comm]

/-- **`MM1` (`continuous_mul_rho_entry`).** An entry of a fixed matrix times the matrix of the
    representation is continuous on the group. -/
theorem continuous_mul_rho_entry {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    Continuous (fun v : G ↦ (C * R.ρ v) i j) := by
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (R.ρ_cont k j)

/-- **`MM1` (`continuous_trace_mul_rho`).** The trace of a fixed matrix times the matrix of the
    representation is continuous on the group. -/
theorem continuous_trace_mul_rho {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (C : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun v : G ↦ Matrix.trace (C * R.ρ v)) := by
  have h : Continuous (fun v : G ↦ ∑ i, (C * R.ρ v) i i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_mul_rho_entry R C i i
  exact h

/-- **`MM2` (`sum_mul_integral_rho_eq`).** A constant matrix on the left passes under the
    integral of the matrix of the representation against a continuous weight. -/
theorem sum_mul_integral_rho_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {W : G → ℂ}
    (hW : Continuous W) (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ∑ k, C i k * ∫ v, R.ρ v k j * W v ∂probHaar G =
      ∫ v, (C * R.ρ v) i j * W v ∂probHaar G := by
  have hint : ∀ k : Fin d,
      Integrable (fun v : G ↦ C i k * (R.ρ v k j * W v)) (probHaar G) := fun k ↦
    (continuous_const.mul ((R.ρ_cont k j).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ v : G, (C * R.ρ v) i j * W v = ∑ k, C i k * (R.ρ v k j * W v) := by
    intro v
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  calc ∑ k, C i k * ∫ v, R.ρ v k j * W v ∂probHaar G
      = ∑ k, ∫ v, C i k * (R.ρ v k j * W v) ∂probHaar G :=
        Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    _ = ∫ v, ∑ k, C i k * (R.ρ v k j * W v) ∂probHaar G :=
        (integral_finsetSum _ fun k _ ↦ hint k).symm
    _ = ∫ v, (C * R.ρ v) i j * W v ∂probHaar G :=
        integral_congr_ae (Filter.Eventually.of_forall fun v ↦ (hpt v).symm)

/-- **`MM2` (`sum_integral_rho_mul_eq`).** A constant matrix on the right passes under the
    integral of the matrix of the representation against a continuous weight. -/
theorem sum_integral_rho_mul_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {W : G → ℂ}
    (hW : Continuous W) (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ∑ k, (∫ v, R.ρ v i k * W v ∂probHaar G) * C k j =
      ∫ v, (R.ρ v * C) i j * W v ∂probHaar G := by
  have hint : ∀ k : Fin d,
      Integrable (fun v : G ↦ R.ρ v i k * W v * C k j) (probHaar G) := fun k ↦
    (((R.ρ_cont i k).mul hW).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ v : G, (R.ρ v * C) i j * W v = ∑ k, R.ρ v i k * W v * C k j := by
    intro v
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_right_comm _ _ _
  calc ∑ k, (∫ v, R.ρ v i k * W v ∂probHaar G) * C k j
      = ∑ k, ∫ v, R.ρ v i k * W v * C k j ∂probHaar G :=
        Finset.sum_congr rfl fun k _ ↦ (integral_mul_const _ _).symm
    _ = ∫ v, ∑ k, R.ρ v i k * W v * C k j ∂probHaar G :=
        (integral_finsetSum _ fun k _ ↦ hint k).symm
    _ = ∫ v, (R.ρ v * C) i j * W v ∂probHaar G :=
        integral_congr_ae (Filter.Eventually.of_forall fun v ↦ (hpt v).symm)

/-- **`MM3` (`rho_mul_weightMatrix_comm`).** THE WEIGHT MATRIX COMMUTES WITH THE REPRESENTATION:
    for a continuous class weight `W`, the matrix `∫ ρ v W v dv` commutes with every `ρ g`
    (the left and the right invariance of the Haar measure). -/
theorem rho_mul_weightMatrix_comm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {W : G → ℂ}
    (hW : Continuous W) (hclass : ∀ x y : G, W (x * y) = W (y * x)) (g : G) :
    R.ρ g * Matrix.of (fun i j : Fin d ↦ ∫ v, R.ρ v i j * W v ∂probHaar G) =
      Matrix.of (fun i j : Fin d ↦ ∫ v, R.ρ v i j * W v ∂probHaar G) * R.ρ g := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have e1 : ∫ v, (R.ρ g * R.ρ v) i j * W v ∂probHaar G =
      ∫ u, R.ρ u i j * W (g⁻¹ * u) ∂probHaar G := by
    have h := integral_mul_left_eq_self (μ := probHaar G)
      (fun u : G ↦ R.ρ u i j * W (g⁻¹ * u)) g
    simp only [inv_mul_cancel_left, R.ρ_mul] at h
    exact h
  have e2 : ∫ u, R.ρ u i j * W (g⁻¹ * u) ∂probHaar G =
      ∫ u, R.ρ u i j * W (u * g⁻¹) ∂probHaar G :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦
      congrArg (fun t ↦ R.ρ u i j * t) (hclass g⁻¹ u))
  have e3 : ∫ v, (R.ρ v * R.ρ g) i j * W v ∂probHaar G =
      ∫ u, R.ρ u i j * W (u * g⁻¹) ∂probHaar G := by
    have h := integral_mul_right_eq_self (μ := probHaar G)
      (fun u : G ↦ R.ρ u i j * W (u * g⁻¹)) g
    simp only [mul_inv_cancel_right, R.ρ_mul] at h
    exact h
  exact (sum_mul_integral_rho_eq R hW (R.ρ g) i j).trans
    ((e1.trans (e2.trans e3.symm)).trans (sum_integral_rho_mul_eq R hW (R.ρ g) i j).symm)

/-- **`MM4` (`exists_weightMatrix_eq_smul_one_and_trace`).** SCHUR, ONE SCALAR FOR THE MATRIX AND
    THE TRACES: for a Schur-irreducible carrier and a continuous class weight `W` there is `c`
    with `∫ ρ v W v dv = c • 1` and `∫ tr (C ρ v) W v dv = c tr C` for every matrix `C`. -/
theorem exists_weightMatrix_eq_smul_one_and_trace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) {W : G → ℂ} (hW : Continuous W)
    (hclass : ∀ x y : G, W (x * y) = W (y * x)) :
    ∃ c : ℂ, Matrix.of (fun i j : Fin d ↦ ∫ v, R.ρ v i j * W v ∂probHaar G) = c • 1 ∧
      ∀ C : Matrix (Fin d) (Fin d) ℂ,
        ∫ v, Matrix.trace (C * R.ρ v) * W v ∂probHaar G = c * Matrix.trace C := by
  obtain ⟨c, hc⟩ := hirr _ fun g ↦ rho_mul_weightMatrix_comm R hW hclass g
  refine ⟨c, hc, fun C ↦ ?_⟩
  have hentry : ∀ i j : Fin d, ∫ v, (C * R.ρ v) i j * W v ∂probHaar G = c * C i j := by
    intro i j
    have h1 : (C * Matrix.of (fun i j : Fin d ↦ ∫ v, R.ρ v i j * W v ∂probHaar G)) i j =
        ∑ k, C i k * ∫ v, R.ρ v k j * W v ∂probHaar G := by
      simp only [Matrix.mul_apply, Matrix.of_apply]
    have h2 : (C * Matrix.of (fun i j : Fin d ↦ ∫ v, R.ρ v i j * W v ∂probHaar G)) i j =
        c * C i j := by
      rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    exact (sum_mul_integral_rho_eq R hW C i j).symm.trans (h1.symm.trans h2)
  have hint : ∀ i : Fin d, Integrable (fun v : G ↦ (C * R.ρ v) i i * W v) (probHaar G) :=
    fun i ↦ ((continuous_mul_rho_entry R C i i).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ v, Matrix.trace (C * R.ρ v) * W v ∂probHaar G
      = ∫ v, ∑ i, (C * R.ρ v) i i * W v ∂probHaar G :=
        integral_congr_ae (Filter.Eventually.of_forall fun v ↦ Finset.sum_mul _ _ _)
    _ = ∑ i, ∫ v, (C * R.ρ v) i i * W v ∂probHaar G :=
        integral_finsetSum _ fun i _ ↦ hint i
    _ = ∑ i, c * C i i := Finset.sum_congr rfl fun i _ ↦ hentry i i
    _ = c * Matrix.trace C := (Finset.mul_sum _ _ _).symm

/-- **`RM1` (`rho_inv_eq_conjTranspose_of_unitary`).** The matrix of the inverse is the
    conjugate transpose of the matrix. -/
theorem rho_inv_eq_conjTranspose_of_unitary {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (v : G) : R.ρ v⁻¹ = (R.ρ v).conjTranspose := by
  have h1 : R.ρ v⁻¹ * R.ρ v = 1 := by rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
  calc R.ρ v⁻¹ = R.ρ v⁻¹ * (R.ρ v * (R.ρ v).conjTranspose) := by
        rw [R.ρ_unitary v, Matrix.mul_one]
    _ = (R.ρ v).conjTranspose := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **`RM1` (`trace_rho_inv_eq_star`).** The trace at the inverse is the conjugate of the
    trace. -/
theorem trace_rho_inv_eq_star {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (v : G) :
    Matrix.trace (R.ρ v⁻¹) = star (Matrix.trace (R.ρ v)) := by
  rw [rho_inv_eq_conjTranspose_of_unitary, Matrix.trace_conjTranspose]

/-- **`RM1` (`charPlaq_inv_of_unitary`).** The character is even: `charPlaq v⁻¹ = charPlaq v`. -/
theorem charPlaq_inv_of_unitary {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (v : G) : charPlaq G R v⁻¹ = charPlaq G R v := by
  change (Matrix.trace (R.ρ v⁻¹)).re = (Matrix.trace (R.ρ v)).re
  rw [trace_rho_inv_eq_star]
  exact Complex.conj_re _

/-- **`RM1` (`im_trace_rho_inv`).** The imaginary part of the trace is odd. -/
theorem im_trace_rho_inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (v : G) :
    (Matrix.trace (R.ρ v⁻¹)).im = -(Matrix.trace (R.ρ v)).im := by
  rw [trace_rho_inv_eq_star]
  exact Complex.conj_im _

/-- **`RM2` (`integral_im_trace_rho_mul_weight_eq_zero`).** The imaginary part of the trace has
    integral zero against the link weight (the inversion invariance of the Haar measure). -/
theorem integral_im_trace_rho_mul_weight_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ) :
    ∫ v, (Matrix.trace (R.ρ v)).im * Real.exp (a * charPlaq G R v) ∂probHaar G = 0 := by
  have h := integral_inv_eq_self
    (fun v : G ↦ (Matrix.trace (R.ρ v)).im * Real.exp (a * charPlaq G R v)) (probHaar G)
  simp only [im_trace_rho_inv, charPlaq_inv_of_unitary, neg_mul, integral_neg] at h
  linarith

/-- **`RM3` (`exists_real_link_scalar`).** THE SCALAR OF THE LINK WEIGHT: there is `c` with
    `∫ ρ v w dv = c • 1`, with `c d` real and equal to `∫ charPlaq w dv`, and with
    `∫ Re tr (C ρ v) w dv = Re (c tr C)` for every matrix `C`; `w = exp (a charPlaq)`. -/
theorem exists_real_link_scalar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) :
    ∃ c : ℂ,
      Matrix.of (fun i j : Fin d ↦
        ∫ v, R.ρ v i j * ((Real.exp (a * charPlaq G R v) : ℝ) : ℂ) ∂probHaar G) = c • 1 ∧
      (c * (d : ℂ)).im = 0 ∧
      (c * (d : ℂ)).re = ∫ v, charPlaq G R v * Real.exp (a * charPlaq G R v) ∂probHaar G ∧
      ∀ C : Matrix (Fin d) (Fin d) ℂ,
        ∫ v, (Matrix.trace (C * R.ρ v)).re * Real.exp (a * charPlaq G R v) ∂probHaar G =
          (c * Matrix.trace C).re := by
  have cs : Continuous (fun w : G ↦ charPlaq G R w) := by
    have h := continuous_re_trace_mul_rho R (1 : Matrix (Fin d) (Fin d) ℂ)
    simp only [Matrix.one_mul] at h
    exact h
  have cW : Continuous (fun v : G ↦ ((Real.exp (a * charPlaq G R v) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul cs))
  have hclass : ∀ x y : G, ((Real.exp (a * charPlaq G R (x * y)) : ℝ) : ℂ) =
      ((Real.exp (a * charPlaq G R (y * x)) : ℝ) : ℂ) := fun x y ↦ by
    rw [charPlaq_mul_comm_of_trace R x y]
  obtain ⟨c, hM, hc⟩ := exists_weightMatrix_eq_smul_one_and_trace R hirr cW hclass
  have hint : ∀ C : Matrix (Fin d) (Fin d) ℂ, Integrable (fun v : G ↦
      Matrix.trace (C * R.ρ v) * ((Real.exp (a * charPlaq G R v) : ℝ) : ℂ)) (probHaar G) :=
    fun C ↦ ((continuous_trace_mul_rho R C).mul cW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : ∀ C : Matrix (Fin d) (Fin d) ℂ,
      ∫ v, (Matrix.trace (C * R.ρ v)).re * Real.exp (a * charPlaq G R v) ∂probHaar G =
        (c * Matrix.trace C).re := by
    intro C
    have h := Complex.reCLM.integral_comp_comm (hint C)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h
    exact h.trans (congrArg Complex.re (hc C))
  have him : ∀ C : Matrix (Fin d) (Fin d) ℂ,
      ∫ v, (Matrix.trace (C * R.ρ v)).im * Real.exp (a * charPlaq G R v) ∂probHaar G =
        (c * Matrix.trace C).im := by
    intro C
    have h := Complex.imCLM.integral_comp_comm (hint C)
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add] at h
    exact h.trans (congrArg Complex.im (hc C))
  have ht1 : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ) = (d : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  refine ⟨c, hM, ?_, ?_, hre⟩
  · have h := him 1
    simp only [Matrix.one_mul] at h
    rw [ht1] at h
    exact h.symm.trans (integral_im_trace_rho_mul_weight_eq_zero R a)
  · have h := hre 1
    simp only [Matrix.one_mul] at h
    rw [ht1] at h
    exact h.symm

/-- **`RM4` (`card_mul_integral_re_trace_mul_rho_eq`).** THE MEAN MATRIX IS A REAL MULTIPLE OF
    THE UNIT, read on real traces: `d · ∫ Re tr (C ρ v) w dv = (∫ charPlaq w dv) Re tr C` for
    every complex matrix `C`, with `w = exp (a charPlaq)`. -/
theorem card_mul_integral_re_trace_mul_rho_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) (C : Matrix (Fin d) (Fin d) ℂ) :
    (d : ℝ) * ∫ v, (Matrix.trace (C * R.ρ v)).re * Real.exp (a * charPlaq G R v)
        ∂probHaar G =
      (∫ v, charPlaq G R v * Real.exp (a * charPlaq G R v) ∂probHaar G) *
        (Matrix.trace C).re := by
  obtain ⟨c, _, him, hre, hC⟩ := exists_real_link_scalar R hirr a
  have key : ∀ t : ℂ, (d : ℝ) * (c * t).re =
      (c * (d : ℂ)).re * t.re - (c * (d : ℂ)).im * t.im := by
    intro t
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
    ring
  rw [hC C, key, him, hre, zero_mul, sub_zero]

/-- **`RM4` (`card_smul_weightMatrix_eq`).** THE MEAN MATRIX IS A REAL MULTIPLE OF THE UNIT, as
    a matrix: `d • ∫ ρ v w dv = (∫ charPlaq w dv) • 1`, with `w = exp (a charPlaq)`. -/
theorem card_smul_weightMatrix_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) :
    (d : ℂ) • Matrix.of (fun i j : Fin d ↦
        ∫ v, R.ρ v i j * ((Real.exp (a * charPlaq G R v) : ℝ) : ℂ) ∂probHaar G) =
      ((∫ v, charPlaq G R v * Real.exp (a * charPlaq G R v) ∂probHaar G : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c, hM, him, hre, _⟩ := exists_real_link_scalar R hirr a
  have hX : (d : ℂ) * c =
      ((∫ v, charPlaq G R v * Real.exp (a * charPlaq G R v) ∂probHaar G : ℝ) : ℂ) := by
    rw [mul_comm (d : ℂ) c]
    exact Complex.ext (hre.trans (Complex.ofReal_re _).symm)
      (him.trans (Complex.ofReal_im _).symm)
  rw [hM, smul_smul, hX]

/-- **`RM4` (`card_mul_linkTiltMean_re_trace_eq`).** The same for the means under the link
    measure: `d · E_a[Re tr (C ρ v)] = E_a[charPlaq] Re tr C`, that is
    `E_a[Re tr (C v)] = c_a Re tr C` with `c_a = E_a[charPlaq] / d`. -/
theorem card_mul_linkTiltMean_re_trace_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) (C : Matrix (Fin d) (Fin d) ℂ) :
    (d : ℝ) * linkTiltMean R a (fun v ↦ (Matrix.trace (C * R.ρ v)).re) =
      linkTiltMean R a (fun v ↦ charPlaq G R v) * (Matrix.trace C).re := by
  have h := card_mul_integral_re_trace_mul_rho_eq R hirr a C
  simp only [linkTiltMean]
  rw [← mul_div_assoc, h, div_mul_eq_mul_div]

/-- **`MM5` (`card_mul_neg_integral_re_trace_sq_eq`).** THE SECOND FORM OF THE WARD IDENTITY'S
    RIGHT SIDE: for a skew-Hermitian `K` and a Schur-irreducible carrier of dimension `d`,
    `d · (−∫ Re tr (K K ρ v) exp (a charPlaq v) dv) = (∫ charPlaq exp (a charPlaq) dv) ‖K‖²`. -/
theorem card_mul_neg_integral_re_trace_sq_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : K.conjTranspose = -K) :
    (d : ℝ) * -∫ v, (Matrix.trace (K * K * R.ρ v)).re * Real.exp (a * charPlaq G R v)
        ∂probHaar G =
      (∫ v, charPlaq G R v * Real.exp (a * charPlaq G R v) ∂probHaar G) * frobNorm K ^ 2 := by
  have htr : (Matrix.trace (K * K)).re = -frobNorm K ^ 2 := by
    have hKK : K * K = -(K.conjTranspose * K) := by rw [hK, Matrix.neg_mul, neg_neg]
    rw [hKK, Matrix.trace_neg, trace_conjTranspose_mul_self_eq,
      frobInner_self_eq_frobNorm_sq, Complex.neg_re, Complex.ofReal_re]
  have h := card_mul_integral_re_trace_mul_rho_eq R hirr a (K * K)
  rw [htr] at h
  linear_combination (-1 : ℝ) * h

/-- **`MM5` (`card_mul_ward_second_moment_eq`).** THE WARD IDENTITY WITH THE NORM OF THE
    GENERATOR: `d · a ∫ (Re tr K ρ v)² exp (a charPlaq v) dv = (∫ charPlaq exp (a charPlaq) dv)
    ‖K‖²` for a skew-Hermitian generator `K` of a one-parameter subgroup. -/
theorem card_mul_ward_second_moment_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : K.conjTranspose = -K) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • K)) :
    (d : ℝ) * (a * ∫ v, (Matrix.trace (K * R.ρ v)).re ^ 2 * Real.exp (a * charPlaq G R v)
        ∂probHaar G) =
      (∫ v, charPlaq G R v * Real.exp (a * charPlaq G R v) ∂probHaar G) * frobNorm K ^ 2 :=
  (congrArg (fun t ↦ (d : ℝ) * t) (ward_identity_integral R a K φ hφ)).trans
    (card_mul_neg_integral_re_trace_sq_eq R hirr a K hK)

/-- **`MM5` (`card_mul_ward_linkTiltMean_eq`).** THE WARD IDENTITY FOR THE MEANS, WITH THE NORM:
    `d · a E_a[(Re tr K ρ v)²] = E_a[charPlaq] ‖K‖²` under the link measure, that is
    `a E_a[(Re tr K v)²] = c_a ‖K‖²` with `c_a = E_a[charPlaq] / d`. -/
theorem card_mul_ward_linkTiltMean_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (a : ℝ) (K : Matrix (Fin d) (Fin d) ℂ)
    (hK : K.conjTranspose = -K) (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • K)) :
    (d : ℝ) * (a * linkTiltMean R a (fun v ↦ (Matrix.trace (K * R.ρ v)).re ^ 2)) =
      linkTiltMean R a (fun v ↦ charPlaq G R v) * frobNorm K ^ 2 := by
  have h := card_mul_ward_second_moment_eq R hirr a K hK φ hφ
  simp only [linkTiltMean]
  rw [← mul_div_assoc, ← mul_div_assoc, h, div_mul_eq_mul_div]

end Aperanton.LinkMeasureMeanMatrixRealScalarAndWardNorm4D
