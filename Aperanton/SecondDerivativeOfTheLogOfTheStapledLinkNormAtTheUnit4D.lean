/-
  Aperanton.SecondDerivativeOfTheLogOfTheStapledLinkNormAtTheUnit4D
  At the unit fine field, along a one-parameter right move, the second derivative at 0 of the
  logarithm of the lattice's own stapledLinkNorm of a coarse link equals minus the sharpness times
  the mean character over the dimension times the spread of the adjoint velocities of the 192
  stapled paths: d a (log N)''(0) = -E_a[charPlaq] (a/192) (a sum |pathVel^H|^2 - (a/192) |sum
  pathVel^H|^2); a step of part (d1) of the rung tool on the route to S1 that proves no statement
  of the seven; two hypotheses on the sum of the path velocities stay.
-/
import Aperanton.LinkNormalisationSecondDerivativeFromWordJets4D

set_option linter.style.header false

/-
  Aperanton.SecondDerivativeOfTheLogOfTheStapledLinkNormAtTheUnit4D
  The second derivative, along a one-parameter right move of the unit fine field, of the
  logarithm of the normalisation of the stapled link kernel: minus the sharpness times the
  mean character over the dimension times the spread of the velocities of the 192 stapled
  paths. FROM roots 1211 and 1215 and the modules before it; no hypothesis on Wilson's weight.
-/

/-!
The second derivative of the logarithm of the stapled link normalisation at the unit fine field.

WHAT IT BINDS. `stapledLinkNorm`, `stapledLinkAct`, `stapledPathHolonomy`, `faceOffsets4D`,
`configRightMul`, the velocity `pathVel` of a stapled path (root 1215), the jets of the words
(root 1211), `charPlaq`, `probHaar`, `linkTiltMean`, `frobNorm`.

WHAT IT PROVES. `SL1`: a sum over the pairs of an element of a finite set and an element of a
finite type is the double sum; the stapled paths of a coarse link are 192. `SL2`: at the unit
fine field the inverse of a stapled path under the right move has an entrywise derivative
curve, a second derivative at `0`, and at `0` the velocity `(pathVel)ᴴ`. `SL3`: THE SECOND
DERIVATIVE OF THE LOGARITHM OF THE NORMALISATION OF A LINK AT THE UNIT FINE FIELD:
`d a (log stapledLinkNorm)'' (0)
  = −E_a[charPlaq] (a / 192) (a Σ ‖(pathVel)ᴴ‖² − (a / 192) ‖Σ (pathVel)ᴴ‖²)`,
the sums over the 192 paths, the mean under the link measure `exp (a charPlaq v) dv / Z`: with
`c_a = E_a[charPlaq] / d` this is `−a c_a` times the variance of the path velocities.

ITS STRENGTH. Every compact group, every Schur-irreducible continuous unitary carrier of
dimension `d ≠ 0`, every sharpness `a`, every field of generators `Y`, every coarse link. Two
hypotheses on the generators stay: the sum of the adjoint path velocities is skew-Hermitian and
generates a one-parameter subgroup of the group in the carrier. It is a step of part (d1) of
the rung tool on the route to the first marked statement and proves no statement of the seven.

THE DOMAIN. A compact Hausdorff second countable group with its Borel sets and its Haar
probability measure; the unit fine field; the right move by a one-parameter field of turns.
-/

namespace Aperanton.SecondDerivativeOfTheLogOfTheStapledLinkNormAtTheUnit4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D
open Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
open Aperanton.WardIdentityOfTheLinkMeasureAlongAOneParameterSubgroup4D
open Aperanton.LinkNormalisationSecondDerivativeFromWordJets4D

/-- **`SL1` (`sum_subtype_prod_eq`).** A sum over the pairs of an element of a finite set and an
    element of a finite type is the double sum. -/
theorem sum_subtype_prod_eq {α β M : Type*} [Fintype β] [AddCommMonoid M] (s : Finset α)
    (F : α → β → M) : ∑ π : ↥s × β, F π.1.1 π.2 = ∑ a ∈ s, ∑ b, F a b := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort s fun a ↦ ∑ b, F a b

/-- **`SL1` (`card_stapledPaths`).** The stapled paths of a coarse link are 192: eight face
    offsets and twenty-four orders. -/
theorem card_stapledPaths (μ : Fin 4) :
    Fintype.card (↥(faceOffsets4D μ) × Equiv.Perm (Fin 4)) = 192 := by
  have h : Fintype.card (↥(faceOffsets4D μ) × Equiv.Perm (Fin 4)) = 8 * Nat.factorial 4 := by
    rw [Fintype.card_prod, Fintype.card_coe, card_faceOffsets4D, Fintype.card_perm,
      Fintype.card_fin]
  exact h.trans (by decide)

/-- **`SL2` (`exists_word_jets_unit`).** At the unit fine field the inverse of a stapled path
    under the right move has an entrywise derivative curve `m₁`, a second derivative `m₂` at
    `0`, and `m₁ 0` is the adjoint of the velocity of the path. -/
theorem exists_word_jets_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    ∃ (m₁ : ℝ → Matrix (Fin d) (Fin d) ℂ) (m₂ : Matrix (Fin d) (Fin d) ℂ),
      (∀ ε i j, HasDerivAt (fun e : ℝ ↦ R.ρ
        ((stapledPathHolonomy (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ η σ)⁻¹) i j)
        (m₁ ε i j) ε) ∧
      (∀ i j, HasDerivAt (fun e : ℝ ↦ m₁ e i j) (m₂ i j) 0) ∧
      m₁ 0 = (pathVel Y ℓ η σ).conjTranspose := by
  obtain ⟨M₁, M₂, h1, h2, _⟩ := (pJet_stapledPathHolonomy R S Y hS ℓ η σ).inv
  refine ⟨M₁ (fun _ ↦ (1 : G)), M₂ (fun _ ↦ (1 : G)) 0,
    fun ε i j ↦ h1 (fun _ ↦ (1 : G)) ε i j, fun i j ↦ h2 (fun _ ↦ (1 : G)) 0 i j, ?_⟩
  ext i j
  exact (h1 (fun _ ↦ (1 : G)) 0 i j).unique
    ((hasVel_stapledPathHolonomy_unit R S Y hS ℓ η σ).inv.2 i j)

/-- **`SL3` (`card_mul_deriv_deriv_log_stapledLinkNorm_unit`).** THE SECOND DERIVATIVE OF THE
    LOGARITHM OF THE NORMALISATION OF A LINK AT THE UNIT FINE FIELD, along the right move by a
    one-parameter field of turns with the generators `Y`:
    `d a (log stapledLinkNorm)'' (0)
      = −E_a[charPlaq] (a / 192) (a Σ ‖(pathVel)ᴴ‖² − (a / 192) ‖Σ (pathVel)ᴴ‖²)`. -/
theorem card_mul_deriv_deriv_log_stapledLinkNorm_unit {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (hirr : R.IsSchurIrreducible) (hd : d ≠ 0)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (a : ℝ) (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (hY : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (pathVel Y ℓ η σ).conjTranspose).conjTranspose =
      -∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), (pathVel Y ℓ η σ).conjTranspose)
    (φ : ℝ → G)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • ∑ η ∈ faceOffsets4D ℓ.2,
      ∑ σ : Equiv.Perm (Fin 4), (pathVel Y ℓ η σ).conjTranspose)) :
    (d : ℝ) * (a * deriv (deriv fun e : ℝ ↦ Real.log (stapledLinkNorm G (charPlaq G R) a
        (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ)) 0) =
      -(linkTiltMean R a (fun v ↦ charPlaq G R v) * (a / 192) *
        (a * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm ((pathVel Y ℓ η σ).conjTranspose) ^ 2 -
          a / 192 * frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            (pathVel Y ℓ η σ).conjTranspose) ^ 2)) := by
  choose m₁ m₂ hx1 hx2 hv using fun π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4) ↦
    exists_word_jets_unit R S Y hS ℓ π.1.1 π.2
  have hx0 : ∀ π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4), R.ρ
      ((stapledPathHolonomy (configRightMul (S 0) (fun _ ↦ (1 : G))) ℓ π.1.1 π.2)⁻¹) = 1 :=
    fun π ↦ (hasVel_stapledPathHolonomy_unit R S Y hS ℓ π.1.1 π.2).inv.1
  have hsumM : ∑ π, m₁ π 0 = ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      (pathVel Y ℓ η σ).conjTranspose :=
    (Finset.sum_congr rfl fun π _ ↦ hv π).trans
      (sum_subtype_prod_eq (faceOffsets4D ℓ.2) fun η σ ↦ (pathVel Y ℓ η σ).conjTranspose)
  have hsumN : ∑ π, frobNorm (m₁ π 0) ^ 2 = ∑ η ∈ faceOffsets4D ℓ.2,
      ∑ σ : Equiv.Perm (Fin 4), frobNorm ((pathVel Y ℓ η σ).conjTranspose) ^ 2 :=
    (Finset.sum_congr rfl fun π _ ↦ congrArg (fun M ↦ frobNorm M ^ 2) (hv π)).trans
      (sum_subtype_prod_eq (faceOffsets4D ℓ.2) fun η σ ↦
        frobNorm ((pathVel Y ℓ η σ).conjTranspose) ^ 2)
  have hY' : (∑ π, m₁ π 0).conjTranspose = -∑ π, m₁ π 0 := by
    rw [hsumM]
    exact hY
  have hφ' : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • ∑ π, m₁ π 0) := by
    rw [hsumM]
    exact hφ
  have hact : ∀ (v : G) (e : ℝ),
      stapledLinkAct (charPlaq G R) a (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ v =
        a / 192 * ∑ π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4), charPlaq G R
          ((stapledPathHolonomy (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ π.1.1 π.2)⁻¹ * v) := by
    intro v e
    simp only [stapledLinkAct_def]
    exact (congrArg (fun t ↦ a / 192 * t) (sum_subtype_prod_eq (faceOffsets4D ℓ.2)
      fun η σ ↦ charPlaq G R
        ((stapledPathHolonomy (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ η σ)⁻¹ * v))).symm
  obtain ⟨f₁, f₂, D1, D2, _, C1, C2, B0, B1, B2⟩ := pScalarJet_stapledLinkAct_free R a S Y hS ℓ
  have d1 : ∀ (v : G) (ε : ℝ), HasDerivAt
      (fun e : ℝ ↦ a / 192 * ∑ π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4), charPlaq G R
        ((stapledPathHolonomy (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ π.1.1 π.2)⁻¹ * v))
      (f₁ ((fun _ ↦ (1 : G)), v) ε) ε := by
    intro v ε
    have h : HasDerivAt (fun e : ℝ ↦ stapledLinkAct (charPlaq G R) a
        (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ v) (f₁ ((fun _ ↦ (1 : G)), v) ε) ε :=
      D1 ((fun _ ↦ (1 : G)), v) ε
    rw [funext fun e ↦ hact v e] at h
    exact h
  have cs : Continuous (fun w : G ↦ charPlaq G R w) := by
    have h := continuous_re_trace_mul_rho R (1 : Matrix (Fin d) (Fin d) ℂ)
    simp only [Matrix.one_mul] at h
    exact h
  have ch : ∀ ε : ℝ, Continuous (fun v : G ↦ a / 192 *
      ∑ π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4), charPlaq G R
        ((stapledPathHolonomy (configRightMul (S ε) (fun _ ↦ (1 : G))) ℓ π.1.1 π.2)⁻¹ * v)) :=
    fun ε ↦ continuous_const.mul (continuous_finsetSum _ fun π _ ↦
      cs.comp (continuous_const.mul continuous_id))
  have ch1 : ∀ ε : ℝ, Continuous (fun v : G ↦ f₁ ((fun _ ↦ (1 : G)), v) ε) := fun ε ↦
    C1.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have ch2 : ∀ ε : ℝ, Continuous (fun v : G ↦ f₂ ((fun _ ↦ (1 : G)), v) ε) := fun ε ↦
    C2.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have key := card_mul_deriv_deriv_log_linkNorm_of_word_jets R hirr hd (a / 192)
    (fun (π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4)) (e : ℝ) ↦
      (stapledPathHolonomy (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ π.1.1 π.2)⁻¹)
    m₁ m₂ hx0 hx1 hx2 hY' φ hφ'
    (h₁ := fun v ε ↦ f₁ ((fun _ ↦ (1 : G)), v) ε)
    (h₂ := fun v ε ↦ f₂ ((fun _ ↦ (1 : G)), v) ε) d1
    (fun v ε ↦ D2 ((fun _ ↦ (1 : G)), v) ε) ch ch1 ch2
    (fun v ε ↦ le_of_eq_of_le (congrArg abs (hact v ε).symm) (B0 ((fun _ ↦ (1 : G)), v) ε))
    (fun v ε ↦ B1 ((fun _ ↦ (1 : G)), v) ε) (fun v ε ↦ B2 ((fun _ ↦ (1 : G)), v) ε)
  have hn : a / 192 * (Fintype.card (↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4)) : ℝ) = a := by
    rw [card_stapledPaths ℓ.2]
    push_cast
    ring
  have hN : (fun e : ℝ ↦ Real.log (stapledLinkNorm G (charPlaq G R) a
      (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ)) =
      fun e ↦ Real.log (∫ v, Real.exp (a / 192 *
        ∑ π : ↥(faceOffsets4D ℓ.2) × Equiv.Perm (Fin 4), charPlaq G R
          ((stapledPathHolonomy (configRightMul (S e) (fun _ ↦ (1 : G))) ℓ π.1.1 π.2)⁻¹ * v))
        ∂probHaar G) := by
    funext e
    unfold stapledLinkNorm
    exact congrArg Real.log (integral_congr_ae
      (Filter.Eventually.of_forall fun v ↦ congrArg Real.exp (hact v e)))
  rw [hn, hsumN, hsumM] at key
  rw [hN]
  exact key

end Aperanton.SecondDerivativeOfTheLogOfTheStapledLinkNormAtTheUnit4D
