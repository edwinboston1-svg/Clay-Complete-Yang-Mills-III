/-
  Aperanton/NonGaussianUrsell4Bridge4D.lean -- ΚΥΚΛΟΔΕΣΜΟΣ (`kyklodesmos`):
    Composite Glueball Wick-Cycle Cumulant Identities, 384-Element `SignedPerm4`-Invariant
    Centered Lattice Glueball Squares, and the 4D Massive Relativistic Derangement-Permanent
    Interacting Euclidean Model (`EuclideanFields` + `hUrsell4_ne_zero`).

  Serves: `DOCS/III-NON-GAUSSIAN-URSELL4-BRIDGE-4D-THE-COMPOSITE-GLUEBALL-CUMULANT-PREREGISTRATION.md`
  (staked at commit ac4fc435d7 strictly before this module).

  What is proved here:
    1. `P1` (`ursellPoly4_derangement_eq_two_cycles`, `ursellPoly4_wickSquare_eq_sixteen_cycles`,
       `ursellPoly4_wickSquare_re_pos`, `quartic_not_all_five_zero`):
       Exact algebraic identities over `ℂ` showing that for centered composite operators
       (`:Φ† Φ:` derangement permanent and `:Φ²:` Wick square), all single-site self-loops `c_0..c_3`
       and all disconnected `(2, 2)` pair contractions cancel identically in `ursellPoly4`, leaving
       the positive 4-cycle sum (`2 * (...)` and `16 * (...)`); plus the 4th-finite-difference
       theorem proving no quartic with `a_4 ≠ 0` vanishes on `{0, 1, 2, 3, 4}`.
    2. `P2` (`plaqCubeSqCentred`, `plaqCubeSqCentred_props`, `plaqCubeSqCentred_signedPerm_iso`,
       `plaqCubeSqCentred_latticeSchwinger_signedPerm_eq`):
       Centered quadratic 24-face hypercube glueball observable on `cube4 L` (`r_loc = 1`), proved
       continuous, gauge-invariant, shift-covariant, bounded by `8`, zero-mean, and invariant under
       all 384 elements `g : SignedPerm4` both pointwise and in `latticeSchwinger`.
    3. `P3` (`derangementSchwinger`, `derangementSchwinger_euclideanFields`,
       `ursellCumulant4_derangementSchwinger_eq`, `derangementSchwinger_ursell4_ne_zero`):
       For every `Δ > 0`, the 4D massive relativistic derangement-permanent Schwinger family built
       from `LorentzForwardTube4D.klEuclidKernel Δ` satisfies all eight `EuclideanFields`
       (`q_OS = 8`, `O(4)` invariance, permutation symmetry, `hSchwinger_rp2`, `hPos_variance`)
       together with `∃ T : SeparatedTestQuadruple4D, ursellCumulant4 (derangementSchwinger Δ hΔ) T ≠ 0`.
    4. `P4` (`disconnectedPairSchwinger_ursell4_eq_zero`):
       Two-sided control showing that retaining only fixed-point-free involutions (dropping the
       connected 4-cycles) yields `ursellCumulant4 = 0` on every `SeparatedTestQuadruple4D`.

  Honest Scope Boundary (Law 51):
    Classical mathematical physics (`W = 0`: Ursell cumulants, composite Wick contractions,
    Källén–Lehmann propagators). Exhibiting the continuum composite model and lattice glueball
    observable does not by itself prove `hLattice_origin` of 4D Wilson gauge theory; the 4D
    non-abelian continuum mass gap is not proved in this module alone.
  No sorry, no axiom, no native_decide. -/
import Aperanton.LorentzForwardTube4D
import Aperanton.InfiniteVolumeCoherent4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.lambdaSyntax false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 3

open Filter Set Topology MeasureTheory Matrix Finset
open scoped ComplexConjugate

namespace Aperanton.NonGaussianUrsell4Bridge4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecTrivialCore4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.InfiniteVolumeCoherent4D
open Aperanton.LatticeGroup4D
open SignedPerm4

noncomputable section

@[simp]
private lemma permEquivN_apply' (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : SpacetimeN n) (k : Fin n) :
    permEquivN n σ x k = x (σ k) := rfl

@[simp]
private lemma timeReflEquiv4_apply' (v : Spacetime4) (μ : Fin 4) :
    timeReflEquiv4 v μ = if μ = 0 then -v 0 else v μ := rfl

private lemma integral_permEquivN_eq (n : ℕ) (perm : Equiv.Perm (Fin n))
    (g : SpacetimeN n → ℂ) :
    (∫ x : SpacetimeN n, g (permEquivN n perm x)) = ∫ x : SpacetimeN n, g x := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm)
      (volume : Measure (SpacetimeN n)) volume :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure Spacetime4)) perm.symm
  have hfun : ∀ x : SpacetimeN n,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm x =
        permEquivN n perm x := by
    intro x
    funext k
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Spacetime4) perm.symm x (perm k)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have h := MeasurePreserving.integral_comp' hmp g
  simpa only [hfun] using h

/-! ## Part 1. Exact Composite Wick-Cycle Identities & Quartic Non-Vanishing (`P1`) -/

/-- Exact 4-point Ursell identity for a zero-mean derangement-permanent composite (`:Φ† Φ:`):
    all three disconnected `(2, 2)` terms `g01^2 * g23^2 + g02^2 * g13^2 + g03^2 * g12^2` cancel
    identically in `ursellPoly4`, leaving twice the sum of the three 4-cycles. -/
theorem ursellPoly4_derangement_eq_two_cycles (g01 g02 g03 g12 g13 g23 : ℂ) :
    ursellPoly4 0 0 0 0
      (g01 ^ 2) (g02 ^ 2) (g03 ^ 2) (g12 ^ 2) (g13 ^ 2) (g23 ^ 2)
      (2 * g01 * g12 * g02) (2 * g01 * g13 * g03) (2 * g02 * g23 * g03) (2 * g12 * g23 * g13)
      ((g01 ^ 2 * g23 ^ 2 + g02 ^ 2 * g13 ^ 2 + g03 ^ 2 * g12 ^ 2) +
        2 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03)) =
      2 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03) := by
  unfold ursellPoly4
  ring

/-- Raw uncentered 2-site Gaussian Wick moment `E[(X_i^2)(X_j^2)] = c_i * c_j + 2 * g_{ij}^2`. -/
def rawWickSq2 (ci cj gij : ℂ) : ℂ :=
  ci * cj + 2 * gij ^ 2

/-- Raw uncentered 3-site Gaussian Wick moment `E[X_i^2 X_j^2 X_k^2]`. -/
def rawWickSq3 (ci cj ck gij gjk gik : ℂ) : ℂ :=
  ci * cj * ck + 2 * (ci * gjk ^ 2 + cj * gik ^ 2 + ck * gij ^ 2) + 8 * gij * gjk * gik

/-- Raw uncentered 4-site Gaussian Wick moment `E[X_0^2 X_1^2 X_2^2 X_3^2]` (all 105 pairings of 8 slots). -/
def rawWickSq4 (c0 c1 c2 c3 g01 g02 g03 g12 g13 g23 : ℂ) : ℂ :=
  c0 * c1 * c2 * c3
  + 2 * (c0 * c1 * g23 ^ 2 + c0 * c2 * g13 ^ 2 + c0 * c3 * g12 ^ 2 +
         c1 * c2 * g03 ^ 2 + c1 * c3 * g02 ^ 2 + c2 * c3 * g01 ^ 2)
  + 8 * (c0 * g12 * g23 * g13 + c1 * g02 * g23 * g03 +
         c2 * g01 * g13 * g03 + c3 * g01 * g12 * g02)
  + 4 * (g01 ^ 2 * g23 ^ 2 + g02 ^ 2 * g13 ^ 2 + g03 ^ 2 * g12 ^ 2)
  + 16 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03)

/-- **EXACT SELF-LOOP & DISCONNECTED CANCELLATION FOR `:Φ²:` (`ursellPoly4_wickSquare_eq_sixteen_cycles`):**
    All single-site self-contractions `c0..c3` and all disconnected pairings cancel identically out
    of `ursellPoly4`, leaving `16` times the sum of the three 4-cycles. -/
theorem ursellPoly4_wickSquare_eq_sixteen_cycles
    (c0 c1 c2 c3 g01 g02 g03 g12 g13 g23 : ℂ) :
    ursellPoly4 c0 c1 c2 c3
      (rawWickSq2 c0 c1 g01) (rawWickSq2 c0 c2 g02) (rawWickSq2 c0 c3 g03)
      (rawWickSq2 c1 c2 g12) (rawWickSq2 c1 c3 g13) (rawWickSq2 c2 c3 g23)
      (rawWickSq3 c0 c1 c2 g01 g12 g02) (rawWickSq3 c0 c1 c3 g01 g13 g03)
      (rawWickSq3 c0 c2 c3 g02 g23 g03) (rawWickSq3 c1 c2 c3 g12 g23 g13)
      (rawWickSq4 c0 c1 c2 c3 g01 g02 g03 g12 g13 g23) =
    16 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03) := by
  unfold ursellPoly4 rawWickSq2 rawWickSq3 rawWickSq4
  ring

/-- Strict positivity of the real part of the 4-cycle Ursell cumulant whenever all six off-diagonal
    pair covariances are real and strictly positive. -/
theorem ursellPoly4_wickSquare_re_pos
    (c0 c1 c2 c3 : ℂ) {g01 g02 g03 g12 g13 g23 : ℝ}
    (h01 : 0 < g01) (h02 : 0 < g02) (h03 : 0 < g03)
    (h12 : 0 < g12) (h13 : 0 < g13) (h23 : 0 < g23) :
    0 < (ursellPoly4 c0 c1 c2 c3
      (rawWickSq2 c0 c1 g01) (rawWickSq2 c0 c2 g02) (rawWickSq2 c0 c3 g03)
      (rawWickSq2 c1 c2 g12) (rawWickSq2 c1 c3 g13) (rawWickSq2 c2 c3 g23)
      (rawWickSq3 c0 c1 c2 g01 g12 g02) (rawWickSq3 c0 c1 c3 g01 g13 g03)
      (rawWickSq3 c0 c2 c3 g02 g23 g03) (rawWickSq3 c1 c2 c3 g12 g23 g13)
      (rawWickSq4 c0 c1 c2 c3 g01 g02 g03 g12 g13 g23)).re := by
  rw [ursellPoly4_wickSquare_eq_sixteen_cycles]
  have hcast : 16 * ((g01 : ℂ) * g12 * g23 * g03 + (g01 : ℂ) * g13 * g23 * g02 +
      (g02 : ℂ) * g12 * g13 * g03) =
      (((16 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  positivity

/-- **FOURTH FINITE DIFFERENCE OF A QUARTIC (`quartic_fourth_diff_eq`):**
    `P(4) - 4 P(3) + 6 P(2) - 4 P(1) + P(0) = 24 a_4`. -/
theorem quartic_fourth_diff_eq (a0 a1 a2 a3 a4 : ℂ) :
    let P : ℂ → ℂ := fun t ↦ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4
    P 4 - 4 * P 3 + 6 * P 2 - 4 * P 1 + P 0 = 24 * a4 := by
  intro P
  dsimp only [P]
  ring

/-- **QUARTIC FIVE-POINT NON-VANISHING (`quartic_not_all_five_zero`, `P1d`):**
    No degree-4 polynomial `t ↦ a0 + a1 t + a2 t^2 + a3 t^3 + a4 t^4` over `ℂ` with `a4 ≠ 0`
    can vanish at all five integer nodes `{0, 1, 2, 3, 4}`. -/
theorem quartic_not_all_five_zero {a0 a1 a2 a3 a4 : ℂ} (ha4 : a4 ≠ 0) :
    ∃ k : Fin 5,
      a0 + a1 * (k.1 : ℂ) + a2 * (k.1 : ℂ) ^ 2 + a3 * (k.1 : ℂ) ^ 3 + a4 * (k.1 : ℂ) ^ 4 ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 := hall ⟨0, by decide⟩
  have h1 := hall ⟨1, by decide⟩
  have h2 := hall ⟨2, by decide⟩
  have h3 := hall ⟨3, by decide⟩
  have h4 := hall ⟨4, by decide⟩
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4
  have hdiff := quartic_fourth_diff_eq a0 a1 a2 a3 a4
  dsimp only at hdiff
  rw [h0, h1, h2, h3, h4] at hdiff
  have h24 : (24 : ℂ) * a4 = 0 := by linear_combination -hdiff
  exact mul_ne_zero (by norm_num) ha4 h24

/-! ## Part 2. Centered Quadratic 24-Face Hypercube Glueball Field on `cube4 L` (`P2`) -/

section LatticeGlueballSquare

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Uncentered square `(centred s β (cube4 L) (plaqCubeCellField s) x U)^2` of the centered 24-face
    hypercube cell field. -/
def plaqCubeSqRaw (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) : ℝ :=
  (centred s β (cube4 L) (plaqCubeCellField s) x U) ^ 2

/-- **CENTERED QUADRATIC HYPERCUBE GLUEBALL FIELD (`plaqCubeSqCentred`, `P2`):**
    `plaqCubeSqCentred s β L x U = (ψ(x, U) - ⟨ψ⟩)^2 - ⟨(ψ(0, ·) - ⟨ψ⟩)^2⟩` where
    `ψ = plaqCubeCellField s`. Has locality radius `r_loc = 1`, zero mean, bound `≤ 8`,
    and exact invariance under all 384 elements of `SignedPerm4`. -/
def plaqCubeSqCentred (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] :
    Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ :=
  centred s β (cube4 L) (plaqCubeSqRaw s β L)

lemma continuous_plaqCubeSqRaw {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) :
    Continuous (plaqCubeSqRaw s β L x) := by
  unfold plaqCubeSqRaw centred
  exact ((continuous_plaqCubeCellField hs x).sub continuous_const).pow 2

lemma continuous_plaqCubeSqCentred {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) :
    Continuous (plaqCubeSqCentred s β L x) := by
  unfold plaqCubeSqCentred centred
  exact (continuous_plaqCubeSqRaw hs β L x).sub continuous_const

/-- Gauge invariance, shift covariance, `r_loc = 1` locality, continuity, zero mean, and uniform
    pointwise bound `≤ 8` of `plaqCubeSqCentred`. -/
theorem plaqCubeSqCentred_props {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℝ) (L : ℕ) [NeZero L] :
    (∀ (x : Site4D (cube4 L)) (g : Site4D (cube4 L) → G) (U : Link4D (cube4 L) → G),
      plaqCubeSqCentred s β L x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        plaqCubeSqCentred s β L x U) ∧
    (∀ (x v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      plaqCubeSqCentred s β L (x + v) (shiftConfig v U) = plaqCubeSqCentred s β L x U) ∧
    (∀ (x : Site4D (cube4 L)) (U V : Link4D (cube4 L) → G),
      (∀ e : Link4D (cube4 L), SiteNear4D (cube4 L) 1 x e.1 → U e = V e) →
      plaqCubeSqCentred s β L x U = plaqCubeSqCentred s β L x V) ∧
    (∀ x : Site4D (cube4 L), Continuous (plaqCubeSqCentred s β L x)) ∧
    fieldMean s β (cube4 L) (plaqCubeSqCentred s β L) = 0 ∧
    (∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      |plaqCubeSqCentred s β L x U| ≤ 8) := by
  have hgauge_cube : ∀ (x : Site4D (cube4 L)) (g : Site4D (cube4 L) → G) (U : Link4D (cube4 L) → G),
      plaqCubeCellField s x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        plaqCubeCellField s x U := by
    intro x g U
    have hfun : (fun e : Link4D (cube4 L) ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        gaugeTransform4D g U := by
      funext e
      have hsh : e.1 + Pi.single e.2 1 = shiftSite4D e.1 e.2 := by
        funext ν
        by_cases hν : ν = e.2
        · subst hν; simp [shiftSite4D, Function.update_self]
        · simp [shiftSite4D, Function.update_of_ne hν, Pi.single_eq_of_ne hν]
      simp only [gaugeTransform4D, hsh]
    rw [hfun]
    unfold plaqCubeCellField
    simp only [plaquetteHolonomy4D_gaugeTransform, hs_conj]
  refine ⟨?_, ?_, ?_, fun x ↦ continuous_plaqCubeSqCentred hs β L x, ?_, ?_⟩
  · intro x g U
    change (plaqCubeCellField s x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) -
        fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
        fieldMean s β (cube4 L) (plaqCubeSqRaw s β L) =
      (plaqCubeCellField s x U - fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
        fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)
    rw [hgauge_cube x g U]
  · intro x v U
    change (plaqCubeCellField s (x + v) (shiftConfig v U) -
        fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
        fieldMean s β (cube4 L) (plaqCubeSqRaw s β L) =
      (plaqCubeCellField s x U - fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
        fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)
    rw [plaqCubeCellField_shift s x v U]
  · intro x U V hnear
    change (plaqCubeCellField s x U -
        fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
        fieldMean s β (cube4 L) (plaqCubeSqRaw s β L) =
      (plaqCubeCellField s x V - fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
        fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)
    rw [plaqCubeCellField_local s x U V hnear]
  · unfold plaqCubeSqCentred fieldMean centred
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 L)
      (continuous_plaqCubeSqRaw hs β L 0) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 L)]
    exact sub_self _
  · intro x U
    have hmean_bdd : |fieldMean s β (cube4 L) (plaqCubeCellField s)| ≤ 1 := by
      unfold fieldMean
      have h1 := Aperanton.Peristrophe.abs_ymExpect4D_le hs β (plaqCubeCellField s (0 : Site4D (cube4 L)))
        continuous_const (fun V ↦ abs_plaqCubeCellField_le s habs hs1 (0 : Site4D (cube4 L)) V)
      rwa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 L)] at h1
    have hcent_bdd : ∀ (y : Site4D (cube4 L)) (V : Link4D (cube4 L) → G),
        |centred s β (cube4 L) (plaqCubeCellField s) y V| ≤ 2 := fun y V ↦ by
      unfold centred
      calc |plaqCubeCellField s y V - fieldMean s β (cube4 L) (plaqCubeCellField s)|
          ≤ |plaqCubeCellField s y V| + |fieldMean s β (cube4 L) (plaqCubeCellField s)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_plaqCubeCellField_le s habs hs1 y V) hmean_bdd
        _ = 2 := by norm_num
    have hraw_bdd : ∀ (y : Site4D (cube4 L)) (V : Link4D (cube4 L) → G),
        |plaqCubeSqRaw s β L y V| ≤ 4 := fun y V ↦ by
      unfold plaqCubeSqRaw
      rw [abs_pow]
      calc |centred s β (cube4 L) (plaqCubeCellField s) y V| ^ 2
          ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcent_bdd y V) 2
        _ = 4 := by norm_num
    have hmean2_bdd : |fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)| ≤ 4 := by
      unfold fieldMean
      have h2 := Aperanton.Peristrophe.abs_ymExpect4D_le hs β (plaqCubeSqRaw s β L 0)
        continuous_const (fun V ↦ hraw_bdd 0 V)
      rwa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 L)] at h2
    unfold plaqCubeSqCentred centred
    calc |plaqCubeSqRaw s β L x U - fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)|
        ≤ |plaqCubeSqRaw s β L x U| + |fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)| := abs_sub _ _
      _ ≤ 4 + 4 := add_le_add (hraw_bdd x U) hmean2_bdd
      _ = 8 := by norm_num

/-- **384-ELEMENT `SignedPerm4` INVARIANCE OF `plaqCubeSqCentred` (`plaqCubeSqCentred_signedPerm_iso`, `P2`).** -/
theorem plaqCubeSqCentred_signedPerm_iso {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqCubeSqCentred s β L (cellActSite g (isoCompat L g) x) (actConfIso G g U) =
      plaqCubeSqCentred s β L x U := by
  have hcell := plaqCubeCellField_signedPerm_iso g s hs_conj hs_inv x U
  change (plaqCubeCellField s (cellActSite g (isoCompat L g) x) (actConfIso G g U) -
      fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
      fieldMean s β (cube4 L) (plaqCubeSqRaw s β L) =
    (plaqCubeCellField s x U - fieldMean s β (cube4 L) (plaqCubeCellField s)) ^ 2 -
      fieldMean s β (cube4 L) (plaqCubeSqRaw s β L)
  rw [hcell]

/-- **384-ELEMENT `SignedPerm4` SCHWINGER SYMMETRY OF `plaqCubeSqCentred` (`P2b`).** -/
theorem plaqCubeSqCentred_latticeSchwinger_signedPerm_eq {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β (cube4 L) a (plaqCubeSqCentred s β L) n
        (schwartzO4N n (toOrthogonal g) F) =
      latticeSchwinger s β (cube4 L) a (plaqCubeSqCentred s β L) n F :=
  latticeSchwinger_signedPerm_eq g hs_conj hs_inv β ha (plaqCubeSqCentred s β L)
    (plaqCubeSqCentred_signedPerm_iso g hs_conj hs_inv β) n F

end LatticeGlueballSquare

/-! ## Part 3. 4D Massive Relativistic Derangement-Permanent Euclidean Model (`P3`) -/

lemma klEuclidKernel_eq_real_integral {Δ : ℝ} (hΔ : 0 < Δ) {v : Spacetime4}
    (hv : 0 < euclidNormSq4 v) :
    klEuclidKernel Δ hΔ v =
      (((∫ k : Fin 3 → ℝ, (2 * omegaDispersion Δ k)⁻¹ *
        Real.exp (-omegaDispersion Δ k * Real.sqrt (euclidNormSq4 v))) : ℝ) : ℂ) := by
  let r : ℝ := Real.sqrt (euclidNormSq4 v)
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  let ζ_r : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0]
  have hζ_mem : ζ_r ∈ ForwardTubeSet 1 := by
    intro j; fin_cases j
    have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
    rw [him]
    exact ⟨by simp [hr], by simp [minkowskiSq4]; positivity⟩
  change (klConeKernel Δ hΔ).tubeFn ζ_r = _
  rw [klConeKernel_tubeFn_eq hΔ hζ_mem]
  have hpt : ∀ k : Fin 3 → ℝ,
      (((2 * omegaDispersion Δ k)⁻¹ : ℝ) •
        Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ k) ζ_r)) =
      ((((2 * omegaDispersion Δ k)⁻¹ * Real.exp (-omegaDispersion Δ k * r)) : ℝ) : ℂ) := by
    intro k
    have hph : tubePhaseCLM 1 (massShellEmbed Δ k) ζ_r = ((-omegaDispersion Δ k * r : ℝ) : ℂ) := by
      change Complex.I * ∑ j : Fin 1, complexMinkowskiInner4 (massShellEmbed Δ k j) (ζ_r j) = _
      simp only [Fin.sum_univ_one]
      unfold complexMinkowskiInner4 massShellEmbed
      simp only [ζ_r, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, sub_zero]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (omegaDispersion Δ k : ℂ) * (r : ℂ) * hI2
    rw [hph, ← Complex.ofReal_exp, Complex.real_smul]
    push_cast; ring
  have hint_c := klConeKernel_integrable_k hΔ hζ_mem
  have hint_r : Integrable (fun k : Fin 3 → ℝ ↦
      (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-omegaDispersion Δ k * r)) volume := by
    have h1 := Complex.reCLM.integrable_comp hint_c
    refine h1.congr (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hpt k]
    exact Complex.ofReal_re _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact (Complex.ofRealCLM.integral_comp_comm hint_r)

lemma klEuclidKernel_im_eq_zero {Δ : ℝ} (hΔ : 0 < Δ) {v : Spacetime4}
    (hv : 0 < euclidNormSq4 v) :
    (klEuclidKernel Δ hΔ v).im = 0 := by
  rw [klEuclidKernel_eq_real_integral hΔ hv, Complex.ofReal_im]

lemma klEuclidKernel_re_pos {Δ : ℝ} (hΔ : 0 < Δ) {v : Spacetime4}
    (hv : 0 < euclidNormSq4 v) :
    0 < (klEuclidKernel Δ hΔ v).re := by
  rw [klEuclidKernel_eq_real_integral hΔ hv, Complex.ofReal_re]
  let r : ℝ := Real.sqrt (euclidNormSq4 v)
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  let ζ_r : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0]
  have hζ_mem : ζ_r ∈ ForwardTubeSet 1 := by
    intro j; fin_cases j
    have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
    rw [him]
    exact ⟨by simp [hr], by simp [minkowskiSq4]; positivity⟩
  have hint_c := klConeKernel_integrable_k hΔ hζ_mem
  have hint_r : Integrable (fun k : Fin 3 → ℝ ↦
      (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-omegaDispersion Δ k * r)) volume := by
    refine hint_c.norm.mono' ?_ (Filter.Eventually.of_forall fun k ↦ ?_)
    · have hco := continuous_omegaDispersion Δ
      refine (((continuous_const.mul hco).inv₀
        (fun k ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ k).ne')).mul ?_).aestronglyMeasurable
      exact Real.continuous_exp.comp (hco.neg.mul continuous_const)
    · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ k]))
        (Real.exp_pos _).le)]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ k])),
        norm_cexp_tubePhaseCLM]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ k]))
      have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
      simp only [Fin.sum_univ_one, him, minkowskiInner4, massShellEmbed, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, sub_zero]
      linarith
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := (0 : Fin 3 → ℝ)) ?_ hint_r ?_ ?_
  · have hco := continuous_omegaDispersion Δ
    refine ((continuous_const.mul hco).inv₀
      (fun k ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ k).ne')).mul ?_
    exact Real.continuous_exp.comp (hco.neg.mul continuous_const)
  · exact fun k ↦ mul_nonneg (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ k])) (Real.exp_pos _).le
  · exact (mul_pos (inv_pos.mpr (by linarith [omegaDispersion_pos hΔ (0 : Fin 3 → ℝ)]))
      (Real.exp_pos _)).ne'

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) volume := by
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
  rw [huniv]
  have h_oi : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have h_io : IntegrableOn (fun t : ℝ ↦ Real.exp (c * t)) (Set.Iic 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ici 0) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr h_oi
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext x; simp
    have h2 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Set.Ici (0 : ℝ)) (f := fun t : ℝ ↦ Real.exp (-c * t))).mpr h1
    rw [hpre] at h2
    refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Iic
    dsimp; ring_nf
  refine IntegrableOn.union ?_ ?_
  · refine h_io.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  · refine h_oi.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private lemma integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, Real.exp (-c * |t|)) = 2 / c := by
  have heven : (∫ t : ℝ, Real.exp (-c * |t|)) = 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) := by
    have hsplit : Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) volume :=
      integrable_exp_neg_mul_abs hc
    have hneg_eq : (∫ t in Set.Iic (0 : ℝ), Real.exp (-c * |t|)) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) := by
      rw [integral_Iic_eq_integral_Iio]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hchg := MeasurePreserving.setIntegral_preimage_emb hmp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ ↦ Real.exp (-c * |u|)) (Set.Ioi 0)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
      rw [hpre] at hchg
      have hchg' : (∫ x in Set.Iio (0 : ℝ), Real.exp (-c * |-x|)) =
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * |y|) := hchg
      have hlhs : (∫ t in Set.Iio (0 : ℝ), Real.exp (-c * |t|)) =
          ∫ x in Set.Iio (0 : ℝ), Real.exp (-c * |-x|) :=
        setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by rw [abs_neg]
      rw [hlhs, hchg']
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu]
    have hpos_eq : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * |t|)) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu]
    rw [← integral_add_compl measurableSet_Iic hsplit, compl_Iic, hneg_eq, hpos_eq]
    ring
  rw [heven]
  have hval : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t)) = 1 / c := by
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    simpa [mul_zero, Real.exp_zero, neg_div] using h
  rw [hval]
  ring

/-- Quantitative short- and long-distance bound on `klEuclidKernel Δ hΔ v`:
    for `δ > 0` and `δ ^ 2 ≤ euclidNormSq4 v`, `‖klEuclidKernel Δ hΔ v‖ ≤ (32 / Δ) * δ⁻³`. -/
theorem norm_klEuclidKernel_le_inv_cube {Δ : ℝ} (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ)
    {v : Spacetime4} (hv : δ ^ 2 ≤ euclidNormSq4 v) :
    ‖klEuclidKernel Δ hΔ v‖ ≤ (32 / Δ) * δ ^ (-3 : ℤ) := by
  have hv_pos : 0 < euclidNormSq4 v := lt_of_lt_of_le (sq_pos_of_pos hδ) hv
  let r : ℝ := Real.sqrt (euclidNormSq4 v)
  have hr_ge : δ ≤ r := by
    have h := Real.sqrt_le_sqrt hv
    rwa [Real.sqrt_sq hδ.le] at h
  have hr_pos : 0 < r := lt_of_lt_of_le hδ hr_ge
  rw [klEuclidKernel_eq_real_integral hΔ hv_pos, Complex.norm_real]
  have h1d : Integrable (fun t : ℝ ↦ Real.exp (-(r / 2) * |t|)) volume := by
    simpa [neg_div] using integrable_exp_neg_mul_abs (half_pos hr_pos)
  have h3d_int : Integrable (fun k : Fin 3 → ℝ ↦
      (2 * Δ)⁻¹ * ∏ j : Fin 3, Real.exp (-(r / 2) * |k j|)) volume :=
    (Integrable.fintype_prod (f := fun _ : Fin 3 ↦ fun t : ℝ ↦ Real.exp (-(r / 2) * |t|))
      (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ)) (fun _ ↦ h1d)).const_mul _
  have h3d_val : (∫ k : Fin 3 → ℝ, (2 * Δ)⁻¹ * ∏ j : Fin 3, Real.exp (-(r / 2) * |k j|)) =
      (32 / Δ) / r ^ 3 := by
    rw [integral_const_mul]
    have hp := integral_fintype_prod_eq_pow (ι := Fin 3)
      (fun t : ℝ ↦ Real.exp (-(r / 2) * |t|)) (μ := (volume : Measure ℝ))
    have h1d_val : (∫ t : ℝ, Real.exp (-(r / 2) * |t|)) = 2 / (r / 2) :=
      integral_exp_neg_mul_abs (half_pos hr_pos)
    rw [h1d_val, Fintype.card_fin] at hp
    change (2 * Δ)⁻¹ * (∫ x : Fin 3 → ℝ, ∏ i : Fin 3, Real.exp (-(r / 2) * |x i|)
      ∂Measure.pi fun _ ↦ (volume : Measure ℝ)) = _
    rw [hp]
    field_simp [hΔ.ne', hr_pos.ne']
    ring
  have hkl_nn : 0 ≤ ∫ k : Fin 3 → ℝ, (2 * omegaDispersion Δ k)⁻¹ *
      Real.exp (-omegaDispersion Δ k * r) :=
    integral_nonneg fun k ↦
      mul_nonneg (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ k])) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hkl_nn]
  have hmajor : ∀ k : Fin 3 → ℝ,
      (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-omegaDispersion Δ k * r) ≤
        (2 * Δ)⁻¹ * ∏ j : Fin 3, Real.exp (-(r / 2) * |k j|) := fun k ↦ by
    have hom_ge : Δ ≤ omegaDispersion Δ k := omegaDispersion_ge hΔ k
    have hinv_le : (2 * omegaDispersion Δ k)⁻¹ ≤ (2 * Δ)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hsum_le : |k 0| + |k 1| + |k 2| ≤ 2 * omegaDispersion Δ k := by
      have hsq : (|k 0| + |k 1| + |k 2|) ^ 2 ≤ (2 * omegaDispersion Δ k) ^ 2 := by
        have hom_sq : (omegaDispersion Δ k) ^ 2 = Δ ^ 2 + (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
          unfold omegaDispersion
          exact Real.sq_sqrt (by positivity)
        nlinarith [hom_sq, sq_abs (k 0), sq_abs (k 1), sq_abs (k 2),
          sq_nonneg (|k 0| - |k 1|), sq_nonneg (|k 1| - |k 2|), sq_nonneg (|k 2| - |k 0|),
          sq_nonneg Δ]
      nlinarith [abs_nonneg (k 0), abs_nonneg (k 1), abs_nonneg (k 2), omegaDispersion_pos hΔ k]
    have hexp_prod : (∏ j : Fin 3, Real.exp (-(r / 2) * |k j|)) =
        Real.exp (-(r / 2) * (|k 0| + |k 1| + |k 2|)) := by
      rw [Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_prod]
    exact mul_le_mul hinv_le (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
  have hint_kl : Integrable (fun k : Fin 3 → ℝ ↦
      (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-omegaDispersion Δ k * r)) volume := by
    refine h3d_int.mono' ?_ (Filter.Eventually.of_forall fun k ↦ ?_)
    · have hco := continuous_omegaDispersion Δ
      refine (((continuous_const.mul hco).inv₀
        (fun k ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ k).ne')).mul ?_).aestronglyMeasurable
      exact Real.continuous_exp.comp (hco.neg.mul continuous_const)
    · rw [Real.norm_of_nonneg (mul_nonneg
        (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ k])) (Real.exp_pos _).le)]
      exact hmajor k
  calc (∫ k : Fin 3 → ℝ, (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-omegaDispersion Δ k * r))
      ≤ (32 / Δ) / r ^ 3 := by rw [← h3d_val]; exact integral_mono hint_kl h3d_int hmajor
    _ ≤ (32 / Δ) / δ ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hδ 3) (pow_le_pow_left₀ hδ.le hr_ge 3)
    _ = (32 / Δ) * δ ^ (-3 : ℤ) := by
        rw [_root_.zpow_neg, zpow_ofNat, div_eq_mul_inv]

lemma klEuclidKernel_neg {Δ : ℝ} (hΔ : 0 < Δ) (v : Spacetime4) :
    klEuclidKernel Δ hΔ (-v) = klEuclidKernel Δ hΔ v := by
  unfold klEuclidKernel
  have hnorm : euclidNormSq4 (-v) = euclidNormSq4 v := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    simp
  rw [hnorm]

lemma klEuclidKernel_o4 {Δ : ℝ} (hΔ : 0 < Δ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (v : Spacetime4) :
    klEuclidKernel Δ hΔ (o4Equiv4 Q v) = klEuclidKernel Δ hΔ v := by
  unfold klEuclidKernel
  rw [euclidNormSq4_o4Equiv4]

/-- Set of derangements (fixed-point-free permutations) of `Fin n`. -/
def derangementsFin (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ ∀ i : Fin n, σ i ≠ i

lemma card_derangementsFin_le_factorial (n : ℕ) :
    (derangementsFin n).card ≤ Nat.factorial n := by
  calc (derangementsFin n).card
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_filter_le _ _
    _ = Fintype.card (Equiv.Perm (Fin n)) := rfl
    _ = Nat.factorial n := (Fintype.card_perm).trans (by rw [Fintype.card_fin])

/-- The `n`-point derangement-permanent kernel built from `klEuclidKernel Δ hΔ`. -/
def derangementKernel (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) (x : SpacetimeN n) : ℂ :=
  ∑ σ ∈ derangementsFin n, ∏ i : Fin n, klEuclidKernel Δ hΔ (x (σ i) - x i)

@[simp]
lemma derangementKernel_zero {Δ : ℝ} (hΔ : 0 < Δ) (x : SpacetimeN 0) :
    derangementKernel Δ hΔ 0 x = 1 := by
  unfold derangementKernel derangementsFin
  have huniv : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) ↦ ∀ i : Fin 0, σ i ≠ i)) =
      {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, IsEmpty.forall_iff, and_true,
      Finset.mem_singleton, true_iff]
    exact Subsingleton.elim σ 1
  rw [huniv, Finset.sum_singleton, Fin.prod_univ_zero]

@[simp]
lemma derangementKernel_one {Δ : ℝ} (hΔ : 0 < Δ) (x : SpacetimeN 1) :
    derangementKernel Δ hΔ 1 x = 0 := by
  unfold derangementKernel derangementsFin
  have hemp : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) ↦ ∀ i : Fin 1, σ i ≠ i)) = ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_forall, Decidable.not_not]
    exact ⟨0, Subsingleton.elim (σ 0) 0⟩
  rw [hemp, Finset.sum_empty]

lemma derangementKernel_two {Δ : ℝ} (hΔ : 0 < Δ) (x : SpacetimeN 2) :
    derangementKernel Δ hΔ 2 x = (klEuclidKernel Δ hΔ (x 1 - x 0)) ^ 2 := by
  unfold derangementKernel derangementsFin
  have hset : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 2) ↦ ∀ i : Fin 2, σ i ≠ i)) =
      {Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      ext i
      fin_cases i
      · have h0 := h 0
        have hlt := (σ 0).2
        have hv : (σ 0).1 = 1 := by
          have hne : (σ 0).1 ≠ 0 := fun e ↦ h0 (Fin.ext e)
          omega
        exact hv
      · have h1 := h 1
        have hlt := (σ 1).2
        have hv : (σ 1).1 = 0 := by
          have hne : (σ 1).1 ≠ 1 := fun e ↦ h1 (Fin.ext e)
          omega
        exact hv
    · rintro rfl i
      fin_cases i <;> decide
  rw [hset, Finset.sum_singleton, Fin.prod_univ_two]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hneg : x 0 - x 1 = -(x 1 - x 0) := by abel
  rw [hneg, klEuclidKernel_neg hΔ, sq]

lemma derangementKernel_shift {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (a : Spacetime4) (x : SpacetimeN n) :
    derangementKernel Δ hΔ n (fun i ↦ x i - a) = derangementKernel Δ hΔ n x := by
  unfold derangementKernel
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  change klEuclidKernel Δ hΔ ((x (σ i) - a) - (x i - a)) = _
  congr 1
  abel

lemma derangementKernel_o4 {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n) :
    derangementKernel Δ hΔ n (o4EquivN n Q x) = derangementKernel Δ hΔ n x := by
  unfold derangementKernel
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  change klEuclidKernel Δ hΔ (o4Equiv4 Q (x (σ i)) - o4Equiv4 Q (x i)) = _
  rw [← map_sub (o4Equiv4 Q), klEuclidKernel_o4 hΔ Q]

lemma derangementKernel_perm {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (x : SpacetimeN n) :
    derangementKernel Δ hΔ n (permEquivN n τ x) = derangementKernel Δ hΔ n x := by
  unfold derangementKernel
  let conjEquiv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ τ * σ * τ⁻¹
      invFun := fun σ ↦ τ⁻¹ * σ * τ
      left_inv := fun σ ↦ by group
      right_inv := fun σ ↦ by group }
  have hτ_inv : ∀ u : Fin n, (τ⁻¹ : Equiv.Perm (Fin n)) (τ u) = u :=
    fun u ↦ Equiv.Perm.inv_def τ ▸ τ.symm_apply_apply u
  have hmem : ∀ σ : Equiv.Perm (Fin n),
      conjEquiv σ ∈ derangementsFin n ↔ σ ∈ derangementsFin n := by
    intro σ
    simp only [derangementsFin, Finset.mem_filter, Finset.mem_univ, true_and, conjEquiv,
      Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
    constructor
    · intro h i hi
      apply h (τ i)
      rw [hτ_inv, hi]
    · intro h j hj
      apply h ((τ⁻¹ : Equiv.Perm (Fin n)) j)
      have h1 := congrArg (fun k : Fin n ↦ (τ⁻¹ : Equiv.Perm (Fin n)) k) hj
      rwa [hτ_inv] at h1
  refine Finset.sum_bij (fun σ _ ↦ conjEquiv σ) (fun σ hσ ↦ (hmem σ).mpr hσ)
    (fun σ₁ _ σ₂ _ h ↦ conjEquiv.injective h)
    (fun ρ hρ ↦ ⟨conjEquiv.symm ρ, ?_, conjEquiv.apply_symm_apply ρ⟩) ?_
  · exact (hmem (conjEquiv.symm ρ)).mp (by rwa [conjEquiv.apply_symm_apply])
  · intro σ _
    rw [← Equiv.prod_comp τ (fun j ↦ klEuclidKernel Δ hΔ (x (conjEquiv σ j) - x j))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [conjEquiv]

private lemma continuousOn_klLeg {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (u v : Fin n) (huv : u ≠ v) :
    ContinuousOn (fun x : SpacetimeN n ↦ klEuclidKernel Δ hΔ (x u - x v))
      (Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ) := by
  let emb : SpacetimeN n → (Fin 1 → Fin 4 → ℂ) := fun x _ ↦
    ![Complex.I * ((Real.sqrt (euclidNormSq4 (x u - x v)) : ℝ) : ℂ), 0, 0, 0]
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
    fin_cases μ <;> dsimp [emb, euclidNormSq4] <;> fun_prop
  refine (klConeKernel Δ hΔ).tubeFn_differentiableOn.continuousOn.comp hemb_cont.continuousOn ?_
  intro x hx j
  fin_cases j
  have hsep : δ ^ 2 ≤ euclidNormSq4 (x u - x v) := hx u v huv
  have hr_pos : 0 < Real.sqrt (euclidNormSq4 (x u - x v)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hδ) hsep)
  have him : imVec4 (emb x 0) = ![Real.sqrt (euclidNormSq4 (x u - x v)), 0, 0, 0] := by
    ext μ; fin_cases μ <;> simp [emb, imVec4]
  rw [him]
  exact ⟨by simp [hr_pos], by simp [minkowskiSq4]; positivity⟩

lemma continuousOn_derangementKernel {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (derangementKernel Δ hΔ n)
      (Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ) := by
  unfold derangementKernel
  exact continuousOn_finsetSum _ fun σ hσ ↦ continuousOn_finsetProd _ fun i _ ↦
    continuousOn_klLeg hΔ hδ (σ i) i ((Finset.mem_filter.mp hσ).2 i)

lemma norm_derangementKernel_le_shell {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x : SpacetimeN n} (hx : x ∈ Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ) :
    ‖derangementKernel Δ hΔ n x‖ ≤
      (Nat.factorial n : ℝ) * (max 1 (32 / Δ)) ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by
  let A : ℝ := max 1 (32 / Δ)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hA32 : 32 / Δ ≤ A := le_max_right _ _
  have hleg : ∀ σ ∈ derangementsFin n,
      ‖∏ i : Fin n, klEuclidKernel Δ hΔ (x (σ i) - x i)‖ ≤
        A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by
    intro σ hσ
    have hd := (Finset.mem_filter.mp hσ).2
    rw [norm_prod]
    have hprod_le : (∏ i : Fin n, ‖klEuclidKernel Δ hΔ (x (σ i) - x i)‖) ≤
        ∏ _i : Fin n, (A * δ ^ (-3 : ℤ)) := by
      gcongr with i _
      have hb := norm_klEuclidKernel_le_inv_cube hΔ hδ (hx (σ i) i (hd i))
      exact hb.trans (mul_le_mul_of_nonneg_right hA32 (zpow_pos hδ _).le)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at hprod_le
    have hz_pow : (δ ^ (-3 : ℤ)) ^ n = δ ^ (-(3 * (n : ℤ))) := by
      rw [← zpow_natCast (δ ^ (-3 : ℤ)) n, ← _root_.zpow_mul]
      simp only [neg_mul]
    rw [hz_pow] at hprod_le
    have hshell : δ ^ (-(3 * (n : ℤ))) ≤ 1 + δ ^ (-(4 * (n : ℤ) + 3)) := by
      rcases le_or_gt 1 δ with hge1 | hlt1
      · have hle1 : δ ^ (-(3 * (n : ℤ))) ≤ 1 :=
          zpow_le_one_of_nonpos₀ hge1 (by omega)
        have hpos_z : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
        linarith
      · have hle_z : δ ^ (-(3 * (n : ℤ))) ≤ δ ^ (-(4 * (n : ℤ) + 3)) :=
          zpow_le_zpow_right_of_le_one₀ hδ hlt1.le (by omega)
        linarith
    exact hprod_le.trans (mul_le_mul_of_nonneg_left hshell (pow_nonneg hA0 n))
  calc ‖derangementKernel Δ hΔ n x‖
      ≤ ∑ σ ∈ derangementsFin n, ‖∏ i : Fin n, klEuclidKernel Δ hΔ (x (σ i) - x i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ ∈ derangementsFin n, (A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :=
        Finset.sum_le_sum hleg
    _ = ((derangementsFin n).card : ℝ) * (A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.factorial n : ℝ) * (A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hA0 n)
          (by linarith [zpow_pos hδ (-(4 * (n : ℤ) + 3))]))
        exact_mod_cast card_derangementsFin_le_factorial n
    _ = (Nat.factorial n : ℝ) * A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by ring

lemma integrable_mul_derangementKernel {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ)
    (F : OffDiagSchwartzSubmodule n) :
    Integrable (fun x : SpacetimeN n ↦ F.1 x * derangementKernel Δ hΔ n x) volume := by
  obtain ⟨δ, R, hsep⟩ := F.2
  have hδ := hsep.1
  let sShell := Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ
  have hs_meas := Aperanton.OffDiagSchwingerCompactness4D.measurableSet_offDiagShell4D n δ
  let g_ind : SpacetimeN n → ℂ := sShell.indicator (derangementKernel Δ hΔ n)
  have hg_meas : AEStronglyMeasurable g_ind volume :=
    (aestronglyMeasurable_indicator_iff hs_meas).mpr
      ((continuousOn_derangementKernel hΔ n hδ).aestronglyMeasurable hs_meas)
  let M : ℝ := (Nat.factorial n : ℝ) * (max 1 (32 / Δ)) ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3)))
  have hdom : Integrable (fun x : SpacetimeN n ↦ M * ‖F.1 x‖) volume :=
    (F.1.integrable (μ := volume)).norm.const_mul M
  have heq : (fun x : SpacetimeN n ↦ F.1 x * derangementKernel Δ hΔ n x) =
      fun x : SpacetimeN n ↦ F.1 x * g_ind x := by
    funext x
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · have hx_in : x ∈ sShell :=
        Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep hFx
      dsimp [g_ind]
      rw [Set.indicator_of_mem hx_in]
  rw [heq]
  refine hdom.mono' (F.1.continuous.aestronglyMeasurable.mul hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hFx : F.1 x = 0
  · simp [hFx]
  · have hx_in : x ∈ sShell :=
      Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep hFx
    dsimp [g_ind]
    rw [Set.indicator_of_mem hx_in, norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_derangementKernel_le_shell hΔ n hδ hx_in) (norm_nonneg _)

/-- **4D MASSIVE INTERACTING DERANGEMENT-PERMANENT SCHWINGER FAMILY (`derangementSchwinger`, `P3`).** -/
def derangementSchwinger (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) :
    OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN n, F.1 x * derangementKernel Δ hΔ n x
  map_add' F₁ F₂ := by
    have heq : (fun x : SpacetimeN n ↦ (F₁ + F₂).1 x * derangementKernel Δ hΔ n x) =
        fun x : SpacetimeN n ↦
          F₁.1 x * derangementKernel Δ hΔ n x + F₂.1 x * derangementKernel Δ hΔ n x := by
      funext x; change (F₁.1 x + F₂.1 x) * _ = _; ring
    rw [heq]
    exact integral_add (integrable_mul_derangementKernel hΔ n F₁)
      (integrable_mul_derangementKernel hΔ n F₂)
  map_smul' c F := by
    have heq : (fun x : SpacetimeN n ↦ (c • F).1 x * derangementKernel Δ hΔ n x) =
        fun x : SpacetimeN n ↦ c * (F.1 x * derangementKernel Δ hΔ n x) := by
      funext x; change (c * F.1 x) * _ = _; ring
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [heq, integral_const_mul]

lemma derangementSchwinger_reflPair_eq {Δ : ℝ} (hΔ : 0 < Δ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (derangementSchwinger Δ hΔ 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re =
      ∫ kq : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        (2 * omegaDispersion Δ kq.1)⁻¹ * (2 * omegaDispersion Δ kq.2)⁻¹ *
          ‖∫ v : Spacetime4, f v *
            Complex.exp (-(((omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2) * v 0 : ℝ) : ℂ) -
              Complex.I * (((kq.1 0 + kq.2 0) * v 1 + (kq.1 1 + kq.2 1) * v 2 +
                (kq.1 2 + kq.2 2) * v 3 : ℝ) : ℂ))‖ ^ 2 := by
  let F_rp := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
  have hF_rp_apply : ∀ x : SpacetimeN 2,
      F_rp.1 x = star (f (timeReflEquiv4 (x 0))) * f (x 1) := fun x ↦
    reflPair_apply R hR t₀ ht₀ f hf_bdd hf_pos x
  have hOrd_rp : ∀ x : SpacetimeN 2, F_rp.1 x ≠ 0 → 0 < x 1 0 - x 0 0 := by
    intro x hx
    rw [hF_rp_apply] at hx
    have hx0_ne : f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hx1_ne : f (x 1) ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have h0_le : t₀ ≤ -(x 0 0) := by simpa using hf_pos _ hx0_ne
    have h1_ge : t₀ ≤ x 1 0 := hf_pos _ hx1_ne
    linarith
  let K2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun kq ↦
    (2 * omegaDispersion Δ kq.1)⁻¹ * (2 * omegaDispersion Δ kq.2)⁻¹
  let H : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℂ := fun q ↦
    F_rp.1 q.1 * ((K2 q.2 : ℂ) *
      Complex.exp (-(((omegaDispersion Δ q.2.1 + omegaDispersion Δ q.2.2) *
          (q.1 1 0 - q.1 0 0) : ℝ) : ℂ) -
        Complex.I * (((q.2.1 0 + q.2.2 0) * (q.1 1 1 - q.1 0 1) +
          (q.2.1 1 + q.2.2 1) * (q.1 1 2 - q.1 0 2) +
          (q.2.1 2 + q.2.2 2) * (q.1 1 3 - q.1 0 3) : ℝ) : ℂ)))
  have hk1_int : Integrable (fun k : Fin 3 → ℝ ↦
      (2 * omegaDispersion Δ k)⁻¹ * Real.exp (-2 * t₀ * omegaDispersion Δ k)) volume := by
    let ζ_t₀ : Fin 1 → Fin 4 → ℂ := fun _ ↦ wickVec4 (2 * t₀) 0
    have hζ_mem : ζ_t₀ ∈ ForwardTubeSet 1 := by
      intro j; fin_cases j
      have him : imVec4 (ζ_t₀ 0) = ![2 * t₀, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [ζ_t₀, wickVec4, imVec4]
      rw [him]
      exact ⟨by simp [ht₀], by simp [minkowskiSq4]; positivity⟩
    refine (klConeKernel_integrable_k hΔ hζ_mem).norm.congr (Filter.Eventually.of_forall fun k ↦ ?_)
    have hom_pos := omegaDispersion_pos hΔ k
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), norm_cexp_tubePhaseCLM]
    congr 2
    have him : imVec4 (ζ_t₀ 0) = ![2 * t₀, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [ζ_t₀, wickVec4, imVec4]
    simp [Fin.sum_univ_one, him, minkowskiInner4, massShellEmbed]
    ring
  have hkq_int : Integrable (fun kq : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      K2 kq * Real.exp (-2 * t₀ * (omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2)))
      (volume.prod volume) := by
    refine (hk1_int.mul_prod hk1_int).congr (Filter.Eventually.of_forall fun kq ↦ ?_)
    dsimp [K2]
    have hexp : Real.exp (-2 * t₀ * (omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2)) =
        Real.exp (-2 * t₀ * omegaDispersion Δ kq.1) *
          Real.exp (-2 * t₀ * omegaDispersion Δ kq.2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hH_int : Integrable H (volume.prod (volume.prod volume)) := by
    have hdom : Integrable (fun q : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
        ‖F_rp.1 q.1‖ *
          (K2 q.2 * Real.exp (-2 * t₀ * (omegaDispersion Δ q.2.1 + omegaDispersion Δ q.2.2))))
        (volume.prod (volume.prod volume)) :=
      (F_rp.1.integrable (μ := volume)).norm.mul_prod hkq_int
    have hH_cont : Continuous H := by
      dsimp [H, K2]
      have hco1 : Continuous (fun q : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
          omegaDispersion Δ q.2.1) := (continuous_omegaDispersion Δ).comp (continuous_fst.comp continuous_snd)
      have hco2 : Continuous (fun q : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
          omegaDispersion Δ q.2.2) := (continuous_omegaDispersion Δ).comp (continuous_snd.comp continuous_snd)
      have hci1 : Continuous (fun q : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
          (2 * omegaDispersion Δ q.2.1)⁻¹) :=
        (continuous_const.mul hco1).inv₀ fun q ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ q.2.1).ne'
      have hci2 : Continuous (fun q : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
          (2 * omegaDispersion Δ q.2.2)⁻¹) :=
        (continuous_const.mul hco2).inv₀ fun q ↦ mul_ne_zero two_ne_zero (omegaDispersion_pos hΔ q.2.2).ne'
      have hcexp : Continuous (fun q : SpacetimeN 2 × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ↦
          Complex.exp (-(((omegaDispersion Δ q.2.1 + omegaDispersion Δ q.2.2) *
              (q.1 1 0 - q.1 0 0) : ℝ) : ℂ) -
            Complex.I * (((q.2.1 0 + q.2.2 0) * (q.1 1 1 - q.1 0 1) +
              (q.2.1 1 + q.2.2 1) * (q.1 1 2 - q.1 0 2) +
              (q.2.1 2 + q.2.2 2) * (q.1 1 3 - q.1 0 3) : ℝ) : ℂ))) := by
        refine Complex.continuous_exp.comp ?_
        have := hco1; have := hco2
        fun_prop
      exact (F_rp.1.continuous.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp (hci1.mul hci2)).mul hcexp)
    refine hdom.mono' hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp [H]
    by_cases h0 : F_rp.1 q.1 = 0
    · simp [h0]
    · have hx_sep : 2 * t₀ ≤ q.1 1 0 - q.1 0 0 := by
        have hx_app := hF_rp_apply q.1
        rw [hx_app] at h0
        have hx0 : f (timeReflEquiv4 (q.1 0)) ≠ 0 := fun h ↦ h0 (by simp [h])
        have hx1 : f (q.1 1) ≠ 0 := fun h ↦ h0 (by simp [h])
        have hu0 : t₀ ≤ -(q.1 0 0) := by simpa using hf_pos _ hx0
        have hu1 : t₀ ≤ q.1 1 0 := hf_pos _ hx1
        linarith
      have hK2_nn : 0 ≤ K2 q.2 := mul_nonneg
        (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ q.2.1]))
        (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ q.2.2]))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK2_nn, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK2_nn)
        (norm_nonneg _)
      have hre : (-(((omegaDispersion Δ q.2.1 + omegaDispersion Δ q.2.2) *
          (q.1 1 0 - q.1 0 0) : ℝ) : ℂ) -
        Complex.I * (((q.2.1 0 + q.2.2 0) * (q.1 1 1 - q.1 0 1) +
          (q.2.1 1 + q.2.2 1) * (q.1 1 2 - q.1 0 2) +
          (q.2.1 2 + q.2.2 2) * (q.1 1 3 - q.1 0 3) : ℝ) : ℂ)).re =
        -(omegaDispersion Δ q.2.1 + omegaDispersion Δ q.2.2) * (q.1 1 0 - q.1 0 0) := by
        simp [Complex.sub_re, Complex.mul_re]
        ring
      rw [hre]
      nlinarith [omegaDispersion_pos hΔ q.2.1, omegaDispersion_pos hΔ q.2.2, hx_sep]
  have hInt_eq : derangementSchwinger Δ hΔ 2 F_rp =
      ∫ x : SpacetimeN 2, ∫ kq : (Fin 3 → ℝ) × (Fin 3 → ℝ), H (x, kq) ∂(volume.prod volume) := by
    change (∫ x : SpacetimeN 2, F_rp.1 x * derangementKernel Δ hΔ 2 x) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [derangementKernel_two hΔ]
    by_cases hFx : F_rp.1 x = 0
    · simp [H, hFx]
    · have hpos : 0 < x 1 0 - x 0 0 := hOrd_rp x hFx
      have hw_mem : wickDiff 1 x ∈ ForwardTubeSet 1 :=
        wickDiff_mem_forwardTubeSet fun j ↦ by fin_cases j; exact hpos
      rw [← klConeKernel_wick_eq_euclid hΔ hpos, klConeKernel_tubeFn_eq hΔ hw_mem, sq]
      let g1 : (Fin 3 → ℝ) → ℂ := fun k ↦
        ((2 * omegaDispersion Δ k)⁻¹ : ℝ) •
          Complex.exp (tubePhaseCLM 1 (massShellEmbed Δ k) (wickDiff 1 x))
      have hg1_eq : ∀ k : Fin 3 → ℝ, g1 k =
          ((2 * omegaDispersion Δ k)⁻¹ : ℂ) *
            Complex.exp (-((omegaDispersion Δ k * (x 1 0 - x 0 0) : ℝ) : ℂ) -
              Complex.I * ((k 0 * (x 1 1 - x 0 1) + k 1 * (x 1 2 - x 0 2) +
                k 2 * (x 1 3 - x 0 3) : ℝ) : ℂ)) := by
        intro k
        dsimp [g1]
        push_cast
        congr 1
        congr 1
        change Complex.I * ∑ j : Fin 1,
          complexMinkowskiInner4 (massShellEmbed Δ k j) (wickDiff 1 x j) = _
        simp only [Fin.sum_univ_one]
        unfold complexMinkowskiInner4 massShellEmbed wickDiff
        simp only [Fin.isValue, ↓reduceIte, (by decide : (1 : Fin 4) ≠ 0),
          (by decide : (2 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 0),
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (omegaDispersion Δ k : ℂ) * ((x 1 0 : ℂ) - (x 0 0 : ℂ)) * hI2
      change F_rp.1 x * ((∫ k, g1 k) * (∫ q, g1 q)) = _
      rw [← MeasureTheory.integral_prod_mul g1 g1, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun kq ↦ ?_)
      dsimp [H, K2]
      rw [hg1_eq kq.1, hg1_eq kq.2]
      have hexp_add :
          Complex.exp (-((omegaDispersion Δ kq.1 * (x 1 0 - x 0 0) : ℝ) : ℂ) -
            Complex.I * ((kq.1 0 * (x 1 1 - x 0 1) + kq.1 1 * (x 1 2 - x 0 2) +
              kq.1 2 * (x 1 3 - x 0 3) : ℝ) : ℂ)) *
          Complex.exp (-((omegaDispersion Δ kq.2 * (x 1 0 - x 0 0) : ℝ) : ℂ) -
            Complex.I * ((kq.2 0 * (x 1 1 - x 0 1) + kq.2 1 * (x 1 2 - x 0 2) +
              kq.2 2 * (x 1 3 - x 0 3) : ℝ) : ℂ)) =
          Complex.exp (-(((omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2) *
              (x 1 0 - x 0 0) : ℝ) : ℂ) -
            Complex.I * (((kq.1 0 + kq.2 0) * (x 1 1 - x 0 1) +
              (kq.1 1 + kq.2 1) * (x 1 2 - x 0 2) +
              (kq.1 2 + kq.2 2) * (x 1 3 - x 0 3) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hlhs :
          F_rp.1 x *
            (((2 * (omegaDispersion Δ kq.1 : ℂ))⁻¹ *
              Complex.exp (-((omegaDispersion Δ kq.1 * (x 1 0 - x 0 0) : ℝ) : ℂ) -
                Complex.I * ((kq.1 0 * (x 1 1 - x 0 1) + kq.1 1 * (x 1 2 - x 0 2) +
                  kq.1 2 * (x 1 3 - x 0 3) : ℝ) : ℂ))) *
             ((2 * (omegaDispersion Δ kq.2 : ℂ))⁻¹ *
              Complex.exp (-((omegaDispersion Δ kq.2 * (x 1 0 - x 0 0) : ℝ) : ℂ) -
                Complex.I * ((kq.2 0 * (x 1 1 - x 0 1) + kq.2 1 * (x 1 2 - x 0 2) +
                  kq.2 2 * (x 1 3 - x 0 3) : ℝ) : ℂ)))) =
          F_rp.1 x * ((2 * (omegaDispersion Δ kq.1 : ℂ))⁻¹ * (2 * (omegaDispersion Δ kq.2 : ℂ))⁻¹ *
            (Complex.exp (-((omegaDispersion Δ kq.1 * (x 1 0 - x 0 0) : ℝ) : ℂ) -
                Complex.I * ((kq.1 0 * (x 1 1 - x 0 1) + kq.1 1 * (x 1 2 - x 0 2) +
                  kq.1 2 * (x 1 3 - x 0 3) : ℝ) : ℂ)) *
             Complex.exp (-((omegaDispersion Δ kq.2 * (x 1 0 - x 0 0) : ℝ) : ℂ) -
                Complex.I * ((kq.2 0 * (x 1 1 - x 0 1) + kq.2 1 * (x 1 2 - x 0 2) +
                  kq.2 2 * (x 1 3 - x 0 3) : ℝ) : ℂ)))) := by ring
      rw [hlhs, hexp_add]
      push_cast
      ring
  rw [hInt_eq, MeasureTheory.integral_integral_swap hH_int]
  let L_f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℂ := fun kq ↦
    ∫ v : Spacetime4, f v *
      Complex.exp (-(((omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2) * v 0 : ℝ) : ℂ) -
        Complex.I * (((kq.1 0 + kq.2 0) * v 1 + (kq.1 1 + kq.2 1) * v 2 +
          (kq.1 2 + kq.2 2) * v 3 : ℝ) : ℂ))
  have hslice : ∀ kq : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      (∫ x : SpacetimeN 2, H (x, kq)) =
        (((K2 kq * ‖L_f kq‖ ^ 2) : ℝ) : ℂ) := by
    intro kq
    let ωs : ℝ := omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2
    let ks0 : ℝ := kq.1 0 + kq.2 0
    let ks1 : ℝ := kq.1 1 + kq.2 1
    let ks2 : ℝ := kq.1 2 + kq.2 2
    let pairEq : Spacetime4 × Spacetime4 ≃ᵐ SpacetimeN 2 :=
      (MeasurableEquiv.finTwoArrow (α := Spacetime4)).symm
    have hmp_pair : MeasurePreserving pairEq (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_finTwoArrow Spacetime4).symm
    rw [← hmp_pair.integral_comp']
    let g₀ : Spacetime4 → ℂ := fun x₀ ↦
      star (f (timeReflEquiv4 x₀)) *
        Complex.exp (((ωs * x₀ 0 : ℝ) : ℂ) +
          Complex.I * ((ks0 * x₀ 1 + ks1 * x₀ 2 + ks2 * x₀ 3 : ℝ) : ℂ))
    let g₁ : Spacetime4 → ℂ := fun x₁ ↦
      f x₁ *
        Complex.exp (-((ωs * x₁ 0 : ℝ) : ℂ) -
          Complex.I * ((ks0 * x₁ 1 + ks1 * x₁ 2 + ks2 * x₁ 3 : ℝ) : ℂ))
    have hfact : ∀ p : Spacetime4 × Spacetime4,
        H (pairEq p, kq) = (K2 kq : ℂ) * (g₀ p.1 * g₁ p.2) := by
      intro p
      dsimp [H, g₀, g₁, ωs, ks0, ks1, ks2]
      have hp0 : pairEq p 0 = p.1 := rfl
      have hp1 : pairEq p 1 = p.2 := rfl
      rw [hF_rp_apply (pairEq p), hp0, hp1]
      have hexp_sum :
          Complex.exp (-(((omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2) *
              (p.2 0 - p.1 0) : ℝ) : ℂ) -
            Complex.I * (((kq.1 0 + kq.2 0) * (p.2 1 - p.1 1) +
              (kq.1 1 + kq.2 1) * (p.2 2 - p.1 2) +
              (kq.1 2 + kq.2 2) * (p.2 3 - p.1 3) : ℝ) : ℂ)) =
          Complex.exp ((((omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2) * p.1 0 : ℝ) : ℂ) +
            Complex.I * (((kq.1 0 + kq.2 0) * p.1 1 + (kq.1 1 + kq.2 1) * p.1 2 +
              (kq.1 2 + kq.2 2) * p.1 3 : ℝ) : ℂ)) *
          Complex.exp (-(((omegaDispersion Δ kq.1 + omegaDispersion Δ kq.2) * p.2 0 : ℝ) : ℂ) -
            Complex.I * (((kq.1 0 + kq.2 0) * p.2 1 + (kq.1 1 + kq.2 1) * p.2 2 +
              (kq.1 2 + kq.2 2) * p.2 3 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_sum]
      simp only [Complex.star_def]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hfact), integral_const_mul,
      MeasureTheory.integral_prod_mul]
    have hg₀_eq : (∫ x₀ : Spacetime4, g₀ x₀) = star (L_f kq) := by
      rw [← integral_timeRefl g₀]
      have hpt : ∀ v : Spacetime4, g₀ (timeReflEquiv4 v) = star (g₁ v) := by
        intro v
        have hrr : timeReflEquiv4 (timeReflEquiv4 v) = v := timeReflEquiv4.left_inv v
        change star (f (timeReflEquiv4 (timeReflEquiv4 v))) *
            Complex.exp (((ωs * (-v 0) : ℝ) : ℂ) +
              Complex.I * ((ks0 * v 1 + ks1 * v 2 + ks2 * v 3 : ℝ) : ℂ)) =
          star (f v *
            Complex.exp (-((ωs * v 0 : ℝ) : ℂ) -
              Complex.I * ((ks0 * v 1 + ks1 * v 2 + ks2 * v 3 : ℝ) : ℂ)))
        rw [hrr, star_mul']
        simp only [Complex.star_def]
        rw [← Complex.exp_conj]
        congr 2
        simp
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
      simp only [Complex.star_def]
      exact integral_conj
    have hg₁_eq : (∫ x₁ : Spacetime4, g₁ x₁) = L_f kq := rfl
    rw [hg₀_eq, hg₁_eq]
    have hconj_mul : star (L_f kq) * L_f kq = ((‖L_f kq‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj_mul]; push_cast; ring
  have heq_slice : (fun kq : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∫ x : SpacetimeN 2, H (x, kq)) =
      fun kq ↦ (((K2 kq * ‖L_f kq‖ ^ 2) : ℝ) : ℂ) := funext hslice
  have hint_slice : Integrable
      (fun kq : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (((K2 kq * ‖L_f kq‖ ^ 2) : ℝ) : ℂ))
      (volume.prod volume) :=
    heq_slice ▸ hH_int.integral_prod_right
  rw [heq_slice]
  have hre_comm := (Complex.reCLM.integral_comp_comm hint_slice).symm
  dsimp only [Complex.reCLM_apply, Function.comp_apply, Complex.ofReal_re] at hre_comm
  exact hre_comm.trans (integral_congr_ae (Filter.Eventually.of_forall fun kq ↦ by
    dsimp [K2, L_f]))

/-- **ALL EIGHT `EuclideanFields` HOLD FOR `derangementSchwinger Δ hΔ` (`P3a`).** -/
theorem derangementSchwinger_euclideanFields {Δ : ℝ} (hΔ : 0 < Δ) :
    EuclideanFields (derangementSchwinger Δ hΔ)
      ((max 1 (32 / Δ)) * (2 ^ 16 * Real.pi ^ 4)) 8 := by
  let A : ℝ := max 1 (32 / Δ)
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨?_, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F
    change (∫ x : SpacetimeN 0, F.1 x * derangementKernel Δ hΔ 0 x) = F.1 0
    simp only [derangementKernel_zero, mul_one]
    rw [← Aperanton.Peristrophe.lebesgueTD_apply, Aperanton.Peristrophe.lebesgue_zero_apply]
  · intro n δ R F hsep
    have hδ := hsep.1
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · change ‖∫ x : SpacetimeN 0, F.1 x * derangementKernel Δ hΔ 0 x‖ ≤ _
      simp only [derangementKernel_zero, mul_one]
      rw [← Aperanton.Peristrophe.lebesgueTD_apply, Aperanton.Peristrophe.lebesgue_zero_apply]
      have h0 : ‖F.1 0‖ ≤ SchwartzMap.seminorm ℂ 0 0 F.1 := by
        have h := SchwartzMap.le_seminorm ℂ 0 0 F.1 0
        rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      have hle_sup := h0.trans (seminorm00_le_schwartzNorm8 0 F.1)
      have hz_pos : 0 < δ ^ (-3 : ℤ) := zpow_pos hδ (-3 : ℤ)
      have h1_le : (1 : ℝ) ≤ (A * (2 ^ 16 * Real.pi ^ 4)) ^ 0 *
          (Nat.factorial 0 : ℝ) ^ 2 * (1 + δ ^ (-(4 * (0 : ℤ) + 3))) := by
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul,
          Nat.cast_zero, mul_zero, zero_add]
        linarith
      exact hle_sup.trans (le_mul_of_one_le_left (schwartzNorm8_nonneg 0 F.1) h1_le)
    · let M : ℝ := (Nat.factorial n : ℝ) * A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3)))
      have hM_nn : 0 ≤ M := by
        have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
        positivity
      have hmaj : Integrable (fun x : SpacetimeN n ↦
          M * (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * majorant n x)) volume :=
        ((integrable_majorant n).const_mul _).const_mul M
      have hnorm_le : ‖derangementSchwinger Δ hΔ n F‖ ≤
          M * (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * (Real.pi ^ 4) ^ n) := by
        change ‖∫ x : SpacetimeN n, F.1 x * derangementKernel Δ hΔ n x‖ ≤ _
        have hpt_b : ∀ x : SpacetimeN n,
            ‖F.1 x * derangementKernel Δ hΔ n x‖ ≤
              M * (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * majorant n x) := fun x ↦ by
          by_cases hFx : F.1 x = 0
          · rw [hFx, zero_mul, norm_zero]
            exact mul_nonneg hM_nn (mul_nonneg (mul_nonneg (by positivity) (schwartzNorm8_nonneg n F.1))
              (by unfold majorant; positivity))
          · have hx_in := Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep hFx
            rw [norm_mul, mul_comm ‖F.1 x‖]
            exact mul_le_mul (norm_derangementKernel_le_shell hΔ n hδ hx_in)
              (norm_le_majorant n F.1 x) (norm_nonneg _) hM_nn
        have hb := norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall hpt_b)
        rwa [integral_const_mul, integral_const_mul, integral_majorant] at hb
      refine hnorm_le.trans ?_
      have hpow2 : (2 : ℝ) ^ (8 * (n + 1)) ≤ (2 ^ 16 : ℝ) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hfac : (Nat.factorial n : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 :=
        le_self_pow₀ (by exact_mod_cast Nat.factorial_pos n) (by decide)
      have hz_nn : 0 ≤ 1 + δ ^ (-(4 * (n : ℤ) + 3)) := by
        linarith [zpow_pos hδ (-(4 * (n : ℤ) + 3))]
      have hN_nn : 0 ≤ schwartzNorm8 n F.1 := schwartzNorm8_nonneg n F.1
      dsimp [M]
      change (Nat.factorial n : ℝ) * A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
          (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * (Real.pi ^ 4) ^ n) ≤
        (A * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1
      calc (Nat.factorial n : ℝ) * A ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
            (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * (Real.pi ^ 4) ^ n)
          = ((Nat.factorial n : ℝ) * 2 ^ (8 * (n + 1))) *
              (A ^ n * (Real.pi ^ 4) ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1) := by
              ring
        _ ≤ ((Nat.factorial n : ℝ) ^ 2 * (2 ^ 16 : ℝ) ^ n) *
              (A ^ n * (Real.pi ^ 4) ^ n * (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow2 (by positivity) (by positivity)) ?_
              exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA_pos.le n) (by positivity)) hz_nn) hN_nn
        _ = (A * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1 := by
              rw [mul_pow, mul_pow]; ring
  · intro n a F
    change (∫ x : SpacetimeN n, F.1 (fun i ↦ x i - a) * derangementKernel Δ hΔ n x) =
      ∫ x : SpacetimeN n, F.1 x * derangementKernel Δ hΔ n x
    have hsub := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
      (fun y : SpacetimeN n ↦ F.1 y * derangementKernel Δ hΔ n y) (fun _ : Fin n ↦ a)
    rw [← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx_sub : (x - fun _ : Fin n ↦ a) = fun i ↦ x i - a := rfl
    change F.1 (fun i ↦ x i - a) * derangementKernel Δ hΔ n x =
      F.1 (x - fun _ : Fin n ↦ a) * derangementKernel Δ hΔ n (x - fun _ : Fin n ↦ a)
    rw [hx_sub, derangementKernel_shift hΔ n a x]
  · intro n Q F
    change (∫ x : SpacetimeN n, F.1 (o4EquivN n Q x) * derangementKernel Δ hΔ n x) =
      ∫ x : SpacetimeN n, F.1 x * derangementKernel Δ hΔ n x
    have hmp := Aperanton.Peristrophe.measurePreserving_o4EquivN n Q
    rw [← MeasurePreserving.integral_comp'
      (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv) hmp
      (fun y : SpacetimeN n ↦ F.1 y * derangementKernel Δ hΔ n y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change F.1 (o4EquivN n Q x) * derangementKernel Δ hΔ n x =
      F.1 (o4EquivN n Q x) * derangementKernel Δ hΔ n (o4EquivN n Q x)
    rw [derangementKernel_o4 hΔ n Q x]
  · intro n σ F
    change (∫ x : SpacetimeN n, F.1 (permEquivN n σ x) * derangementKernel Δ hΔ n x) =
      ∫ x : SpacetimeN n, F.1 x * derangementKernel Δ hΔ n x
    rw [← integral_permEquivN_eq n σ (fun y : SpacetimeN n ↦ F.1 y * derangementKernel Δ hΔ n y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [derangementKernel_perm hΔ n σ x]
  · intro R hR t₀ ht₀ f hf_bdd hf_pos
    rw [derangementSchwinger_reflPair_eq hΔ R hR t₀ ht₀ f hf_bdd hf_pos]
    exact integral_nonneg fun kq ↦ mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ kq.1]))
      (inv_nonneg.mpr (by linarith [omegaDispersion_pos hΔ kq.2]))) (sq_nonneg _)
  · let c₀ : Spacetime4 := ![2, 0, 0, 0]
    have hr_half : (0 : ℝ) < 1 / 2 := by norm_num
    let f₀ : SchwartzMap Spacetime4 ℂ := cubeBump4D (1 / 2) hr_half c₀
    have hR : (0 : ℝ) < 4 := by norm_num
    have ht₀ : (0 : ℝ) < 1 := by norm_num
    have hf₀_bdd : ∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ 4 ^ 2 := by
      intro v hv
      have hc0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv 0)
      have hc1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv 1)
      have hc2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv 2)
      have hc3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv 3)
      simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2 hc3
      rw [euclidNormSq4_eq]
      nlinarith
    have hf₀_pos : ∀ v : Spacetime4, f₀ v ≠ 0 → 1 ≤ v 0 := by
      intro v hv
      have hc0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_half hv 0)
      simp only [c₀, Matrix.cons_val_zero] at hc0
      linarith
    refine ⟨4, 1, hR, ht₀, f₀, hf₀_bdd, hf₀_pos, ?_⟩
    have hS1_zero : derangementSchwinger Δ hΔ 1 ⟨schwartzProdOfCpt 1 4 (fun _ ↦ f₀) hR (fun _ ↦ hf₀_bdd),
        ⟨1, 4, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f₀) one_pos hR (fun _ ↦ hf₀_bdd)
          (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩ = 0 := by
      change (∫ x : SpacetimeN 1, _ * derangementKernel Δ hΔ 1 x) = 0
      simp [derangementKernel_one]
    rw [hS1_zero, norm_zero, sq, mul_zero, sub_zero]
    let F_rp := reflPairOffDiag 4 hR 1 ht₀ f₀ hf₀_bdd hf₀_pos
    change 0 < (∫ x : SpacetimeN 2, F_rp.1 x * derangementKernel Δ hΔ 2 x).re
    let r_clamp : SpacetimeN 2 → ℝ := fun x ↦ Real.sqrt (max 1 (euclidNormSq4 (x 1 - x 0)))
    let emb_c : SpacetimeN 2 → (Fin 1 → Fin 4 → ℂ) := fun x _ ↦
      ![Complex.I * ((r_clamp x : ℝ) : ℂ), 0, 0, 0]
    let w : SpacetimeN 2 → ℝ := fun x ↦
      (f₀ (timeReflEquiv4 (x 0))).re * (f₀ (x 1)).re *
        ((klConeKernel Δ hΔ).tubeFn (emb_c x)).re ^ 2
    have hpt_eq : ∀ x : SpacetimeN 2,
        F_rp.1 x * derangementKernel Δ hΔ 2 x = ((w x : ℝ) : ℂ) := by
      intro x
      rw [reflPair_apply 4 hR 1 ht₀ f₀ hf₀_bdd hf₀_pos x, derangementKernel_two hΔ]
      have h0_re : f₀ (timeReflEquiv4 (x 0)) = ((f₀ (timeReflEquiv4 (x 0))).re : ℂ) :=
        Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr_half c₀ _)
      have h1_re : f₀ (x 1) = ((f₀ (x 1)).re : ℂ) :=
        Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr_half c₀ _)
      by_cases h0 : (f₀ (timeReflEquiv4 (x 0))).re * (f₀ (x 1)).re = 0
      · have hprod0 : (starRingEnd ℂ) (f₀ (timeReflEquiv4 (x 0))) * f₀ (x 1) = 0 := by
          rw [h0_re, h1_re, Complex.conj_ofReal, ← Complex.ofReal_mul, h0, Complex.ofReal_zero]
        rw [hprod0, zero_mul]
        dsimp [w]; rw [h0, zero_mul, Complex.ofReal_zero]
      · have hf0_ne : f₀ (timeReflEquiv4 (x 0)) ≠ 0 := fun h ↦ h0 (by rw [h, Complex.zero_re, zero_mul])
        have hf1_ne : f₀ (x 1) ≠ 0 := fun h ↦ h0 (by rw [h, Complex.zero_re, mul_zero])
        have ht0_a : 1 ≤ -(x 0 0) := by simpa using hf₀_pos _ hf0_ne
        have ht1_a : 1 ≤ x 1 0 := hf₀_pos _ hf1_ne
        have hge1 : 1 ≤ euclidNormSq4 (x 1 - x 0) := by
          rw [euclidNormSq4_eq]; simp only [Pi.sub_apply]
          nlinarith [sq_nonneg (x 1 1 - x 0 1), sq_nonneg (x 1 2 - x 0 2), sq_nonneg (x 1 3 - x 0 3)]
        have hpos_d : 0 < euclidNormSq4 (x 1 - x 0) := lt_of_lt_of_le one_pos hge1
        have hkl_re : klEuclidKernel Δ hΔ (x 1 - x 0) = ((klEuclidKernel Δ hΔ (x 1 - x 0)).re : ℂ) :=
          Complex.ext rfl (klEuclidKernel_im_eq_zero hΔ hpos_d)
        have hemb_eq : (klConeKernel Δ hΔ).tubeFn (emb_c x) = klEuclidKernel Δ hΔ (x 1 - x 0) := by
          dsimp [emb_c, r_clamp, klEuclidKernel]
          rw [max_eq_right hge1]
        dsimp [w]
        rw [hemb_eq]
        conv_lhs => rw [h0_re, h1_re, hkl_re]
        rw [Complex.conj_ofReal]
        push_cast; ring
    have hint_c := integrable_mul_derangementKernel hΔ 2 F_rp
    have hint_w : Integrable w volume := by
      refine (Complex.reCLM.integrable_comp hint_c).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      change (F_rp.1 x * derangementKernel Δ hΔ 2 x).re = w x
      rw [hpt_eq x, Complex.ofReal_re]
    have hre_int : (∫ x : SpacetimeN 2, F_rp.1 x * derangementKernel Δ hΔ 2 x).re =
        ∫ x : SpacetimeN 2, w x := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt_eq)]
      exact (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_w)).symm
    rw [hre_int]
    have hw_cont : Continuous w := by
      have hemb_cont : Continuous emb_c := by
        refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
        fin_cases μ <;> dsimp [emb_c, r_clamp, euclidNormSq4] <;> fun_prop
      have hkl_c : Continuous (fun x : SpacetimeN 2 ↦
          ((klConeKernel Δ hΔ).tubeFn (emb_c x)).re ^ 2) := by
        refine (Complex.continuous_re.comp ?_).pow 2
        refine (klConeKernel Δ hΔ).tubeFn_differentiableOn.continuousOn.comp_continuous hemb_cont ?_
        intro x j; fin_cases j
        have hr1 : 0 < r_clamp x := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
        have him : imVec4 (emb_c x 0) = ![r_clamp x, 0, 0, 0] := by
          ext μ; fin_cases μ <;> simp [emb_c, imVec4]
        rw [him]
        exact ⟨by simp [hr1], by simp [minkowskiSq4]; positivity⟩
      exact (((Complex.continuous_re.comp f₀.continuous).comp
        (timeReflEquiv4.continuous.comp (continuous_apply 0))).mul
        ((Complex.continuous_re.comp f₀.continuous).comp (continuous_apply 1))).mul hkl_c
    have hw_nn : ∀ x : SpacetimeN 2, 0 ≤ w x := fun x ↦
      mul_nonneg (mul_nonneg (cubeBump4D_re_nonneg (1 / 2) hr_half c₀ _)
        (cubeBump4D_re_nonneg (1 / 2) hr_half c₀ _)) (sq_nonneg _)
    let x_star : SpacetimeN 2 := ![timeReflEquiv4 c₀, c₀]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := x_star) hw_cont hint_w hw_nn ?_
    dsimp [w, x_star]
    have hrr : timeReflEquiv4 (timeReflEquiv4 c₀) = c₀ := timeReflEquiv4.left_inv c₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hrr]
    have hge1 : 1 ≤ euclidNormSq4 (c₀ - timeReflEquiv4 c₀) := by
      rw [euclidNormSq4_eq]; simp [c₀]; norm_num
    have hd_pos : 0 < euclidNormSq4 (c₀ - timeReflEquiv4 c₀) := lt_of_lt_of_le one_pos hge1
    have hemb_star : (klConeKernel Δ hΔ).tubeFn (emb_c ![timeReflEquiv4 c₀, c₀]) =
        klEuclidKernel Δ hΔ (c₀ - timeReflEquiv4 c₀) := by
      dsimp [emb_c, r_clamp, klEuclidKernel]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_right hge1]
    rw [hemb_star]
    exact (mul_pos (mul_pos (cubeBump4D_re_center_pos (1 / 2) hr_half c₀)
      (cubeBump4D_re_center_pos (1 / 2) hr_half c₀))
      (sq_pos_of_pos (klEuclidKernel_re_pos hΔ hd_pos))).ne'

/-! ## Part 4. Explicit 9-Derangement Expansion at `n = 4`, `hUrsell4_ne_zero`, & Disconnected Control (`P3b`, `P4`) -/

private def d4_0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def d4_1 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def d4_2 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
private def d4_3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def d4_4 : Equiv.Perm (Fin 4) := d4_3⁻¹
private def d4_5 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
private def d4_6 : Equiv.Perm (Fin 4) := d4_5⁻¹
private def d4_7 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
private def d4_8 : Equiv.Perm (Fin 4) := d4_7⁻¹

private def derang4List : List (Equiv.Perm (Fin 4)) :=
  [d4_0, d4_1, d4_2, d4_3, d4_4, d4_5, d4_6, d4_7, d4_8]

private lemma derangementsFin_four_eq : derangementsFin 4 = derang4List.toFinset := by decide
private lemma derang4List_nodup : derang4List.Nodup := by decide

private lemma d4_vals :
    (d4_0 0 = 1 ∧ d4_0 1 = 0 ∧ d4_0 2 = 3 ∧ d4_0 3 = 2) ∧
    (d4_1 0 = 2 ∧ d4_1 1 = 3 ∧ d4_1 2 = 0 ∧ d4_1 3 = 1) ∧
    (d4_2 0 = 3 ∧ d4_2 1 = 2 ∧ d4_2 2 = 1 ∧ d4_2 3 = 0) ∧
    (d4_3 0 = 1 ∧ d4_3 1 = 2 ∧ d4_3 2 = 3 ∧ d4_3 3 = 0) ∧
    (d4_4 0 = 3 ∧ d4_4 1 = 0 ∧ d4_4 2 = 1 ∧ d4_4 3 = 2) ∧
    (d4_5 0 = 1 ∧ d4_5 1 = 3 ∧ d4_5 2 = 0 ∧ d4_5 3 = 2) ∧
    (d4_6 0 = 2 ∧ d4_6 1 = 0 ∧ d4_6 2 = 3 ∧ d4_6 3 = 1) ∧
    (d4_7 0 = 2 ∧ d4_7 1 = 3 ∧ d4_7 2 = 1 ∧ d4_7 3 = 0) ∧
    (d4_8 0 = 3 ∧ d4_8 1 = 2 ∧ d4_8 2 = 0 ∧ d4_8 3 = 1) := by decide

lemma sum_derangementsFin_four {R : Type*} [CommRing R] (K : Fin 4 → Fin 4 → R)
    (hsym : ∀ i j : Fin 4, K i j = K j i) :
    (∑ σ ∈ derangementsFin 4, ∏ i : Fin 4, K (σ i) i) =
      (K 1 0 ^ 2 * K 3 2 ^ 2 + K 2 0 ^ 2 * K 3 1 ^ 2 + K 3 0 ^ 2 * K 2 1 ^ 2) +
      2 * (K 1 0 * K 2 1 * K 3 2 * K 3 0 +
           K 1 0 * K 3 1 * K 3 2 * K 2 0 +
           K 2 0 * K 2 1 * K 3 1 * K 3 0) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := d4_vals
  rw [derangementsFin_four_eq, List.sum_toFinset _ derang4List_nodup]
  simp only [derang4List, List.map, List.sum_cons, List.sum_nil, add_zero, Fin.prod_univ_four]
  simp only [v0.1, v0.2.1, v0.2.2.1, v0.2.2.2,
    v1.1, v1.2.1, v1.2.2.1, v1.2.2.2,
    v2.1, v2.2.1, v2.2.2.1, v2.2.2.2,
    v3.1, v3.2.1, v3.2.2.1, v3.2.2.2,
    v4.1, v4.2.1, v4.2.2.1, v4.2.2.2,
    v5.1, v5.2.1, v5.2.2.1, v5.2.2.2,
    v6.1, v6.2.1, v6.2.2.1, v6.2.2.2,
    v7.1, v7.2.1, v7.2.2.1, v7.2.2.2,
    v8.1, v8.2.1, v8.2.2.1, v8.2.2.2]
  rw [hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
  ring

lemma derangementKernel_four_eq {Δ : ℝ} (hΔ : 0 < Δ) (x : SpacetimeN 4) :
    let g01 := klEuclidKernel Δ hΔ (x 1 - x 0)
    let g02 := klEuclidKernel Δ hΔ (x 2 - x 0)
    let g03 := klEuclidKernel Δ hΔ (x 3 - x 0)
    let g12 := klEuclidKernel Δ hΔ (x 2 - x 1)
    let g13 := klEuclidKernel Δ hΔ (x 3 - x 1)
    let g23 := klEuclidKernel Δ hΔ (x 3 - x 2)
    derangementKernel Δ hΔ 4 x =
      (g01 ^ 2 * g23 ^ 2 + g02 ^ 2 * g13 ^ 2 + g03 ^ 2 * g12 ^ 2) +
      2 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03) := by
  intro g01 g02 g03 g12 g13 g23
  unfold derangementKernel
  exact sum_derangementsFin_four (fun i j ↦ klEuclidKernel Δ hΔ (x i - x j)) fun i j ↦ by
    have hneg : x i - x j = -(x j - x i) := by abel
    rw [hneg, klEuclidKernel_neg hΔ]

private lemma integrable_quad_fourLegs {Δ : ℝ} (hΔ : 0 < Δ) (T : SeparatedTestQuadruple4D)
    (u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ : Fin 4)
    (h0 : u₀ ≠ v₀) (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (h3 : u₃ ≠ v₃) :
    Integrable (fun x : SpacetimeN 4 ↦
      (∏ k : Fin 4, T.f k (x k)) *
        (klEuclidKernel Δ hΔ (x u₀ - x v₀) * klEuclidKernel Δ hΔ (x u₁ - x v₁) *
          klEuclidKernel Δ hΔ (x u₂ - x v₂) * klEuclidKernel Δ hΔ (x u₃ - x v₃))) volume := by
  let F₄ : OffDiagSchwartzSubmodule 4 := T.subProd (Function.Embedding.refl (Fin 4))
  have hF₄_eq : ∀ x : SpacetimeN 4, F₄.1 x = ∏ k : Fin 4, T.f k (x k) := fun _ ↦ rfl
  have hsep₄ : IsOffDiagWithSep 4 T.δ T.R F₄.1 :=
    schwartzProdOfCpt_isOffDiagWithSep 4 (fun k ↦ T.f k) T.hδ T.hR
      (fun k v hv ↦ T.hf_bdd k v hv) (fun i j hij u v hu hv ↦ T.hf_sep i j hij u v hu hv)
  let sShell := Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D 4 T.δ
  have hs_meas := Aperanton.OffDiagSchwingerCompactness4D.measurableSet_offDiagShell4D 4 T.δ
  let legProd : SpacetimeN 4 → ℂ := fun x ↦
    klEuclidKernel Δ hΔ (x u₀ - x v₀) * klEuclidKernel Δ hΔ (x u₁ - x v₁) *
      klEuclidKernel Δ hΔ (x u₂ - x v₂) * klEuclidKernel Δ hΔ (x u₃ - x v₃)
  have hcont : ContinuousOn legProd sShell :=
    (((continuousOn_klLeg hΔ T.hδ u₀ v₀ h0).mul (continuousOn_klLeg hΔ T.hδ u₁ v₁ h1)).mul
      (continuousOn_klLeg hΔ T.hδ u₂ v₂ h2)).mul (continuousOn_klLeg hΔ T.hδ u₃ v₃ h3)
  let g_ind : SpacetimeN 4 → ℂ := sShell.indicator legProd
  have hg_meas : AEStronglyMeasurable g_ind volume :=
    (aestronglyMeasurable_indicator_iff hs_meas).mpr (hcont.aestronglyMeasurable hs_meas)
  let B : ℝ := (32 / Δ) * T.δ ^ (-3 : ℤ)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (zpow_pos T.hδ _).le
  have hdom : Integrable (fun x : SpacetimeN 4 ↦ B ^ 4 * ‖F₄.1 x‖) volume :=
    (F₄.1.integrable (μ := volume)).norm.const_mul (B ^ 4)
  have heq : (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) * legProd x) =
      fun x : SpacetimeN 4 ↦ F₄.1 x * g_ind x := by
    funext x
    rw [← hF₄_eq x]
    by_cases hFx : F₄.1 x = 0
    · simp [hFx]
    · have hx_in := Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep₄ hFx
      dsimp [g_ind]
      rw [Set.indicator_of_mem hx_in]
  rw [heq]
  refine hdom.mono' (F₄.1.continuous.aestronglyMeasurable.mul hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hFx : F₄.1 x = 0
  · simp [hFx]
  · have hx_in := Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep₄ hFx
    dsimp [g_ind]
    rw [Set.indicator_of_mem hx_in, norm_mul, mul_comm (B ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    dsimp [legProd]
    rw [norm_mul, norm_mul, norm_mul]
    have b0 := norm_klEuclidKernel_le_inv_cube hΔ T.hδ (hx_in u₀ v₀ h0)
    have b1 := norm_klEuclidKernel_le_inv_cube hΔ T.hδ (hx_in u₁ v₁ h1)
    have b2 := norm_klEuclidKernel_le_inv_cube hΔ T.hδ (hx_in u₂ v₂ h2)
    have b3 := norm_klEuclidKernel_le_inv_cube hΔ T.hδ (hx_in u₃ v₃ h3)
    calc ‖klEuclidKernel Δ hΔ (x u₀ - x v₀)‖ * ‖klEuclidKernel Δ hΔ (x u₁ - x v₁)‖ *
          ‖klEuclidKernel Δ hΔ (x u₂ - x v₂)‖ * ‖klEuclidKernel Δ hΔ (x u₃ - x v₃)‖
        ≤ B * B * B * B :=
          mul_le_mul (mul_le_mul (mul_le_mul b0 b1 (norm_nonneg _) hB_nn) b2
            (norm_nonneg _) (mul_nonneg hB_nn hB_nn)) b3
            (norm_nonneg _) (mul_nonneg (mul_nonneg hB_nn hB_nn) hB_nn)
      _ = B ^ 4 := by ring

/-- Fubini factorization of two disjoint 2-point `derangementSchwinger` evaluations into one
    4-point integral on `SpacetimeN 4`. -/
private lemma subProd_pair_mul_of_disj {Δ : ℝ} (hΔ : 0 < Δ) (T : SeparatedTestQuadruple4D)
    (ι₁ ι₂ : Fin 2 ↪ Fin 4) (hdisj : ∀ i j : Fin 2, ι₁ i ≠ ι₂ j) :
    derangementSchwinger Δ hΔ 2 (T.subProd ι₁) * derangementSchwinger Δ hΔ 2 (T.subProd ι₂) =
      ∫ x : SpacetimeN 4,
        (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x (ι₁ 1) - x (ι₁ 0)) ^ 2 *
            klEuclidKernel Δ hΔ (x (ι₂ 1) - x (ι₂ 0)) ^ 2) := by
  let f4 : Fin 4 → Fin 4 := ![ι₁ 0, ι₁ 1, ι₂ 0, ι₂ 1]
  have hinj : Function.Injective f4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f4] at hij
    · rfl
    · exact absurd (ι₁.injective hij) (by decide)
    · exact (hdisj 0 0 hij).elim
    · exact (hdisj 0 1 hij).elim
    · exact absurd (ι₁.injective hij) (by decide)
    · rfl
    · exact (hdisj 1 0 hij).elim
    · exact (hdisj 1 1 hij).elim
    · exact (hdisj 0 0 hij.symm).elim
    · exact (hdisj 1 0 hij.symm).elim
    · rfl
    · exact absurd (ι₂.injective hij) (by decide)
    · exact (hdisj 0 1 hij.symm).elim
    · exact (hdisj 1 1 hij.symm).elim
    · exact absurd (ι₂.injective hij) (by decide)
    · rfl
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f4 ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hπ0 : π 0 = ι₁ 0 := rfl
  have hπ1 : π 1 = ι₁ 1 := rfl
  have hπ2 : π 2 = ι₂ 0 := rfl
  have hπ3 : π 3 = ι₂ 1 := rfl
  change (∫ u : SpacetimeN 2, (T.subProd ι₁).1 u * derangementKernel Δ hΔ 2 u) *
      (∫ v : SpacetimeN 2, (T.subProd ι₂).1 v * derangementKernel Δ hΔ 2 v) = _
  rw [← MeasureTheory.integral_prod_mul]
  let eSum : SpacetimeN 2 × SpacetimeN 2 ≃ᵐ (Fin 2 ⊕ Fin 2 → Spacetime4) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ Spacetime4)).symm
  let eFin : (Fin 2 ⊕ Fin 2 → Spacetime4) ≃ᵐ SpacetimeN 4 :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2))
  let split4 : SpacetimeN 2 × SpacetimeN 2 ≃ᵐ SpacetimeN 4 := eSum.trans eFin
  have hmp_split : MeasurePreserving split4 (volume.prod volume) volume := by
    have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 ↦ Spacetime4)
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2))
    exact h2.comp h1
  have hsplit_val : ∀ p : SpacetimeN 2 × SpacetimeN 2,
      split4 p 0 = p.1 0 ∧ split4 p 1 = p.1 1 ∧ split4 p 2 = p.2 0 ∧ split4 p 3 = p.2 1 := by
    intro p
    have s0 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inl 0)
    have s1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inl 1)
    have s2 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inr 0)
    have s3 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inr 1)
    exact ⟨s0, s1, s2, s3⟩
  rw [← integral_permEquivN_eq 4 π⁻¹]
  rw [← hmp_split.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  obtain ⟨s0, s1, s2, s3⟩ := hsplit_val p
  have hT1 : (T.subProd ι₁).1 p.1 = T.f (ι₁ 0) (p.1 0) * T.f (ι₁ 1) (p.1 1) := by
    dsimp [SeparatedTestQuadruple4D.subProd]
    exact Fin.prod_univ_two _
  have hT2 : (T.subProd ι₂).1 p.2 = T.f (ι₂ 0) (p.2 0) * T.f (ι₂ 1) (p.2 1) := by
    dsimp [SeparatedTestQuadruple4D.subProd]
    exact Fin.prod_univ_two _
  dsimp only [Function.comp_apply]
  rw [hT1, hT2, derangementKernel_two hΔ p.1, derangementKernel_two hΔ p.2]
  have hπ_inv : ∀ u : Fin 4, (π⁻¹ : Equiv.Perm (Fin 4)) (π u) = u :=
    fun u ↦ Equiv.Perm.inv_def π ▸ π.symm_apply_apply u
  have hp0 : split4 p (π⁻¹ (ι₁ 0)) = p.1 0 := by rw [← hπ0, hπ_inv, s0]
  have hp1 : split4 p (π⁻¹ (ι₁ 1)) = p.1 1 := by rw [← hπ1, hπ_inv, s1]
  have hp2 : split4 p (π⁻¹ (ι₂ 0)) = p.2 0 := by rw [← hπ2, hπ_inv, s2]
  have hp3 : split4 p (π⁻¹ (ι₂ 1)) = p.2 1 := by rw [← hπ3, hπ_inv, s3]
  have hprod_π : (∏ k : Fin 4, T.f k (permEquivN 4 π⁻¹ (split4 p) k)) =
      T.f (ι₁ 0) (p.1 0) * T.f (ι₁ 1) (p.1 1) * T.f (ι₂ 0) (p.2 0) * T.f (ι₂ 1) (p.2 1) := by
    rw [← Equiv.prod_comp π (fun k : Fin 4 ↦ T.f k (permEquivN 4 π⁻¹ (split4 p) k))]
    rw [Fin.prod_univ_four]
    simp only [permEquivN_apply', hπ_inv, hπ0, hπ1, hπ2, hπ3, s0, s1, s2, s3]
    rw [hp0, hp1, hp2, hp3]
  change (T.f (ι₁ 0) (p.1 0) * T.f (ι₁ 1) (p.1 1) * klEuclidKernel Δ hΔ (p.1 1 - p.1 0) ^ 2) *
      (T.f (ι₂ 0) (p.2 0) * T.f (ι₂ 1) (p.2 1) * klEuclidKernel Δ hΔ (p.2 1 - p.2 0) ^ 2) =
    (∏ k : Fin 4, T.f k (permEquivN 4 π⁻¹ (split4 p) k)) *
      (klEuclidKernel Δ hΔ (split4 p (π⁻¹ (ι₁ 1)) - split4 p (π⁻¹ (ι₁ 0))) ^ 2 *
        klEuclidKernel Δ hΔ (split4 p (π⁻¹ (ι₂ 1)) - split4 p (π⁻¹ (ι₂ 0))) ^ 2)
  rw [hprod_π, hp0, hp1, hp2, hp3]
  ring

/-- **EXACT 4-CYCLE INTEGRAL FORMULA FOR `ursellCumulant4 (derangementSchwinger Δ hΔ)` (`P3b`):**
    On every `SeparatedTestQuadruple4D`, the three disconnected `(2, 2)` pairings cancel out of
    `derangementSchwinger Δ hΔ 4`, leaving `2` times the integral of the three connected 4-cycles. -/
theorem ursellCumulant4_derangementSchwinger_eq {Δ : ℝ} (hΔ : 0 < Δ)
    (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 (derangementSchwinger Δ hΔ) T =
      2 * ∫ x : SpacetimeN 4,
        (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 1 - x 0) * klEuclidKernel Δ hΔ (x 2 - x 1) *
             klEuclidKernel Δ hΔ (x 3 - x 2) * klEuclidKernel Δ hΔ (x 3 - x 0) +
           klEuclidKernel Δ hΔ (x 1 - x 0) * klEuclidKernel Δ hΔ (x 3 - x 1) *
             klEuclidKernel Δ hΔ (x 3 - x 2) * klEuclidKernel Δ hΔ (x 2 - x 0) +
           klEuclidKernel Δ hΔ (x 2 - x 0) * klEuclidKernel Δ hΔ (x 2 - x 1) *
             klEuclidKernel Δ hΔ (x 3 - x 1) * klEuclidKernel Δ hΔ (x 3 - x 0)) := by
  have hS1 : ∀ F : OffDiagSchwartzSubmodule 1, derangementSchwinger Δ hΔ 1 F = 0 := fun F ↦ by
    change (∫ x : SpacetimeN 1, F.1 x * derangementKernel Δ hΔ 1 x) = 0
    simp [derangementKernel_one]
  unfold ursellCumulant4 ursellPoly4
  simp only [hS1, zero_mul, mul_zero, add_zero, sub_zero]
  rw [subProd_pair_mul_of_disj hΔ T _ _ (by decide),
      subProd_pair_mul_of_disj hΔ T _ _ (by decide),
      subProd_pair_mul_of_disj hΔ T _ _ (by decide)]
  have hF4_eq : ∀ x : SpacetimeN 4,
      (T.subProd (Function.Embedding.refl (Fin 4))).1 x = ∏ k : Fin 4, T.f k (x k) := fun _ ↦ rfl
  have hS4 : derangementSchwinger Δ hΔ 4 (T.subProd (Function.Embedding.refl (Fin 4))) =
      ∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) * derangementKernel Δ hΔ 4 x := by
    change (∫ x : SpacetimeN 4, (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
      derangementKernel Δ hΔ 4 x) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hF4_eq x]
  rw [hS4]
  have hi_p1 : Integrable (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 1 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 2) ^ 2)) volume := by
    refine (integrable_quad_fourLegs hΔ T 1 0 1 0 3 2 3 2
      (by decide) (by decide) (by decide) (by decide)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hi_p2 : Integrable (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 2 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 1) ^ 2)) volume := by
    refine (integrable_quad_fourLegs hΔ T 2 0 2 0 3 1 3 1
      (by decide) (by decide) (by decide) (by decide)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hi_p3 : Integrable (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 3 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 2 - x 1) ^ 2)) volume := by
    refine (integrable_quad_fourLegs hΔ T 3 0 3 0 2 1 2 1
      (by decide) (by decide) (by decide) (by decide)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hi_s4 : Integrable (fun x : SpacetimeN 4 ↦
      (∏ k : Fin 4, T.f k (x k)) * derangementKernel Δ hΔ 4 x) volume := by
    refine (integrable_mul_derangementKernel hΔ 4
      (T.subProd (Function.Embedding.refl (Fin 4)))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hF4_eq x]
  have hi_12 : Integrable (fun a : SpacetimeN 4 ↦
      (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 1 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 2) ^ 2) +
      (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 2 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 1) ^ 2)) volume :=
    hi_p1.add hi_p2
  have hi_123 : Integrable (fun a : SpacetimeN 4 ↦
      ((∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 1 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 2) ^ 2) +
       (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 2 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 1) ^ 2)) +
      (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 3 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 2 - a 1) ^ 2)) volume :=
    hi_12.add hi_p3
  change (∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) * derangementKernel Δ hΔ 4 x) -
      (((∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 1 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 2) ^ 2)) +
        (∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 2 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 1) ^ 2))) +
       (∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 3 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 2 - x 1) ^ 2))) = _
  rw [← integral_add hi_p1 hi_p2, ← integral_add hi_12 hi_p3,
      ← integral_sub hi_s4 hi_123, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [derangementKernel_four_eq hΔ x]
  ring

/-- **NON-VANISHING 4-POINT URSELL CUMULANT (`derangementSchwinger_ursell4_ne_zero`, `P3b`):**
    For every `Δ > 0`, there exists a `SeparatedTestQuadruple4D` on which
    `ursellCumulant4 (derangementSchwinger Δ hΔ) T ≠ 0` (in fact `0 < (...).re`). -/
theorem derangementSchwinger_ursell4_ne_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ T : SeparatedTestQuadruple4D, ursellCumulant4 (derangementSchwinger Δ hΔ) T ≠ 0 := by
  let c : Fin 4 → Spacetime4 := fun k ↦ Pi.single 0 (3 * (k.1 : ℝ))
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : (0 : ℝ) < 14 := by norm_num
  let f : Fin 4 → SchwartzMap Spacetime4 ℂ := fun k ↦ cubeBump4D (1 / 2) hr (c k)
  have hf_bdd : ∀ k : Fin 4, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ 14 ^ 2 := by
    intro k v hv
    have hc : ∀ μ : Fin 4, |v μ - c k μ| < (1 / 2 : ℝ) :=
      cubeBump4DRaw_coord_lt_of_ne_zero hr hv
    have hv0 : |v 0| ≤ 12 + 1 / 2 := by
      have h0 := abs_lt.mp (hc 0)
      have hk : (k.1 : ℝ) ≤ 4 := by exact_mod_cast k.2.le
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
      simp only [c, Pi.single_eq_same] at h0
      rw [abs_le]; constructor <;> linarith
    have hv1 : |v 1| ≤ (1 / 2 : ℝ) := by
      have h1 := abs_lt.mp (hc 1)
      simp only [c, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)] at h1
      rw [abs_le]; constructor <;> linarith
    have hv2 : |v 2| ≤ (1 / 2 : ℝ) := by
      have h2 := abs_lt.mp (hc 2)
      simp only [c, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)] at h2
      rw [abs_le]; constructor <;> linarith
    have hv3 : |v 3| ≤ (1 / 2 : ℝ) := by
      have h3 := abs_lt.mp (hc 3)
      simp only [c, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h3
      rw [abs_le]; constructor <;> linarith
    rw [euclidNormSq4_eq]
    have hs0 : (v 0) ^ 2 ≤ (25 / 2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 25 / 2)]; linarith)
    have hs1 : (v 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    have hs2 : (v 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    have hs3 : (v 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    nlinarith
  have hf_sep : ∀ i j : Fin 4, i ≠ j → ∀ u v : Spacetime4,
      f i u ≠ 0 → f j v ≠ 0 → (1 : ℝ) ^ 2 ≤ euclidNormSq4 (u - v) := by
    intro i j hij u v hu hv
    have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0)
    have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
    simp only [c, Pi.single_eq_same] at hu0 hv0
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hgap : (1 : ℝ) ≤ |u 0 - v 0| := by
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hsq0 : (1 : ℝ) ^ 2 ≤ (u 0 - v 0) ^ 2 := sq_le_sq.mpr (by simpa using hgap)
    rw [euclidNormSq4_eq]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
  let T₀ : SeparatedTestQuadruple4D :=
    { δ := 1
      R := 14
      hδ := one_pos
      hR := hR
      f := f
      hf_bdd := hf_bdd
      hf_sep := hf_sep }
  refine ⟨T₀, fun hzero ↦ ?_⟩
  suffices hre_pos : 0 < (ursellCumulant4 (derangementSchwinger Δ hΔ) T₀).re by
    rw [hzero, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  rw [ursellCumulant4_derangementSchwinger_eq hΔ T₀]
  let klClamp : Fin 4 → Fin 4 → SpacetimeN 4 → ℝ := fun i j x ↦
    ((klConeKernel Δ hΔ).tubeFn (fun _ : Fin 1 ↦
      ![Complex.I * ((Real.sqrt (max 1 (euclidNormSq4 (x i - x j))) : ℝ) : ℂ), 0, 0, 0])).re
  have hklClamp_cont : ∀ i j : Fin 4, Continuous (klClamp i j) := fun i j ↦ by
    let emb : SpacetimeN 4 → (Fin 1 → Fin 4 → ℂ) := fun x _ ↦
      ![Complex.I * ((Real.sqrt (max 1 (euclidNormSq4 (x i - x j))) : ℝ) : ℂ), 0, 0, 0]
    have hemb_c : Continuous emb := by
      refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
      fin_cases μ <;> dsimp [emb, euclidNormSq4] <;> fun_prop
    refine Complex.continuous_re.comp
      ((klConeKernel Δ hΔ).tubeFn_differentiableOn.continuousOn.comp_continuous hemb_c ?_)
    intro x q; fin_cases q
    have hr1 : 0 < Real.sqrt (max 1 (euclidNormSq4 (x i - x j))) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
    have him : imVec4 (emb x 0) = ![Real.sqrt (max 1 (euclidNormSq4 (x i - x j))), 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp [emb, imVec4]
    rw [him]
    refine ⟨by simp [hr1], ?_⟩
    rw [minkowskiSq4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_pos hr1
  have hklClamp_pos : ∀ (i j : Fin 4) (x : SpacetimeN 4), 0 < klClamp i j x := fun i j x ↦ by
    let r := Real.sqrt (max 1 (euclidNormSq4 (x i - x j)))
    have hr1 : 0 < r ^ 2 := by
      dsimp [r]; rw [Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    let v_r : Spacetime4 := ![r, 0, 0, 0]
    have hvr_sq : euclidNormSq4 v_r = max 1 (euclidNormSq4 (x i - x j)) := by
      rw [euclidNormSq4_eq]; simp [v_r, r]
    have hvr_pos : 0 < euclidNormSq4 v_r := by
      rw [hvr_sq]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
    have heq : klClamp i j x = (klEuclidKernel Δ hΔ v_r).re := by
      dsimp [klClamp, klEuclidKernel]
      rw [hvr_sq]
    rw [heq]
    exact klEuclidKernel_re_pos hΔ hvr_pos
  let w4 : SpacetimeN 4 → ℝ := fun x ↦
    2 * (∏ k : Fin 4, (f k (x k)).re) *
      (klClamp 1 0 x * klClamp 2 1 x * klClamp 3 2 x * klClamp 3 0 x +
       klClamp 1 0 x * klClamp 3 1 x * klClamp 3 2 x * klClamp 2 0 x +
       klClamp 2 0 x * klClamp 2 1 x * klClamp 3 1 x * klClamp 3 0 x)
  let cycC : SpacetimeN 4 → ℂ := fun x ↦
    (∏ k : Fin 4, T₀.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 1 - x 0) * klEuclidKernel Δ hΔ (x 2 - x 1) *
         klEuclidKernel Δ hΔ (x 3 - x 2) * klEuclidKernel Δ hΔ (x 3 - x 0) +
       klEuclidKernel Δ hΔ (x 1 - x 0) * klEuclidKernel Δ hΔ (x 3 - x 1) *
         klEuclidKernel Δ hΔ (x 3 - x 2) * klEuclidKernel Δ hΔ (x 2 - x 0) +
       klEuclidKernel Δ hΔ (x 2 - x 0) * klEuclidKernel Δ hΔ (x 2 - x 1) *
         klEuclidKernel Δ hΔ (x 3 - x 1) * klEuclidKernel Δ hΔ (x 3 - x 0))
  have hpt : ∀ x : SpacetimeN 4, (2 : ℂ) * cycC x = ((w4 x : ℝ) : ℂ) := by
    intro x
    have hf_re : ∀ k : Fin 4, T₀.f k (x k) = (((f k (x k)).re : ℝ) : ℂ) := fun k ↦
      Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr (c k) (x k))
    have hprod_re : (∏ k : Fin 4, T₀.f k (x k)) = (((∏ k : Fin 4, (f k (x k)).re) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ hf_re k
    by_cases h0 : (∏ k : Fin 4, (f k (x k)).re) = 0
    · dsimp [cycC, w4]
      rw [hprod_re, h0, Complex.ofReal_zero, zero_mul, mul_zero, mul_zero, zero_mul,
        Complex.ofReal_zero]
    · have hfnz : ∀ k : Fin 4, f k (x k) ≠ 0 := fun k hk ↦ h0 <|
        Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.zero_re])
      have hkl_eq : ∀ i j : Fin 4, i ≠ j →
          klEuclidKernel Δ hΔ (x i - x j) = ((klClamp i j x : ℝ) : ℂ) := fun i j hij ↦ by
        have hsep : 1 ≤ euclidNormSq4 (x i - x j) := by
          simpa using hf_sep i j hij (x i) (x j) (hfnz i) (hfnz j)
        have hpos_d : 0 < euclidNormSq4 (x i - x j) := lt_of_lt_of_le one_pos hsep
        have hre_c : klEuclidKernel Δ hΔ (x i - x j) = ((klEuclidKernel Δ hΔ (x i - x j)).re : ℂ) :=
          Complex.ext rfl (klEuclidKernel_im_eq_zero hΔ hpos_d)
        have hcl : klClamp i j x = (klEuclidKernel Δ hΔ (x i - x j)).re := by
          dsimp [klClamp, klEuclidKernel]
          rw [max_eq_right hsep]
        rw [hcl, ← hre_c]
      dsimp [cycC, w4]
      rw [hprod_re,
          hkl_eq 1 0 (by decide), hkl_eq 2 1 (by decide), hkl_eq 3 2 (by decide),
          hkl_eq 3 0 (by decide), hkl_eq 3 1 (by decide), hkl_eq 2 0 (by decide)]
      push_cast; ring
  have hint_cyc : Integrable cycC volume := by
    have i1 := integrable_quad_fourLegs hΔ T₀ 1 0 2 1 3 2 3 0
      (by decide) (by decide) (by decide) (by decide)
    have i2 := integrable_quad_fourLegs hΔ T₀ 1 0 3 1 3 2 2 0
      (by decide) (by decide) (by decide) (by decide)
    have i3 := integrable_quad_fourLegs hΔ T₀ 2 0 2 1 3 1 3 0
      (by decide) (by decide) (by decide) (by decide)
    refine ((i1.add i2).add i3).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [cycC, Pi.add_apply]; ring
  have hint_2cyc : Integrable (fun x : SpacetimeN 4 ↦ (2 : ℂ) * cycC x) volume :=
    hint_cyc.const_mul 2
  have hint_w4 : Integrable w4 volume := by
    refine (Complex.reCLM.integrable_comp hint_2cyc).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change ((2 : ℂ) * cycC x).re = w4 x
    rw [hpt x, Complex.ofReal_re]
  change 0 < ((2 : ℂ) * ∫ x : SpacetimeN 4, cycC x).re
  rw [← integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hre_comm := (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_w4)).symm
  dsimp only [Complex.reCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hre_comm
  rw [hre_comm]
  have hw4_cont : Continuous w4 := by
    have hfp : Continuous (fun x : SpacetimeN 4 ↦ ∏ k : Fin 4, (f k (x k)).re) :=
      continuous_finsetProd _ fun k _ ↦
        (Complex.continuous_re.comp (f k).continuous).comp (continuous_apply k)
    refine (continuous_const.mul hfp).mul ?_
    exact (((((hklClamp_cont 1 0).mul (hklClamp_cont 2 1)).mul (hklClamp_cont 3 2)).mul
      (hklClamp_cont 3 0)).add
      ((((hklClamp_cont 1 0).mul (hklClamp_cont 3 1)).mul (hklClamp_cont 3 2)).mul
        (hklClamp_cont 2 0))).add
      ((((hklClamp_cont 2 0).mul (hklClamp_cont 2 1)).mul (hklClamp_cont 3 1)).mul
        (hklClamp_cont 3 0))
  have hw4_nn : ∀ x : SpacetimeN 4, 0 ≤ w4 x := fun x ↦ by
    dsimp [w4]
    have hfp_nn : 0 ≤ ∏ k : Fin 4, (f k (x k)).re :=
      Finset.prod_nonneg fun k _ ↦ cubeBump4D_re_nonneg (1 / 2) hr (c k) (x k)
    have p10 := (hklClamp_pos 1 0 x).le
    have p21 := (hklClamp_pos 2 1 x).le
    have p32 := (hklClamp_pos 3 2 x).le
    have p30 := (hklClamp_pos 3 0 x).le
    have p31 := (hklClamp_pos 3 1 x).le
    have p20 := (hklClamp_pos 2 0 x).le
    positivity
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := c) hw4_cont hint_w4 hw4_nn ?_
  dsimp [w4]
  have hfp_pos : 0 < ∏ k : Fin 4, (f k (c k)).re :=
    Finset.prod_pos fun k _ ↦ cubeBump4D_re_center_pos (1 / 2) hr (c k)
  have p10 := hklClamp_pos 1 0 c
  have p21 := hklClamp_pos 2 1 c
  have p32 := hklClamp_pos 3 2 c
  have p30 := hklClamp_pos 3 0 c
  have p31 := hklClamp_pos 3 1 c
  have p20 := hklClamp_pos 2 0 c
  exact (by positivity : 0 < 2 * (∏ k : Fin 4, (f k (c k)).re) *
    (klClamp 1 0 c * klClamp 2 1 c * klClamp 3 2 c * klClamp 3 0 c +
     klClamp 1 0 c * klClamp 3 1 c * klClamp 3 2 c * klClamp 2 0 c +
     klClamp 2 0 c * klClamp 2 1 c * klClamp 3 1 c * klClamp 3 0 c)).ne'

/-! ### Two-Sided Control (`P4`): Disconnected Involution Family Has `ursellCumulant4 = 0` -/

/-- Fixed-point-free involutions of `Fin n` (retaining `(2, 2)` pairings while dropping 4-cycles). -/
def fpfInvolutionsFin (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ (∀ i : Fin n, σ i ≠ i) ∧ σ * σ = 1

/-- Disconnected pair-contraction kernel (retaining only fixed-point-free involutions). -/
def disconnectedPairKernel (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) (x : SpacetimeN n) : ℂ :=
  ∑ σ ∈ fpfInvolutionsFin n, ∏ i : Fin n, klEuclidKernel Δ hΔ (x (σ i) - x i)

lemma continuousOn_disconnectedPairKernel {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (disconnectedPairKernel Δ hΔ n)
      (Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ) := by
  unfold disconnectedPairKernel
  exact continuousOn_finsetSum _ fun σ hσ ↦ continuousOn_finsetProd _ fun i _ ↦
    continuousOn_klLeg hΔ hδ (σ i) i ((Finset.mem_filter.mp hσ).2.1 i)

lemma norm_disconnectedPairKernel_le_shell {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x : SpacetimeN n} (hx : x ∈ Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ) :
    ‖disconnectedPairKernel Δ hΔ n x‖ ≤
      (Nat.factorial n : ℝ) * ((32 / Δ) * δ ^ (-3 : ℤ)) ^ n := by
  let B : ℝ := (32 / Δ) * δ ^ (-3 : ℤ)
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (zpow_pos hδ _).le
  calc ‖disconnectedPairKernel Δ hΔ n x‖
      ≤ ∑ σ ∈ fpfInvolutionsFin n, ‖∏ i : Fin n, klEuclidKernel Δ hΔ (x (σ i) - x i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ ∈ fpfInvolutionsFin n, B ^ n := by
        refine Finset.sum_le_sum fun σ hσ ↦ ?_
        have hprod_le : (∏ i : Fin n, ‖klEuclidKernel Δ hΔ (x (σ i) - x i)‖) ≤
            ∏ _i : Fin n, B := by
          gcongr with i _
          exact norm_klEuclidKernel_le_inv_cube hΔ hδ (hx (σ i) i ((Finset.mem_filter.mp hσ).2.1 i))
        rw [norm_prod]
        exact hprod_le.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    _ = ((fpfInvolutionsFin n).card : ℝ) * B ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.factorial n : ℝ) * B ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB_nn n)
        have hsub : (fpfInvolutionsFin n).card ≤ Nat.factorial n := by
          calc (fpfInvolutionsFin n).card
              ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_filter_le _ _
            _ = Fintype.card (Equiv.Perm (Fin n)) := rfl
            _ = Nat.factorial n := (Fintype.card_perm).trans (by rw [Fintype.card_fin])
        exact_mod_cast hsub

lemma integrable_mul_disconnectedPairKernel {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ)
    (F : OffDiagSchwartzSubmodule n) :
    Integrable (fun x : SpacetimeN n ↦ F.1 x * disconnectedPairKernel Δ hΔ n x) volume := by
  obtain ⟨δ, R, hsep⟩ := F.2
  have hδ := hsep.1
  let sShell := Aperanton.OffDiagSchwingerCompactness4D.offDiagShell4D n δ
  have hs_meas := Aperanton.OffDiagSchwingerCompactness4D.measurableSet_offDiagShell4D n δ
  let g_ind : SpacetimeN n → ℂ := sShell.indicator (disconnectedPairKernel Δ hΔ n)
  have hg_meas : AEStronglyMeasurable g_ind volume :=
    (aestronglyMeasurable_indicator_iff hs_meas).mpr
      ((continuousOn_disconnectedPairKernel hΔ n hδ).aestronglyMeasurable hs_meas)
  let M : ℝ := (Nat.factorial n : ℝ) * ((32 / Δ) * δ ^ (-3 : ℤ)) ^ n
  have hdom : Integrable (fun x : SpacetimeN n ↦ M * ‖F.1 x‖) volume :=
    (F.1.integrable (μ := volume)).norm.const_mul M
  have heq : (fun x : SpacetimeN n ↦ F.1 x * disconnectedPairKernel Δ hΔ n x) =
      fun x : SpacetimeN n ↦ F.1 x * g_ind x := by
    funext x
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · have hx_in := Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep hFx
      dsimp [g_ind]; rw [Set.indicator_of_mem hx_in]
  rw [heq]
  refine hdom.mono' (F.1.continuous.aestronglyMeasurable.mul hg_meas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hFx : F.1 x = 0
  · simp [hFx]
  · have hx_in := Aperanton.OffDiagSchwingerCompactness4D.mem_offDiagShell4D_of_sep hsep hFx
    dsimp [g_ind]
    rw [Set.indicator_of_mem hx_in, norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_disconnectedPairKernel_le_shell hΔ n hδ hx_in) (norm_nonneg _)

/-- Disconnected fixed-point-free involution Schwinger family (dropping the 4-cycles). -/
def disconnectedPairSchwinger (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) :
    OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN n, F.1 x * disconnectedPairKernel Δ hΔ n x
  map_add' F₁ F₂ := by
    have heq : (fun x : SpacetimeN n ↦ (F₁ + F₂).1 x * disconnectedPairKernel Δ hΔ n x) =
        fun x : SpacetimeN n ↦
          F₁.1 x * disconnectedPairKernel Δ hΔ n x + F₂.1 x * disconnectedPairKernel Δ hΔ n x := by
      funext x; change (F₁.1 x + F₂.1 x) * _ = _; ring
    rw [heq]
    exact integral_add (integrable_mul_disconnectedPairKernel hΔ n F₁)
      (integrable_mul_disconnectedPairKernel hΔ n F₂)
  map_smul' c F := by
    have heq : (fun x : SpacetimeN n ↦ (c • F).1 x * disconnectedPairKernel Δ hΔ n x) =
        fun x : SpacetimeN n ↦ c * (F.1 x * disconnectedPairKernel Δ hΔ n x) := by
      funext x; change (c * F.1 x) * _ = _; ring
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [heq, integral_const_mul]

private def fpfInv4List : List (Equiv.Perm (Fin 4)) := [d4_0, d4_1, d4_2]
private lemma fpfInvolutionsFin_four_eq : fpfInvolutionsFin 4 = fpfInv4List.toFinset := by decide
private lemma fpfInv4List_nodup : fpfInv4List.Nodup := by decide

private lemma disconnectedPairKernel_four_eq {Δ : ℝ} (hΔ : 0 < Δ) (x : SpacetimeN 4) :
    disconnectedPairKernel Δ hΔ 4 x =
      klEuclidKernel Δ hΔ (x 1 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 2) ^ 2 +
      klEuclidKernel Δ hΔ (x 2 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 1) ^ 2 +
      klEuclidKernel Δ hΔ (x 3 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 2 - x 1) ^ 2 := by
  obtain ⟨v0, v1, v2, _⟩ := d4_vals
  unfold disconnectedPairKernel
  rw [fpfInvolutionsFin_four_eq, List.sum_toFinset _ fpfInv4List_nodup]
  simp only [fpfInv4List, List.map, List.sum_cons, List.sum_nil, add_zero, Fin.prod_univ_four]
  simp only [v0.1, v0.2.1, v0.2.2.1, v0.2.2.2,
    v1.1, v1.2.1, v1.2.2.1, v1.2.2.2,
    v2.1, v2.2.1, v2.2.2.1, v2.2.2.2]
  have s01 : klEuclidKernel Δ hΔ (x 0 - x 1) = klEuclidKernel Δ hΔ (x 1 - x 0) := by
    rw [show x 0 - x 1 = -(x 1 - x 0) by abel, klEuclidKernel_neg hΔ]
  have s02 : klEuclidKernel Δ hΔ (x 0 - x 2) = klEuclidKernel Δ hΔ (x 2 - x 0) := by
    rw [show x 0 - x 2 = -(x 2 - x 0) by abel, klEuclidKernel_neg hΔ]
  have s03 : klEuclidKernel Δ hΔ (x 0 - x 3) = klEuclidKernel Δ hΔ (x 3 - x 0) := by
    rw [show x 0 - x 3 = -(x 3 - x 0) by abel, klEuclidKernel_neg hΔ]
  have s12 : klEuclidKernel Δ hΔ (x 1 - x 2) = klEuclidKernel Δ hΔ (x 2 - x 1) := by
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, klEuclidKernel_neg hΔ]
  have s13 : klEuclidKernel Δ hΔ (x 1 - x 3) = klEuclidKernel Δ hΔ (x 3 - x 1) := by
    rw [show x 1 - x 3 = -(x 3 - x 1) by abel, klEuclidKernel_neg hΔ]
  have s23 : klEuclidKernel Δ hΔ (x 2 - x 3) = klEuclidKernel Δ hΔ (x 3 - x 2) := by
    rw [show x 2 - x 3 = -(x 3 - x 2) by abel, klEuclidKernel_neg hΔ]
  rw [s01, s02, s03, s12, s13, s23]
  ring

/-- **TWO-SIDED CONTROL (`disconnectedPairSchwinger_ursell4_eq_zero`, `P4`):**
    Dropping the six 4-cycles (retaining only fixed-point-free involutions) causes `ursellCumulant4`
    to vanish identically on every `SeparatedTestQuadruple4D`. -/
theorem disconnectedPairSchwinger_ursell4_eq_zero {Δ : ℝ} (hΔ : 0 < Δ)
    (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 (disconnectedPairSchwinger Δ hΔ) T = 0 := by
  have hS1 : ∀ F : OffDiagSchwartzSubmodule 1, disconnectedPairSchwinger Δ hΔ 1 F = 0 := fun F ↦ by
    change (∫ x : SpacetimeN 1, F.1 x * disconnectedPairKernel Δ hΔ 1 x) = 0
    have hemp : fpfInvolutionsFin 1 = ∅ := by decide
    simp [disconnectedPairKernel, hemp]
  have hS2_eq : ∀ F : OffDiagSchwartzSubmodule 2,
      disconnectedPairSchwinger Δ hΔ 2 F = derangementSchwinger Δ hΔ 2 F := fun F ↦ by
    change (∫ x : SpacetimeN 2, F.1 x * disconnectedPairKernel Δ hΔ 2 x) =
      ∫ x : SpacetimeN 2, F.1 x * derangementKernel Δ hΔ 2 x
    have hset : fpfInvolutionsFin 2 = derangementsFin 2 := by decide
    simp [disconnectedPairKernel, derangementKernel, hset]
  unfold ursellCumulant4 ursellPoly4
  simp only [hS1, hS2_eq, zero_mul, mul_zero, add_zero, sub_zero]
  rw [subProd_pair_mul_of_disj hΔ T _ _ (by decide),
      subProd_pair_mul_of_disj hΔ T _ _ (by decide),
      subProd_pair_mul_of_disj hΔ T _ _ (by decide)]
  have hF4_eq : ∀ x : SpacetimeN 4,
      (T.subProd (Function.Embedding.refl (Fin 4))).1 x = ∏ k : Fin 4, T.f k (x k) := fun _ ↦ rfl
  have hS4 : disconnectedPairSchwinger Δ hΔ 4 (T.subProd (Function.Embedding.refl (Fin 4))) =
      ∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) * disconnectedPairKernel Δ hΔ 4 x := by
    change (∫ x : SpacetimeN 4, (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
      disconnectedPairKernel Δ hΔ 4 x) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hF4_eq x]
  rw [hS4]
  have hi_p1 : Integrable (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 1 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 2) ^ 2)) volume := by
    refine (integrable_quad_fourLegs hΔ T 1 0 1 0 3 2 3 2
      (by decide) (by decide) (by decide) (by decide)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hi_p2 : Integrable (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 2 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 1) ^ 2)) volume := by
    refine (integrable_quad_fourLegs hΔ T 2 0 2 0 3 1 3 1
      (by decide) (by decide) (by decide) (by decide)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hi_p3 : Integrable (fun x : SpacetimeN 4 ↦ (∏ k : Fin 4, T.f k (x k)) *
      (klEuclidKernel Δ hΔ (x 3 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 2 - x 1) ^ 2)) volume := by
    refine (integrable_quad_fourLegs hΔ T 3 0 3 0 2 1 2 1
      (by decide) (by decide) (by decide) (by decide)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  have hi_s4 : Integrable (fun x : SpacetimeN 4 ↦
      (∏ k : Fin 4, T.f k (x k)) * disconnectedPairKernel Δ hΔ 4 x) volume := by
    refine (integrable_mul_disconnectedPairKernel hΔ 4
      (T.subProd (Function.Embedding.refl (Fin 4)))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hF4_eq x]
  have hi_12 : Integrable (fun a : SpacetimeN 4 ↦
      (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 1 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 2) ^ 2) +
      (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 2 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 1) ^ 2)) volume :=
    hi_p1.add hi_p2
  have hi_123 : Integrable (fun a : SpacetimeN 4 ↦
      ((∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 1 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 2) ^ 2) +
       (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 2 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 3 - a 1) ^ 2)) +
      (∏ k : Fin 4, T.f k (a k)) * (klEuclidKernel Δ hΔ (a 3 - a 0) ^ 2 * klEuclidKernel Δ hΔ (a 2 - a 1) ^ 2)) volume :=
    hi_12.add hi_p3
  change (∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) * disconnectedPairKernel Δ hΔ 4 x) -
      (((∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 1 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 2) ^ 2)) +
        (∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 2 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 1) ^ 2))) +
       (∫ x : SpacetimeN 4, (∏ k : Fin 4, T.f k (x k)) *
          (klEuclidKernel Δ hΔ (x 3 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 2 - x 1) ^ 2))) = 0
  rw [← integral_add hi_p1 hi_p2, ← integral_add hi_12 hi_p3,
      ← integral_sub hi_s4 hi_123]
  have hzero_fn : (fun x : SpacetimeN 4 ↦
      (∏ k : Fin 4, T.f k (x k)) * disconnectedPairKernel Δ hΔ 4 x -
        (((∏ k : Fin 4, T.f k (x k)) *
            (klEuclidKernel Δ hΔ (x 1 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 2) ^ 2) +
          (∏ k : Fin 4, T.f k (x k)) *
            (klEuclidKernel Δ hΔ (x 2 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 3 - x 1) ^ 2)) +
          (∏ k : Fin 4, T.f k (x k)) *
            (klEuclidKernel Δ hΔ (x 3 - x 0) ^ 2 * klEuclidKernel Δ hΔ (x 2 - x 1) ^ 2))) =
      fun _ ↦ 0 := by
    funext x
    rw [disconnectedPairKernel_four_eq hΔ x]
    ring
  simp [Pi.add_apply, Pi.sub_apply, hzero_fn]

end

end Aperanton.NonGaussianUrsell4Bridge4D
