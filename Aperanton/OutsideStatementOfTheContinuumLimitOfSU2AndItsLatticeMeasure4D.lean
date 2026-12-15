/-
  Aperanton.OutsideStatementOfTheContinuumLimitOfSU2AndItsLatticeMeasure4D
  The statement of the Lean-checked continuum limit of the SU(2) Wilson action density on
  four-space, and the first bridge from it to the library: its lattice measure is the library's
  lattice measure at half the coupling.
-/
import Mathlib
import Aperanton.LatticeGaugeModel4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option linter.style.longLine false
set_option autoImplicit false

/-!
# The outside statement of the continuum limit of SU(2), and its lattice measure

## The source of Part A
Part A is the text of an outside statement file: `YM4 Lean/Challenge.lean` of the public
repository `Yang--Mills-LLM-experiment` (264 lines; SHA-256
`ada446fc04ff7991bfaa0d52f71016c33dc003c92bb66d68c80c2cf1251bf9cb`), from its first line after
`import Mathlib` to the line before its last namespace, without a change.  Its last namespace
states one theorem, `YangMills.wilson_subsequence : Wilson.ContinuumLimitFor Wilson.selectedGauge`
(`selectedGauge` is `specialUnitary 2`); in that file it stands with `sorry`, as the target of a
comparator, and that repository holds a proof of it (Lean 4.33.1).  The proof is NOT in this
library and was not checked with this library's toolchain: in this library
`YangMills.Wilson.ContinuumLimitFor (YangMills.Wilson.specialUnitary 2)` is a HYPOTHESIS of every
statement that uses it.

## What is classical in the outside statement
The lattice law is Wilson's (1974).  The clauses of invariance under rotations and translations,
of symmetry and of reflection positivity are the Euclidean axioms of Osterwalder and Schrader
(1973).  The clause on the bare coupling is the one-loop law of asymptotic freedom (1973); in
the library's units its constant is `su2OneLoopStep` (root 1270, `OG13`).  None of these is a
result of the outside repository.

## What Part B proves
* `OB1` (`integral_law`): for a gauge model `M` of the outside statement whose carrier is
  identified with the library's SU(2) (`CarrierIso`: a group isomorphism, continuous both ways,
  under which the normalised trace is half the character of the defining representation), for
  EVERY function `F` of the field: the integral of `F` against `law M N β` is
  `ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N)` of `F` read on the library's
  link configuration.  No integrability is asked.
* `OB2` (`su2CarrierIso`, `integral_law_specialUnitary_two`): the carrier of `specialUnitary 2`,
  Mathlib's `Matrix.specialUnitaryGroup (Fin 2) ℂ`, is identified with the library's `SU2Group`,
  and `OB1` holds for the gauge model of the outside statement.
* On the way: the plaquette energy, the action and the weight of the outside statement read on
  the library's configuration (`energy_eq`, `action_eq`, `weight_eq`); the Haar probability of
  the outside carrier is carried to the library's (`map_haar`); the product measure of the
  outside statement is the image of `linkHaar4D` (`measurePreserving_linksEquiv`).

## The dictionary
The coupling `β` of the outside statement multiplies `Σ_p (1 - Re tr U_p / 2)` with a minus
sign; the library's coupling multiplies `Σ_p Re tr U_p`.  The library's coupling is half of the
outside one, and the constant `exp (-β #faces)` leaves with the normalisation.

## From which hypotheses
None beyond the identification of the carriers, which `OB2` supplies for SU(2).
-/

/-! ## Part A. The outside statement, without a change -/

/-!
# The four-dimensional Wilson continuum limit

The reference observable uses one smooth bump and its translate three units away.
Its least positive bare coupling is used both on growing observation tori and in
the infinite-volume limit. The continuum Schwinger distributions satisfy the
Euclidean conditions below on tests flat at collisions. Their components satisfy
the full Osterwalder–Schrader axioms, including spatial clustering.
-/

noncomputable section
open MeasureTheory Set

namespace YangMills.Wilson

abbrev Point := Fin 4 → ℝ

/-- Compact gauge group, normalized real character of the chosen representation,
real Lie algebra dimension, and adjoint Casimir in normalized-trace units. -/
structure GaugeModel where
  Carrier : Type
  [group : Group Carrier]
  [topology : TopologicalSpace Carrier]
  [topologicalGroup : IsTopologicalGroup Carrier]
  [compact : CompactSpace Carrier]
  [t2 : T2Space Carrier]
  normalizedRealTrace : Carrier → ℝ
  lieDim : ℕ
  adjointCasimir : ℝ

attribute [instance] GaugeModel.group GaugeModel.topology GaugeModel.topologicalGroup
  GaugeModel.compact GaugeModel.t2

instance (G : GaugeModel) : MeasurableSpace G.Carrier := borel G.Carrier
instance (G : GaugeModel) : BorelSpace G.Carrier := ⟨rfl⟩

abbrev Site (N : ℕ) := Fin 4 → ZMod N
abbrev Field (G : GaugeModel) (N : ℕ) := Site N → Fin 4 → G.Carrier
abbrev Face (N : ℕ) := {p : Site N × Fin 4 × Fin 4 // p.2.1 < p.2.2}

theorem compact_unitaries (N : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have box : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine box.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)) ?_
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => entry_norm_bound_of_unitary hU i j

/-- A closed subgroup of U(N), in its given matrix representation. The Lie dimension
and adjoint Casimir use the inner product −Re tr(XY)/N. -/
def ofMatrixSubgroup {N : ℕ} [NeZero N]
    (H : ClosedSubgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (lieDim : ℕ) (adjointCasimir : ℝ) : GaugeModel := by
  letI : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := isCompact_iff_compactSpace.mp (compact_unitaries N)
  exact { Carrier := H.toSubgroup, compact := isCompact_iff_compactSpace.mp H.isClosed'.isCompact
          normalizedRealTrace := fun U => ((U.val : Matrix (Fin N) (Fin N) ℂ).trace).re / N
          lieDim := lieDim, adjointCasimir := adjointCasimir }

/-- Mathlib's SU(N) in its defining representation, with the normalized trace. -/
def specialUnitary (N : ℕ) (_hN : 2 ≤ N := by decide) : GaugeModel := by
  let G := Matrix.specialUnitaryGroup (Fin N) ℂ
  have hclosed : IsClosed {U : Matrix (Fin N) (Fin N) ℂ | U.det = 1} :=
    isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
  haveI : CompactSpace G := isCompact_iff_compactSpace.mp ((compact_unitaries N).inter_right hclosed)
  haveI : IsTopologicalGroup G :=
    { continuous_mul := continuous_mul
      continuous_inv := (Continuous.matrix_conjTranspose (continuous_subtype_val (p := (· ∈ G)))).subtype_mk fun U => (U⁻¹).2 }
  exact { Carrier := G
          normalizedRealTrace := fun U => ((U : Matrix (Fin N) (Fin N) ℂ).trace).re / N
          lieDim := N^2 - 1, adjointCasimir := 2 * (N : ℝ)^2 }

/-- Change the rank here to state the challenge for another SU(N). -/
abbrev selectedGauge := specialUnitary 2

def haar (G : GaugeModel) : Measure G.Carrier := Measure.haarMeasure ⊤

def physicalSide (L m : ℕ) : ℝ := 2 * (L:ℝ)^m
def siteCount (L m K : ℕ) : ℕ := 2 * L^(m+K)
instance (L m K : ℕ) [NeZero L] : NeZero (siteCount L m K) :=
  ⟨mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne L))⟩

/-- One minus the normalized real trace of the positively oriented plaquette holonomy. -/
def energy (G : GaugeModel) {N : ℕ} (U : Field G N) (p : Face N) : ℝ :=
  let (x,μ,ν) := p.1
  1 - G.normalizedRealTrace (U x μ * U (x + Pi.single μ 1) ν * (U (x + Pi.single ν 1) μ)⁻¹ * (U x ν)⁻¹)

def action (G : GaugeModel) {N : ℕ} [NeZero N] (U : Field G N) : ℝ := ∑ p : Face N, energy G U p

def law (G : GaugeModel) (N : ℕ) [NeZero N] (β : ℝ) : Measure (Field G N) :=
  let μ := Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => haar G
  let w := fun U : Field G N => Real.exp (-β * action G U)
  μ.withDensity (fun U => ENNReal.ofReal (w U / ∫ V, w V ∂μ))

/-- The finite torus sees the periodic sum of the test at the plaquette barycenter. -/
def smear (G : GaugeModel) (L m K : ℕ) [NeZero L] (f : Point → ℝ) (U : Field G (siteCount L m K)) : ℝ :=
  ∑ p : Face (siteCount L m K), energy G U p *
    ∑' z : Fin 4 → ℤ, f (fun i =>
      (((p.1.1 i).val : ℝ) + (if i = p.1.2.1 then 1/2 else 0) +
        (if i = p.1.2.2 then 1/2 else 0)) * (L:ℝ)^(-(K:ℤ)) + physicalSide L m * (z i:ℝ))

def centeredMoment (G : GaugeModel) (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ} (f : Fin n → Point → ℝ) : ℝ :=
  let μ := law G (siteCount L m K) β
  ∫ U, ∏ i, (smear G L m K (f i) U - ∫ V, smear G L m K (f i) V ∂μ) ∂μ

def bump (x : Point) : ℝ := Real.smoothTransition (2 - ∑ i, ((32 / (6/5 : ℝ)) * x i)^2)
def translatedBump (x : Point) : ℝ := bump (x - Pi.single 0 3)

def referenceResponse (G : GaugeModel) (L M K : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  centeredMoment G L M K β ![bump, translatedBump]

def fixedPhysicalLevel (G : GaugeModel) (g₀ : ℝ) : ℝ :=
  (3 * (G.lieDim : ℝ) * g₀^4 / Real.pi^4) * ∫ x : Point, ∫ y : Point,
    bump x * translatedBump y / (Real.sqrt (∑ i, (x i-y i)^2))^8

def couplingsAt (G : GaugeModel) (L M K : ℕ) [NeZero L] (g₀ : ℝ) : Set ℝ :=
  {g | 0 < g ∧ referenceResponse G L M K (g^2)⁻¹ = fixedPhysicalLevel G g₀}

def bareCoupling (G : GaugeModel) (L M K : ℕ) [NeZero L] (g₀ : ℝ) : ℝ :=
  sInf (couplingsAt G L M K g₀)

end YangMills.Wilson
end

noncomputable section
open scoped ContDiff ENNReal ComplexConjugate
namespace YangMills.WilsonOS

abbrev Point := Fin 4 → ℝ
abbrev Config (n : ℕ) := Fin n → Point
abbrev Test (n : ℕ) := Config n → ℂ
abbrev Family := (n : ℕ) → Test n → ℂ
abbrev Index (n : ℕ) := Fin n → Fin 4 → ℕ

/-- The coordinate partial derivative with multi-index α. -/
def partialDeriv {n : ℕ} (α : Index n) (f : Test n) : Test n :=
  (List.finRange n).foldr (fun i h => (List.finRange 4).foldr
    (fun μ g => (fun (u : Test n) x => lineDeriv ℝ u x (Pi.single i (Pi.single μ 1)))^[α i μ] g) h) f

/-- The Schwartz seminorm of order k, with the Euclidean norm on configuration space. -/
def seminorm {n : ℕ} (k : ℕ) (f : Test n) : ℝ≥0∞ :=
  ⨆ (x : Config n) (α : Index n) (_ : (∑ i, ∑ μ, α i μ) ≤ k),
    ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖partialDeriv α f x‖)

/-- A Schwartz test whose derivatives of all orders vanish outside U. -/
def FlatOutside {n : ℕ} (U : Set (Config n)) (f : Test n) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ k : ℕ, 1 ≤ k → seminorm k f < ⊤) ∧
    ∀ x ∉ U, ∀ α : Index n, partialDeriv α f x = 0

def Flat {n : ℕ} (f : Test n) := FlatOutside {x | Function.Injective x} f
def PositiveTime {n : ℕ} (f : Test n) :=
  FlatOutside {x | Function.Injective x ∧ ∀ i, 0 < x i 3} f
def reflect (x : Point) : Point := ![x 0, x 1, x 2, -x 3]
def reflectConj {n : ℕ} (f : Test n) : Test n := fun x => conj (f fun i => reflect (x i))
def tensor {n : ℕ} (f : Fin n → Point → ℝ) : Test n := fun x => ∏ i, (f i (x i) : ℂ)
def reflectedProduct {p q : ℕ} (f : Test p) (g : Test q) : Test (p + q) :=
  fun z => reflectConj f (fun i => z (Fin.castAdd q i)) * g (fun j => z (Fin.natAdd p j))

abbrev Sequence := (n : ℕ) → Test n
def Admissible (Φ : Sequence) : Prop :=
  (∀ n, PositiveTime (Φ (n+1))) ∧ {n | Φ n ≠ 0}.Finite
def pairing (S : Family) (Φ Ψ : Sequence) : ℂ :=
  ∑ᶠ p : ℕ × ℕ, S (p.1+p.2) (reflectedProduct (Φ p.1) (Ψ p.2))
def translate {n : ℕ} (w : Point) (f : Test n) : Test n := fun x => f fun i => x i - w

/-- Euclidean distribution axioms inherited by a mixture of phases. -/
structure EuclideanAxioms (S : Family) : Prop where
  normalized : ∀ f : Test 0, S 0 f = f Fin.elim0
  linear : ∀ (n : ℕ) (f g : Test (n+1)) (a b : ℂ), Flat f → Flat g →
    S (n+1) (a • f + b • g) = a * S (n+1) f + b * S (n+1) g
  growth : ∃ (k : ℕ) (c C s : ℝ), 0 < k ∧ 0 < c ∧ 0 < C ∧ 0 < s ∧
    ∀ (n : ℕ) (f : Test (n+1)), Flat f → ‖S (n+1) f‖ ≤
      c * C ^ (n+1) * ((n+1).factorial : ℝ)^s * (seminorm (k*(n+1)) f).toReal
  euclidean : ∀ (n : ℕ) (f : Test (n+1)), Flat f →
    ∀ R ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ v : Point,
    S (n+1) (fun x => f fun i => R⁻¹.mulVec (x i - v)) = S (n+1) f
  permutation : ∀ (n : ℕ) (f : Test (n+1)), Flat f → ∀ π : Equiv.Perm (Fin (n+1)),
    S (n+1) (fun x => f fun i => x (π i)) = S (n+1) f
  reflectionReal : ∀ (n : ℕ) (f : Test (n+1)), Flat f → S (n+1) (reflectConj f) = conj (S (n+1) f)
  reflectionPositive : ∀ Φ, Admissible Φ → (pairing S Φ Φ).im = 0 ∧ 0 ≤ (pairing S Φ Φ).re

open Filter Topology in
/-- The full Osterwalder–Schrader axioms, including clustering along spatial rays. -/
structure Axioms (S : Family) : Prop extends EuclideanAxioms S where
  cluster : ∀ Φ Ψ, Admissible Φ → Admissible Ψ → ∀ v : Point, v 3 = 0 → v ≠ 0 →
    Tendsto (fun t : ℝ => pairing S Φ (fun n => translate (t • v) (Ψ n))) atTop
      (𝓝 ((∑ᶠ n, S n (reflectConj (Φ n))) * ∑ᶠ n, S n (Ψ n)))

end YangMills.WilsonOS
end

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace YangMills.Wilson

/-- Smooth real tests with compact, pairwise disjoint supports in four-space. -/
def Separated {n : ℕ} (f : Fin n → Point → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) ∧
    Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))

open Classical in
/-- Connected correlations from the moments by the moment–cumulant formula. -/
def connected (S : WilsonOS.Family) {n : ℕ} (f : Fin n → Point → ℝ) : ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
      (∀ B ∈ P, B.Nonempty) ∧ (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ),
    (-1 : ℝ)^(P.card-1) * ((P.card-1).factorial : ℝ) *
      ∏ B ∈ P, (S B.card (WilsonOS.tensor fun i => f (B.orderEmbOfFin rfl i))).re

open MeasureTheory in
/-- The continuum moments are the barycenter of components satisfying all OS axioms. -/
def HasOSDecomposition (S : WilsonOS.Family) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ : Measure Ξ) (T : Ξ → WilsonOS.Family),
    IsProbabilityMeasure μ ∧ (∀ ξ, WilsonOS.Axioms (T ξ)) ∧
    (∀ n (f : Fin n → Point → ℝ), Separated f →
      Integrable (fun ξ => T ξ n (WilsonOS.tensor f)) μ ∧
      S n (WilsonOS.tensor f) = ∫ ξ, T ξ n (WilsonOS.tensor f) ∂μ) ∧
    ∀ᵐ ξ ∂μ, ∃ f : Fin 4 → Point → ℝ, Separated f ∧ connected (T ξ) f ≠ 0

end YangMills.Wilson
end

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace YangMills.Wilson

/-- The continuum limit on four-space, with the bare coupling selected by
the smallest positive solution of the fixed two-point reference equation. -/
def ContinuumLimitFor (G : GaugeModel) : Prop :=
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        (∀ᶠ k : ℕ in atTop, ∀ g₀ ∈ Ioo (0:ℝ) δ,
          IsLeast (couplingsAt G L M k g₀) (bareCoupling G L M k g₀)) ∧
        ∀ g₀ ∈ Ioo (0:ℝ) δ, let g := fun k : ℕ => bareCoupling G L M k g₀
          ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family), StrictMono K ∧
            Tendsto (fun j => physicalSide L (m j)) atTop atTop ∧
            (∀ j, Tendsto (fun t => physicalSide L (v j t)) atTop atTop) ∧
            (∀ j, IsLeast (couplingsAt G L M (K j) g₀) (g (K j))) ∧
            Tendsto (fun j => g (K j)^2 * (K j:ℝ) * Real.log (L:ℝ)) atTop (𝓝 (24 * Real.pi^2 / (11 * G.adjointCasimir))) ∧
            (∀ n (f : Fin n → Point → ℝ), Separated f → ∃ z : ℕ → ℂ,
              (∀ j, Tendsto (fun t => (centeredMoment G L (v j t) (K j) ((g (K j))^2)⁻¹ f : ℂ))
                atTop (𝓝 (z j))) ∧ Tendsto z atTop (𝓝 (S n (WilsonOS.tensor f))) ∧
              Tendsto (fun j => (centeredMoment G L (m j) (K j) ((g (K j))^2)⁻¹ f : ℂ))
                atTop (𝓝 (S n (WilsonOS.tensor f)))) ∧
            WilsonOS.EuclideanAxioms S ∧ HasOSDecomposition S ∧
            (∃ f : Fin 2 → Point → ℝ, Separated f ∧ 0 < (S 2 (WilsonOS.tensor f)).re) ∧
            ∃ f : Fin 4 → Point → ℝ, Separated f ∧ 0 < connected S f

end YangMills.Wilson
end


/-! ## Part B. The lattice measure of the outside statement is the library's -/

namespace Aperanton.OutsideBridge

open MeasureTheory
open YangMills.Wilson
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe

noncomputable section

/-- An identification of the carrier of a gauge model of the outside statement with the
library's `SU2Group`: a group isomorphism, continuous both ways, under which the normalised
trace is half the character of the defining representation. -/
structure CarrierIso (M : GaugeModel) where
  /-- the group isomorphism -/
  e : M.Carrier ≃* SU2Group
  /-- it is continuous -/
  cont : Continuous e
  /-- its inverse is continuous -/
  cont_symm : Continuous e.symm
  /-- the normalised trace is half the character -/
  trace_eq : ∀ A : M.Carrier, M.normalizedRealTrace A = su2GaugeCarrier.wilsonPlaq (e A) / 2

theorem shiftSite4D_eq_add_single {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ = x + Pi.single μ 1 := by
  funext i
  unfold shiftSite4D
  by_cases h : i = μ
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- A site of the outside statement as a site of the library's cubic box. -/
def toSite (N : ℕ) (x : Site N) : Site4D (cube4 N) := x

/-- A site of the library's cubic box as a site of the outside statement. -/
def ofSite (N : ℕ) (x : Site4D (cube4 N)) : Site N := x

/-- The faces of the outside statement are the plaquettes of the library's cubic box. -/
def faceEquiv (N : ℕ) : Face N ≃ Plaquette4D (cube4 N) where
  toFun p := (toSite N p.1.1, ⟨(p.1.2.1, p.1.2.2), p.2⟩)
  invFun q := ⟨(ofSite N q.1, q.2.1.1, q.2.1.2), q.2.2⟩
  left_inv p := by rcases p with ⟨⟨x, μ, ν⟩, h⟩; rfl
  right_inv q := by rcases q with ⟨x, ⟨⟨μ, ν⟩, h⟩⟩; rfl

variable {M : GaugeModel}

/-- A field of the outside statement as a link configuration of the library. -/
def toLinks (ι : CarrierIso M) (N : ℕ) (U : Field M N) : Link4D (cube4 N) → SU2Group :=
  fun l => ι.e (U (ofSite N l.1) l.2)

/-- A link configuration of the library as a field of the outside statement. -/
def ofLinks (ι : CarrierIso M) (N : ℕ) (W : Link4D (cube4 N) → SU2Group) : Field M N :=
  fun x μ => ι.e.symm (W (toSite N x, μ))

theorem toLinks_ofLinks (ι : CarrierIso M) (N : ℕ) (W : Link4D (cube4 N) → SU2Group) :
    toLinks ι N (ofLinks ι N W) = W := by
  funext l
  simp [toLinks, ofLinks, toSite, ofSite]

theorem ofLinks_toLinks (ι : CarrierIso M) (N : ℕ) (U : Field M N) :
    ofLinks ι N (toLinks ι N U) = U := by
  funext x μ
  simp [toLinks, ofLinks, toSite, ofSite]

theorem holonomy_eq (ι : CarrierIso M) (N : ℕ) (U : Field M N) (x : Site N) (μ ν : Fin 4)
    (h : μ < ν) :
    plaquetteHolonomy4D (toLinks ι N U) ((toSite N x, ⟨(μ, ν), h⟩) : Plaquette4D (cube4 N)) =
      ι.e (U x μ * U (x + Pi.single μ 1) ν * (U (x + Pi.single ν 1) μ)⁻¹ * (U x ν)⁻¹) := by
  change toLinks ι N U (toSite N x, μ) * toLinks ι N U (shiftSite4D (toSite N x) μ, ν) *
    (toLinks ι N U (shiftSite4D (toSite N x) ν, μ))⁻¹ * (toLinks ι N U (toSite N x, ν))⁻¹ = _
  rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, map_mul, map_mul, map_mul,
    map_inv, map_inv]
  rfl

/-- The plaquette energy of the outside statement, read on the library's configuration. -/
theorem energy_eq (ι : CarrierIso M) (N : ℕ) (U : Field M N) (p : Face N) :
    energy M U p = 1 - su2GaugeCarrier.wilsonPlaq
        (plaquetteHolonomy4D (toLinks ι N U) (faceEquiv N p)) / 2 := by
  rcases p with ⟨⟨x, μ, ν⟩, h⟩
  have hh := holonomy_eq ι N U x μ ν h
  change 1 - M.normalizedRealTrace
      (U x μ * U (x + Pi.single μ 1) ν * (U (x + Pi.single ν 1) μ)⁻¹ * (U x ν)⁻¹) =
    1 - su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (toLinks ι N U)
      ((toSite N x, ⟨(μ, ν), h⟩) : Plaquette4D (cube4 N))) / 2
  rw [hh, ι.trace_eq]

theorem action_eq (ι : CarrierIso M) (N : ℕ) [NeZero N] (U : Field M N) :
    action M U = (Fintype.card (Face N) : ℝ) -
      (1 / 2) * ∑ p : Plaquette4D (cube4 N),
        su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (toLinks ι N U) p) := by
  have h := (faceEquiv N).sum_comp (fun q : Plaquette4D (cube4 N) =>
    su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D (toLinks ι N U) q))
  unfold action
  simp only [energy_eq ι]
  rw [← h, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The weight of the outside statement at the coupling `β` is a positive constant times the
library's Boltzmann weight at the coupling `β / 2`. -/
theorem weight_eq (ι : CarrierIso M) (N : ℕ) [NeZero N] (β : ℝ) (U : Field M N) :
    Real.exp (-β * action M U) =
      Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
        wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq (β / 2) (toLinks ι N U) := by
  rw [action_eq ι, wilsonBoltzmann4D, wilsonAction4D, ← Real.exp_add]
  congr 1
  ring

theorem continuous_toLinks (ι : CarrierIso M) (N : ℕ) : Continuous (toLinks ι N) :=
  continuous_pi fun l =>
    ι.cont.comp ((continuous_apply l.2).comp (continuous_apply (ofSite N l.1)))

instance instIsProbabilityMeasureHaar (M : GaugeModel) : IsProbabilityMeasure (haar M) :=
  inferInstanceAs (IsProbabilityMeasure (probHaar M.Carrier))

/-- The identification as a measurable equivalence. -/
def eMeas (ι : CarrierIso M) : M.Carrier ≃ᵐ SU2Group :=
  ({ toEquiv := ι.e.toEquiv
     continuous_toFun := ι.cont
     continuous_invFun := ι.cont_symm } : M.Carrier ≃ₜ SU2Group).toMeasurableEquiv

/-- The Haar probability of the outside carrier is carried to the library's. -/
theorem map_haar (ι : CarrierIso M) : Measure.map ι.e (haar M) = probHaar SU2Group := by
  have hmeas : Measurable ι.e := ι.cont.measurable
  have : IsProbabilityMeasure (Measure.map ι.e (haar M)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have : (haar M).IsMulLeftInvariant :=
    inferInstanceAs (probHaar M.Carrier).IsMulLeftInvariant
  have : (Measure.map ι.e (haar M)).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map (ι.e : M.Carrier →ₙ* SU2Group) hmeas ι.e.surjective
  exact eq_probHaar_of_isMulLeftInvariant_prob SU2Group (Measure.map ι.e (haar M))

theorem measurePreserving_eMeas_symm (ι : CarrierIso M) :
    MeasurePreserving (eMeas ι).symm (probHaar SU2Group) (haar M) :=
  MeasurePreserving.symm (eMeas ι) ⟨(eMeas ι).measurable, map_haar ι⟩

/-- The link configurations of the library and the fields of the outside statement. -/
def linksEquiv (ι : CarrierIso M) (N : ℕ) : (Link4D (cube4 N) → SU2Group) ≃ᵐ Field M N :=
  (MeasurableEquiv.curry (Site4D (cube4 N)) (Fin 4) SU2Group).trans
    (MeasurableEquiv.piCongrRight fun _ : Site4D (cube4 N) =>
      MeasurableEquiv.piCongrRight fun _ : Fin 4 => (eMeas ι).symm)

theorem linksEquiv_apply (ι : CarrierIso M) (N : ℕ) (W : Link4D (cube4 N) → SU2Group) :
    linksEquiv ι N W = ofLinks ι N W := rfl

/-- The measure of the outside statement before its density. -/
def outsideHaar (M : GaugeModel) (N : ℕ) [NeZero N] : Measure (Field M N) :=
  Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => haar M

theorem measurePreserving_linksEquiv (ι : CarrierIso M) (N : ℕ) [NeZero N] :
    MeasurePreserving (linksEquiv ι N) (linkHaar4D SU2Group (cube4 N)) (outsideHaar M N) := by
  have hcurry : MeasurePreserving (MeasurableEquiv.curry (Site4D (cube4 N)) (Fin 4) SU2Group)
      (linkHaar4D SU2Group (cube4 N))
      (Measure.pi fun _ : Site4D (cube4 N) => Measure.pi fun _ : Fin 4 => probHaar SU2Group) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    have h := Measure.infinitePi_map_curry
      (fun (_ : Site4D (cube4 N)) (_ : Fin 4) => probHaar SU2Group)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have h4 : MeasurePreserving (fun (a : Fin 4 → SU2Group) (μ : Fin 4) => (eMeas ι).symm (a μ))
      (Measure.pi fun _ : Fin 4 => probHaar SU2Group) (Measure.pi fun _ : Fin 4 => haar M) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_eMeas_symm ι
  have hS : MeasurePreserving
      (fun (V : Site4D (cube4 N) → Fin 4 → SU2Group) (x : Site4D (cube4 N)) (μ : Fin 4) =>
        (eMeas ι).symm (V x μ))
      (Measure.pi fun _ : Site4D (cube4 N) => Measure.pi fun _ : Fin 4 => probHaar SU2Group)
      (Measure.pi fun _ : Site4D (cube4 N) => Measure.pi fun _ : Fin 4 => haar M) :=
    measurePreserving_pi _ _ fun _ => h4
  exact hS.comp hcurry

/-- **LEMMA 1 (the measure).** The expectation of the outside statement at the coupling `β`, for
a gauge model whose carrier is identified with the library's SU(2), is the expectation of the
library at the coupling `β / 2`: for every function `F` of the field, with no integrability
asked. -/
theorem integral_law (ι : CarrierIso M) (N : ℕ) [NeZero N] (β : ℝ) (F : Field M N → ℝ) :
    ∫ U, F U ∂(law M N β) =
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N)
        (fun W => F (ofLinks ι N W)) := by
  have hmp := measurePreserving_linksEquiv ι N
  have hc : 0 < Real.exp (-β * (Fintype.card (Face N) : ℝ)) := Real.exp_pos _
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := su2GaugeCarrier.continuous_wilsonPlaq
  have hw : ∀ W : Link4D (cube4 N) → SU2Group,
      Real.exp (-β * action M (linksEquiv ι N W)) =
        Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
          wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq (β / 2) W := by
    intro W
    rw [linksEquiv_apply, weight_eq ι, toLinks_ofLinks]
  have hZpos : 0 < wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N) :=
    wilsonPartition4D_pos SU2Group hs (β / 2) (cube4 N)
  have hZ : ∫ V, Real.exp (-β * action M V) ∂(outsideHaar M N) =
      Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
        wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N) := by
    rw [← hmp.integral_comp' (fun V => Real.exp (-β * action M V))]
    simp only [hw]
    rw [integral_const_mul]
    rfl
  have hlaw : law M N β = (outsideHaar M N).withDensity (fun U => ENNReal.ofReal
      (Real.exp (-β * action M U) /
        ∫ V, Real.exp (-β * action M V) ∂(outsideHaar M N))) := rfl
  rw [hlaw, hZ]
  have hmeasW : Measurable (fun U : Field M N => Real.exp (-β * action M U)) := by
    have h1 : (fun U : Field M N => Real.exp (-β * action M U)) =
        fun U => Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
          wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq (β / 2) ((linksEquiv ι N).symm U) := by
      funext U
      have h2 := hw ((linksEquiv ι N).symm U)
      rw [MeasurableEquiv.apply_symm_apply] at h2
      exact h2
    rw [h1]
    exact ((continuous_wilsonBoltzmann4D SU2Group hs (β / 2)).measurable.comp
      (linksEquiv ι N).symm.measurable).const_mul _
  have hmeas : Measurable (fun U : Field M N => ENNReal.ofReal
      (Real.exp (-β * action M U) /
        (Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
          wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N)))) :=
    ENNReal.measurable_ofReal.comp (hmeasW.div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hmp.integral_comp' _).symm.trans ?_
  have hpt : ∀ W : Link4D (cube4 N) → SU2Group,
      (ENNReal.ofReal (Real.exp (-β * action M (linksEquiv ι N W)) /
          (Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
            wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2)
              (cube4 N)))).toReal • F (linksEquiv ι N W) =
      (wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq (β / 2) W * F (ofLinks ι N W)) *
        (wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N))⁻¹ := by
    intro W
    have hnn : 0 ≤ Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
          wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq (β / 2) W /
        (Real.exp (-β * (Fintype.card (Face N) : ℝ)) *
          wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N)) :=
      div_nonneg (mul_nonneg hc.le
        (wilsonBoltzmann4D_pos su2GaugeCarrier.wilsonPlaq (β / 2) W).le)
        (mul_pos hc hZpos).le
    rw [hw, ENNReal.toReal_ofReal hnn, smul_eq_mul, linksEquiv_apply]
    field_simp
  simp only [hpt]
  rw [integral_mul_const]
  unfold ymExpect4D
  exact (div_eq_mul_inv _ _).symm

/-! ### The outside gauge model of SU(2) -/

/-- The carrier of `specialUnitary 2` is Mathlib's special unitary group; the library's
`SU2Group` is the subgroup of the unitary group of determinant one.  They are one group. -/
def su2CarrierIso : CarrierIso (specialUnitary 2) where
  e :=
    { toFun := fun A : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
        (⟨⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1⟩,
          (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2⟩ : SU2Group)
      invFun := fun g : SU2Group =>
        (⟨g.1.1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨g.1.2, g.2⟩⟩ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  cont := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  cont_symm :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  trace_eq := fun A => by
    change ((A.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re / ((2 : ℕ) : ℝ) =
      ((A.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re / 2
    norm_num

/-- **LEMMA 1 for the outside statement.** The lattice measure of the outside statement for
`specialUnitary 2` at the coupling `β` is the library's lattice measure of SU(2) at the coupling
`β / 2`. -/
theorem integral_law_specialUnitary_two (N : ℕ) [NeZero N] (β : ℝ)
    (F : Field (specialUnitary 2) N → ℝ) :
    ∫ U, F U ∂(law (specialUnitary 2) N β) =
      ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 N)
        (fun W => F (ofLinks su2CarrierIso N W)) :=
  integral_law su2CarrierIso N β F

end

end Aperanton.OutsideBridge
