/-
  Aperanton/SimpleLieMatrixReduction4D.lean -- ΘΕΜΕΛΙΩΣΙΣ: UNIVERSAL MATRIX-LIE REDUCTION,
  VON NEUMANN TANGENT LIE ALGEBRA, AND QUANTITATIVE HOT WITNESS FOR EVERY COMPACT CONNECTED
  SIMPLE LIE GROUP.

  Page (committed strictly prior to this organ):
    DOCS/III-SIMPLE-LIE-MATRIX-REDUCTION-4D-THE-VON-NEUMANN-HOT-WITNESS-PREREGISTRATION.md

  This organ lifts the faithful matrix-group pushforward, unitary Frobenius plaquette calculus,
  von Neumann closed matrix subgroup tangent Lie algebra (`3 ≤ m`), Ahlfors `m`-regularity of Haar
  balls, Cartan `(m + 3r)`-dimensional commuting seam moduli, universal quantitative hot witness
  `c * √β ≤ exp(swapDefect4D G L.carrier.wilsonPlaq β N)`, bar-hitting `lastColdOf G L N`,
  unconditional slice mass-gap transfer `general_slice_gap_along_lastCold`, and three sharp
  negative controls (`no_hot_witness_at_zero_box_general`, `finiteGroup_swapDefect_bounded`,
  `lieTangent_abelian_of_finrank_le_two`) to every `(G, L : IsCompactConnectedSimpleLieGroup G)`
  with zero external `[LieGroup]` typeclasses.

  No sorry, no axiom, no native_decide. -/
import Aperanton.ClayYangMillsDefs
import Aperanton.HotDeconfinementAndLinkGap
import Aperanton.SwapDefectEnlargement
import Aperanton.SwapDefectEverySide
import Aperanton.SliceFieldState4D
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.SimpleLieMatrixReduction4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Nat BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge

noncomputable section

attribute [-instance] Matrix.SpecialLinearGroup.hasCoeToGeneralLinearGroup

section Chunk1Scope

open scoped Matrix.Norms.Frobenius

/-! ## Section 1. Topological & Metric Instances on Complex Matrix Unitary Subgroups -/

instance instSecondCountableMatrixComplex (d : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) := by
  change SecondCountableTopology (Fin d → Fin d → ℂ)
  infer_instance

instance instSecondCountableUnitaryGroup (d : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

lemma unitaryGroup_mem_of_rep {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    R.ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Unitary.mem_iff]
  exact ⟨R.ρ_conjTranspose_mul g, R.ρ_unitary g⟩

/-- Continuous group homomorphism `G →* U(d)` induced by `R : ContUnitaryRep G d`. -/
def repToUnitaryHom {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) : G →* Matrix.unitaryGroup (Fin d) ℂ where
  toFun g := ⟨R.ρ g, unitaryGroup_mem_of_rep R g⟩
  map_one' := Subtype.ext R.ρ_one
  map_mul' g h := Subtype.ext (R.ρ_mul g h)

lemma continuous_repToUnitaryHom {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) : Continuous (repToUnitaryHom R) := by
  refine continuous_induced_rng.mpr ?_
  exact continuous_matrix fun i j ↦ R.ρ_cont i j

/-- Canonical homomorphism `carrierHom L : G →* U(L.repDim)` attached to
    `L : IsCompactConnectedSimpleLieGroup G`. -/
def carrierHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    G →* Matrix.unitaryGroup (Fin L.repDim) ℂ :=
  repToUnitaryHom L.carrier.rep

lemma continuous_carrierHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Continuous (carrierHom L) :=
  continuous_repToUnitaryHom L.carrier.rep

lemma isClosed_ker_carrierHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    IsClosed ((carrierHom L).ker : Set G) := by
  have h1 : ((carrierHom L).ker : Set G) = (carrierHom L) ⁻¹' {(1 : Matrix.unitaryGroup (Fin L.repDim) ℂ)} := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [h1]
  exact isClosed_singleton.preimage (continuous_carrierHom L)

lemma ker_carrierHom_ne_top {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (carrierHom L).ker ≠ ⊤ := by
  intro htop
  have hall1 : ∀ g : G, L.carrier.rep.ρ g = 1 := by
    intro g
    have hg : g ∈ (carrierHom L).ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hg
    exact congrArg Subtype.val hg
  have hcomm : ∀ g h : G, g * h = h * g := by
    exfalso
    have hd : 2 ≤ L.repDim := L.hrepDim
    set e0 : Fin L.repDim → ℂ := Pi.single ⟨0, by omega⟩ 1
    set e1 : Fin L.repDim → ℂ := Pi.single ⟨1, by omega⟩ 1
    set W0 : Submodule ℂ (Fin L.repDim → ℂ) := Submodule.span ℂ {e0}
    have hinv : IsGInvariantSubspace L.carrier.rep W0 := by
      intro g v hv
      rw [hall1 g, Matrix.one_mulVec]
      exact hv
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [e0] at this
    have hW_ne_bot : W0 ≠ ⊥ := by
      intro hb
      have : e0 ∈ W0 := Submodule.subset_span (Set.mem_singleton e0)
      rw [hb, Submodule.mem_bot] at this
      exact he0_ne this
    have hW_ne_top : W0 ≠ ⊤ := by
      intro ht
      have he1_mem : e1 ∈ W0 := by rw [ht]; trivial
      rcases Submodule.mem_span_singleton.mp he1_mem with ⟨c, hc⟩
      have h1 := congrFun hc ⟨1, by omega⟩
      have hne : (⟨1, by omega⟩ : Fin L.repDim) ≠ ⟨0, by omega⟩ := by simp
      simp [e0, e1, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    rcases L.carrier.subspace_irred.2 W0 hinv with hb | ht
    · exact hW_ne_bot hb
    · exact hW_ne_top ht
  exact L.carrier.not_mul_comm hcomm

/-- **Kernel Centrality (`ker_carrierHom_le_center`):**
    For every `L : IsCompactConnectedSimpleLieGroup G`, the kernel of `carrierHom L` is contained
    in `Subgroup.center G`, hence is finite of order at most `L.quotientDatum.centerOrder`. -/
theorem ker_carrierHom_le_center {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (carrierHom L).ker ≤ Subgroup.center G := by
  have hnorm : (carrierHom L).ker.Normal := MonoidHom.normal_ker (carrierHom L)
  rcases L.hClosedNormal_dichotomy (carrierHom L).ker hnorm (isClosed_ker_carrierHom L) with htop | hle
  · exact absurd htop (ker_carrierHom_ne_top L)
  · exact hle

theorem finite_ker_carrierHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ((carrierHom L).ker : Set G).Finite := by
  haveI : Finite (Subgroup.center G) := L.hCenter_finite
  have hfin : (Subgroup.center G : Set G).Finite := Set.toFinite (Subgroup.center G : Set G)
  exact hfin.subset (ker_carrierHom_le_center L)

/-- The faithful compact connected closed matrix subgroup `H = (carrierHom L).range ≤ U(L.repDim)`. -/
def carrierRange {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Subgroup (Matrix.unitaryGroup (Fin L.repDim) ℂ) :=
  (carrierHom L).range

section CarrierRangeInstances

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

lemma isCompact_carrierRange_set :
    IsCompact (carrierRange L : Set (Matrix.unitaryGroup (Fin L.repDim) ℂ)) := by
  change IsCompact (Set.range (carrierHom L))
  exact isCompact_range (continuous_carrierHom L)

lemma isClosed_carrierRange :
    IsClosed (carrierRange L : Set (Matrix.unitaryGroup (Fin L.repDim) ℂ)) :=
  (isCompact_carrierRange_set L).isClosed

lemma isClosed_carrierRange_matrix :
    IsClosed ((Subtype.val '' (carrierRange L : Set (Matrix.unitaryGroup (Fin L.repDim) ℂ))) :
      Set (Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :=
  ((isCompact_carrierRange_set L).image continuous_subtype_val).isClosed

instance instCompactSpaceCarrierRange : CompactSpace (carrierRange L) :=
  isCompact_iff_compactSpace.mp (isCompact_carrierRange_set L)

instance instConnectedSpaceCarrierRange : ConnectedSpace (carrierRange L) := by
  haveI : ConnectedSpace G := L.connected
  have hconn : IsConnected (Set.range (carrierHom L)) :=
    isConnected_range (continuous_carrierHom L)
  exact Subtype.connectedSpace hconn

instance instSecondCountableCarrierRange : SecondCountableTopology (carrierRange L) :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

/-- Surjective continuous group homomorphism `G →* carrierRange L`. -/
def carrierOnto : G →* carrierRange L :=
  (carrierHom L).rangeRestrict

lemma continuous_carrierOnto : Continuous (carrierOnto L) :=
  (continuous_carrierHom L).subtype_mk _

lemma surjective_carrierOnto : Function.Surjective (carrierOnto L) :=
  (carrierHom L).rangeRestrict_surjective

/-- The faithful representation of `carrierRange L` by inclusion into `U(L.repDim)`. -/
def carrierRangeRep : ContUnitaryRep (carrierRange L) L.repDim where
  ρ h := h.1.1
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary h := (Unitary.mem_iff.mp h.1.2).2
  ρ_cont i j := ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j)

lemma carrierRangeRep_subspaceIrred : IsSubspaceIrreducible (carrierRangeRep L) := by
  refine ⟨L.carrier.subspace_irred.1, fun W hW ↦ L.carrier.subspace_irred.2 W ?_⟩
  intro g v hv
  exact hW (carrierOnto L g) v hv

theorem noncomm_carrierRange : ¬ ∀ u v : carrierRange L, u * v = v * u :=
  not_mul_comm_of_subspaceIrred_two_le L.hrepDim (carrierRangeRep L)
    (carrierRangeRep_subspaceIrred L)

/-- Single-plaquette real matrix character `h ↦ Re Tr(h)` on `carrierRange L`. -/
def matrixPlaq (h : carrierRange L) : ℝ :=
  charPlaq (carrierRange L) (carrierRangeRep L) h

lemma continuous_matrixPlaq : Continuous (matrixPlaq L) :=
  continuous_charPlaq (carrierRange L) (carrierRangeRep L)

lemma wilsonPlaq_eq_matrixPlaq (g : G) :
    L.carrier.wilsonPlaq g = matrixPlaq L (carrierOnto L g) := rfl

/-- **Haar Pushforward Equivalence (`probHaar_map_carrierOnto`):**
    Pushing `probHaar G` forward along `carrierOnto L : G →* carrierRange L` yields
    `probHaar (carrierRange L)` identically. -/
theorem probHaar_map_carrierOnto :
    Measure.map (carrierOnto L) (probHaar G) = probHaar (carrierRange L) := by
  set μM : Measure (carrierRange L) := Measure.map (carrierOnto L) (probHaar G)
  have hm : Measurable (carrierOnto L) := (continuous_carrierOnto L).measurable
  have hprob : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
    obtain ⟨ga, rfl⟩ := surjective_carrierOnto L a
    dsimp only [μM]
    rw [Measure.map_map (measurable_const_mul (carrierOnto L ga)) hm]
    have hcomp : (fun x : carrierRange L ↦ carrierOnto L ga * x) ∘ carrierOnto L =
        carrierOnto L ∘ (fun g : G ↦ ga * g) := by
      funext g
      exact ((carrierOnto L).map_mul ga g).symm
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul ga), probHaar_mul_left G ga]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob (carrierRange L) _ _ _ _ _ _ μM hleft hprob

lemma linkHaar4D_map_carrierOnto (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Measure.map (fun (U : Link4D N → G) (e : Link4D N) ↦ carrierOnto L (U e)) (linkHaar4D G N) =
      linkHaar4D (carrierRange L) N := by
  unfold linkHaar4D
  have hmp : ∀ e : Link4D N, MeasurePreserving (carrierOnto L) (probHaar G)
      (probHaar (carrierRange L)) :=
    fun _ ↦ ⟨(continuous_carrierOnto L).measurable, probHaar_map_carrierOnto L⟩
  exact (MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
    (fun _ : Link4D N ↦ probHaar (carrierRange L)) hmp).map_eq

lemma plaquetteHolonomy4D_carrierOnto {N : Fin 4 → ℕ} (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p =
      carrierOnto L (plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  simp only [map_mul, map_inv]

/-- **Exact Partition Function Equivalence (`wilsonPartition4D_eq_carrierRange`):**
    `wilsonPartition4D` on `G` with `L.carrier.wilsonPlaq` equals `wilsonPartition4D` on the
    faithful concrete matrix subgroup `carrierRange L ≤ U(L.repDim)`. -/
theorem wilsonPartition4D_eq_carrierRange (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G L.carrier.wilsonPlaq β N =
      wilsonPartition4D (carrierRange L) (matrixPlaq L) β N := by
  unfold wilsonPartition4D
  rw [← linkHaar4D_map_carrierOnto L N]
  have hm : Measurable (fun (U : Link4D N → G) (e : Link4D N) ↦ carrierOnto L (U e)) :=
    (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)).measurable
  have hc : Continuous (wilsonBoltzmann4D (matrixPlaq L) β : (Link4D N → carrierRange L) → ℝ) :=
    continuous_wilsonBoltzmann4D (carrierRange L) (continuous_matrixPlaq L) β
  rw [MeasureTheory.integral_map hm.aemeasurable
    (by rw [linkHaar4D_map_carrierOnto L N]; exact hc.aestronglyMeasurable)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  unfold wilsonBoltzmann4D wilsonAction4D
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_carrierOnto L U p]
  rfl

/-- **Exact Swap-Defect Equivalence (`swapDefect4D_eq_carrierRange`):**
    `swapDefect4D` on `(G, L)` equals `swapDefect4D` on `carrierRange L ≤ U(L.repDim)`. -/
theorem swapDefect4D_eq_carrierRange (β : ℝ) (N : ℕ) :
    swapDefect4D G L.carrier.wilsonPlaq β N =
      swapDefect4D (carrierRange L) (matrixPlaq L) β N := by
  unfold swapDefect4D
  split_ifs with hN
  · letI : NeZero N := ⟨hN.ne'⟩
    rw [wilsonPartition4D_eq_carrierRange L (max β 0) (boxHalf4D N),
      wilsonPartition4D_eq_carrierRange L (max β 0) (boxFull4D N)]
  · rfl

end CarrierRangeInstances

/-! ## Section 2. Universal Unitary Frobenius Defect & Plaquette Subadditivity -/

section UnitaryDefect

/-- Real Frobenius inner product `⟨A, B⟩_F = Re Tr(Aᴴ B)` on `M_d(ℂ)`. -/
def frobInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * B)).re

lemma frobInner_apply_sum {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A B = ∑ i : Fin d, ∑ j : Fin d, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
  unfold frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma frobInner_symm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A B = frobInner B A := by
  rw [frobInner_apply_sum, frobInner_apply_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma frobInner_self_eq_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A A = ‖A‖ ^ 2 := by
  rw [frobInner_apply_sum, Matrix.frobenius_norm_def]
  have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow : ((∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn]
    norm_num
  rw [hrpow]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

lemma unitary_conjTranspose_mul_self {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (u : Matrix (Fin d) (Fin d) ℂ)ᴴ * (u : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp u.2).1

lemma unitary_mul_conjTranspose_self {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (u : Matrix (Fin d) (Fin d) ℂ) * (u : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp u.2).2

lemma frob_norm_unitary_mul_left {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖(u : Matrix (Fin d) (Fin d) ℂ) * A‖ = ‖A‖ := by
  have hsq : ‖(u : Matrix (Fin d) (Fin d) ℂ) * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← frobInner_self_eq_norm_sq, ← frobInner_self_eq_norm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((u : Matrix (Fin d) (Fin d) ℂ)ᴴ),
      unitary_conjTranspose_mul_self u, Matrix.one_mul]
  nlinarith [norm_nonneg ((u : Matrix (Fin d) (Fin d) ℂ) * A), norm_nonneg A]

lemma frob_norm_unitary_mul_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖A * (u : Matrix (Fin d) (Fin d) ℂ)‖ = ‖A‖ := by
  have hsq : ‖A * (u : Matrix (Fin d) (Fin d) ℂ)‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← frobInner_self_eq_norm_sq, ← frobInner_self_eq_norm_sq]
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.trace_mul_comm ((u : Matrix (Fin d) (Fin d) ℂ)ᴴ * Aᴴ),
      Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin d) (Fin d) ℂ),
      unitary_mul_conjTranspose_self u, Matrix.one_mul, Matrix.trace_mul_comm A Aᴴ]
  nlinarith [norm_nonneg (A * (u : Matrix (Fin d) (Fin d) ℂ)), norm_nonneg A]

/-- Universal unitary Frobenius defect `ρ(u) = d - Re Tr(u)` on `U(d)`. -/
def unitaryDefect {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  (d : ℝ) - (Matrix.trace (u : Matrix (Fin d) (Fin d) ℂ)).re

/-- **Exact Frobenius Representation (`unitaryDefect_eq_half_norm_sub_sq`):**
    `unitaryDefect u = (1 / 2) * ‖1 - u‖_F^2` for every `d` and every `u ∈ U(d)`. -/
theorem unitaryDefect_eq_half_norm_sub_sq {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect u = (1 / 2 : ℝ) * ‖(1 : Matrix (Fin d) (Fin d) ℂ) - u.1‖ ^ 2 := by
  rw [← frobInner_self_eq_norm_sq]
  unfold frobInner unitaryDefect
  have hexp : ((1 : Matrix (Fin d) (Fin d) ℂ) - u.1)ᴴ * (1 - u.1) =
      (1 : Matrix (Fin d) (Fin d) ℂ) - u.1 - u.1ᴴ + u.1ᴴ * u.1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [hexp, unitary_conjTranspose_mul_self u]
  have htr1 : (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℂ)).re = (d : ℝ) := by
    simp [Matrix.trace]
  have htr_conj : (Matrix.trace u.1ᴴ).re = (Matrix.trace u.1).re := by
    simp [Matrix.trace, Complex.re_sum, Complex.conj_re]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, htr1, htr_conj]
  ring

theorem unitaryDefect_nonneg {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ unitaryDefect u := by
  rw [unitaryDefect_eq_half_norm_sub_sq]
  positivity

@[simp]
theorem unitaryDefect_one {d : ℕ} :
    unitaryDefect (1 : Matrix.unitaryGroup (Fin d) ℂ) = 0 := by
  rw [unitaryDefect_eq_half_norm_sub_sq]
  simp

theorem unitaryDefect_eq_zero_iff {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect u = 0 ↔ u = 1 := by
  rw [unitaryDefect_eq_half_norm_sub_sq]
  constructor
  · intro h
    have hn0 : ‖(1 : Matrix (Fin d) (Fin d) ℂ) - u.1‖ = 0 := by
      have hsq0 : ‖(1 : Matrix (Fin d) (Fin d) ℂ) - u.1‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    have hsub : (1 : Matrix (Fin d) (Fin d) ℂ) - u.1 = 0 := norm_eq_zero.mp hn0
    exact Subtype.ext (sub_eq_zero.mp hsub).symm
  · rintro rfl
    simp

theorem unitaryDefect_inv {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect u⁻¹ = unitaryDefect u := by
  unfold unitaryDefect
  have hinv : (u⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = u.1ᴴ := rfl
  rw [hinv]
  simp [Matrix.trace, Complex.re_sum, Complex.conj_re]

theorem unitaryDefect_conj {d : ℕ} (k u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect (k * u * k⁻¹) = unitaryDefect u := by
  unfold unitaryDefect
  have hmul : (k * u * k⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = k.1 * u.1 * k.1ᴴ := rfl
  rw [hmul, Matrix.trace_mul_comm (k.1 * u.1) k.1ᴴ, ← Matrix.mul_assoc,
    unitary_conjTranspose_mul_self k, Matrix.one_mul]

/-- **Universal Unitary Quasi-Triangle Inequality (`unitaryDefect_mul_le`):**
    `unitaryDefect (u * v) ≤ 2 * unitaryDefect u + 2 * unitaryDefect v` for all `u, v ∈ U(d)`. -/
theorem unitaryDefect_mul_le {d : ℕ} (u v : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect (u * v) ≤ 2 * unitaryDefect u + 2 * unitaryDefect v := by
  rw [unitaryDefect_eq_half_norm_sub_sq, unitaryDefect_eq_half_norm_sub_sq,
    unitaryDefect_eq_half_norm_sub_sq]
  have hid : (1 : Matrix (Fin d) (Fin d) ℂ) - (u * v).1 =
      (1 - u.1) * v.1 + (1 - v.1) := by
    change (1 : Matrix (Fin d) (Fin d) ℂ) - u.1 * v.1 = (1 - u.1) * v.1 + (1 - v.1)
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have htri : ‖(1 : Matrix (Fin d) (Fin d) ℂ) - (u * v).1‖ ≤
      ‖(1 : Matrix (Fin d) (Fin d) ℂ) - u.1‖ + ‖(1 : Matrix (Fin d) (Fin d) ℂ) - v.1‖ := by
    rw [hid]
    calc ‖(1 - u.1) * v.1 + (1 - v.1)‖
        ≤ ‖(1 - u.1) * v.1‖ + ‖1 - v.1‖ := norm_add_le _ _
      _ = ‖1 - u.1‖ + ‖1 - v.1‖ := by rw [frob_norm_unitary_mul_right]
  have hsq : ‖(1 : Matrix (Fin d) (Fin d) ℂ) - (u * v).1‖ ^ 2 ≤
      (‖(1 : Matrix (Fin d) (Fin d) ℂ) - u.1‖ + ‖(1 : Matrix (Fin d) (Fin d) ℂ) - v.1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖(1 : Matrix (Fin d) (Fin d) ℂ) - u.1‖ -
    ‖(1 : Matrix (Fin d) (Fin d) ℂ) - v.1‖)]

theorem unitaryDefect_mul4_le {d : ℕ} (x1 x2 x3 x4 : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect (x1 * x2 * x3 * x4) ≤
      4 * (unitaryDefect x1 + unitaryDefect x2 + unitaryDefect x3 + unitaryDefect x4) := by
  have hassoc : x1 * x2 * x3 * x4 = (x1 * x2) * (x3 * x4) := by group
  rw [hassoc]
  linarith [unitaryDefect_mul_le (x1 * x2) (x3 * x4),
    unitaryDefect_mul_le x1 x2, unitaryDefect_mul_le x3 x4]

/-- **Universal Plaquette Perturbation Bound (`unitaryDefect_plaquette_le`):**
    Around any flat quadruple `c1 * c2 * c3⁻¹ * c4⁻¹ = 1` in `U(d)`, the perturbed plaquette
    defect is at most `4` times the sum of the four link defects. -/
theorem unitaryDefect_plaquette_le {d : ℕ}
    (e1 e2 e3 e4 c1 c2 c3 c4 : Matrix.unitaryGroup (Fin d) ℂ)
    (hflat : c1 * c2 * c3⁻¹ * c4⁻¹ = 1) :
    unitaryDefect ((e1 * c1) * (e2 * c2) * (e3 * c3)⁻¹ * (e4 * c4)⁻¹) ≤
      4 * (unitaryDefect e1 + unitaryDefect e2 + unitaryDefect e3 + unitaryDefect e4) := by
  have hc4 : c4 = c1 * c2 * c3⁻¹ := by
    calc c4 = (c1 * c2 * c3⁻¹ * c4⁻¹) * c4 := by rw [hflat, one_mul]
      _ = c1 * c2 * c3⁻¹ := by group
  subst hc4
  have hre : (e1 * c1) * (e2 * c2) * (e3 * c3)⁻¹ * (e4 * (c1 * c2 * c3⁻¹))⁻¹ =
      e1 * (c1 * e2 * c1⁻¹) * ((c1 * c2 * c3⁻¹) * e3⁻¹ * (c1 * c2 * c3⁻¹)⁻¹) * e4⁻¹ := by
    group
  rw [hre]
  have h := unitaryDefect_mul4_le e1 (c1 * e2 * c1⁻¹)
    ((c1 * c2 * c3⁻¹) * e3⁻¹ * (c1 * c2 * c3⁻¹)⁻¹) e4⁻¹
  rw [unitaryDefect_conj, unitaryDefect_conj, unitaryDefect_inv, unitaryDefect_inv] at h
  exact h

end UnitaryDefect

/-! ## Section 3. Preregistered Negative Controls (Zero-Box, Finite-Group Ceiling, 2D Skew-Hermitian) -/

section NegativeControls

/-- **Negative Control 1 (`no_hot_witness_at_zero_box_general`):**
    At box side `N = 0`, `swapDefect4D` vanishes identically for every `(G, L)`, so `0 < N`
    cannot be omitted from `general_hot_witness`. -/
theorem no_hot_witness_at_zero_box_general {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ β : ℝ, 1 / 80 ≤ swapDefect4D G L.carrier.wilsonPlaq β 0 := by
  rintro ⟨β, hβ⟩
  have hz : swapDefect4D G L.carrier.wilsonPlaq β 0 = 0 := by
    unfold swapDefect4D
    exact dite_eq_right (lt_irrefl 0)
  rw [hz] at hβ
  norm_num at hβ

/-- On any finite compact group `F` (`[Fintype F]` with discrete topology), every singleton has
    Haar probability `1 / |F|`. -/
lemma probHaar_singleton_fintype (F : Type*) [Group F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (x : F) :
    (probHaar F).real {x} = 1 / (Fintype.card F : ℝ) := by
  have huniv : ∑ y : F, (probHaar F).real {y} = 1 := by
    have huniv_enn : ∑ y : F, probHaar F {y} = 1 := by
      have heq : (Set.univ : Set F) = ⋃ y ∈ (Finset.univ : Finset F), ({y} : Set F) := by
        ext y; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F) : Set F)
          (fun y : F ↦ ({y} : Set F)) :=
        fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
      calc ∑ y : F, probHaar F {y}
          = probHaar F (⋃ y ∈ (Finset.univ : Finset F), ({y} : Set F)) :=
              (measure_biUnion_finset hdisj (fun a _ ↦ measurableSet_singleton a)).symm
        _ = probHaar F Set.univ := by rw [← heq]
        _ = 1 := measure_univ
    have htr := congrArg ENNReal.toReal huniv_enn
    rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at htr
    exact htr
  have hall : ∀ y : F, (probHaar F).real {y} = (probHaar F).real {x} := by
    intro y
    have hmap := probHaar_mul_left F (x * y⁻¹)
    have hset : (fun g : F ↦ x * y⁻¹ * g) ⁻¹' ({x} : Set F) = {y} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hg
        calc g = (x * y⁻¹)⁻¹ * (x * y⁻¹ * g) := by group
          _ = (x * y⁻¹)⁻¹ * x := by rw [hg]
          _ = y := by group
      · rintro rfl
        group
    have hm : Measurable (fun g : F ↦ x * y⁻¹ * g) := measurable_const_mul _
    have hmeas : probHaar F {y} = probHaar F {x} := by
      calc probHaar F {y} = probHaar F ((fun g : F ↦ x * y⁻¹ * g) ⁻¹' {x}) := by rw [hset]
        _ = (Measure.map (fun g : F ↦ x * y⁻¹ * g) (probHaar F)) {x} :=
            (Measure.map_apply hm (measurableSet_singleton x)).symm
        _ = probHaar F {x} := by rw [hmap]
    simp only [MeasureTheory.measureReal_def, hmeas]
  simp_rw [hall] at huniv
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at huniv
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

/-- **Negative Control 2 (`finiteGroup_swapDefect_bounded`):**
    On every finite group `F`, `swapDefect4D F s β L` is uniformly bounded above by
    `(64 * L ^ 4) * log |F|` for **all** `β : ℝ`, refuting `exp_swapDefect_ge`'s unbounded
    growth `c * √β → +∞` whenever connectedness / positive Lie dimension is dropped. -/
theorem finiteGroup_swapDefect_bounded (F : Type*) [Group F] [Fintype F] [TopologicalSpace F]
    [DiscreteTopology F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {s : F → ℝ} {d : ℝ} (hd1 : s 1 = d) (hle : ∀ g : F, s g ≤ d) (β : ℝ) (L : ℕ) :
    swapDefect4D F s β L ≤ (64 * L ^ 4 : ℝ) * Real.log (Fintype.card F) := by
  classical
  have hcard1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card F) := Real.log_nonneg hcard1
  by_cases hL : 0 < L
  · letI : NeZero L := ⟨hL.ne'⟩
    set b : ℝ := max β 0
    have hb : 0 ≤ b := le_max_right β 0
    have hs_cont : Continuous s := continuous_of_discreteTopology
    -- Upper bound on Z_half: pointwise Boltzmann <= exp(48 L^4 b d)
    have hZhalf_le : wilsonPartition4D F s b (boxHalf4D L) ≤
        Real.exp (b * d * (48 * (L : ℝ) ^ 4)) := by
      have hpt : ∀ U : Link4D (boxHalf4D L) → F,
          wilsonBoltzmann4D s b U ≤ Real.exp (b * d * (48 * (L : ℝ) ^ 4)) := by
        intro U
        unfold wilsonBoltzmann4D wilsonAction4D
        apply Real.exp_le_exp.mpr
        have hsum : ∑ p : Plaquette4D (boxHalf4D L), s (plaquetteHolonomy4D U p) ≤
            (48 * (L : ℝ) ^ 4) * d := by
          calc ∑ p : Plaquette4D (boxHalf4D L), s (plaquetteHolonomy4D U p)
              ≤ ∑ _p : Plaquette4D (boxHalf4D L), d := Finset.sum_le_sum fun p _ ↦ hle _
            _ = (Fintype.card (Plaquette4D (boxHalf4D L)) : ℝ) * d := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = (48 * (L : ℝ) ^ 4) * d := by
                rw [card_plaquette4D_half L]; push_cast; ring
        have := mul_le_mul_of_nonneg_left hsum hb
        linarith
      calc wilsonPartition4D F s b (boxHalf4D L)
          ≤ ∫ _U : Link4D (boxHalf4D L) → F, Real.exp (b * d * (48 * (L : ℝ) ^ 4))
              ∂(linkHaar4D F (boxHalf4D L)) :=
            integral_mono (integrable_continuous_linkHaar4D F
              (continuous_wilsonBoltzmann4D F hs_cont b)) (integrable_const _) hpt
        _ = Real.exp (b * d * (48 * (L : ℝ) ^ 4)) := by
            rw [integral_const]; simp
    -- Lower bound on Z_full: restrict to the trivial flat configuration U0 = 1
    set U0 : Link4D (boxFull4D L) → F := fun _ ↦ 1
    have hU0_meas : (linkHaar4D F (boxFull4D L)).real {U0} =
        (1 / (Fintype.card F : ℝ)) ^ (64 * L ^ 4) := by
      have hset : ({U0} : Set (Link4D (boxFull4D L) → F)) =
          Set.pi Set.univ (fun _ : Link4D (boxFull4D L) ↦ ({(1 : F)} : Set F)) := by
        ext U
        simp [U0, funext_iff]
      unfold linkHaar4D
      rw [MeasureTheory.measureReal_def, hset, MeasureTheory.Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ]
      have hcardL : Fintype.card (Link4D (boxFull4D L)) = 64 * L ^ 4 := by
        rw [card_link4D]
        simp [Fin.prod_univ_four, boxFull4D]
        ring
      rw [hcardL, ENNReal.toReal_pow]
      congr 1
      change (probHaar F).real {(1 : F)} = 1 / (Fintype.card F : ℝ)
      exact probHaar_singleton_fintype F 1
    have hU0_val : wilsonBoltzmann4D s b U0 = Real.exp (b * d * (96 * (L : ℝ) ^ 4)) := by
      unfold wilsonBoltzmann4D wilsonAction4D
      congr 1
      have hol1 : ∀ p : Plaquette4D (boxFull4D L), plaquetteHolonomy4D U0 p = 1 := by
        intro p; simp [plaquetteHolonomy4D, U0]
      simp_rw [hol1, hd1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_plaquette4D_full L]
      push_cast
      ring
    have hZfull_ge : (1 / (Fintype.card F : ℝ)) ^ (64 * L ^ 4) *
        Real.exp (b * d * (96 * (L : ℝ) ^ 4)) ≤
        wilsonPartition4D F s b (boxFull4D L) := by
      have hpt : ∀ U : Link4D (boxFull4D L) → F,
          Set.indicator ({U0} : Set (Link4D (boxFull4D L) → F))
            (fun _ ↦ Real.exp (b * d * (96 * (L : ℝ) ^ 4))) U ≤
          wilsonBoltzmann4D s b U := by
        intro U
        by_cases hU : U ∈ ({U0} : Set (Link4D (boxFull4D L) → F))
        · rw [Set.indicator_of_mem hU]
          rw [Set.mem_singleton_iff.mp hU, hU0_val]
        · rw [Set.indicator_of_notMem hU]
          exact (Real.exp_pos _).le
      have hint_ind : Integrable (Set.indicator ({U0} : Set (Link4D (boxFull4D L) → F))
          (fun _ ↦ Real.exp (b * d * (96 * (L : ℝ) ^ 4)))) (linkHaar4D F (boxFull4D L)) :=
        (integrable_const _).indicator (measurableSet_singleton U0)
      have hm := integral_mono hint_ind
        (integrable_continuous_linkHaar4D F (continuous_wilsonBoltzmann4D F hs_cont b)) hpt
      rw [integral_indicator_const _ (measurableSet_singleton U0), smul_eq_mul, hU0_meas] at hm
      exact hm
    have hpos_half := wilsonPartition4D_pos F hs_cont b (boxHalf4D L)
    have hpos_full := wilsonPartition4D_pos F hs_cont b (boxFull4D L)
    have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := lt_of_lt_of_le one_pos hcard1
    have hpow_pos : (0 : ℝ) < (1 / (Fintype.card F : ℝ)) ^ (64 * L ^ 4) := by positivity
    have hlog_half : Real.log (wilsonPartition4D F s b (boxHalf4D L)) ≤
        b * d * (48 * (L : ℝ) ^ 4) := by
      have h := Real.log_le_log hpos_half hZhalf_le
      rwa [Real.log_exp] at h
    have hlog_full : b * d * (96 * (L : ℝ) ^ 4) -
        (64 * (L : ℝ) ^ 4) * Real.log (Fintype.card F) ≤
        Real.log (wilsonPartition4D F s b (boxFull4D L)) := by
      have h := Real.log_le_log (mul_pos hpow_pos (Real.exp_pos _)) hZfull_ge
      rw [Real.log_mul hpow_pos.ne' (Real.exp_pos _).ne', Real.log_pow, one_div, Real.log_inv,
        Real.log_exp] at h
      push_cast at h
      linarith
    unfold swapDefect4D
    simp only [hL, ↓reduceDIte]
    change 2 * Real.log (wilsonPartition4D F s b (boxHalf4D L)) -
        Real.log (wilsonPartition4D F s b (boxFull4D L)) ≤
      (64 * (L : ℝ) ^ 4) * Real.log (Fintype.card F)
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [swapDefect4D]

lemma frobInner_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (A : Matrix (Fin d) (Fin d) ℂ)
    (c : ι → ℝ) (B : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (∑ l ∈ s, c l • B l) = ∑ l ∈ s, c l * frobInner A (B l) := by
  unfold frobInner
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp [Algebra.smul_def]

/-- Skew-Hermitian Ad-invariance of `frobInner`: for skew-Hermitian `X` (`Xᴴ = -X`),
    `frobInner (X * Y - Y * X) Z + frobInner Y (X * Z - Z * X) = 0`. -/
lemma frobInner_commutator_skew {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (Y Z : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (X * Y - Y * X) Z + frobInner Y (X * Z - Z * X) = 0 := by
  unfold frobInner
  have htr : Matrix.trace ((X * Y - Y * X)ᴴ * Z) + Matrix.trace (Yᴴ * (X * Z - Z * X)) = 0 := by
    rw [← Matrix.trace_add]
    have h2 : (X * Y - Y * X)ᴴ * Z + Yᴴ * (X * Z - Z * X) =
        X * (Yᴴ * Z) - (Yᴴ * Z) * X := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX]
      noncomm_ring
    rw [h2, Matrix.trace_sub, Matrix.trace_mul_comm X (Yᴴ * Z), sub_self]
  simpa [← Complex.add_re] using congrArg Complex.re htr

lemma frobInner_commutator_self_left {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (X * Y - Y * X) X = 0 := by
  have h := frobInner_commutator_skew hX Y X
  simpa [frobInner] using h

lemma frobInner_commutator_self_right {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Yᴴ = -Y) :
    frobInner (X * Y - Y * X) Y = 0 := by
  have h := frobInner_commutator_self_left hY X
  have hneg : X * Y - Y * X = -(Y * X - X * Y) := by abel
  rw [hneg]
  unfold frobInner at h ⊢
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, h, neg_zero]

/-- **Negative Control 3 (`lieTangent_abelian_of_finrank_le_two`):**
    Every real subspace `V ≤ M_d(ℂ)` of skew-Hermitian matrices (`∀ X ∈ V, Xᴴ = -X`) that is
    closed under `[X, Y] = X * Y - Y * X` and has `Module.finrank ℝ V ≤ 2` is commutative!
    Proves `3 ≤ finrank ℝ (lieTangent H)` is sharp for non-abelian connected compact groups. -/
theorem lieTangent_abelian_of_finrank_le_two {d : ℕ}
    (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hskew : ∀ X ∈ V, Xᴴ = -X)
    (hbrack : ∀ X ∈ V, ∀ Y ∈ V, X * Y - Y * X ∈ V)
    (hdim : Module.finrank ℝ V ≤ 2) :
    ∀ X ∈ V, ∀ Y ∈ V, X * Y = Y * X := by
  intro X hX Y hY
  by_contra hne
  set C : Matrix (Fin d) (Fin d) ℂ := X * Y - Y * X
  have hC_ne : C ≠ 0 := sub_ne_zero.mpr hne
  have hC_mem : C ∈ V := hbrack X hX Y hY
  have horthX : frobInner C X = 0 := frobInner_commutator_self_left (hskew X hX) Y
  have horthY : frobInner C Y = 0 := frobInner_commutator_self_right X (hskew Y hY)
  have hCC_pos : 0 < frobInner C C := by
    rw [frobInner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hC_ne)
  let v : Fin 3 → V := ![⟨X, hX⟩, ⟨Y, hY⟩, ⟨C, hC_mem⟩]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • X + c 1 • Y + c 2 • C = 0 := by
      have h0 := congrArg Subtype.val hc
      rw [Fin.sum_univ_three] at h0
      simpa [v, add_assoc] using h0
    have hc2 : c 2 = 0 := by
      have hf := congrArg (frobInner C) hval
      have hsum : frobInner C (c 0 • X + c 1 • Y + c 2 • C) =
          c 0 * frobInner C X + c 1 * frobInner C Y + c 2 * frobInner C C := by
        have heq : c 0 • X + c 1 • Y + c 2 • C =
            ∑ i : Fin 3, c i • (![X, Y, C] i) := by
          rw [Fin.sum_univ_three]
          simp [add_assoc]
        rw [heq, frobInner_sum_right, Fin.sum_univ_three]
        simp [add_assoc]
      rw [hsum, horthX, horthY] at hf
      have hf0 : frobInner C 0 = 0 := by simp [frobInner]
      rw [hf0] at hf
      nlinarith
    have hXY : c 0 • X + c 1 • Y = 0 := by
      rw [hc2, zero_smul, add_zero] at hval
      exact hval
    have hc0 : c 0 = 0 := by
      by_contra hc0_ne
      have hX_eq : X = (-(c 0)⁻¹ * c 1) • Y := by
        have h1 : c 0 • X = -(c 1 • Y) := eq_neg_of_add_eq_zero_left hXY
        have h2 := congrArg ((c 0)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hc0_ne, smul_neg, smul_smul, ← neg_smul] at h2
        simpa [neg_mul] using h2
      apply hC_ne
      dsimp [C]
      rw [hX_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_self]
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hXY
      by_contra hc1_ne
      have hY0 : Y = 0 := (smul_eq_zero.mp hXY).resolve_left hc1_ne
      apply hC_ne
      simp [C, hY0]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

end NegativeControls

end Chunk1Scope

/-! ## Section 4. Von Neumann Tangent Lie Subalgebra, Local Surjectivity, and `3 ≤ m` -/

/-! ### 4.0 Isolated Frobenius Norm Bridge (`frobNorm` without Topology Diamonds) -/

/-- Real Frobenius norm `frobNorm A = √(frobInner A A)` on `M_d(ℂ)`. Defined without activating
    `Matrix.Norms.Frobenius` globally so `Matrix (Fin d) (Fin d) ℂ` carries a single canonical
    product `TopologicalSpace` instance throughout. -/
def frobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (frobInner A A)

section FrobBridge

open scoped Matrix.Norms.Frobenius

lemma frobNorm_eq_frob {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm A = ‖A‖ := by
  unfold frobNorm
  rw [frobInner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg A)]

lemma frobNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNorm A := by
  rw [frobNorm_eq_frob]; exact norm_nonneg A

@[simp]
lemma frobNorm_zero {d : ℕ} : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  rw [frobNorm_eq_frob]; exact norm_zero

lemma frobNorm_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_eq_frob]; exact norm_eq_zero

lemma frobNorm_pos_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    0 < frobNorm A ↔ A ≠ 0 := by
  rw [frobNorm_eq_frob]; exact norm_pos_iff

@[simp]
lemma frobNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (-A) = frobNorm A := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob]; exact norm_neg A

lemma frobNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob, frobNorm_eq_frob]; exact norm_add_le A B

lemma frobNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob, frobNorm_eq_frob]; exact norm_sub_le A B

lemma frobNorm_sub_rev {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob]; exact norm_sub_rev A B

lemma frobNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob, frobNorm_eq_frob]
  exact Matrix.frobenius_norm_mul A B

lemma frobNorm_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob]
  exact Matrix.frobenius_norm_conjTranspose A

lemma frobNorm_unitary_mul_left {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm ((u : Matrix (Fin d) (Fin d) ℂ) * A) = frobNorm A := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob]
  exact frob_norm_unitary_mul_left u A

lemma frobNorm_unitary_mul_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm (A * (u : Matrix (Fin d) (Fin d) ℂ)) = frobNorm A := by
  rw [frobNorm_eq_frob, frobNorm_eq_frob]
  exact frob_norm_unitary_mul_right A u

lemma frobInner_self_eq_frobNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A A = frobNorm A ^ 2 := by
  rw [frobNorm_eq_frob]
  exact frobInner_self_eq_norm_sq A

lemma unitaryDefect_eq_half_frobNorm_sub_sq {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryDefect u = (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - u.1) ^ 2 := by
  rw [frobNorm_eq_frob]
  exact unitaryDefect_eq_half_norm_sub_sq u

lemma frobNorm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, frobNorm (g i) := by
  simp_rw [frobNorm_eq_frob]
  exact norm_sum_le s g

end FrobBridge

section VonNeumannLie

/-! ### 4.1 Diamond-Free Frobenius Inner Product & Matrix Power-Series Calculus -/

lemma frobInner_add_right {d : ℕ} (A B₁ B₂ : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

lemma frobInner_sub_right {d : ℕ} (A B₁ B₂ : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

lemma frobInner_smul_right {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_apply_sum, frobInner_apply_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
  ring

lemma frobInner_add_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  rw [frobInner_symm, frobInner_add_right, frobInner_symm B A₁, frobInner_symm B A₂]

lemma frobInner_sub_left {d : ℕ} (A₁ A₂ B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  rw [frobInner_symm, frobInner_sub_right, frobInner_symm B A₁, frobInner_symm B A₂]

lemma frobInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (c • A) B = c * frobInner A B := by
  rw [frobInner_symm, frobInner_smul_right, frobInner_symm B A]

@[simp]
lemma frobInner_zero_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobInner A 0 = 0 := by simp [frobInner]

@[simp]
lemma frobInner_zero_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobInner 0 A = 0 := by simp [frobInner]

lemma frobNorm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_smul_left, frobInner_smul_right,
      frobInner_self_eq_frobNorm_sq, mul_pow, sq_abs]
    ring
  nlinarith [frobNorm_nonneg (c • A), mul_nonneg (abs_nonneg c) (frobNorm_nonneg A)]

lemma matrix_entry_norm_le_frobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖A i j‖ ≤ frobNorm A := by
  have hsq : ‖A i j‖ ^ 2 ≤ frobNorm A ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    let g : Fin d → Fin d → ℝ := fun i' j' ↦ (A i' j').re * (A i' j').re + (A i' j').im * (A i' j').im
    have hnn : ∀ i' j', 0 ≤ g i' j' := fun i' j' ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have h1 : g i j ≤ ∑ j' : Fin d, g i j' :=
      Finset.single_le_sum (f := g i) (fun j' _ ↦ hnn i j') (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, g i j' ≤ ∑ i' : Fin d, ∑ j' : Fin d, g i' j' :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d, g i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnn i' j') (Finset.mem_univ i)
    exact h1.trans h2
  nlinarith [norm_nonneg (A i j), frobNorm_nonneg A]

lemma continuous_frobInner_pair {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g : X → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X ↦ frobInner (f x) (g x)) := by
  have heq : (fun x : X ↦ frobInner (f x) (g x)) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((f x i j).re * (g x i j).re + (f x i j).im * (g x i j).im) := by
    funext x
    exact frobInner_apply_sum (f x) (g x)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hc1 : Continuous (fun x : X ↦ f x i j) := hf.matrix_elem i j
  have hc2 : Continuous (fun x : X ↦ g x i j) := hg.matrix_elem i j
  exact ((Complex.continuous_re.comp hc1).mul (Complex.continuous_re.comp hc2)).add
    ((Complex.continuous_im.comp hc1).mul (Complex.continuous_im.comp hc2))

lemma continuous_frobNorm {d : ℕ} :
    Continuous (frobNorm : Matrix (Fin d) (Fin d) ℂ → ℝ) := by
  unfold frobNorm
  exact Real.continuous_sqrt.comp (continuous_frobInner_pair continuous_id continuous_id)

lemma tendsto_matrix_of_entry {α : Type*} {l : Filter α} {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℂ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ i j : Fin d, Tendsto (fun x ↦ f x i j) l (𝓝 (A i j))) :
    Tendsto f l (𝓝 A) := by
  have hp : Tendsto (fun x : α ↦ fun i j : Fin d ↦ f x i j) l
      (𝓝 (fun i j : Fin d ↦ A i j)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  have hc : Continuous (Matrix.of : (Fin d → Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact (hc.tendsto (fun i j : Fin d ↦ A i j)).comp hp

lemma tendsto_matrix_of_tendsto_frobNorm {α : Type*} {l : Filter α} {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℂ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : Tendsto (fun x ↦ frobNorm (f x - A)) l (𝓝 0)) :
    Tendsto f l (𝓝 A) := by
  refine tendsto_matrix_of_entry fun i j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun x ↦ matrix_entry_norm_le_frobNorm (f x - A) i j) h

lemma tendsto_frobNorm_of_tendsto_matrix {α : Type*} {l : Filter α} {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℂ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : Tendsto f l (𝓝 A)) :
    Tendsto (fun x ↦ frobNorm (f x - A)) l (𝓝 0) := by
  have hsub : Tendsto (fun x ↦ f x - A) l (𝓝 (A - A)) :=
    h.sub (tendsto_const_nhds (x := A))
  rw [sub_self] at hsub
  have h0 := (continuous_frobNorm.tendsto (0 : Matrix (Fin d) (Fin d) ℂ)).comp hsub
  rw [frobNorm_zero] at h0
  exact h0

lemma isCompact_frob_closedBall {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) (R : ℝ) :
    IsCompact {A : Matrix (Fin d) (Fin d) ℂ | frobNorm (A - Y) ≤ R} := by
  set M : ℝ := frobNorm Y + max R 0
  have hB_comp : IsCompact ((Metric.closedBall (0 : ℂ) M).matrix :
      Set (Matrix (Fin d) (Fin d) ℂ)) :=
    (isCompact_closedBall (0 : ℂ) M).matrix
  have hcl : IsClosed {A : Matrix (Fin d) (Fin d) ℂ | frobNorm (A - Y) ≤ R} :=
    isClosed_le (continuous_frobNorm.comp (continuous_id.sub continuous_const)) continuous_const
  refine hB_comp.of_isClosed_subset hcl fun A hA i j ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖A i j‖ ≤ ‖(A - Y) i j‖ + ‖Y i j‖ := by
    have heq : A i j = (A - Y) i j + Y i j := by simp
    rw [heq]
    exact norm_add_le _ _
  have h2 : ‖(A - Y) i j‖ ≤ frobNorm (A - Y) := matrix_entry_norm_le_frobNorm (A - Y) i j
  have h3 : ‖Y i j‖ ≤ frobNorm Y := matrix_entry_norm_le_frobNorm Y i j
  have h4 : R ≤ max R 0 := le_max_left R 0
  have hA' : frobNorm (A - Y) ≤ R := hA
  dsimp [M]
  linarith

lemma geom_half_partial_bound {d : ℕ} {f : ℕ → Matrix (Fin d) (Fin d) ℂ} {c : ℝ}
    (hstep : ∀ n : ℕ, frobNorm (f (n + 1) - f n) ≤ c * (1 / 2 : ℝ) ^ n) :
    ∀ n : ℕ, frobNorm (f n - f 0) ≤ (2 - 2 * (1 / 2 : ℝ) ^ n) * c := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : f (k + 1) - f 0 = (f (k + 1) - f k) + (f k - f 0) :=
      (sub_add_sub_cancel (f (k + 1)) (f k) (f 0)).symm
    rw [hsplit]
    calc frobNorm ((f (k + 1) - f k) + (f k - f 0))
        ≤ frobNorm (f (k + 1) - f k) + frobNorm (f k - f 0) := frobNorm_add_le _ _
      _ ≤ c * (1 / 2 : ℝ) ^ k + (2 - 2 * (1 / 2 : ℝ) ^ k) * c := add_le_add (hstep k) ih
      _ = (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) * c := by rw [pow_succ]; ring

lemma cauchy_matrix_converges {d : ℕ} {f : ℕ → Matrix (Fin d) (Fin d) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hstep : ∀ n : ℕ, frobNorm (f (n + 1) - f n) ≤ c * (1 / 2 : ℝ) ^ n) :
    ∃ L : Matrix (Fin d) (Fin d) ℂ, Tendsto f atTop (𝓝 L) ∧ frobNorm (L - f 0) ≤ 2 * c := by
  have hentry : ∀ i j : Fin d, ∃ z : ℂ, Tendsto (fun n ↦ f n i j) atTop (𝓝 z) := by
    intro i j
    have hcau : CauchySeq (fun n ↦ f n i j) := by
      refine cauchySeq_of_le_geometric (1 / 2 : ℝ) c (by norm_num) fun n ↦ ?_
      rw [dist_comm, dist_eq_norm]
      exact (matrix_entry_norm_le_frobNorm (f (n + 1) - f n) i j).trans (hstep n)
    exact cauchySeq_tendsto_of_complete hcau
  choose g hg using fun i j ↦ hentry i j
  let L : Matrix (Fin d) (Fin d) ℂ := Matrix.of g
  have hconv : Tendsto f atTop (𝓝 L) := tendsto_matrix_of_entry hg
  have hnorm_tend : Tendsto (fun n ↦ frobNorm (f n - f 0)) atTop (𝓝 (frobNorm (L - f 0))) :=
    ((continuous_frobNorm.comp (continuous_id.sub continuous_const)).tendsto L).comp hconv
  have hbound : ∀ n : ℕ, frobNorm (f n - f 0) ≤ 2 * c := by
    intro n
    have hb := geom_half_partial_bound hstep n
    have hpow_nn : 0 ≤ 2 * (1 / 2 : ℝ) ^ n * c := by positivity
    linarith
  exact ⟨L, hconv, le_of_tendsto' hnorm_tend hbound⟩

lemma frobNorm_pow_le_of_pos {d : ℕ} {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A ^ n) ≤ frobNorm A ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ A (m + 1), pow_succ (frobNorm A) (m + 1)]
    exact (frobNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (ih (Nat.succ_pos m)) (frobNorm_nonneg A))

lemma frobNorm_pow_sub_pow_le {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A ^ n - B ^ n) ≤ (n : ℝ) * (frobNorm A + frobNorm B) ^ (n - 1) * frobNorm (A - B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : A ^ (m + 2) - B ^ (m + 2) =
        (A ^ (m + 1) - B ^ (m + 1)) * A + B ^ (m + 1) * (A - B) := by
      rw [pow_succ A (m + 1), pow_succ B (m + 1), Matrix.sub_mul, Matrix.mul_sub,
        sub_add_sub_cancel]
    rw [hsplit]
    have h1 : frobNorm ((A ^ (m + 1) - B ^ (m + 1)) * A) ≤
        ((m + 1 : ℕ) : ℝ) * (frobNorm A + frobNorm B) ^ m * frobNorm (A - B) *
          (frobNorm A + frobNorm B) := by
      calc frobNorm ((A ^ (m + 1) - B ^ (m + 1)) * A)
          ≤ frobNorm (A ^ (m + 1) - B ^ (m + 1)) * frobNorm A := frobNorm_mul_le _ _
        _ ≤ (((m + 1 : ℕ) : ℝ) * (frobNorm A + frobNorm B) ^ m * frobNorm (A - B)) *
              (frobNorm A + frobNorm B) := by
            refine mul_le_mul (ih (Nat.succ_pos m)) ?_ (frobNorm_nonneg A) ?_
            · linarith [frobNorm_nonneg B]
            · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) m))
                (frobNorm_nonneg (A - B))
    have h2 : frobNorm (B ^ (m + 1) * (A - B)) ≤
        (frobNorm A + frobNorm B) ^ (m + 1) * frobNorm (A - B) := by
      calc frobNorm (B ^ (m + 1) * (A - B))
          ≤ frobNorm (B ^ (m + 1)) * frobNorm (A - B) := frobNorm_mul_le _ _
        _ ≤ frobNorm B ^ (m + 1) * frobNorm (A - B) :=
            mul_le_mul_of_nonneg_right (frobNorm_pow_le_of_pos (Nat.succ_pos m) B)
              (frobNorm_nonneg _)
        _ ≤ (frobNorm A + frobNorm B) ^ (m + 1) * frobNorm (A - B) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (frobNorm_nonneg B) (by linarith [frobNorm_nonneg A]) (m + 1))
              (frobNorm_nonneg _)
    calc frobNorm ((A ^ (m + 1) - B ^ (m + 1)) * A + B ^ (m + 1) * (A - B))
        ≤ frobNorm ((A ^ (m + 1) - B ^ (m + 1)) * A) + frobNorm (B ^ (m + 1) * (A - B)) :=
          frobNorm_add_le _ _
      _ ≤ ((m + 1 : ℕ) : ℝ) * (frobNorm A + frobNorm B) ^ m * frobNorm (A - B) *
              (frobNorm A + frobNorm B) +
            (frobNorm A + frobNorm B) ^ (m + 1) * frobNorm (A - B) := add_le_add h1 h2
      _ = ((m + 2 : ℕ) : ℝ) * (frobNorm A + frobNorm B) ^ (m + 1) * frobNorm (A - B) := by
          rw [pow_succ (frobNorm A + frobNorm B) m]
          push_cast
          ring

lemma rat_inv_factorial_smul_eq_real {d : ℕ} (n : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (n !⁻¹ : ℚ) • M = ((n ! : ℝ)⁻¹) • M := by
  ext i j
  simp only [Matrix.smul_apply]
  exact (inv_natCast_smul_eq ℝ ℚ (n !) (M i j)).symm

lemma hasSum_matrix_and_frobNorm_le {d : ℕ} {g : ℕ → Matrix (Fin d) (Fin d) ℂ} {b : ℕ → ℝ}
    (hb : Summable b) (hgb : ∀ n : ℕ, frobNorm (g n) ≤ b n) :
    HasSum g (∑' n : ℕ, g n) ∧ frobNorm (∑' n : ℕ, g n) ≤ ∑' n : ℕ, b n := by
  have hij : ∀ i j : Fin d, Summable (fun n : ℕ ↦ g n i j) := fun i j ↦
    Summable.of_norm_bounded hb fun n ↦ (matrix_entry_norm_le_frobNorm (g n) i j).trans (hgb n)
  let ofHom : (Fin d → Fin d → ℂ) →+ Matrix (Fin d) (Fin d) ℂ :=
    { toFun := Matrix.of, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hc_of : Continuous ofHom :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hp : HasSum (fun n : ℕ ↦ fun i j : Fin d ↦ g n i j)
      (fun i j : Fin d ↦ ∑' n : ℕ, g n i j) :=
    Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ (hij i j).hasSum
  let S : Matrix (Fin d) (Fin d) ℂ := ofHom (fun i j : Fin d ↦ ∑' n : ℕ, g n i j)
  have hS : HasSum g S := hp.map ofHom hc_of
  have htsum_eq : ∑' n : ℕ, g n = S := hS.tsum_eq
  rw [htsum_eq]
  refine ⟨hS, ?_⟩
  have hpart : Tendsto (fun N : ℕ ↦ frobNorm (∑ n ∈ Finset.range N, g n))
      atTop (𝓝 (frobNorm S)) :=
    (continuous_frobNorm.tendsto S).comp hS.tendsto_sum_nat
  refine le_of_tendsto' hpart fun N ↦ ?_
  calc frobNorm (∑ n ∈ Finset.range N, g n)
      ≤ ∑ n ∈ Finset.range N, frobNorm (g n) := frobNorm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_le_sum fun n _ ↦ hgb n
    _ ≤ ∑' n : ℕ, b n :=
        hb.sum_le_tsum (Finset.range N) fun k _ ↦ (frobNorm_nonneg (g k)).trans (hgb k)

lemma real_exp_hasSum (R : ℝ) :
    HasSum (fun k : ℕ ↦ (k ! : ℝ)⁻¹ * R ^ k) (Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) R

lemma matrix_exp_hasSum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℚ) • A ^ n) (NormedSpace.exp A) := by
  let b : ℕ → ℝ := fun n ↦
    (if n = 0 then frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) else 0) +
      (n ! : ℝ)⁻¹ * frobNorm A ^ n
  have hb0 : Summable (fun n : ℕ ↦
      if n = 0 then frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) else (0 : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hne : n ≠ 0 := by simpa using hn
    simp [hne]
  have hb : Summable b := hb0.add (real_exp_hasSum (frobNorm A)).summable
  have hgb : ∀ n : ℕ, frobNorm ((n !⁻¹ : ℚ) • A ^ n) ≤ b n := by
    intro n
    rw [rat_inv_factorial_smul_eq_real, frobNorm_smul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rcases n with _ | k
    · simp [b]
    · simp only [b, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (frobNorm_pow_le_of_pos (Nat.succ_pos k) A)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h := (hasSum_matrix_and_frobNorm_le hb hgb).1
  have hexp : NormedSpace.exp A = ∑' n : ℕ, (n !⁻¹ : ℚ) • A ^ n :=
    congrFun NormedSpace.exp_eq_tsum_rat A
  rwa [← hexp] at h

/-- **Universal Matrix Exponential Linearization Bound (`exp_sub_exp_sub_linear_bound`):**
    `frobNorm (exp A - exp B - (A - B)) ≤ (frobNorm A + frobNorm B) * exp(frobNorm A + frobNorm B) * frobNorm (A - B)`
    for all `d : ℕ` and all `A, B ∈ M_d(ℂ)`, with zero `√d` dependence. -/
theorem exp_sub_exp_sub_linear_bound {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) ≤
      (frobNorm A + frobNorm B) * Real.exp (frobNorm A + frobNorm B) * frobNorm (A - B) := by
  have hdiff : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℚ) • A ^ n - (n !⁻¹ : ℚ) • B ^ n)
      (NormedSpace.exp A - NormedSpace.exp B) :=
    (matrix_exp_hasSum A).sub (matrix_exp_hasSum B)
  have hshift := (hasSum_nat_add_iff' 2).mpr hdiff
  have hfirst2 : (∑ i ∈ Finset.range 2, ((i !⁻¹ : ℚ) • A ^ i - (i !⁻¹ : ℚ) • B ^ i)) = A - B := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hfirst2] at hshift
  set R : ℝ := frobNorm A + frobNorm B
  let b : ℕ → ℝ := fun k ↦ ((k ! : ℝ)⁻¹ * R ^ k) * (R * frobNorm (A - B))
  have hb_has : HasSum b (Real.exp R * (R * frobNorm (A - B))) :=
    (real_exp_hasSum R).mul_right (R * frobNorm (A - B))
  have hterm : ∀ k : ℕ,
      frobNorm (((k + 2)!⁻¹ : ℚ) • A ^ (k + 2) - ((k + 2)!⁻¹ : ℚ) • B ^ (k + 2)) ≤ b k := by
    intro k
    rw [rat_inv_factorial_smul_eq_real, rat_inv_factorial_smul_eq_real, ← smul_sub,
      frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hpow := frobNorm_pow_sub_pow_le (Nat.succ_pos (k + 1)) A B
    have hfac_eq : (((k + 2)! : ℝ)⁻¹) * ((k + 2 : ℕ) : ℝ) = ((k + 1)! : ℝ)⁻¹ := by
      have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne1 : (((k + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
      field_simp [hne, hne1]
    have hfac_le : ((k + 1)! : ℝ)⁻¹ ≤ (k ! : ℝ)⁻¹ := by
      have hk_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact inv_anti₀ hk_pos (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
    calc (((k + 2)! : ℝ)⁻¹) * frobNorm (A ^ (k + 2) - B ^ (k + 2))
        ≤ (((k + 2)! : ℝ)⁻¹) * (((k + 2 : ℕ) : ℝ) * R ^ (k + 1) * frobNorm (A - B)) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (((k + 2)! : ℝ)⁻¹ * ((k + 2 : ℕ) : ℝ)) * (R ^ (k + 1) * frobNorm (A - B)) := by ring
      _ = ((k + 1)! : ℝ)⁻¹ * (R ^ k * (R * frobNorm (A - B))) := by rw [hfac_eq, pow_succ R k]; ring
      _ ≤ (k ! : ℝ)⁻¹ * (R ^ k * (R * frobNorm (A - B))) :=
          mul_le_mul_of_nonneg_right hfac_le
            (mul_nonneg (pow_nonneg (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) k)
              (mul_nonneg (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) (frobNorm_nonneg _)))
      _ = b k := by dsimp [b]; ring
  have htsum := (hasSum_matrix_and_frobNorm_le hb_has.summable hterm).2
  rw [hshift.tsum_eq, hb_has.tsum_eq] at htsum
  calc frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B))
      ≤ Real.exp R * (R * frobNorm (A - B)) := htsum
    _ = R * Real.exp R * frobNorm (A - B) := by ring

lemma exp_sub_one_sub_self_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A - 1 - A) ≤ frobNorm A ^ 2 * Real.exp (frobNorm A) := by
  have h := exp_sub_exp_sub_linear_bound A 0
  simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at h
  calc frobNorm (NormedSpace.exp A - 1 - A)
      ≤ frobNorm A * Real.exp (frobNorm A) * frobNorm A := h
    _ = frobNorm A ^ 2 * Real.exp (frobNorm A) := by ring

lemma exp_sub_one_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A - 1) ≤ frobNorm A * (1 + frobNorm A * Real.exp (frobNorm A)) := by
  have hsplit : NormedSpace.exp A - 1 = A + (NormedSpace.exp A - 1 - A) := by
    ext i j; simp
  rw [hsplit]
  have h1 := frobNorm_add_le A (NormedSpace.exp A - 1 - A)
  have h2 := exp_sub_one_sub_self_bound A
  linarith

lemma continuous_matrix_exp {d : ℕ} :
    Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) := by
  rw [continuous_iff_continuousAt]
  intro A
  unfold ContinuousAt
  apply tendsto_matrix_of_tendsto_frobNorm
  have hnorm0 : Tendsto (fun B : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm (B - A)) (𝓝 A) (𝓝 0) :=
    tendsto_frobNorm_of_tendsto_matrix tendsto_id
  have hnormB : Tendsto (fun B : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm B) (𝓝 A) (𝓝 (frobNorm A)) :=
    continuous_frobNorm.tendsto A
  have hupper : Tendsto (fun B : Matrix (Fin d) (Fin d) ℂ ↦
      (1 + (frobNorm B + frobNorm A) * Real.exp (frobNorm B + frobNorm A)) * frobNorm (B - A))
      (𝓝 A) (𝓝 0) := by
    have hc : Tendsto (fun B : Matrix (Fin d) (Fin d) ℂ ↦
        1 + (frobNorm B + frobNorm A) * Real.exp (frobNorm B + frobNorm A)) (𝓝 A)
        (𝓝 (1 + (frobNorm A + frobNorm A) * Real.exp (frobNorm A + frobNorm A))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add ((hnormB.add (tendsto_const_nhds (x := frobNorm A))).mul
        ((Real.continuous_exp.tendsto _).comp (hnormB.add (tendsto_const_nhds (x := frobNorm A)))))
    have hm := hc.mul hnorm0
    rw [mul_zero] at hm
    exact hm
  refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun B ↦ ?_) hupper
  have hsplit : NormedSpace.exp B - NormedSpace.exp A =
      (B - A) + (NormedSpace.exp B - NormedSpace.exp A - (B - A)) := by
    ext i j; simp
  rw [hsplit]
  have h1 := frobNorm_add_le (B - A) (NormedSpace.exp B - NormedSpace.exp A - (B - A))
  have h2 := exp_sub_exp_sub_linear_bound B A
  linarith

lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h3 : (1 / 2 : ℝ) * Real.exp x ≤ 1 := by
    calc (1 / 2 : ℝ) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

lemma tendsto_const_div_add_one_atTop_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := C)).mul h0
  rwa [mul_zero] at h

/-! ### 4.2 Unitary Exponential, Lie-Trotter, and `lieTangent H` -/

lemma conjTranspose_real_smul {d : ℕ} (t : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (t • A)ᴴ = t • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

lemma skew_real_smul {d : ℕ} (t : ℝ) {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) :
    (t • X)ᴴ = -(t • X) := by
  rw [conjTranspose_real_smul, hX, smul_neg]

lemma skew_add {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (X + Y)ᴴ = -(X + Y) := by
  rw [Matrix.conjTranspose_add, hX, hY]
  ext i j; simp; ring

lemma exp_mem_unitaryGroup_of_skew {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) :
    NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Unitary.mem_iff]
  have hconj : (NormedSpace.exp X)ᴴ = NormedSpace.exp (-X) := by
    rw [← Matrix.exp_conjTranspose, hX]
  constructor
  · change (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1
    rw [hconj, ← Matrix.exp_add_of_commute (-X) X (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  · change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
    rw [hconj, ← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]

/-- Canonical unitary matrix exponential `expUnitary X hX ∈ U(d)` for skew-Hermitian `X`. -/
def expUnitary {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = -X) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨NormedSpace.exp X, exp_mem_unitaryGroup_of_skew hX⟩

@[simp]
lemma expUnitary_val {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = -X) :
    (expUnitary X hX : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp X := rfl

lemma expUnitary_zero {d : ℕ} :
    expUnitary (0 : Matrix (Fin d) (Fin d) ℂ) (by simp) = 1 :=
  Subtype.ext NormedSpace.exp_zero

lemma expUnitary_neg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = -X) :
    expUnitary (-X) (by rw [Matrix.conjTranspose_neg, hX, neg_neg]) = (expUnitary X hX)⁻¹ := by
  apply Subtype.ext
  change NormedSpace.exp (-X) = (NormedSpace.exp X)ᴴ
  rw [← Matrix.exp_conjTranspose, hX]

lemma expUnitary_add_of_commute {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (hcomm : Commute X Y) :
    expUnitary (X + Y) (skew_add hX hY) =
      expUnitary X hX * expUnitary Y hY :=
  Subtype.ext (Matrix.exp_add_of_commute X Y hcomm)

lemma expUnitary_nsmul {d : ℕ} (n : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = -X) :
    expUnitary ((n : ℝ) • X) (skew_real_smul n hX) = (expUnitary X hX) ^ n := by
  apply Subtype.ext
  have hcast : ((n : ℝ) • X) = n • X := Nat.cast_smul_eq_nsmul ℝ n X
  rw [expUnitary_val, hcast, Matrix.exp_nsmul]
  rfl

lemma expUnitary_zsmul {d : ℕ} (z : ℤ) (X : Matrix (Fin d) (Fin d) ℂ) (hX : Xᴴ = -X) :
    expUnitary ((z : ℝ) • X) (skew_real_smul z hX) = (expUnitary X hX) ^ z := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simp only [Int.cast_natCast, zpow_natCast]
    exact expUnitary_nsmul n X hX
  · rw [_root_.zpow_neg, zpow_natCast, ← expUnitary_nsmul n X hX, ← expUnitary_neg]
    exact Subtype.ext (congrArg NormedSpace.exp (by push_cast; rw [neg_smul]))

/-- Unitary Frobenius power telescoping: `frobNorm (u^n - v^n) ≤ n * frobNorm (u - v)` on `U(d)`. -/
lemma unitary_pow_sub_frobNorm_le {d : ℕ} (u v : Matrix.unitaryGroup (Fin d) ℂ) (n : ℕ) :
    frobNorm (((u ^ n : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) -
      ((v ^ n : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) ≤
      (n : ℝ) * frobNorm ((u : Matrix (Fin d) (Fin d) ℂ) - (v : Matrix (Fin d) (Fin d) ℂ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : ((u ^ (k + 1) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) -
        ((v ^ (k + 1) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
        (((u ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) -
          ((v ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) * u.1 +
        ((v ^ k : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * (u.1 - v.1) := by
      change (u ^ k).1 * u.1 - (v ^ k).1 * v.1 = _
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    rw [hsplit]
    have h1 := frobNorm_add_le (((u ^ k).1 - (v ^ k).1) * u.1) ((v ^ k).1 * (u.1 - v.1))
    rw [frobNorm_unitary_mul_right, frobNorm_unitary_mul_left] at h1
    calc frobNorm (((u ^ k).1 - (v ^ k).1) * u.1 + (v ^ k).1 * (u.1 - v.1))
        ≤ frobNorm ((u ^ k).1 - (v ^ k).1) + frobNorm (u.1 - v.1) := h1
      _ ≤ (k : ℝ) * frobNorm (u.1 - v.1) + frobNorm (u.1 - v.1) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * frobNorm (u.1 - v.1) := by push_cast; ring

/-- Second-order remainder for `exp(s A) * exp(s B) - exp(s (A + B))` on `0 ≤ s ≤ 1`. -/
lemma exp_mul_exp_sub_exp_add_bound {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    frobNorm (NormedSpace.exp (s • A) * NormedSpace.exp (s • B) - NormedSpace.exp (s • (A + B))) ≤
      s ^ 2 * (frobNorm A * frobNorm B +
        frobNorm A ^ 2 * Real.exp (frobNorm A) * (1 + frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B))) +
        (1 + frobNorm A) * (frobNorm B ^ 2 * Real.exp (frobNorm B)) +
        (frobNorm A + frobNorm B) ^ 2 * Real.exp (frobNorm A + frobNorm B)) := by
  set RA : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (s • A) - 1 - s • A
  set RB : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (s • B) - 1 - s • B
  set RAB : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (s • (A + B)) - 1 - s • (A + B)
  set EB : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (s • B) - 1
  have hexpA : NormedSpace.exp (s • A) = 1 + s • A + RA := by dsimp [RA]; ext i j; simp
  have hexpB : NormedSpace.exp (s • B) = 1 + s • B + RB := by dsimp [RB]; ext i j; simp
  have hexpAB : NormedSpace.exp (s • (A + B)) = 1 + s • (A + B) + RAB := by
    dsimp [RAB]; ext i j; simp
  have hid : NormedSpace.exp (s • A) * NormedSpace.exp (s • B) - NormedSpace.exp (s • (A + B)) =
      (s ^ 2) • (A * B) + (RA + RA * EB) + (RB + (s • A) * RB) - RAB := by
    have hEB : s • B + RB = EB := by dsimp [RB, EB]; ext i j; simp
    rw [hexpA, hexpB, hexpAB, ← hEB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq, smul_add]
    ext i j; simp; ring
  have hRA : frobNorm RA ≤ s ^ 2 * (frobNorm A ^ 2 * Real.exp (frobNorm A)) := by
    have h := exp_sub_one_sub_self_bound (s • A)
    rw [frobNorm_smul, abs_of_nonneg hs0] at h
    have hexp_le : Real.exp (s * frobNorm A) ≤ Real.exp (frobNorm A) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg A) hs1)
    calc frobNorm RA ≤ (s * frobNorm A) ^ 2 * Real.exp (s * frobNorm A) := h
      _ ≤ (s * frobNorm A) ^ 2 * Real.exp (frobNorm A) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = s ^ 2 * (frobNorm A ^ 2 * Real.exp (frobNorm A)) := by ring
  have hRB : frobNorm RB ≤ s ^ 2 * (frobNorm B ^ 2 * Real.exp (frobNorm B)) := by
    have h := exp_sub_one_sub_self_bound (s • B)
    rw [frobNorm_smul, abs_of_nonneg hs0] at h
    have hexp_le : Real.exp (s * frobNorm B) ≤ Real.exp (frobNorm B) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg B) hs1)
    calc frobNorm RB ≤ (s * frobNorm B) ^ 2 * Real.exp (s * frobNorm B) := h
      _ ≤ (s * frobNorm B) ^ 2 * Real.exp (frobNorm B) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = s ^ 2 * (frobNorm B ^ 2 * Real.exp (frobNorm B)) := by ring
  have hRAB : frobNorm RAB ≤
      s ^ 2 * ((frobNorm A + frobNorm B) ^ 2 * Real.exp (frobNorm A + frobNorm B)) := by
    have h := exp_sub_one_sub_self_bound (s • (A + B))
    rw [frobNorm_smul, abs_of_nonneg hs0] at h
    have hab : frobNorm (A + B) ≤ frobNorm A + frobNorm B := frobNorm_add_le A B
    have hsab : s * frobNorm (A + B) ≤ frobNorm A + frobNorm B :=
      (mul_le_of_le_one_left (frobNorm_nonneg _) hs1).trans hab
    calc frobNorm RAB ≤ (s * frobNorm (A + B)) ^ 2 * Real.exp (s * frobNorm (A + B)) := h
      _ ≤ (s * (frobNorm A + frobNorm B)) ^ 2 * Real.exp (frobNorm A + frobNorm B) := by
          refine mul_le_mul (pow_le_pow_left₀ (mul_nonneg hs0 (frobNorm_nonneg _))
            (mul_le_mul_of_nonneg_left hab hs0) 2)
            (Real.exp_le_exp.mpr hsab) (Real.exp_pos _).le (sq_nonneg _)
      _ = s ^ 2 * ((frobNorm A + frobNorm B) ^ 2 * Real.exp (frobNorm A + frobNorm B)) := by ring
  have hEB : frobNorm EB ≤ frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B)) := by
    have h := exp_sub_one_bound (s • B)
    rw [frobNorm_smul, abs_of_nonneg hs0] at h
    have hsB : s * frobNorm B ≤ frobNorm B := mul_le_of_le_one_left (frobNorm_nonneg B) hs1
    have hprod : (s * frobNorm B) * Real.exp (s * frobNorm B) ≤
        frobNorm B * Real.exp (frobNorm B) :=
      mul_le_mul hsB (Real.exp_le_exp.mpr hsB) (Real.exp_pos _).le (frobNorm_nonneg B)
    calc frobNorm EB ≤ (s * frobNorm B) * (1 + (s * frobNorm B) * Real.exp (s * frobNorm B)) := h
      _ ≤ frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B)) :=
          mul_le_mul hsB (by linarith)
            (by have hp := mul_nonneg (mul_nonneg hs0 (frobNorm_nonneg B)) (Real.exp_pos (s * frobNorm B)).le; linarith)
            (frobNorm_nonneg B)
  have hsA : frobNorm (s • A) ≤ frobNorm A := by
    rw [frobNorm_smul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (frobNorm_nonneg A) hs1
  have ht1 : frobNorm ((s ^ 2) • (A * B)) ≤ s ^ 2 * (frobNorm A * frobNorm B) := by
    rw [frobNorm_smul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left (frobNorm_mul_le A B) (sq_nonneg s)
  have ht2 : frobNorm (RA + RA * EB) ≤
      s ^ 2 * (frobNorm A ^ 2 * Real.exp (frobNorm A) *
        (1 + frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B)))) := by
    have hm1 := frobNorm_add_le RA (RA * EB)
    have hm2 := frobNorm_mul_le RA EB
    calc frobNorm (RA + RA * EB)
        ≤ frobNorm RA * (1 + frobNorm EB) := by linarith
      _ ≤ (s ^ 2 * (frobNorm A ^ 2 * Real.exp (frobNorm A))) *
            (1 + frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B))) :=
          mul_le_mul hRA (by linarith) (by linarith [frobNorm_nonneg EB])
            (mul_nonneg (sq_nonneg s) (mul_nonneg (sq_nonneg (frobNorm A)) (Real.exp_pos _).le))
      _ = s ^ 2 * (frobNorm A ^ 2 * Real.exp (frobNorm A) *
            (1 + frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B)))) := by ring
  have ht3 : frobNorm (RB + (s • A) * RB) ≤
      s ^ 2 * ((1 + frobNorm A) * (frobNorm B ^ 2 * Real.exp (frobNorm B))) := by
    have hm1 := frobNorm_add_le RB ((s • A) * RB)
    have hm2 := frobNorm_mul_le (s • A) RB
    calc frobNorm (RB + (s • A) * RB)
        ≤ (1 + frobNorm (s • A)) * frobNorm RB := by linarith
      _ ≤ (1 + frobNorm A) * (s ^ 2 * (frobNorm B ^ 2 * Real.exp (frobNorm B))) :=
          mul_le_mul (by linarith) hRB (frobNorm_nonneg RB) (by linarith [frobNorm_nonneg A])
      _ = s ^ 2 * ((1 + frobNorm A) * (frobNorm B ^ 2 * Real.exp (frobNorm B))) := by ring
  rw [hid]
  have hs1 := frobNorm_sub_le ((s ^ 2) • (A * B) + (RA + RA * EB) + (RB + (s • A) * RB)) RAB
  have hs2 := frobNorm_add_le ((s ^ 2) • (A * B) + (RA + RA * EB)) (RB + (s • A) * RB)
  have hs3 := frobNorm_add_le ((s ^ 2) • (A * B)) (RA + RA * EB)
  linarith

/-- Unitary Lie-Trotter product formula in `U(d)`: for skew-Hermitian `A, B`,
    `(exp((1/(n+1)) A) * exp((1/(n+1)) B))^(n+1) → exp(A + B)` as `n → ∞`. -/
theorem unitary_lie_trotter {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    Tendsto (fun n : ℕ ↦
      (expUnitary ((1 / (n + 1 : ℝ)) • A) (skew_real_smul _ hA) *
        expUnitary ((1 / (n + 1 : ℝ)) • B) (skew_real_smul _ hB)) ^ (n + 1))
      atTop (𝓝 (expUnitary (A + B) (skew_add hA hB))) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  apply tendsto_matrix_of_tendsto_frobNorm
  set C : ℝ := frobNorm A * frobNorm B +
    frobNorm A ^ 2 * Real.exp (frobNorm A) * (1 + frobNorm B * (1 + frobNorm B * Real.exp (frobNorm B))) +
    (1 + frobNorm A) * (frobNorm B ^ 2 * Real.exp (frobNorm B)) +
    (frobNorm A + frobNorm B) ^ 2 * Real.exp (frobNorm A + frobNorm B)
  refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun n ↦ ?_)
    (tendsto_const_div_add_one_atTop_zero C)
  set un : Matrix.unitaryGroup (Fin d) ℂ :=
    expUnitary ((1 / (n + 1 : ℝ)) • A) (skew_real_smul _ hA) *
      expUnitary ((1 / (n + 1 : ℝ)) • B) (skew_real_smul _ hB)
  set vn : Matrix.unitaryGroup (Fin d) ℂ :=
    expUnitary ((1 / (n + 1 : ℝ)) • (A + B)) (skew_real_smul _ (skew_add hA hB))
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hvn_pow : vn ^ (n + 1) = expUnitary (A + B) (skew_add hA hB) := by
    have hmul : ((n + 1 : ℕ) : ℝ) • ((1 / (n + 1 : ℝ)) • (A + B)) = A + B := by
      rw [smul_smul]
      push_cast
      field_simp [hpos.ne']
      exact one_smul ℝ (A + B)
    rw [← expUnitary_nsmul]
    exact Subtype.ext (congrArg NormedSpace.exp hmul)
  change frobNorm (((un ^ (n + 1) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) -
    (expUnitary (A + B) (skew_add hA hB) : Matrix (Fin d) (Fin d) ℂ)) ≤ C * (1 / (n + 1 : ℝ))
  rw [← hvn_pow]
  have hs0 : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
  have hs1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpos.le
  have hstep1 := unitary_pow_sub_frobNorm_le un vn (n + 1)
  have hstep2 : frobNorm ((un : Matrix (Fin d) (Fin d) ℂ) - vn.1) ≤ (1 / (n + 1 : ℝ)) ^ 2 * C :=
    exp_mul_exp_sub_exp_add_bound A B hs0 hs1
  calc frobNorm (((un ^ (n + 1) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) -
        ((vn ^ (n + 1) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ))
      ≤ ((n + 1 : ℕ) : ℝ) * frobNorm ((un : Matrix (Fin d) (Fin d) ℂ) - vn.1) := hstep1
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((1 / (n + 1 : ℝ)) ^ 2 * C) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = C * (1 / (n + 1 : ℝ)) := by push_cast; field_simp [hpos.ne']

/-- **Von Neumann Tangent Lie Subalgebra (`lieTangent H hClosed`):**
    `{X ∈ M_d(ℂ) | Xᴴ = -X ∧ ∀ t : ℝ, expUnitary (t • X) ∈ H}` as an `ℝ`-submodule of `M_d(ℂ)`. -/
def lieTangent {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | ∃ hX : Xᴴ = -X, ∀ t : ℝ, expUnitary (t • X) (skew_real_smul t hX) ∈ H}
  zero_mem' := ⟨by simp, fun t ↦ by
    have : expUnitary (t • (0 : Matrix (Fin d) (Fin d) ℂ)) (skew_real_smul t (by simp)) = 1 := by
      simp [expUnitary_zero]
    rw [this]
    exact H.one_mem⟩
  add_mem' := by
    rintro X Y ⟨hX, hXH⟩ ⟨hY, hYH⟩
    refine ⟨skew_add hX hY, fun t ↦ ?_⟩
    have htrot := unitary_lie_trotter (skew_real_smul t hX) (skew_real_smul t hY)
    have heq_lim : expUnitary (t • X + t • Y)
        (skew_add (skew_real_smul t hX) (skew_real_smul t hY)) =
        expUnitary (t • (X + Y)) (skew_real_smul t (skew_add hX hY)) :=
      Subtype.ext (congrArg NormedSpace.exp (smul_add t X Y).symm)
    rw [heq_lim] at htrot
    refine hClosed.mem_of_tendsto htrot (Filter.Eventually.of_forall fun n ↦ H.pow_mem ?_ (n + 1))
    have h1 : expUnitary ((1 / (n + 1 : ℝ)) • (t • X))
        (skew_real_smul _ (skew_real_smul t hX)) =
        expUnitary (((1 / (n + 1 : ℝ)) * t) • X) (skew_real_smul _ hX) :=
      Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _))
    have h2 : expUnitary ((1 / (n + 1 : ℝ)) • (t • Y))
        (skew_real_smul _ (skew_real_smul t hY)) =
        expUnitary (((1 / (n + 1 : ℝ)) * t) • Y) (skew_real_smul _ hY) :=
      Subtype.ext (congrArg NormedSpace.exp (smul_smul _ _ _))
    rw [h1, h2]
    exact H.mul_mem (hXH _) (hYH _)
  smul_mem' := by
    rintro c X ⟨hX, hXH⟩
    refine ⟨skew_real_smul c hX, fun t ↦ ?_⟩
    have heq : expUnitary (t • (c • X)) (skew_real_smul t (skew_real_smul c hX)) =
        expUnitary ((t * c) • X) (skew_real_smul (t * c) hX) :=
      Subtype.ext (congrArg NormedSpace.exp (smul_smul t c X))
    rw [heq]
    exact hXH (t * c)

lemma isClosed_lieTangent {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    IsClosed (lieTangent H hClosed : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro X hXnot
  by_cases hskew : Xᴴ = -X
  · have hex_t : ∃ t : ℝ, expUnitary (t • X) (skew_real_smul t hskew) ∉ H := by
      by_contra hall
      exact hXnot ⟨hskew, fun t ↦ by by_contra ht; exact hall ⟨t, ht⟩⟩
    obtain ⟨t, ht⟩ := hex_t
    have hopenU : IsOpen ((H : Set (Matrix.unitaryGroup (Fin d) ℂ))ᶜ) := hClosed.isOpen_compl
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hopenU
    have hmemV : NormedSpace.exp (t • X) ∈ V := by
      have : expUnitary (t • X) (skew_real_smul t hskew) ∈ (H : Set _)ᶜ := ht
      rw [← hV_eq] at this
      exact this
    have hcont : Continuous (fun Y : Matrix (Fin d) (Fin d) ℂ ↦ NormedSpace.exp (t • Y)) :=
      continuous_matrix_exp.comp (continuous_id.const_smul t)
    refine Filter.mem_of_superset ((hV_open.preimage hcont).mem_nhds hmemV) fun Y hYV hYlie ↦ ?_
    have hmemH : expUnitary (t • Y) (skew_real_smul t hYlie.1) ∈ H := hYlie.2 t
    have hnotH : expUnitary (t • Y) (skew_real_smul t hYlie.1) ∈ (H : Set _)ᶜ := by
      rw [← hV_eq]
      exact hYV
    exact hnotH hmemH
  · have hcl_skew : IsClosed {Y : Matrix (Fin d) (Fin d) ℂ | Yᴴ = -Y} :=
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id.neg
    refine Filter.mem_of_superset (hcl_skew.isOpen_compl.mem_nhds hskew) fun Y hY hYlie ↦ ?_
    exact hY hYlie.1

lemma lieTangent_skew {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) :
    Xᴴ = -X :=
  hX.1

lemma lieTangent_exp_mem {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) (t : ℝ) :
    expUnitary (t • X) (skew_real_smul t hX.1) ∈ H :=
  hX.2 t

lemma lieTangent_exp_one_mem {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) :
    expUnitary X hX.1 ∈ H := by
  simpa [one_smul] using hX.2 1

def unitOfUnitary {d : ℕ} (u : Matrix.unitaryGroup (Fin d) ℂ) : (Matrix (Fin d) (Fin d) ℂ)ˣ where
  val := u.1
  inv := u.1ᴴ
  val_inv := unitary_mul_conjTranspose_self u
  inv_val := unitary_conjTranspose_mul_self u

/-- `Ad(H)`-invariance of `lieTangent H`: if `h ∈ H` and `Y ∈ lieTangent H`, then `h Y hᴴ ∈ lieTangent H`. -/
theorem lieTangent_ad_mem {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {h : Matrix.unitaryGroup (Fin d) ℂ} (hh : h ∈ H)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ lieTangent H hClosed) :
    h.1 * Y * h.1ᴴ ∈ lieTangent H hClosed := by
  have hskew : (h.1 * Y * h.1ᴴ)ᴴ = -(h.1 * Y * h.1ᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hY.1]
    simp [Matrix.mul_assoc]
  refine ⟨hskew, fun t ↦ ?_⟩
  have hconj : expUnitary (t • (h.1 * Y * h.1ᴴ)) (skew_real_smul t hskew) =
      h * expUnitary (t • Y) (skew_real_smul t hY.1) * h⁻¹ := by
    apply Subtype.ext
    change NormedSpace.exp (t • (h.1 * Y * h.1ᴴ)) = h.1 * NormedSpace.exp (t • Y) * h.1ᴴ
    have hsmul : t • (h.1 * Y * h.1ᴴ) =
        (unitOfUnitary h : Matrix (Fin d) (Fin d) ℂ) * (t • Y) *
          ((unitOfUnitary h)⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) := by
      change t • (h.1 * Y * h.1ᴴ) = h.1 * (t • Y) * h.1ᴴ
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hsmul, Matrix.exp_units_conj]
    rfl
  rw [hconj]
  exact H.mul_mem (H.mul_mem hh (hY.2 t)) (H.inv_mem hh)

/-- Second-order conjugation linearization:
    `frobNorm (exp(s X) Y exp(-s X) - Y - s (X Y - Y X)) ≤ C(X, Y) s^2` for `0 ≤ s ≤ 1`. -/
lemma ad_exp_sub_commutator_bound {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    frobNorm ((NormedSpace.exp (s • X) * Y) * NormedSpace.exp (-(s • X)) - Y -
      s • (X * Y - Y * X)) ≤
      s ^ 2 * (frobNorm X ^ 2 * frobNorm Y +
        frobNorm X ^ 2 * Real.exp (frobNorm X) * frobNorm Y *
          (1 + frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X))) +
        (1 + frobNorm X) * frobNorm Y * (frobNorm X ^ 2 * Real.exp (frobNorm X))) := by
  set R₁ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (s • X) - 1 - s • X
  set R₂ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (-(s • X)) - 1 - (-(s • X))
  set E₂ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp (-(s • X)) - 1
  have hexp1 : NormedSpace.exp (s • X) = 1 + s • X + R₁ := by dsimp [R₁]; ext i j; simp
  have hexp2 : NormedSpace.exp (-(s • X)) = 1 + (-(s • X)) + R₂ := by
    dsimp [R₂]; ext i j; simp; ring
  have hE₂_eq : -(s • X) + R₂ = E₂ := by dsimp [R₂, E₂]; ext i j; simp
  have hid : (NormedSpace.exp (s • X) * Y) * NormedSpace.exp (-(s • X)) - Y -
      s • (X * Y - Y * X) =
      -((s ^ 2) • ((X * Y) * X)) + (R₁ * Y + (R₁ * Y) * E₂) + (Y * R₂ + ((s • X) * Y) * R₂) := by
    rw [hexp1, hexp2, ← hE₂_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, ← sq, smul_sub]
    ext i j; simp; ring
  have hsX : s * frobNorm X ≤ frobNorm X := mul_le_of_le_one_left (frobNorm_nonneg X) hs1
  have hR₁ : frobNorm R₁ ≤ s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X)) := by
    have h := exp_sub_one_sub_self_bound (s • X)
    rw [frobNorm_smul, abs_of_nonneg hs0] at h
    calc frobNorm R₁ ≤ (s * frobNorm X) ^ 2 * Real.exp (s * frobNorm X) := h
      _ ≤ (s * frobNorm X) ^ 2 * Real.exp (frobNorm X) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsX) (sq_nonneg _)
      _ = s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X)) := by ring
  have hR₂ : frobNorm R₂ ≤ s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X)) := by
    have h := exp_sub_one_sub_self_bound (-(s • X))
    rw [frobNorm_neg, frobNorm_smul, abs_of_nonneg hs0] at h
    calc frobNorm R₂ ≤ (s * frobNorm X) ^ 2 * Real.exp (s * frobNorm X) := h
      _ ≤ (s * frobNorm X) ^ 2 * Real.exp (frobNorm X) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsX) (sq_nonneg _)
      _ = s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X)) := by ring
  have hE₂ : frobNorm E₂ ≤ frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)) := by
    have h := exp_sub_one_bound (-(s • X))
    rw [frobNorm_neg, frobNorm_smul, abs_of_nonneg hs0] at h
    have hprod : (s * frobNorm X) * Real.exp (s * frobNorm X) ≤
        frobNorm X * Real.exp (frobNorm X) :=
      mul_le_mul hsX (Real.exp_le_exp.mpr hsX) (Real.exp_pos _).le (frobNorm_nonneg X)
    calc frobNorm E₂ ≤ (s * frobNorm X) * (1 + (s * frobNorm X) * Real.exp (s * frobNorm X)) := h
      _ ≤ frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)) :=
          mul_le_mul hsX (by linarith)
            (by have hp := mul_nonneg (mul_nonneg hs0 (frobNorm_nonneg X)) (Real.exp_pos (s * frobNorm X)).le; linarith)
            (frobNorm_nonneg X)
  have ht1 : frobNorm (-((s ^ 2) • ((X * Y) * X))) ≤ s ^ 2 * (frobNorm X ^ 2 * frobNorm Y) := by
    rw [frobNorm_neg, frobNorm_smul, abs_of_nonneg (sq_nonneg s)]
    have hm : frobNorm ((X * Y) * X) ≤ frobNorm X ^ 2 * frobNorm Y := by
      calc frobNorm ((X * Y) * X) ≤ frobNorm (X * Y) * frobNorm X := frobNorm_mul_le _ _
        _ ≤ (frobNorm X * frobNorm Y) * frobNorm X :=
            mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg X)
        _ = frobNorm X ^ 2 * frobNorm Y := by ring
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg s)
  have ht2 : frobNorm (R₁ * Y + (R₁ * Y) * E₂) ≤
      s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X) * frobNorm Y *
        (1 + frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)))) := by
    have hRY : frobNorm (R₁ * Y) ≤ (s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X))) * frobNorm Y :=
      (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hR₁ (frobNorm_nonneg Y))
    have hm1 := frobNorm_add_le (R₁ * Y) ((R₁ * Y) * E₂)
    have hm2 := frobNorm_mul_le (R₁ * Y) E₂
    calc frobNorm (R₁ * Y + (R₁ * Y) * E₂)
        ≤ frobNorm (R₁ * Y) * (1 + frobNorm E₂) := by linarith
      _ ≤ ((s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X))) * frobNorm Y) *
            (1 + frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X))) :=
          mul_le_mul hRY (by linarith) (by linarith [frobNorm_nonneg E₂])
            (mul_nonneg (mul_nonneg (sq_nonneg s)
              (mul_nonneg (sq_nonneg (frobNorm X)) (Real.exp_pos _).le)) (frobNorm_nonneg Y))
      _ = s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X) * frobNorm Y *
            (1 + frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)))) := by ring
  have ht3 : frobNorm (Y * R₂ + ((s • X) * Y) * R₂) ≤
      s ^ 2 * ((1 + frobNorm X) * frobNorm Y * (frobNorm X ^ 2 * Real.exp (frobNorm X))) := by
    have hsXY : frobNorm ((s • X) * Y) ≤ frobNorm X * frobNorm Y := by
      calc frobNorm ((s • X) * Y) ≤ frobNorm (s • X) * frobNorm Y := frobNorm_mul_le _ _
        _ ≤ frobNorm X * frobNorm Y := by
            rw [frobNorm_smul, abs_of_nonneg hs0]
            exact mul_le_mul_of_nonneg_right hsX (frobNorm_nonneg Y)
    have hm1 := frobNorm_add_le (Y * R₂) (((s • X) * Y) * R₂)
    have hm2 := frobNorm_mul_le Y R₂
    have hm3 := frobNorm_mul_le ((s • X) * Y) R₂
    calc frobNorm (Y * R₂ + ((s • X) * Y) * R₂)
        ≤ (frobNorm Y + frobNorm ((s • X) * Y)) * frobNorm R₂ := by linarith
      _ ≤ ((1 + frobNorm X) * frobNorm Y) *
            (s ^ 2 * (frobNorm X ^ 2 * Real.exp (frobNorm X))) :=
          mul_le_mul (by linarith) hR₂ (frobNorm_nonneg R₂)
            (mul_nonneg (by linarith [frobNorm_nonneg X]) (frobNorm_nonneg Y))
      _ = s ^ 2 * ((1 + frobNorm X) * frobNorm Y * (frobNorm X ^ 2 * Real.exp (frobNorm X))) := by
          ring
  rw [hid]
  have hs1 := frobNorm_add_le (-((s ^ 2) • ((X * Y) * X)) + (R₁ * Y + (R₁ * Y) * E₂))
    (Y * R₂ + ((s • X) * Y) * R₂)
  have hs2 := frobNorm_add_le (-((s ^ 2) • ((X * Y) * X))) (R₁ * Y + (R₁ * Y) * E₂)
  linarith

/-- **Lie Bracket Closure (`lieTangent_commutator_mem`):**
    If `X, Y ∈ lieTangent H`, then `[X, Y] = X * Y - Y * X ∈ lieTangent H`. -/
theorem lieTangent_commutator_mem {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ lieTangent H hClosed) (hY : Y ∈ lieTangent H hClosed) :
    X * Y - Y * X ∈ lieTangent H hClosed := by
  set γ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun s ↦ (NormedSpace.exp (s • X) * Y) * NormedSpace.exp (-(s • X))
  have hγ_mem : ∀ s : ℝ, γ s ∈ lieTangent H hClosed := by
    intro s
    have hconj : NormedSpace.exp (-(s • X)) =
        (expUnitary (s • X) (skew_real_smul s hX.1)).1ᴴ := by
      change NormedSpace.exp (-(s • X)) = (NormedSpace.exp (s • X))ᴴ
      rw [← Matrix.exp_conjTranspose, skew_real_smul s hX.1]
    dsimp [γ]
    rw [hconj]
    exact lieTangent_ad_mem (hX.2 s) hY
  have hγ0 : γ 0 = Y := by
    dsimp [γ]
    rw [zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
  set C : ℝ := frobNorm X ^ 2 * frobNorm Y +
    frobNorm X ^ 2 * Real.exp (frobNorm X) * frobNorm Y *
      (1 + frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X))) +
    (1 + frobNorm X) * frobNorm Y * (frobNorm X ^ 2 * Real.exp (frobNorm X))
  have hslope : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) • (γ (1 / (n + 1 : ℝ)) - γ 0))
      atTop (𝓝 (X * Y - Y * X)) := by
    apply tendsto_matrix_of_tendsto_frobNorm
    refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun n ↦ ?_)
      (tendsto_const_div_add_one_atTop_zero C)
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hs0 : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
    have hs1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpos.le
    have hid : (n + 1 : ℝ) • (γ (1 / (n + 1 : ℝ)) - γ 0) - (X * Y - Y * X) =
        (n + 1 : ℝ) • (γ (1 / (n + 1 : ℝ)) - Y - (1 / (n + 1 : ℝ)) • (X * Y - Y * X)) := by
      symm
      rw [smul_sub, smul_smul, hγ0]
      field_simp [hpos.ne']
      rw [one_smul]
    rw [hid, frobNorm_smul, abs_of_nonneg hpos.le]
    have hb := ad_exp_sub_commutator_bound X Y hs0 hs1
    calc (n + 1 : ℝ) * frobNorm (γ (1 / (n + 1 : ℝ)) - Y - (1 / (n + 1 : ℝ)) • (X * Y - Y * X))
        ≤ (n + 1 : ℝ) * ((1 / (n + 1 : ℝ)) ^ 2 * C) :=
          mul_le_mul_of_nonneg_left hb hpos.le
      _ = C * (1 / (n + 1 : ℝ)) := by field_simp [hpos.ne']
  refine (isClosed_lieTangent H hClosed).mem_of_tendsto hslope (Filter.Eventually.of_forall fun n ↦ ?_)
  exact (lieTangent H hClosed).smul_mem _ ((lieTangent H hClosed).sub_mem (hγ_mem _) (hγ_mem 0))

/-! ### 4.3 Variational Orthogonal Projection & Quantitative Cartan Local Surjectivity -/

/-- Variational orthogonal projection onto any closed `ℝ`-submodule `W ≤ M_d(ℂ)` under `frobInner`. -/
lemma exists_frobOrth_decomp {d : ℕ} (W : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hW_closed : IsClosed (W : Set (Matrix (Fin d) (Fin d) ℂ)))
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    ∃ P ∈ W, ∀ X ∈ W, frobInner X (Y - P) = 0 := by
  set K : Set (Matrix (Fin d) (Fin d) ℂ) := (W : Set _) ∩ {P | frobNorm (P - Y) ≤ frobNorm Y}
  have h0K : (0 : Matrix (Fin d) (Fin d) ℂ) ∈ K :=
    ⟨W.zero_mem, by simp⟩
  have hK_comp : IsCompact K :=
    (isCompact_frob_closedBall Y (frobNorm Y)).inter_left hW_closed
  have hcont : ContinuousOn (fun P : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm (Y - P)) K :=
    (continuous_frobNorm.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨P₀, hP₀K, hminK⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hcont
  have hminW : ∀ P ∈ W, frobNorm (Y - P₀) ≤ frobNorm (Y - P) := by
    intro P hPW
    by_cases hball : frobNorm (P - Y) ≤ frobNorm Y
    · exact hminK ⟨hPW, hball⟩
    · have hgt : frobNorm Y < frobNorm (Y - P) := by
        rw [frobNorm_sub_rev] at hball
        exact not_le.mp hball
      have hle0 : frobNorm (Y - P₀) ≤ frobNorm Y := by simpa using hminK h0K
      exact le_of_lt (lt_of_le_of_lt hle0 hgt)
  refine ⟨P₀, hP₀K.1, fun X hXW ↦ ?_⟩
  by_cases hX0 : X = 0
  · subst hX0; simp
  · have hXX : 0 < frobInner X X := by
      rw [frobInner_self_eq_frobNorm_sq]
      exact sq_pos_of_pos (frobNorm_pos_iff.mpr hX0)
    set t : ℝ := frobInner X (Y - P₀) / frobInner X X
    have hP_mem : P₀ + t • X ∈ W := W.add_mem hP₀K.1 (W.smul_mem t hXW)
    have hsq_le : frobNorm (Y - P₀) ^ 2 ≤ frobNorm (Y - (P₀ + t • X)) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) (hminW _ hP_mem) 2
    rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq] at hsq_le
    have hsub : Y - (P₀ + t • X) = (Y - P₀) - t • X := sub_add_eq_sub_sub Y P₀ (t • X)
    rw [hsub] at hsq_le
    have hexp : frobInner ((Y - P₀) - t • X) ((Y - P₀) - t • X) =
        frobInner (Y - P₀) (Y - P₀) - 2 * t * frobInner X (Y - P₀) + t ^ 2 * frobInner X X := by
      calc frobInner ((Y - P₀) - t • X) ((Y - P₀) - t • X)
          = frobInner (Y - P₀) ((Y - P₀) - t • X) - frobInner (t • X) ((Y - P₀) - t • X) :=
            frobInner_sub_left _ _ _
        _ = (frobInner (Y - P₀) (Y - P₀) - t * frobInner (Y - P₀) X) -
              t * (frobInner X (Y - P₀) - t * frobInner X X) := by
            rw [frobInner_sub_right (Y - P₀) (Y - P₀) (t • X),
              frobInner_smul_right (Y - P₀) X t,
              frobInner_smul_left t X ((Y - P₀) - t • X),
              frobInner_sub_right X (Y - P₀) (t • X),
              frobInner_smul_right X X t]
        _ = frobInner (Y - P₀) (Y - P₀) - 2 * t * frobInner X (Y - P₀) + t ^ 2 * frobInner X X := by
            rw [frobInner_symm (Y - P₀) X]; ring
    rw [hexp] at hsq_le
    have hquad : 0 ≤ -(frobInner X (Y - P₀)) ^ 2 / frobInner X X := by
      have hid : -2 * t * frobInner X (Y - P₀) + t ^ 2 * frobInner X X =
          -(frobInner X (Y - P₀)) ^ 2 / frobInner X X := by
        dsimp [t]
        field_simp [hXX.ne']
        ring
      linarith
    have hnum_le : (frobInner X (Y - P₀)) ^ 2 ≤ 0 := by
      have := mul_nonneg hquad hXX.le
      have hdiv : (-(frobInner X (Y - P₀)) ^ 2 / frobInner X X) * frobInner X X =
          -(frobInner X (Y - P₀)) ^ 2 := div_mul_cancel₀ _ hXX.ne'
      linarith
    nlinarith [sq_nonneg (frobInner X (Y - P₀))]

lemma frobOrth_unique {d : ℕ} (W : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    {Y P₁ P₂ : Matrix (Fin d) (Fin d) ℂ}
    (hP₁ : P₁ ∈ W) (h₁ : ∀ X ∈ W, frobInner X (Y - P₁) = 0)
    (hP₂ : P₂ ∈ W) (h₂ : ∀ X ∈ W, frobInner X (Y - P₂) = 0) :
    P₁ = P₂ := by
  have hdiff_mem : P₁ - P₂ ∈ W := W.sub_mem hP₁ hP₂
  have h0 : frobInner (P₁ - P₂) (P₁ - P₂) = 0 := by
    have heq : P₁ - P₂ = (Y - P₂) - (Y - P₁) := by ext i j; simp
    calc frobInner (P₁ - P₂) (P₁ - P₂)
        = frobInner (P₁ - P₂) ((Y - P₂) - (Y - P₁)) := by rw [← heq]
      _ = frobInner (P₁ - P₂) (Y - P₂) - frobInner (P₁ - P₂) (Y - P₁) :=
          frobInner_sub_right _ _ _
      _ = 0 := by rw [h₂ _ hdiff_mem, h₁ _ hdiff_mem, sub_self]
  rw [frobInner_self_eq_frobNorm_sq] at h0
  exact sub_eq_zero.mp (frobNorm_eq_zero.mp (sq_eq_zero_iff.mp h0))

lemma frob_pythagoras {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (horth : frobInner A B = 0) :
    frobNorm (A + B) ^ 2 = frobNorm A ^ 2 + frobNorm B ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
    ← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_symm B A, horth]
  ring

def skewSpace (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {A | Aᴴ = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := skew_add hA hB
  smul_mem' c {A} hA := skew_real_smul c hA

def hermSpace (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {A | Aᴴ = A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA, hB]
  smul_mem' c {A} hA := by
    change (c • A)ᴴ = c • A
    rw [conjTranspose_real_smul, hA]

def orthSkew {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {W | Wᴴ = -W ∧ ∀ P ∈ lieTangent H hClosed, frobInner P W = 0}
  zero_mem' := ⟨by simp, fun P _ ↦ by simp⟩
  add_mem' {W₁ W₂} h₁ h₂ := ⟨skew_add h₁.1 h₂.1,
    fun P hP ↦ by rw [frobInner_add_right, h₁.2 P hP, h₂.2 P hP, add_zero]⟩
  smul_mem' c {W} h := ⟨skew_real_smul c h.1,
    fun P hP ↦ by rw [frobInner_smul_right, h.2 P hP, mul_zero]⟩

lemma orthSkew_skew {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : W ∈ orthSkew H hClosed) :
    Wᴴ = -W :=
  hW.1

lemma orthSkew_orth {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : W ∈ orthSkew H hClosed) :
    ∀ P ∈ lieTangent H hClosed, frobInner P W = 0 :=
  hW.2

lemma isClosed_orthSkew {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    IsClosed (orthSkew H hClosed : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hcl1 : IsClosed {W : Matrix (Fin d) (Fin d) ℂ | Wᴴ = -W} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id.neg
  have hcl2 : IsClosed {W : Matrix (Fin d) (Fin d) ℂ |
      ∀ P ∈ lieTangent H hClosed, frobInner P W = 0} := by
    have heq : {W : Matrix (Fin d) (Fin d) ℂ | ∀ P ∈ lieTangent H hClosed, frobInner P W = 0} =
        ⋂ P ∈ (lieTangent H hClosed : Set _), {W | frobInner P W = 0} := by
      ext W; simp
    rw [heq]
    exact isClosed_biInter fun P _ ↦
      isClosed_eq (continuous_frobInner_pair (continuous_const (y := P)) continuous_id)
        continuous_const
  exact hcl1.inter hcl2

/-- Canonical orthogonal projection `M_d(ℂ) → lieTangent H`. -/
def projLie {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (Y : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Classical.choose (exists_frobOrth_decomp (lieTangent H hClosed) (isClosed_lieTangent H hClosed) Y)

lemma projLie_mem {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    projLie H hClosed Y ∈ lieTangent H hClosed :=
  (Classical.choose_spec
    (exists_frobOrth_decomp (lieTangent H hClosed) (isClosed_lieTangent H hClosed) Y)).1

lemma projLie_orth {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    ∀ X ∈ lieTangent H hClosed, frobInner X (Y - projLie H hClosed Y) = 0 :=
  (Classical.choose_spec
    (exists_frobOrth_decomp (lieTangent H hClosed) (isClosed_lieTangent H hClosed) Y)).2

lemma projLie_sub {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    projLie H hClosed (A - B) = projLie H hClosed A - projLie H hClosed B := by
  refine frobOrth_unique (lieTangent H hClosed)
    (projLie_mem H hClosed (A - B)) (projLie_orth H hClosed (A - B))
    ((lieTangent H hClosed).sub_mem (projLie_mem H hClosed A) (projLie_mem H hClosed B)) ?_
  intro X hX
  have heq : (A - B) - (projLie H hClosed A - projLie H hClosed B) =
      (A - projLie H hClosed A) - (B - projLie H hClosed B) := by ext i j; simp; ring
  rw [heq, frobInner_sub_right, projLie_orth H hClosed A X hX,
    projLie_orth H hClosed B X hX, sub_self]

lemma projLie_zero {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    projLie H hClosed 0 = 0 := by
  have := projLie_sub H hClosed 0 0
  simpa using this

lemma projLie_frobNorm_le {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (projLie H hClosed Y) ≤ frobNorm Y := by
  set P := projLie H hClosed Y
  have hpyth := frob_pythagoras (projLie_orth H hClosed Y P (projLie_mem H hClosed Y))
  have hsum : P + (Y - P) = Y := by ext i j; simp
  rw [hsum] at hpyth
  nlinarith [sq_nonneg (frobNorm (Y - P)), frobNorm_nonneg P, frobNorm_nonneg Y]

def compS {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℝ) • (A + Aᴴ)

def compK {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℝ) • (A - Aᴴ)

def compP {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  projLie H hClosed (compK A)

def compW {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  compK A - compP H hClosed A

lemma comp_sum_eq {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    compP H hClosed A + compW H hClosed A + compS A = A := by
  dsimp [compW, compK, compS]
  ext i j
  simp [Complex.real_smul]
  ring

lemma compS_herm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : (compS A)ᴴ = compS A := by
  dsimp [compS]
  rw [conjTranspose_real_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]

lemma compK_skew {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : (compK A)ᴴ = -compK A := by
  dsimp [compK]
  rw [conjTranspose_real_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    ← smul_neg, neg_sub]

lemma compW_mem {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    compW H hClosed A ∈ orthSkew H hClosed := by
  refine ⟨?_, fun P hP ↦ projLie_orth H hClosed (compK A) P hP⟩
  dsimp [compW, compP]
  rw [Matrix.conjTranspose_sub, compK_skew A, (projLie_mem H hClosed (compK A)).1]
  ext i j; simp; ring

lemma compS_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    compS (A - B) = compS A - compS B := by
  dsimp [compS]
  rw [Matrix.conjTranspose_sub, ← smul_sub]
  congr 1; ext i j; simp; ring

lemma compK_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    compK (A - B) = compK A - compK B := by
  dsimp [compK]
  rw [Matrix.conjTranspose_sub, ← smul_sub]
  congr 1; ext i j; simp; ring

lemma compP_sub {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    compP H hClosed (A - B) = compP H hClosed A - compP H hClosed B := by
  dsimp [compP]
  rw [compK_sub, projLie_sub]

lemma compW_sub {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    compW H hClosed (A - B) = compW H hClosed A - compW H hClosed B := by
  dsimp [compW]
  rw [compK_sub, compP_sub]
  ext i j; simp; ring

lemma compS_frobNorm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : frobNorm (compS A) ≤ frobNorm A := by
  dsimp [compS]
  rw [frobNorm_smul, abs_of_nonneg (by positivity)]
  have h : frobNorm (A + Aᴴ) ≤ frobNorm A + frobNorm Aᴴ := frobNorm_add_le _ _
  rw [frobNorm_conjTranspose] at h
  linarith

lemma compK_frobNorm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : frobNorm (compK A) ≤ frobNorm A := by
  dsimp [compK]
  rw [frobNorm_smul, abs_of_nonneg (by positivity)]
  have h : frobNorm (A - Aᴴ) ≤ frobNorm A + frobNorm Aᴴ := frobNorm_sub_le _ _
  rw [frobNorm_conjTranspose] at h
  linarith

lemma compP_frobNorm_le {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (compP H hClosed A) ≤ frobNorm A :=
  (projLie_frobNorm_le H hClosed (compK A)).trans (compK_frobNorm_le A)

lemma compW_frobNorm_le {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (compW H hClosed A) ≤ frobNorm A := by
  set P := compP H hClosed A
  set W := compW H hClosed A
  have hpyth := frob_pythagoras (projLie_orth H hClosed (compK A) P (projLie_mem H hClosed _))
  have hsum : P + W = compK A := by
    change compP H hClosed A + (compK A - compP H hClosed A) = compK A
    ext i j; simp
  change frobNorm (P + W) ^ 2 = frobNorm P ^ 2 + frobNorm W ^ 2 at hpyth
  rw [hsum] at hpyth
  have hK := compK_frobNorm_le A
  have hKsq : frobNorm (compK A) ^ 2 ≤ frobNorm A ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) hK 2
  nlinarith [sq_nonneg (frobNorm P), frobNorm_nonneg W, frobNorm_nonneg A]

/-- Local bi-Lipschitz bounds on `NormedSpace.exp` on the closed Frobenius ball of radius `1/10`. -/
lemma exp_biLipschitz_tenth {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : frobNorm A ≤ 1 / 10) (hB : frobNorm B ≤ 1 / 10) :
    (1 / 2 : ℝ) * frobNorm (A - B) ≤ frobNorm (NormedSpace.exp A - NormedSpace.exp B) ∧
      frobNorm (NormedSpace.exp A - NormedSpace.exp B) ≤ (3 / 2 : ℝ) * frobNorm (A - B) := by
  have hrem := exp_sub_exp_sub_linear_bound A B
  have hexp2 : Real.exp (frobNorm A + frobNorm B) ≤ 2 := exp_le_two_of_le_half (by linarith)
  have hrem_half : frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) ≤
      (1 / 2 : ℝ) * frobNorm (A - B) := by
    calc frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B))
        ≤ (frobNorm A + frobNorm B) * Real.exp (frobNorm A + frobNorm B) * frobNorm (A - B) := hrem
      _ ≤ (1 / 5 : ℝ) * 2 * frobNorm (A - B) := by
          refine mul_le_mul_of_nonneg_right ?_ (frobNorm_nonneg _)
          exact mul_le_mul (by linarith) hexp2 (Real.exp_pos _).le (by positivity)
      _ ≤ (1 / 2 : ℝ) * frobNorm (A - B) := by linarith [frobNorm_nonneg (A - B)]
  constructor
  · have htri : frobNorm (A - B) ≤ frobNorm (NormedSpace.exp A - NormedSpace.exp B) +
        frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := by
      have hid : A - B = (NormedSpace.exp A - NormedSpace.exp B) -
          (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := by ext i j; simp
      calc frobNorm (A - B)
          = frobNorm ((NormedSpace.exp A - NormedSpace.exp B) -
              (NormedSpace.exp A - NormedSpace.exp B - (A - B))) := congrArg frobNorm hid
        _ ≤ frobNorm (NormedSpace.exp A - NormedSpace.exp B) +
              frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := frobNorm_sub_le _ _
    linarith
  · have htri : frobNorm (NormedSpace.exp A - NormedSpace.exp B) ≤
        frobNorm (A - B) + frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := by
      have hid : NormedSpace.exp A - NormedSpace.exp B =
          (A - B) + (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := by ext i j; simp
      calc frobNorm (NormedSpace.exp A - NormedSpace.exp B)
          = frobNorm ((A - B) + (NormedSpace.exp A - NormedSpace.exp B - (A - B))) :=
            congrArg frobNorm hid
        _ ≤ frobNorm (A - B) + frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) :=
            frobNorm_add_le _ _
    linarith

def psiTri {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (NormedSpace.exp (compP H hClosed A) * NormedSpace.exp (compW H hClosed A)) *
    NormedSpace.exp (compS A)

def phiRem {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  psiTri H hClosed A - 1 - A

lemma phiRem_zero {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    phiRem H hClosed 0 = 0 := by
  have hK0 : compK (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [compK]
  have hP0 : compP H hClosed 0 = 0 := by simp [compP, hK0, projLie_zero]
  have hW0 : compW H hClosed 0 = 0 := by simp [compW, hK0, hP0]
  have hS0 : compS (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [compS]
  simp [phiRem, psiTri, hP0, hW0, hS0]

/-- `1/2`-contraction of `phiRem` on the Frobenius ball `frobNorm A, frobNorm B ≤ 1/100`. -/
lemma phiRem_lip_hundredth {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : frobNorm A₁ ≤ 1 / 100) (hA₂ : frobNorm A₂ ≤ 1 / 100) :
    frobNorm (phiRem H hClosed A₁ - phiRem H hClosed A₂) ≤ (1 / 2 : ℝ) * frobNorm (A₁ - A₂) := by
  obtain ⟨P₁, hP₁_def⟩ : ∃ P, compP H hClosed A₁ = P := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁_def⟩ : ∃ W, compW H hClosed A₁ = W := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁_def⟩ : ∃ S, compS A₁ = S := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂_def⟩ : ∃ P, compP H hClosed A₂ = P := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂_def⟩ : ∃ W, compW H hClosed A₂ = W := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂_def⟩ : ∃ S, compS A₂ = S := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁_def⟩ : ∃ a, NormedSpace.exp P₁ - 1 = a := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁_def⟩ : ∃ b, NormedSpace.exp W₁ - 1 = b := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁_def⟩ : ∃ c, NormedSpace.exp S₁ - 1 = c := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂_def⟩ : ∃ a, NormedSpace.exp P₂ - 1 = a := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂_def⟩ : ∃ b, NormedSpace.exp W₂ - 1 = b := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂_def⟩ : ∃ c, NormedSpace.exp S₂ - 1 = c := ⟨_, rfl⟩
  have hP₁ : frobNorm P₁ ≤ 1 / 100 := by rw [← hP₁_def]; exact (compP_frobNorm_le H hClosed A₁).trans hA₁
  have hW₁ : frobNorm W₁ ≤ 1 / 100 := by rw [← hW₁_def]; exact (compW_frobNorm_le H hClosed A₁).trans hA₁
  have hS₁ : frobNorm S₁ ≤ 1 / 100 := by rw [← hS₁_def]; exact (compS_frobNorm_le A₁).trans hA₁
  have hP₂ : frobNorm P₂ ≤ 1 / 100 := by rw [← hP₂_def]; exact (compP_frobNorm_le H hClosed A₂).trans hA₂
  have hW₂ : frobNorm W₂ ≤ 1 / 100 := by rw [← hW₂_def]; exact (compW_frobNorm_le H hClosed A₂).trans hA₂
  have hS₂ : frobNorm S₂ ≤ 1 / 100 := by rw [← hS₂_def]; exact (compS_frobNorm_le A₂).trans hA₂
  have hdP : frobNorm (P₁ - P₂) ≤ frobNorm (A₁ - A₂) := by
    rw [← hP₁_def, ← hP₂_def, ← compP_sub]; exact compP_frobNorm_le H hClosed (A₁ - A₂)
  have hdW : frobNorm (W₁ - W₂) ≤ frobNorm (A₁ - A₂) := by
    rw [← hW₁_def, ← hW₂_def, ← compW_sub]; exact compW_frobNorm_le H hClosed (A₁ - A₂)
  have hdS : frobNorm (S₁ - S₂) ≤ frobNorm (A₁ - A₂) := by
    rw [← hS₁_def, ← hS₂_def, ← compS_sub]; exact compS_frobNorm_le (A₁ - A₂)
  have hfactor : ∀ (M : Matrix (Fin d) (Fin d) ℂ), frobNorm M ≤ 1 / 100 →
      frobNorm (NormedSpace.exp M - 1) ≤ 1 / 50 := by
    intro M hM
    have hb := exp_sub_one_bound M
    have hexp : Real.exp (frobNorm M) ≤ 2 := exp_le_two_of_le_half (by linarith)
    have hprod : frobNorm M * Real.exp (frobNorm M) ≤ (1 / 100 : ℝ) * 2 :=
      mul_le_mul hM hexp (Real.exp_pos (frobNorm M)).le (by positivity)
    calc frobNorm (NormedSpace.exp M - 1)
        ≤ frobNorm M * (1 + frobNorm M * Real.exp (frobNorm M)) := hb
      _ ≤ (1 / 100 : ℝ) * (1 + (1 / 100 : ℝ) * 2) :=
          mul_le_mul hM (by linarith)
            (by linarith [mul_nonneg (frobNorm_nonneg M) (Real.exp_pos (frobNorm M)).le])
            (by positivity)
      _ ≤ 1 / 50 := by norm_num
  have ha₁ : frobNorm a₁ ≤ 1 / 50 := by rw [← ha₁_def]; exact hfactor P₁ hP₁
  have hb₁ : frobNorm b₁ ≤ 1 / 50 := by rw [← hb₁_def]; exact hfactor W₁ hW₁
  have hc₁ : frobNorm c₁ ≤ 1 / 50 := by rw [← hc₁_def]; exact hfactor S₁ hS₁
  have ha₂ : frobNorm a₂ ≤ 1 / 50 := by rw [← ha₂_def]; exact hfactor P₂ hP₂
  have hb₂ : frobNorm b₂ ≤ 1 / 50 := by rw [← hb₂_def]; exact hfactor W₂ hW₂
  have hc₂ : frobNorm c₂ ≤ 1 / 50 := by rw [← hc₂_def]; exact hfactor S₂ hS₂
  have hlin : ∀ (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ),
      frobNorm M₁ ≤ 1 / 100 → frobNorm M₂ ≤ 1 / 100 → frobNorm (M₁ - M₂) ≤ frobNorm (A₁ - A₂) →
      frobNorm ((NormedSpace.exp M₁ - 1) - (NormedSpace.exp M₂ - 1) - (M₁ - M₂)) ≤
        (1 / 25 : ℝ) * frobNorm (A₁ - A₂) ∧
      frobNorm ((NormedSpace.exp M₁ - 1) - (NormedSpace.exp M₂ - 1)) ≤ 2 * frobNorm (A₁ - A₂) := by
    intro M₁ M₂ hM₁ hM₂ hdM
    have heq_sub : (NormedSpace.exp M₁ - 1) - (NormedSpace.exp M₂ - 1) =
        NormedSpace.exp M₁ - NormedSpace.exp M₂ := by ext i j; simp
    rw [heq_sub]
    have hexp2 : Real.exp (frobNorm M₁ + frobNorm M₂) ≤ 2 := exp_le_two_of_le_half (by linarith)
    have hr := exp_sub_exp_sub_linear_bound M₁ M₂
    have hr1 : frobNorm (NormedSpace.exp M₁ - NormedSpace.exp M₂ - (M₁ - M₂)) ≤
        (1 / 25 : ℝ) * frobNorm (A₁ - A₂) := by
      calc frobNorm (NormedSpace.exp M₁ - NormedSpace.exp M₂ - (M₁ - M₂))
          ≤ (frobNorm M₁ + frobNorm M₂) * Real.exp (frobNorm M₁ + frobNorm M₂) *
              frobNorm (M₁ - M₂) := hr
        _ ≤ ((1 / 50 : ℝ) * 2) * frobNorm (A₁ - A₂) := by
            refine mul_le_mul ?_ hdM (frobNorm_nonneg _) (by positivity)
            exact mul_le_mul (by linarith) hexp2 (Real.exp_pos _).le (by positivity)
        _ = (1 / 25 : ℝ) * frobNorm (A₁ - A₂) := by ring
    refine ⟨hr1, ?_⟩
    have hM₁_10 : frobNorm M₁ ≤ 1 / 10 := by linarith
    have hM₂_10 : frobNorm M₂ ≤ 1 / 10 := by linarith
    have hlip := (exp_biLipschitz_tenth hM₁_10 hM₂_10).2
    linarith [frobNorm_nonneg (M₁ - M₂)]
  obtain ⟨hda_rem0, hda0⟩ := hlin P₁ P₂ hP₁ hP₂ hdP
  rw [ha₁_def, ha₂_def] at hda_rem0 hda0
  obtain ⟨hdb_rem0, hdb0⟩ := hlin W₁ W₂ hW₁ hW₂ hdW
  rw [hb₁_def, hb₂_def] at hdb_rem0 hdb0
  obtain ⟨hdc_rem0, hdc0⟩ := hlin S₁ S₂ hS₁ hS₂ hdS
  rw [hc₁_def, hc₂_def] at hdc_rem0 hdc0
  have hexpand : ∀ (P W S a b c : Matrix (Fin d) (Fin d) ℂ),
      a = NormedSpace.exp P - 1 → b = NormedSpace.exp W - 1 → c = NormedSpace.exp S - 1 →
      (NormedSpace.exp P * NormedSpace.exp W) * NormedSpace.exp S - 1 - (P + W + S) =
        (a - P) + (b - W) + (c - S) + (a * b + a * c + b * c + (a * b) * c) := by
    intro P W S a b c ha hb hc
    have h1 : NormedSpace.exp P = 1 + a := by rw [ha]; ext i j; simp
    have h2 : NormedSpace.exp W = 1 + b := by rw [hb]; ext i j; simp
    have h3 : NormedSpace.exp S = 1 + c := by rw [hc]; ext i j; simp
    rw [h1, h2, h3]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  have hrem1 : phiRem H hClosed A₁ =
      (a₁ - P₁) + (b₁ - W₁) + (c₁ - S₁) + (a₁ * b₁ + a₁ * c₁ + b₁ * c₁ + (a₁ * b₁) * c₁) := by
    have hsum1 : P₁ + W₁ + S₁ = A₁ := by
      rw [← hP₁_def, ← hW₁_def, ← hS₁_def]; exact comp_sum_eq H hClosed A₁
    have hpsi1 : psiTri H hClosed A₁ =
        (NormedSpace.exp P₁ * NormedSpace.exp W₁) * NormedSpace.exp S₁ := by
      unfold psiTri; rw [hP₁_def, hW₁_def, hS₁_def]
    unfold phiRem
    rw [hpsi1, ← hsum1]
    exact hexpand P₁ W₁ S₁ a₁ b₁ c₁ ha₁_def.symm hb₁_def.symm hc₁_def.symm
  have hrem2 : phiRem H hClosed A₂ =
      (a₂ - P₂) + (b₂ - W₂) + (c₂ - S₂) + (a₂ * b₂ + a₂ * c₂ + b₂ * c₂ + (a₂ * b₂) * c₂) := by
    have hsum2 : P₂ + W₂ + S₂ = A₂ := by
      rw [← hP₂_def, ← hW₂_def, ← hS₂_def]; exact comp_sum_eq H hClosed A₂
    have hpsi2 : psiTri H hClosed A₂ =
        (NormedSpace.exp P₂ * NormedSpace.exp W₂) * NormedSpace.exp S₂ := by
      unfold psiTri; rw [hP₂_def, hW₂_def, hS₂_def]
    unfold phiRem
    rw [hpsi2, ← hsum2]
    exact hexpand P₂ W₂ S₂ a₂ b₂ c₂ ha₂_def.symm hb₂_def.symm hc₂_def.symm
  have hda_rem := hda_rem0; have hda := hda0
  have hdb_rem := hdb_rem0; have hdb := hdb0
  have hdc_rem := hdc_rem0; have hdc := hdc0
  have hdiff_id : phiRem H hClosed A₁ - phiRem H hClosed A₂ =
      ((a₁ - a₂) - (P₁ - P₂)) + ((b₁ - b₂) - (W₁ - W₂)) + ((c₁ - c₂) - (S₁ - S₂)) +
        ((a₁ * b₁ - a₂ * b₂) + (a₁ * c₁ - a₂ * c₂) + (b₁ * c₁ - b₂ * c₂) +
          ((a₁ * b₁) * c₁ - (a₂ * b₂) * c₂)) := by
    rw [hrem1, hrem2]
    ext i j; simp; ring
  have hprod2 : ∀ (x₁ x₂ y₁ y₂ : Matrix (Fin d) (Fin d) ℂ),
      frobNorm x₁ ≤ 1 / 50 → frobNorm y₁ ≤ 1 / 50 → frobNorm x₂ ≤ 1 / 50 → frobNorm y₂ ≤ 1 / 50 →
      frobNorm (x₁ - x₂) ≤ 2 * frobNorm (A₁ - A₂) → frobNorm (y₁ - y₂) ≤ 2 * frobNorm (A₁ - A₂) →
      frobNorm (x₁ * y₁ - x₂ * y₂) ≤ (2 / 25 : ℝ) * frobNorm (A₁ - A₂) := by
    intro x₁ x₂ y₁ y₂ hx₁ hy₁ hx₂ hy₂ hdx hdy
    have hsp : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    rw [hsp]
    have hm1 := frobNorm_add_le ((x₁ - x₂) * y₁) (x₂ * (y₁ - y₂))
    have hm2 := (frobNorm_mul_le (x₁ - x₂) y₁).trans
      (mul_le_mul hdx hy₁ (frobNorm_nonneg _) (by linarith [frobNorm_nonneg (A₁ - A₂)]))
    have hm3 := (frobNorm_mul_le x₂ (y₁ - y₂)).trans
      (mul_le_mul hx₂ hdy (frobNorm_nonneg _) (by positivity))
    linarith
  have hab := hprod2 a₁ a₂ b₁ b₂ ha₁ hb₁ ha₂ hb₂ hda hdb
  have hac := hprod2 a₁ a₂ c₁ c₂ ha₁ hc₁ ha₂ hc₂ hda hdc
  have hbc := hprod2 b₁ b₂ c₁ c₂ hb₁ hc₁ hb₂ hc₂ hdb hdc
  have habc : frobNorm ((a₁ * b₁) * c₁ - (a₂ * b₂) * c₂) ≤ (1 / 25 : ℝ) * frobNorm (A₁ - A₂) := by
    have hsp : (a₁ * b₁) * c₁ - (a₂ * b₂) * c₂ =
        (a₁ * b₁ - a₂ * b₂) * c₁ + (a₂ * b₂) * (c₁ - c₂) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    rw [hsp]
    have ha₂b₂ : frobNorm (a₂ * b₂) ≤ (1 / 50 : ℝ) * (1 / 50 : ℝ) :=
      (frobNorm_mul_le _ _).trans (mul_le_mul ha₂ hb₂ (frobNorm_nonneg _) (by positivity))
    have hm1 := frobNorm_add_le ((a₁ * b₁ - a₂ * b₂) * c₁) ((a₂ * b₂) * (c₁ - c₂))
    have hm2 := (frobNorm_mul_le (a₁ * b₁ - a₂ * b₂) c₁).trans
      (mul_le_mul hab hc₁ (frobNorm_nonneg _) (by linarith [frobNorm_nonneg (A₁ - A₂)]))
    have hm3 := (frobNorm_mul_le (a₂ * b₂) (c₁ - c₂)).trans
      (mul_le_mul ha₂b₂ hdc (frobNorm_nonneg _) (by positivity))
    linarith [frobNorm_nonneg (A₁ - A₂)]
  rw [hdiff_id]
  have hs1 := frobNorm_add_le
    (((a₁ - a₂) - (P₁ - P₂)) + ((b₁ - b₂) - (W₁ - W₂)) + ((c₁ - c₂) - (S₁ - S₂)))
    ((a₁ * b₁ - a₂ * b₂) + (a₁ * c₁ - a₂ * c₂) + (b₁ * c₁ - b₂ * c₂) +
      ((a₁ * b₁) * c₁ - (a₂ * b₂) * c₂))
  have hs2 := frobNorm_add_le (((a₁ - a₂) - (P₁ - P₂)) + ((b₁ - b₂) - (W₁ - W₂)))
    ((c₁ - c₂) - (S₁ - S₂))
  have hs3 := frobNorm_add_le ((a₁ - a₂) - (P₁ - P₂)) ((b₁ - b₂) - (W₁ - W₂))
  have hs4 := frobNorm_add_le ((a₁ * b₁ - a₂ * b₂) + (a₁ * c₁ - a₂ * c₂) + (b₁ * c₁ - b₂ * c₂))
    ((a₁ * b₁) * c₁ - (a₂ * b₂) * c₂)
  have hs5 := frobNorm_add_le ((a₁ * b₁ - a₂ * b₂) + (a₁ * c₁ - a₂ * c₂)) (b₁ * c₁ - b₂ * c₂)
  have hs6 := frobNorm_add_le (a₁ * b₁ - a₂ * b₂) (a₁ * c₁ - a₂ * c₂)
  linarith [frobNorm_nonneg (A₁ - A₂)]

/-- Banach contraction local right-inverse of `psiTri` on `frobNorm (Y - 1) ≤ 1/200`. -/
lemma exists_psiTri_preimage {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : frobNorm (Y - 1) ≤ 1 / 200) :
    ∃ A : Matrix (Fin d) (Fin d) ℂ, frobNorm A ≤ 2 * frobNorm (Y - 1) ∧ psiTri H hClosed A = Y := by
  let iter : ℕ → Matrix (Fin d) (Fin d) ℂ := fun n ↦
    Nat.rec 0 (fun _ An ↦ (Y - 1) - phiRem H hClosed An) n
  have hiter0 : iter 0 = 0 := rfl
  have hiter_succ : ∀ n : ℕ, iter (n + 1) = (Y - 1) - phiRem H hClosed (iter n) := fun _ ↦ rfl
  have hball : ∀ n : ℕ, frobNorm (iter n) ≤ 1 / 100 := by
    intro n
    induction n with
    | zero => simp [hiter0]
    | succ k ih =>
      rw [hiter_succ]
      have h0 : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 100 := by simp
      have hlip := phiRem_lip_hundredth H hClosed ih h0
      rw [phiRem_zero, sub_zero, sub_zero] at hlip
      have hsub := frobNorm_sub_le (Y - 1) (phiRem H hClosed (iter k))
      linarith
  have hstep : ∀ n : ℕ, frobNorm (iter (n + 1) - iter n) ≤ frobNorm (Y - 1) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [hiter_succ, hiter0, phiRem_zero, sub_zero, sub_zero, pow_zero, mul_one]
    | succ k ih =>
      have hdiff : iter (k + 2) - iter (k + 1) =
          phiRem H hClosed (iter k) - phiRem H hClosed (iter (k + 1)) := by
        rw [hiter_succ (k + 1), hiter_succ k]
        ext i j; simp
      rw [hdiff]
      have hlip := phiRem_lip_hundredth H hClosed (hball k) (hball (k + 1))
      rw [frobNorm_sub_rev (iter k) (iter (k + 1))] at hlip
      calc frobNorm (phiRem H hClosed (iter k) - phiRem H hClosed (iter (k + 1)))
          ≤ (1 / 2 : ℝ) * frobNorm (iter (k + 1) - iter k) := hlip
        _ ≤ (1 / 2 : ℝ) * (frobNorm (Y - 1) * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = frobNorm (Y - 1) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  obtain ⟨A, hA_conv, hA_bound⟩ := cauchy_matrix_converges (frobNorm_nonneg (Y - 1)) hstep
  rw [hiter0, sub_zero] at hA_bound
  have hA_hund : frobNorm A ≤ 1 / 100 := by linarith
  have hphi_tend : Tendsto (fun n : ℕ ↦ phiRem H hClosed (iter n))
      atTop (𝓝 (phiRem H hClosed A)) := by
    apply tendsto_matrix_of_tendsto_frobNorm
    have hnorm0 := tendsto_frobNorm_of_tendsto_matrix hA_conv
    have hhalf0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * frobNorm (iter n - A)) atTop (𝓝 0) := by
      have hm := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hnorm0
      rwa [mul_zero] at hm
    exact squeeze_zero (fun _ ↦ frobNorm_nonneg _)
      (fun n ↦ phiRem_lip_hundredth H hClosed (hball n) hA_hund) hhalf0
  have hfixed : A = (Y - 1) - phiRem H hClosed A := by
    have h1 : Tendsto (fun n : ℕ ↦ iter (n + 1)) atTop (𝓝 A) :=
      (tendsto_add_atTop_iff_nat 1).mpr hA_conv
    have h2 : Tendsto (fun n : ℕ ↦ (Y - 1) - phiRem H hClosed (iter n))
        atTop (𝓝 ((Y - 1) - phiRem H hClosed A)) :=
      (tendsto_const_nhds (x := Y - 1)).sub hphi_tend
    exact tendsto_nhds_unique h1 h2
  refine ⟨A, hA_bound, ?_⟩
  dsimp [phiRem] at hfixed
  ext i j
  have hij := congrFun (congrFun hfixed i) j
  simp only [Matrix.sub_apply] at hij
  set oij : ℂ := (1 : Matrix (Fin d) (Fin d) ℂ) i j
  change A i j = Y i j - oij - (psiTri H hClosed A i j - oij - A i j) at hij
  have hsub0 : psiTri H hClosed A i j - Y i j = 0 := by
    calc psiTri H hClosed A i j - Y i j
        = A i j - (Y i j - oij - (psiTri H hClosed A i j - oij - A i j)) := by ring
      _ = 0 := sub_eq_zero.mpr hij
  exact sub_eq_zero.mp hsub0

/-- **Quantitative Von Neumann / Cartan Local Surjectivity (`exists_ball_subset_exp_lieTangent`):**
    For every closed subgroup `H ≤ U(d)`, there exists `δ₀ > 0` such that every `h ∈ H` with
    `frobNorm (h - 1) < δ₀` equals `expUnitary P` for some `P ∈ lieTangent H` with
    `frobNorm P ≤ 2 * frobNorm (h - 1)`. -/
theorem exists_ball_subset_exp_lieTangent {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    ∃ δ₀ > 0, ∀ h : Matrix.unitaryGroup (Fin d) ℂ, h ∈ H →
      frobNorm ((h : Matrix (Fin d) (Fin d) ℂ) - 1) < δ₀ →
      ∃ (P : Matrix (Fin d) (Fin d) ℂ) (hP : P ∈ lieTangent H hClosed),
        frobNorm P ≤ 2 * frobNorm ((h : Matrix (Fin d) (Fin d) ℂ) - 1) ∧
        h = expUnitary P hP.1 := by
  by_contra hnot
  have hex_seq : ∀ k : ℕ, ∃ h : Matrix.unitaryGroup (Fin d) ℂ,
      h ∈ H ∧ frobNorm ((h : Matrix (Fin d) (Fin d) ℂ) - 1) < min (1 / 200 : ℝ) (1 / (k + 1 : ℝ)) ∧
      ∀ (P : Matrix (Fin d) (Fin d) ℂ) (hP : P ∈ lieTangent H hClosed),
        frobNorm P ≤ 2 * frobNorm ((h : Matrix (Fin d) (Fin d) ℂ) - 1) → h ≠ expUnitary P hP.1 := by
    intro k
    have hrad : 0 < min (1 / 200 : ℝ) (1 / (k + 1 : ℝ)) :=
      lt_min (by norm_num) (by positivity)
    by_contra hk_not
    apply hnot
    refine ⟨min (1 / 200 : ℝ) (1 / (k + 1 : ℝ)), hrad, fun h hh hnorm ↦ ?_⟩
    by_contra hP_not
    exact hk_not ⟨h, hh, hnorm, fun P hP hPle heq ↦ hP_not ⟨P, hP, hPle, heq⟩⟩
  choose hk hhk_mem hhk_norm hhk_not using hex_seq
  have hex_A : ∀ k : ℕ, ∃ A : Matrix (Fin d) (Fin d) ℂ,
      frobNorm A ≤ 2 * frobNorm ((hk k : Matrix (Fin d) (Fin d) ℂ) - 1) ∧
      psiTri H hClosed A = (hk k).1 := by
    intro k
    exact exists_psiTri_preimage H hClosed
      (le_of_lt ((hhk_norm k).trans_le (min_le_left _ _)))
  choose Ak hAk_norm hAk_psi using hex_A
  have hdecomp : ∀ k : ℕ,
      (hk k).1 = NormedSpace.exp (compP H hClosed (Ak k)) *
        NormedSpace.exp (compW H hClosed (Ak k)) ∧
      compW H hClosed (Ak k) ≠ 0 ∧
      expUnitary (compW H hClosed (Ak k)) (orthSkew_skew (compW_mem H hClosed (Ak k))) ∈ H := by
    intro k
    set Pk := compP H hClosed (Ak k)
    set Wk := compW H hClosed (Ak k)
    set Sk := compS (Ak k)
    have hPk_mem : Pk ∈ lieTangent H hClosed := projLie_mem H hClosed (compK (Ak k))
    have hWk_mem : Wk ∈ orthSkew H hClosed := compW_mem H hClosed (Ak k)
    have hprod : (NormedSpace.exp Pk * NormedSpace.exp Wk) * NormedSpace.exp Sk = (hk k).1 :=
      hAk_psi k
    set uP : Matrix.unitaryGroup (Fin d) ℂ := expUnitary Pk (lieTangent_skew hPk_mem)
    set uW : Matrix.unitaryGroup (Fin d) ℂ := expUnitary Wk (orthSkew_skew hWk_mem)
    have huP_inv : uP.1ᴴ * uP.1 = 1 := unitary_conjTranspose_mul_self uP
    have huW_inv : uW.1ᴴ * uW.1 = 1 := unitary_conjTranspose_mul_self uW
    have huP_mul : uP.1 * uP.1ᴴ = 1 := unitary_mul_conjTranspose_self uP
    have huW_mul : uW.1 * uW.1ᴴ = 1 := unitary_mul_conjTranspose_self uW
    have hprod' : (uP.1 * uW.1) * NormedSpace.exp Sk = (hk k).1 := hprod
    have hexpS_eq : NormedSpace.exp Sk = (uW.1ᴴ * uP.1ᴴ) * (hk k).1 := by
      calc NormedSpace.exp Sk
          = (uW.1ᴴ * (uP.1ᴴ * uP.1) * uW.1) * NormedSpace.exp Sk := by
            rw [huP_inv, Matrix.mul_one, huW_inv, Matrix.one_mul]
        _ = (uW.1ᴴ * uP.1ᴴ) * ((uP.1 * uW.1) * NormedSpace.exp Sk) := by
            simp only [Matrix.mul_assoc]
        _ = (uW.1ᴴ * uP.1ᴴ) * (hk k).1 := by rw [hprod']
    have hexpS_herm : (NormedSpace.exp Sk)ᴴ = NormedSpace.exp Sk := by
      rw [← Matrix.exp_conjTranspose, compS_herm]
    have hexpS_sq : NormedSpace.exp ((2 : ℝ) • Sk) = NormedSpace.exp 0 := by
      have hcast : ((2 : ℝ) • Sk) = (2 : ℕ) • Sk := Nat.cast_smul_eq_nsmul ℝ 2 Sk
      rw [hcast, Matrix.exp_nsmul, pow_two, NormedSpace.exp_zero]
      nth_rw 1 [← hexpS_herm]
      rw [hexpS_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((hk k).1ᴴ * (uP.1 * uW.1)) * ((uW.1ᴴ * uP.1ᴴ) * (hk k).1)
          = (hk k).1ᴴ * (uP.1 * (uW.1 * (uW.1ᴴ * (uP.1ᴴ * (hk k).1)))) := by
            simp only [Matrix.mul_assoc]
        _ = (hk k).1ᴴ * (uP.1 * ((uW.1 * uW.1ᴴ) * (uP.1ᴴ * (hk k).1))) := by
            simp only [Matrix.mul_assoc]
        _ = (hk k).1ᴴ * (uP.1 * (uP.1ᴴ * (hk k).1)) := by
            rw [huW_mul, Matrix.one_mul]
        _ = (hk k).1ᴴ * ((uP.1 * uP.1ᴴ) * (hk k).1) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [huP_mul, Matrix.one_mul, unitary_conjTranspose_mul_self (hk k)]
    have h2S_tenth : frobNorm ((2 : ℝ) • Sk) ≤ 1 / 10 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
      have hSk_le : frobNorm Sk ≤ 1 / 100 := by
        have h1 : frobNorm Sk ≤ frobNorm (Ak k) := compS_frobNorm_le (Ak k)
        have h2 : frobNorm ((hk k : Matrix (Fin d) (Fin d) ℂ) - 1) < 1 / 200 :=
          (hhk_norm k).trans_le (min_le_left _ _)
        linarith [hAk_norm k]
      linarith
    have h2S_zero : (2 : ℝ) • Sk = 0 := by
      have h0 : frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 / 10 := by simp
      have hlip := (exp_biLipschitz_tenth h2S_tenth h0).1
      rw [hexpS_sq, sub_self, frobNorm_zero, sub_zero] at hlip
      have hn0 : frobNorm ((2 : ℝ) • Sk) = 0 :=
        le_antisymm (by linarith) (frobNorm_nonneg _)
      exact frobNorm_eq_zero.mp hn0
    have hSk_zero : Sk = 0 := (smul_eq_zero.mp h2S_zero).resolve_left two_ne_zero
    have hprod_PW : (hk k).1 = NormedSpace.exp Pk * NormedSpace.exp Wk := by
      rw [← hprod, hSk_zero, NormedSpace.exp_zero, Matrix.mul_one]
    have hPk_le : frobNorm Pk ≤ 2 * frobNorm ((hk k : Matrix (Fin d) (Fin d) ℂ) - 1) :=
      (compP_frobNorm_le H hClosed (Ak k)).trans (hAk_norm k)
    have hWk_ne : Wk ≠ 0 := by
      intro hW0
      have hhk_eq : hk k = expUnitary Pk hPk_mem.1 := by
        apply Subtype.ext
        rw [hprod_PW, hW0, NormedSpace.exp_zero, Matrix.mul_one]
        rfl
      exact hhk_not k Pk hPk_mem hPk_le hhk_eq
    have huW_mem : expUnitary Wk (orthSkew_skew hWk_mem) ∈ H := by
      have huP_mem : uP ∈ H := lieTangent_exp_one_mem hPk_mem
      have heq_u : expUnitary Wk (orthSkew_skew hWk_mem) = uP⁻¹ * hk k := by
        apply Subtype.ext
        change NormedSpace.exp Wk = uP.1ᴴ * (hk k).1
        rw [hprod_PW]
        change NormedSpace.exp Wk = uP.1ᴴ * (uP.1 * NormedSpace.exp Wk)
        rw [← Matrix.mul_assoc, huP_inv, Matrix.one_mul]
      rw [heq_u]
      exact H.mul_mem (H.inv_mem huP_mem) (hhk_mem k)
    exact ⟨hprod_PW, hWk_ne, huW_mem⟩
  set Wseq : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ compW H hClosed (Ak k)
  have hW_pos : ∀ k : ℕ, 0 < frobNorm (Wseq k) := fun k ↦ frobNorm_pos_iff.mpr (hdecomp k).2.1
  have hW_norm_tend : Tendsto (fun k : ℕ ↦ frobNorm (Wseq k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun k ↦ ?_)
      (tendsto_const_div_add_one_atTop_zero 2)
    have h1 : frobNorm (Wseq k) ≤ frobNorm (Ak k) := compW_frobNorm_le H hClosed (Ak k)
    have h2 : frobNorm ((hk k : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ 1 / (k + 1 : ℝ) :=
      le_of_lt ((hhk_norm k).trans_le (min_le_right _ _))
    linarith [hAk_norm k]
  set useq : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ (frobNorm (Wseq k))⁻¹ • Wseq k
  set S_unit : Set (Matrix (Fin d) (Fin d) ℂ) :=
    (orthSkew H hClosed : Set _) ∩ {U | frobNorm U = 1}
  have hS_comp : IsCompact S_unit := by
    have hcl : IsClosed S_unit :=
      (isClosed_orthSkew H hClosed).inter (isClosed_eq continuous_frobNorm continuous_const)
    refine (isCompact_frob_closedBall 0 1).of_isClosed_subset hcl fun U hU ↦ ?_
    change frobNorm (U - 0) ≤ 1
    rw [sub_zero, hU.2]
  have huseq_mem : ∀ k : ℕ, useq k ∈ S_unit := by
    intro k
    refine ⟨(orthSkew H hClosed).smul_mem _ (compW_mem H hClosed (Ak k)), ?_⟩
    dsimp [useq]
    rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr (frobNorm_nonneg _)),
      inv_mul_cancel₀ (hW_pos k).ne']
  obtain ⟨u_star, hu_star_mem, φ_sub, hφ_mono, hu_conv⟩ := hS_comp.tendsto_subseq huseq_mem
  have hu_star_in_lie : u_star ∈ lieTangent H hClosed := by
    refine ⟨hu_star_mem.1.1, fun t ↦ ?_⟩
    set rn : ℕ → ℝ := fun n ↦ frobNorm (Wseq (φ_sub n))
    have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n ↦ hW_pos (φ_sub n)
    have hrn_tend : Tendsto rn atTop (𝓝 0) := hW_norm_tend.comp hφ_mono.tendsto_atTop
    set mn : ℕ → ℤ := fun n ↦ Int.floor (t / rn n)
    have hmn_rn_tend : Tendsto (fun n : ℕ ↦ (mn n : ℝ) * rn n) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hrn_tend.eventually (gt_mem_nhds hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hrp := hrn_pos n
      have hm1 : (mn n : ℝ) * rn n ≤ t := (le_div_iff₀ hrp).mp (Int.floor_le (t / rn n))
      have hm2 : t - rn n < (mn n : ℝ) * rn n := by
        have := (div_lt_iff₀ hrp).mp (Int.lt_floor_add_one (t / rn n))
        linarith
      rw [Real.dist_eq, abs_lt]
      have hr_lt : rn n < ε := hN n hn
      constructor <;> linarith
    have hsmul_conv : Tendsto (fun n : ℕ ↦ (mn n : ℝ) • Wseq (φ_sub n))
        atTop (𝓝 (t • u_star)) := by
      have heq_seq : (fun n : ℕ ↦ (mn n : ℝ) • Wseq (φ_sub n)) =
          (fun n : ℕ ↦ ((mn n : ℝ) * rn n) • useq (φ_sub n)) := by
        funext n
        dsimp [useq, rn]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hrn_pos n).ne', mul_one]
      rw [heq_seq]
      exact hmn_rn_tend.smul hu_conv
    have hexp_conv : Tendsto (fun n : ℕ ↦
        expUnitary ((mn n : ℝ) • Wseq (φ_sub n))
          (skew_real_smul _ (orthSkew_skew (compW_mem H hClosed (Ak (φ_sub n))))))
        atTop (𝓝 (expUnitary (t • u_star) (skew_real_smul t (orthSkew_skew hu_star_mem.1)))) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      exact (continuous_matrix_exp.tendsto _).comp hsmul_conv
    refine hClosed.mem_of_tendsto hexp_conv (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [expUnitary_zsmul]
    exact H.zpow_mem (hdecomp (φ_sub n)).2.2 (mn n)
  have horth_self : frobInner u_star u_star = 0 := orthSkew_orth hu_star_mem.1 u_star hu_star_in_lie
  rw [frobInner_self_eq_frobNorm_sq, hu_star_mem.2] at horth_self
  norm_num at horth_self

/-! ### 4.4 Connected Subgroup Generation & `3 ≤ finrank ℝ (lieTangent H)` -/

/-- In any connected topological group `G₀`, any neighborhood `U ∈ 𝓝 1` generates `⊤`. -/
lemma subgroup_closure_eq_top_of_mem_nhds_one {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [ConnectedSpace G₀] {U : Set G₀} (hU : U ∈ 𝓝 (1 : G₀)) :
    Subgroup.closure U = ⊤ := by
  set K : Subgroup G₀ := Subgroup.closure U
  have hK1 : (K : Set G₀) ∈ 𝓝 (1 : G₀) :=
    Filter.mem_of_superset hU Subgroup.subset_closure
  have hopen : IsOpen (K : Set G₀) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt (fun y : G₀ ↦ x⁻¹ * y) x :=
      (continuous_const.mul continuous_id).continuousAt
    have hpre : (fun y : G₀ ↦ x⁻¹ * y) ⁻¹' (K : Set G₀) ∈ 𝓝 x := by
      apply hcont.preimage_mem_nhds
      simpa using hK1
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    have hyK : x⁻¹ * y ∈ K := hy
    have hprod := K.mul_mem hx hyK
    simpa using hprod
  have hclosed : IsClosed (K : Set G₀) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hcont : ContinuousAt (fun y : G₀ ↦ x⁻¹ * y) x :=
      (continuous_const.mul continuous_id).continuousAt
    have hpre : (fun y : G₀ ↦ x⁻¹ * y) ⁻¹' (K : Set G₀) ∈ 𝓝 x := by
      apply hcont.preimage_mem_nhds
      simpa using hK1
    refine Filter.mem_of_superset hpre fun y hy hyK ↦ hx ?_
    have hxyK : x⁻¹ * y ∈ K := hy
    have hinv : (x⁻¹ * y)⁻¹ ∈ K := K.inv_mem hxyK
    have hprod := K.mul_mem hyK hinv
    have heq : y * (x⁻¹ * y)⁻¹ = x := by group
    rwa [heq] at hprod
  have hclopen : IsClopen (K : Set G₀) := ⟨hclosed, hopen⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exfalso
    have h1 : (1 : G₀) ∈ (K : Set G₀) := K.one_mem
    rw [hempty] at h1
    exact h1
  · ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : x ∈ (K : Set G₀) := by rw [huniv]; trivial
    exact hx

/-- Pairwise commuting generators generate a commutative subgroup. -/
lemma subgroup_closure_commutative {G₀ : Type*} [Group G₀] {U : Set G₀}
    (hcomm : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x) :
    ∀ a ∈ Subgroup.closure U, ∀ b ∈ Subgroup.closure U, a * b = b * a := by
  have step1 : ∀ u ∈ U, ∀ b ∈ Subgroup.closure U, u * b = b * u := by
    intro u hu
    let Cu : Subgroup G₀ :=
      { carrier := {b | u * b = b * u}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          change u * (x * y) = (x * y) * u
          rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
        inv_mem' := fun {x} hx ↦ by
          change u * x⁻¹ = x⁻¹ * u
          calc u * x⁻¹ = x⁻¹ * (x * u) * x⁻¹ := by group
            _ = x⁻¹ * (u * x) * x⁻¹ := by rw [hx]
            _ = x⁻¹ * u := by group }
    have hle : Subgroup.closure U ≤ Cu := (Subgroup.closure_le Cu).mpr fun y hy ↦ hcomm u hu y hy
    exact fun b hb ↦ hle hb
  intro a ha b hb
  let Cb : Subgroup G₀ :=
    { carrier := {x | x * b = b * x}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y) * b = b * (x * y)
        rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      inv_mem' := fun {x} hx ↦ by
        change x⁻¹ * b = b * x⁻¹
        calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * b) * x⁻¹ := by rw [← hx]
          _ = b * x⁻¹ := by group }
  have hle : Subgroup.closure U ≤ Cb := (Subgroup.closure_le Cb).mpr fun u hu ↦ step1 u hu b hb
  exact hle ha

/-- Every connected non-commutative closed subgroup `H ≤ U(d)` has `3 ≤ finrank ℝ (lieTangent H)`. -/
theorem three_le_finrank_lieTangent_of_noncomm {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    [ConnectedSpace H]
    (hnoncomm : ¬ ∀ u v : H, u * v = v * u) :
    3 ≤ Module.finrank ℝ (lieTangent H hClosed) := by
  by_contra hlt
  have hle2 : Module.finrank ℝ (lieTangent H hClosed) ≤ 2 := by omega
  have hab_lie : ∀ X ∈ lieTangent H hClosed, ∀ Y ∈ lieTangent H hClosed, X * Y = Y * X :=
    lieTangent_abelian_of_finrank_le_two (lieTangent H hClosed)
      (fun _ hX ↦ hX.1) (fun _ hX _ hY ↦ lieTangent_commutator_mem hX hY) hle2
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ := exists_ball_subset_exp_lieTangent H hClosed
  set U : Set H := {h : H | ∃ (P : Matrix (Fin d) (Fin d) ℂ) (hP : P ∈ lieTangent H hClosed),
    h.1 = expUnitary P hP.1}
  have hU_nhds : U ∈ 𝓝 (1 : H) := by
    set B : Set H := {h : H | frobNorm ((h.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < δ₀}
    have hB_open : IsOpen B :=
      isOpen_lt (continuous_frobNorm.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
        continuous_const
    have h1B : (1 : H) ∈ B := by
      change frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - 1) < δ₀
      simpa using hδ₀_pos
    refine Filter.mem_of_superset (hB_open.mem_nhds h1B) fun h hh ↦ ?_
    obtain ⟨P, hP, _, heq⟩ := hsurj h.1 h.2 hh
    exact ⟨P, hP, heq⟩
  have htop : Subgroup.closure U = ⊤ := subgroup_closure_eq_top_of_mem_nhds_one hU_nhds
  have hU_comm : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := by
    rintro x ⟨Px, hPx, hx⟩ y ⟨Py, hPy, hy⟩
    apply Subtype.ext
    apply Subtype.ext
    change (x.1 : Matrix (Fin d) (Fin d) ℂ) * y.1 = y.1 * x.1
    rw [hx, hy]
    change NormedSpace.exp Px * NormedSpace.exp Py = NormedSpace.exp Py * NormedSpace.exp Px
    have hc : Commute Px Py := hab_lie Px hPx Py hPy
    rw [← Matrix.exp_add_of_commute Px Py hc, ← Matrix.exp_add_of_commute Py Px hc.symm, add_comm]
  apply hnoncomm
  intro u v
  exact subgroup_closure_commutative hU_comm u (by rw [htop]; trivial) v (by rw [htop]; trivial)

/-- **Headline Lie Dimension Bound (`three_le_finrank_lieTangent`):**
    For every `L : IsCompactConnectedSimpleLieGroup G`, the von Neumann tangent Lie algebra of
    `carrierRange L` has real dimension `3 ≤ m`. -/
theorem three_le_finrank_lieTangent {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    3 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
  three_le_finrank_lieTangent_of_noncomm (carrierRange L) (isClosed_carrierRange L)
    (noncomm_carrierRange L)

end VonNeumannLie

/-! ## Section 5. Frobenius Orthonormal Basis, Ahlfors `m`-Regularity of Haar Balls, and Single-Link Bounds -/

/-! ### 5.1 Finite-Dimensional Frobenius Gram-Schmidt Orthonormal Basis -/

lemma frobInner_sum_left_general {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_left, ih, Finset.sum_insert ha]

lemma frobInner_sum_right_general {d : ℕ} {ι : Type*} (A : Matrix (Fin d) (Fin d) ℂ)
    (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  rw [frobInner_symm, frobInner_sum_left_general]
  exact Finset.sum_congr rfl fun i _ ↦ frobInner_symm (f i) A

/-- Orthonormality of a finite family `e : Fin k → V` in `V ≤ M_d(ℂ)` with respect to `frobInner`. -/
def IsFrobOrthonormal {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) : Prop :=
  (∀ i : Fin k, frobNorm (e i).1 = 1) ∧
    (∀ i j : Fin k, i ≠ j → frobInner (e i).1 (e j).1 = 0)

/-- Linear combination `∑ i : Fin k, x i • (e i).1` in `M_d(ℂ)`. -/
def linComb {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (x : Fin k → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin k, x i • (e i).1

lemma linComb_mem {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (x : Fin k → ℝ) : linComb e x ∈ V :=
  V.sum_mem fun i _ ↦ V.smul_mem (x i) (e i).2

lemma linComb_sub {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (e : Fin k → V) (x y : Fin k → ℝ) :
    linComb e x - linComb e y = linComb e (x - y) := by
  unfold linComb
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, sub_smul]

lemma frobInner_orthonormal_linComb {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (he : IsFrobOrthonormal e) (i : Fin k) (x : Fin k → ℝ) :
    frobInner (e i).1 (linComb e x) = x i := by
  unfold linComb
  rw [frobInner_sum_right_general]
  have hterm : ∀ j : Fin k, frobInner (e i).1 (x j • (e j).1) = if j = i then x i else 0 := by
    intro j
    rw [frobInner_smul_right]
    split_ifs with hji
    · subst hji
      rw [frobInner_self_eq_frobNorm_sq, he.1 j]
      ring
    · rw [he.2 i j (Ne.symm hji), mul_zero]
  simp_rw [hterm]
  simp

lemma frobNorm_linComb_sq {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (he : IsFrobOrthonormal e) (x : Fin k → ℝ) :
    frobNorm (linComb e x) ^ 2 = ∑ i : Fin k, (x i) ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq]
  nth_rw 1 [linComb]
  rw [frobInner_sum_left_general]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobInner_smul_left, frobInner_orthonormal_linComb he i x]
  ring

lemma abs_le_frobNorm_linComb {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (he : IsFrobOrthonormal e) (x : Fin k → ℝ) (i : Fin k) :
    |x i| ≤ frobNorm (linComb e x) := by
  have hsq : |x i| ^ 2 ≤ frobNorm (linComb e x) ^ 2 := by
    rw [sq_abs, frobNorm_linComb_sq he x]
    exact Finset.single_le_sum (f := fun j : Fin k ↦ (x j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_nonneg (x i), frobNorm_nonneg (linComb e x)]

lemma frobNorm_linComb_le_of_abs_le {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (he : IsFrobOrthonormal e) {x : Fin k → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hx : ∀ i : Fin k, |x i| ≤ a) :
    frobNorm (linComb e x) ≤ (k : ℝ) * a := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold linComb
    simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : frobNorm (linComb e x) ^ 2 ≤ ((k : ℝ) * a) ^ 2 := by
      rw [frobNorm_linComb_sq he x]
      calc ∑ i : Fin k, (x i) ^ 2
          ≤ ∑ _i : Fin k, a ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
        _ = (k : ℝ) * a ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((k : ℝ) * a) ^ 2 := by
            have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            calc (k : ℝ) * a ^ 2 ≤ (k : ℝ) ^ 2 * a ^ 2 :=
                  mul_le_mul_of_nonneg_right hk2 (sq_nonneg a)
              _ = ((k : ℝ) * a) ^ 2 := by ring
    nlinarith [frobNorm_nonneg (linComb e x), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha]

lemma frobOrthonormal_linearIndependent {d k : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin k → V} (he : IsFrobOrthonormal e) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have hval : linComb e x = 0 := by
    have h0 := congrArg Subtype.val hx
    simpa [linComb] using h0
  intro i
  have habs := abs_le_frobNorm_linComb he x i
  rw [hval, frobNorm_zero] at habs
  exact abs_nonpos_iff.mp habs

lemma isFrobOrthonormal_snoc {d n : ℕ} {V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    {e : Fin n → V} (he : IsFrobOrthonormal e) {unorm : V}
    (hunorm : frobNorm unorm.1 = 1) (horth : ∀ i : Fin n, frobInner (e i).1 unorm.1 = 0) :
    IsFrobOrthonormal (Fin.snoc e unorm) := by
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [hunorm]
    · intro j
      simp [he.1 j]
  · intro i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · intro hij
        exact absurd rfl hij
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [frobInner_symm unorm.1 (e j₀).1]
        exact horth j₀
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact horth i₀
      · intro hij
        simp only [Fin.snoc_castSucc]
        have hne : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
        exact he.2 i₀ j₀ hne

lemma exists_frobOrthonormal_partial {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :
    ∀ k : ℕ, k ≤ Module.finrank ℝ V → ∃ e : Fin k → V, IsFrobOrthonormal e := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun i ↦ Fin.elim0 i, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hk)
    have hli : LinearIndependent ℝ e := frobOrthonormal_linearIndependent he
    have hnot_top : Submodule.span ℝ (Set.range e) ≠ ⊤ := by
      intro htop
      have hcard := finrank_span_eq_card hli
      rw [htop, finrank_top, Fintype.card_fin] at hcard
      omega
    have hex_w : ∃ w : V, w ∉ Submodule.span ℝ (Set.range e) := by
      by_contra hall
      push Not at hall
      apply hnot_top
      rw [eq_top_iff]
      intro w _
      exact hall w
    obtain ⟨w, hw_not⟩ := hex_w
    let proj : V := ∑ i : Fin n, frobInner (e i).1 w.1 • e i
    let u : V := w - proj
    have hu_val : u.1 = w.1 - ∑ i : Fin n, frobInner (e i).1 w.1 • (e i).1 := by
      simp [u, proj]
    have hu_ne : u.1 ≠ 0 := by
      intro hu0
      have hw_eq : w = proj := sub_eq_zero.mp (Subtype.ext hu0)
      apply hw_not
      rw [hw_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu_pos : 0 < frobNorm u.1 := frobNorm_pos_iff.mpr hu_ne
    have hu_orth : ∀ i : Fin n, frobInner (e i).1 u.1 = 0 := by
      intro i
      rw [hu_val, frobInner_sub_right]
      have hlin := frobInner_orthonormal_linComb he i (fun j ↦ frobInner (e j).1 w.1)
      unfold linComb at hlin
      rw [hlin, sub_self]
    let unorm : V := (frobNorm u.1)⁻¹ • u
    have hunorm_norm : frobNorm unorm.1 = 1 := by
      change frobNorm ((frobNorm u.1)⁻¹ • u.1) = 1
      rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hunorm_orth : ∀ i : Fin n, frobInner (e i).1 unorm.1 = 0 := by
      intro i
      change frobInner (e i).1 ((frobNorm u.1)⁻¹ • u.1) = 0
      rw [frobInner_smul_right, hu_orth i, mul_zero]
    exact ⟨Fin.snoc e unorm, isFrobOrthonormal_snoc he hunorm_norm hunorm_orth⟩

/-- Full Frobenius orthonormal basis of any `ℝ`-submodule `V ≤ M_d(ℂ)`. -/
theorem exists_frobOrthonormal_basis {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :
    ∃ e : Fin (Module.finrank ℝ V) → V, IsFrobOrthonormal e ∧
      ∀ w : V, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1) := by
  obtain ⟨e, he⟩ := exists_frobOrthonormal_partial V (Module.finrank ℝ V) le_rfl
  refine ⟨e, he, fun w ↦ ?_⟩
  let r : V := w - ∑ i : Fin (Module.finrank ℝ V), frobInner (e i).1 w.1 • e i
  have hr_val : r.1 = w.1 - linComb e (fun i ↦ frobInner (e i).1 w.1) := by
    simp [r, linComb]
  have hr_orth : ∀ i : Fin (Module.finrank ℝ V), frobInner (e i).1 r.1 = 0 := by
    intro i
    rw [hr_val, frobInner_sub_right, frobInner_orthonormal_linComb he i, sub_self]
  have hr_zero : r.1 = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < frobNorm r.1 := frobNorm_pos_iff.mpr hr_ne
    let unorm : V := (frobNorm r.1)⁻¹ • r
    have hunorm_norm : frobNorm unorm.1 = 1 := by
      change frobNorm ((frobNorm r.1)⁻¹ • r.1) = 1
      rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hunorm_orth : ∀ i : Fin (Module.finrank ℝ V), frobInner (e i).1 unorm.1 = 0 := by
      intro i
      change frobInner (e i).1 ((frobNorm r.1)⁻¹ • r.1) = 0
      rw [frobInner_smul_right, hr_orth i, mul_zero]
    have he' := isFrobOrthonormal_snoc he hunorm_norm hunorm_orth
    have hli' := frobOrthonormal_linearIndependent he'
    have hcard := finrank_span_eq_card hli'
    have hle := Submodule.finrank_le (Submodule.span ℝ (Set.range (Fin.snoc e unorm)))
    rw [hcard, Fintype.card_fin] at hle
    omega
  rw [hr_val] at hr_zero
  exact sub_eq_zero.mp hr_zero

/-! ### 5.2 Closed Frobenius Haar Balls & Left-Invariance -/

section HaarBalls

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))

instance instSecondCountableSubgroupUnitary : SecondCountableTopology H :=
  Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal

/-- Closed Frobenius ball around `1 : H` of radius `r`. -/
def haarBall (r : ℝ) : Set H :=
  {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ r}

/-- Closed Frobenius ball around `g₀ : H` of radius `r`. -/
def haarBallAt (g₀ : H) (r : ℝ) : Set H :=
  {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) ≤ r}

lemma isClosed_haarBall (r : ℝ) : IsClosed (haarBall H r) :=
  isClosed_le (continuous_frobNorm.comp
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)) continuous_const

lemma measurableSet_haarBall (r : ℝ) : MeasurableSet (haarBall H r) :=
  (isClosed_haarBall H r).measurableSet

lemma isClosed_haarBallAt (g₀ : H) (r : ℝ) : IsClosed (haarBallAt H g₀ r) :=
  isClosed_le (continuous_frobNorm.comp
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)) continuous_const

lemma measurableSet_haarBallAt (g₀ : H) (r : ℝ) : MeasurableSet (haarBallAt H g₀ r) :=
  (isClosed_haarBallAt H g₀ r).measurableSet

lemma haarBallAt_eq_preimage (g₀ : H) (r : ℝ) :
    haarBallAt H g₀ r = (fun g : H ↦ g₀⁻¹ * g) ⁻¹' haarBall H r := by
  ext g
  change frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) ≤ r ↔
    frobNorm (((g₀⁻¹ * g).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ r
  have hid : ((g₀⁻¹ * g).1 : Matrix (Fin d) (Fin d) ℂ) - 1 =
      (g₀⁻¹.1 : Matrix (Fin d) (Fin d) ℂ) *
        ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) := by
    change (g₀.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * g.1.1 - 1 =
      (g₀.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * (g.1.1 - g₀.1.1)
    rw [Matrix.mul_sub, unitary_conjTranspose_mul_self g₀.1]
  rw [hid, frobNorm_unitary_mul_left]

lemma probHaar_haarBallAt [CompactSpace H] (g₀ : H) (r : ℝ) :
    (probHaar H).real (haarBallAt H g₀ r) = (probHaar H).real (haarBall H r) := by
  rw [haarBallAt_eq_preimage, ← map_measureReal_apply (measurable_const_mul g₀⁻¹)
    (measurableSet_haarBall H r), probHaar_mul_left H g₀⁻¹]

lemma probHaar_real_univ [CompactSpace H] : (probHaar H).real Set.univ = 1 := by
  simp [MeasureTheory.measureReal_def]

/-- Strict positivity of `(probHaar H).real (haarBall H ρ)` for every radius `ρ > 0`. -/
lemma probHaar_haarBall_pos [CompactSpace H] {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (probHaar H).real (haarBall H ρ) := by
  let U : H → Set H := fun g₀ ↦
    {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ρ}
  have hU_open : ∀ g₀ : H, IsOpen (U g₀) := fun g₀ ↦
    isOpen_lt (continuous_frobNorm.comp
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)) continuous_const
  have hcover : (Set.univ : Set H) ⊆ ⋃ g₀ : H, U g₀ := by
    intro g _
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    change frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (g.1 : Matrix (Fin d) (Fin d) ℂ)) < ρ
    simpa using hρ
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hcover
  have hs_ball : (Set.univ : Set H) ⊆ ⋃ g₀ ∈ s, haarBallAt H g₀ ρ := by
    refine hs_cov.trans ?_
    intro g hg
    simp only [Set.mem_iUnion] at hg ⊢
    rcases hg with ⟨g₀, hg₀, hlt⟩
    have hlt' : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ρ := hlt
    exact ⟨g₀, hg₀, hlt'.le⟩
  have h1 : (1 : ℝ) ≤ (s.card : ℝ) * (probHaar H).real (haarBall H ρ) := by
    calc (1 : ℝ)
        = (probHaar H).real Set.univ := (probHaar_real_univ H).symm
      _ ≤ (probHaar H).real (⋃ g₀ ∈ s, haarBallAt H g₀ ρ) :=
          measureReal_mono hs_ball (measure_ne_top (probHaar H) _)
      _ ≤ ∑ g₀ ∈ s, (probHaar H).real (haarBallAt H g₀ ρ) := measureReal_biUnion_finset_le s _
      _ = ∑ _g₀ ∈ s, (probHaar H).real (haarBall H ρ) :=
          Finset.sum_congr rfl fun g₀ _ ↦ probHaar_haarBallAt H g₀ ρ
      _ = (s.card : ℝ) * (probHaar H).real (haarBall H ρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  by_contra hle
  have h0 : (probHaar H).real (haarBall H ρ) ≤ 0 := not_lt.mp hle
  have hprod_le : (s.card : ℝ) * (probHaar H).real (haarBall H ρ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0
  linarith

/-! ### 5.3 Two-Sided Ahlfors `m`-Regularity of `probHaar H` -/

/-- Interval subdivision helper: `[ -R, R ]` is covered by `K ≥ 1` subintervals of width `2 R / K`. -/
lemma interval_subcube_index {R : ℝ} (hR : 0 < R) {K : ℕ} (hK : 1 ≤ K)
    {t : ℝ} (ht : |t| ≤ R) :
    ∃ k : Fin K,
      |t - (-R + ((2 * (k : ℝ) + 1) / (K : ℝ)) * R)| ≤ R / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  set u : ℝ := ((t + R) / (2 * R)) * (K : ℝ)
  have hu_nn : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) hK_pos.le
  have hu_le : u ≤ (K : ℝ) := by
    dsimp [u]
    have hdiv1 : (t + R) / (2 * R) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    calc ((t + R) / (2 * R)) * (K : ℝ) ≤ 1 * (K : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv1 hK_pos.le
      _ = (K : ℝ) := one_mul _
  set knat : ℕ := min (Nat.floor u) (K - 1)
  have hknat_lt : knat < K := by
    have hle : knat ≤ K - 1 := min_le_right _ _
    omega
  refine ⟨⟨knat, hknat_lt⟩, ?_⟩
  have hu_diff : |u - ((knat : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases hfl : Nat.floor u ≤ K - 1
    · have hkn_eq : knat = Nat.floor u := min_eq_left hfl
      rw [hkn_eq, abs_le]
      have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu_nn
      have h2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
      constructor <;> linarith
    · have hkn_eq : knat = K - 1 := min_eq_right (le_of_not_ge hfl)
      have hge_K : K ≤ Nat.floor u := by omega
      have hK_le_u : (K : ℝ) ≤ u :=
        (Nat.cast_le.mpr hge_K).trans (Nat.floor_le hu_nn)
      have hu_eq_K : u = (K : ℝ) := le_antisymm hu_le hK_le_u
      have hcast_km1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK, Nat.cast_one]
      rw [hkn_eq, hcast_km1, hu_eq_K, abs_le]
      constructor <;> linarith
  have hid : t - (-R + ((2 * (knat : ℝ) + 1) / (K : ℝ)) * R) =
      ((2 * R) / (K : ℝ)) * (u - ((knat : ℝ) + 1 / 2)) := by
    dsimp [u]
    field_simp [hR.ne', hK_pos.ne']
    ring
  rw [hid, abs_mul, abs_of_pos (div_pos (by positivity) hK_pos)]
  calc ((2 * R) / (K : ℝ)) * |u - ((knat : ℝ) + 1 / 2)|
      ≤ ((2 * R) / (K : ℝ)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hu_diff (div_nonneg (by positivity) hK_pos.le)
    _ = R / (K : ℝ) := by ring

/-- **Lower Ahlfors `m`-Regularity (`haarBall_lower_regular`):**
    For every compact closed subgroup `H ≤ U(d)`, there exists `C_lo > 0` such that
    `C_lo * r ^ m ≤ (probHaar H).real (haarBall H r)` for all `0 < r ≤ 1`,
    where `m = Module.finrank ℝ (lieTangent H hClosed)`. -/
theorem haarBall_lower_regular [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    ∃ C_lo > 0, ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_lo * r ^ (Module.finrank ℝ (lieTangent H hClosed)) ≤
        (probHaar H).real (haarBall H r) := by
  obtain ⟨δ₀, hδ₀_pos, hsurj⟩ := exists_ball_subset_exp_lieTangent H hClosed
  set ρ₀ : ℝ := min (δ₀ / 2) (1 / 40)
  have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
  have hρ₀_lt_δ : ρ₀ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2ρ₀_tenth : 2 * ρ₀ ≤ 1 / 10 := by
    have hle : ρ₀ ≤ 1 / 40 := min_le_right _ _
    linarith
  set m : ℕ := Module.finrank ℝ (lieTangent H hClosed)
  obtain ⟨e, he_on, he_span⟩ := exists_frobOrthonormal_basis (lieTangent H hClosed)
  have hmeas_pos : 0 < (probHaar H).real (haarBall H ρ₀) := probHaar_haarBall_pos H hρ₀_pos
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · refine ⟨(probHaar H).real (haarBall H ρ₀), hmeas_pos, fun r hr0 _ ↦ ?_⟩
    rw [hm0, pow_zero, mul_one]
    refine measureReal_mono fun h hh ↦ ?_
    have hlt : frobNorm ((h.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < δ₀ :=
      lt_of_le_of_lt hh hρ₀_lt_δ
    obtain ⟨P, hP_mem, _, hP_eq⟩ := hsurj h.1 h.2 hlt
    have hP_zero : P = 0 := by
      have hsp := he_span ⟨P, hP_mem⟩
      change P = linComb e _ at hsp
      rw [hsp]
      unfold linComb
      have hempty : IsEmpty (Fin m) := by rw [hm0]; infer_instance
      simp
    have hh1 : (h.1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      rw [hP_eq]
      simp [expUnitary, hP_zero]
    change frobNorm ((h.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ r
    rw [hh1, sub_self, frobNorm_zero]
    exact hr0.le
  · set D : ℝ := (6 * (m : ℝ) * ρ₀ + 1) ^ m
    have hD_pos : 0 < D := by positivity
    refine ⟨(probHaar H).real (haarBall H ρ₀) / D, div_pos hmeas_pos hD_pos, fun r hr0 hr1 ↦ ?_⟩
    have hex_P : ∀ h : H, h ∈ haarBall H ρ₀ →
        ∃ (P : Matrix (Fin d) (Fin d) ℂ) (hP : P ∈ lieTangent H hClosed),
          frobNorm P ≤ 2 * ρ₀ ∧ h.1 = expUnitary P hP.1 := by
      intro h hh
      have hlt : frobNorm ((h.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < δ₀ :=
        lt_of_le_of_lt hh hρ₀_lt_δ
      obtain ⟨P, hP_mem, hP_le, hP_eq⟩ := hsurj h.1 h.2 hlt
      exact ⟨P, hP_mem, hP_le.trans (mul_le_mul_of_nonneg_left hh zero_le_two), hP_eq⟩
    set K : ℕ := Nat.ceil ((6 * (m : ℝ) * ρ₀) / r)
    have hnum_pos : 0 < (6 * (m : ℝ) * ρ₀) / r := by
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      positivity
    have hK_pos_nat : 1 ≤ K := Nat.ceil_pos.mpr hnum_pos
    have hK_ge : (6 * (m : ℝ) * ρ₀) / r ≤ (K : ℝ) := Nat.le_ceil _
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
    have hwidth_le_r : (6 * (m : ℝ) * ρ₀) / (K : ℝ) ≤ r := by
      rw [div_le_iff₀ hK_pos]
      have := (div_le_iff₀ hr0).mp hK_ge
      linarith
    have hK_upper : (K : ℝ) ≤ (6 * (m : ℝ) * ρ₀ + 1) / r := by
      have hlt1 : (K : ℝ) < (6 * (m : ℝ) * ρ₀) / r + 1 := Nat.ceil_lt_add_one hnum_pos.le
      have h1r : 1 ≤ 1 / r := one_le_div hr0 |>.mpr hr1
      calc (K : ℝ) ≤ (6 * (m : ℝ) * ρ₀) / r + 1 := hlt1.le
        _ ≤ (6 * (m : ℝ) * ρ₀) / r + 1 / r := add_le_add_right h1r _
        _ = (6 * (m : ℝ) * ρ₀ + 1) / r := by ring
    classical
    let cellCenter : Fin K → ℝ :=
      fun k ↦ -(2 * ρ₀) + ((2 * (k : ℝ) + 1) / (K : ℝ)) * (2 * ρ₀)
    let inCell : (Fin m → Fin K) → H → Prop := fun α h ↦
      ∃ (P : Matrix (Fin d) (Fin d) ℂ) (hP : P ∈ lieTangent H hClosed),
        frobNorm P ≤ 2 * ρ₀ ∧ h.1 = expUnitary P hP.1 ∧
        ∀ i : Fin m, |frobInner (e i).1 P - cellCenter (α i)| ≤ (2 * ρ₀) / (K : ℝ)
    let centerH : (Fin m → Fin K) → H := fun α ↦
      if hex : ∃ h : H, inCell α h then Classical.choose hex else 1
    have hcover : haarBall H ρ₀ ⊆ ⋃ α : Fin m → Fin K, haarBallAt H (centerH α) r := by
      intro h hh
      obtain ⟨P, hP_mem, hP_norm, hP_eq⟩ := hex_P h hh
      have hcoord_le : ∀ i : Fin m, |frobInner (e i).1 P| ≤ 2 * ρ₀ := by
        intro i
        have hsp := he_span ⟨P, hP_mem⟩
        have habs := abs_le_frobNorm_linComb he_on (fun j ↦ frobInner (e j).1 P) i
        change |frobInner (e i).1 P| ≤ frobNorm (linComb e (fun j ↦ frobInner (e j).1 P)) at habs
        rw [← hsp] at habs
        exact habs.trans hP_norm
      choose α hα using fun i : Fin m ↦
        interval_subcube_index (by positivity : 0 < 2 * ρ₀) hK_pos_nat (hcoord_le i)
      have hin : inCell α h := ⟨P, hP_mem, hP_norm, hP_eq, hα⟩
      have hcen_in : inCell α (centerH α) := by
        dsimp only [centerH]
        split_ifs with hex
        · exact Classical.choose_spec hex
        · exact absurd ⟨h, hin⟩ hex
      obtain ⟨Pc, hPc_mem, hPc_norm, hPc_eq, hα_c⟩ := hcen_in
      refine Set.mem_iUnion.mpr ⟨α, ?_⟩
      change frobNorm ((h.1 : Matrix (Fin d) (Fin d) ℂ) - ((centerH α).1 : Matrix (Fin d) (Fin d) ℂ)) ≤ r
      rw [hP_eq, hPc_eq]
      change frobNorm (NormedSpace.exp P - NormedSpace.exp Pc) ≤ r
      have hP_tenth : frobNorm P ≤ 1 / 10 := hP_norm.trans h2ρ₀_tenth
      have hPc_tenth : frobNorm Pc ≤ 1 / 10 := hPc_norm.trans h2ρ₀_tenth
      have hlip := (exp_biLipschitz_tenth hP_tenth hPc_tenth).2
      have hdiff_lin : P - Pc = linComb e (fun i ↦ frobInner (e i).1 P - frobInner (e i).1 Pc) := by
        have h1 := he_span ⟨P, hP_mem⟩
        have h2 := he_span ⟨Pc, hPc_mem⟩
        change P = linComb e _ at h1
        change Pc = linComb e _ at h2
        nth_rw 1 [h1, h2]
        exact linComb_sub e _ _
      have hcoord_diff : ∀ i : Fin m,
          |frobInner (e i).1 P - frobInner (e i).1 Pc| ≤ (4 * ρ₀) / (K : ℝ) := by
        intro i
        have htri : |frobInner (e i).1 P - frobInner (e i).1 Pc| ≤
            |frobInner (e i).1 P - cellCenter (α i)| +
            |frobInner (e i).1 Pc - cellCenter (α i)| := by
          have hid : frobInner (e i).1 P - frobInner (e i).1 Pc =
              (frobInner (e i).1 P - cellCenter (α i)) -
              (frobInner (e i).1 Pc - cellCenter (α i)) := by ring
          rw [hid]
          exact abs_sub _ _
        have h1 := hα i
        have h2 := hα_c i
        calc |frobInner (e i).1 P - frobInner (e i).1 Pc|
            ≤ (2 * ρ₀) / (K : ℝ) + (2 * ρ₀) / (K : ℝ) := by linarith
          _ = (4 * ρ₀) / (K : ℝ) := by ring
      have hP_diff_le : frobNorm (P - Pc) ≤ (m : ℝ) * ((4 * ρ₀) / (K : ℝ)) := by
        rw [hdiff_lin]
        exact frobNorm_linComb_le_of_abs_le he_on (by positivity) hcoord_diff
      calc frobNorm (NormedSpace.exp P - NormedSpace.exp Pc)
          ≤ (3 / 2 : ℝ) * frobNorm (P - Pc) := hlip
        _ ≤ (3 / 2 : ℝ) * ((m : ℝ) * ((4 * ρ₀) / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hP_diff_le (by positivity)
        _ = (6 * (m : ℝ) * ρ₀) / (K : ℝ) := by ring
        _ ≤ r := hwidth_le_r
    have hsum_ineq : (probHaar H).real (haarBall H ρ₀) ≤
        ((K : ℝ) ^ m) * (probHaar H).real (haarBall H r) := by
      calc (probHaar H).real (haarBall H ρ₀)
          ≤ (probHaar H).real (⋃ α : Fin m → Fin K, haarBallAt H (centerH α) r) :=
            measureReal_mono hcover
        _ ≤ ∑ α : Fin m → Fin K, (probHaar H).real (haarBallAt H (centerH α) r) :=
            measureReal_iUnion_fintype_le _
        _ = ∑ _α : Fin m → Fin K, (probHaar H).real (haarBall H r) :=
            Finset.sum_congr rfl fun α _ ↦ probHaar_haarBallAt H (centerH α) r
        _ = ((K : ℝ) ^ m) * (probHaar H).real (haarBall H r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hKm_le : (K : ℝ) ^ m ≤ D / r ^ m := by
      have hp := pow_le_pow_left₀ hK_pos.le hK_upper m
      rwa [div_pow] at hp
    have hrm_pos : 0 < r ^ m := pow_pos hr0 m
    rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    have h2 : (probHaar H).real (haarBall H ρ₀) ≤
        (D / r ^ m) * (probHaar H).real (haarBall H r) :=
      hsum_ineq.trans (mul_le_mul_of_nonneg_right hKm_le measureReal_nonneg)
    have h3 := mul_le_mul_of_nonneg_right h2 hrm_pos.le
    calc (probHaar H).real (haarBall H ρ₀) * r ^ m
        ≤ ((D / r ^ m) * (probHaar H).real (haarBall H r)) * r ^ m := h3
      _ = (probHaar H).real (haarBall H r) * D := by
          field_simp [hrm_pos.ne']

/-- **Upper Ahlfors `m`-Regularity (`haarBall_upper_regular`):**
    For every compact closed subgroup `H ≤ U(d)`, there exists `C_hi > 0` such that
    `(probHaar H).real (haarBall H r) ≤ C_hi * r ^ m` for all `0 ≤ r`,
    where `m = Module.finrank ℝ (lieTangent H hClosed)`. -/
theorem haarBall_upper_regular [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    ∃ C_hi > 0, ∀ r : ℝ, 0 ≤ r →
      (probHaar H).real (haarBall H r) ≤
        C_hi * r ^ (Module.finrank ℝ (lieTangent H hClosed)) := by
  set m : ℕ := Module.finrank ℝ (lieTangent H hClosed)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · refine ⟨1, zero_lt_one, fun r _ ↦ ?_⟩
    rw [hm0, pow_zero, one_mul, ← probHaar_real_univ H]
    exact measureReal_mono (Set.subset_univ _)
  · obtain ⟨e, he_on, _⟩ := exists_frobOrthonormal_basis (lieTangent H hClosed)
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    set R₀ : ℝ := (1 / 10 : ℝ) / (m : ℝ)
    have hR₀_pos : 0 < R₀ := div_pos (by norm_num) hm_r
    set C_hi : ℝ := (12 / R₀) ^ m
    have hChi_pos : 0 < C_hi := by positivity
    have hpos_r : ∀ r : ℝ, 0 < r → (probHaar H).real (haarBall H r) ≤ C_hi * r ^ m := by
      intro r hr0
      by_cases hr_small : r ≤ R₀ / 6
      · set L_pack : ℕ := Nat.floor (R₀ / (6 * r))
        have h1_le_div : ((1 : ℕ) : ℝ) ≤ R₀ / (6 * r) := by
          rw [Nat.cast_one]
          exact (one_le_div (by positivity)).mpr (by linarith)
        have hL_pos_nat : 1 ≤ L_pack := Nat.le_floor h1_le_div
        have hL_pos : (0 : ℝ) < (L_pack : ℝ) := by exact_mod_cast hL_pos_nat
        have hL_lower : R₀ / (12 * r) ≤ (L_pack : ℝ) := by
          have hlt : R₀ / (6 * r) < (L_pack : ℝ) + 1 := Nat.lt_floor_add_one _
          have h1L : (1 : ℝ) ≤ (L_pack : ℝ) := by exact_mod_cast hL_pos_nat
          have hhalf : R₀ / (6 * r) = 2 * (R₀ / (12 * r)) := by ring
          linarith
        let gridPt : (Fin m → Fin L_pack) → H := fun α ↦
          let x : Fin m → ℝ := fun i ↦ (6 * r) * ((α i : ℕ) : ℝ)
          have hmem : linComb e x ∈ lieTangent H hClosed := linComb_mem e x
          ⟨expUnitary (linComb e x) hmem.1, lieTangent_exp_one_mem hmem⟩
        have hdisj : Pairwise (fun α β : Fin m → Fin L_pack ↦
            Disjoint (haarBallAt H (gridPt α) r) (haarBallAt H (gridPt β) r)) := by
          intro α β hne
          rw [Set.disjoint_left]
          intro h hα hβ
          have hex_i : ∃ i : Fin m, α i ≠ β i := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex_i
          let xα : Fin m → ℝ := fun i ↦ (6 * r) * ((α i : ℕ) : ℝ)
          let xβ : Fin m → ℝ := fun i ↦ (6 * r) * ((β i : ℕ) : ℝ)
          have hx_tenth : ∀ γ_idx : Fin m → Fin L_pack,
              frobNorm (linComb e (fun i ↦ (6 * r) * ((γ_idx i : ℕ) : ℝ))) ≤ 1 / 10 := by
            intro γ_idx
            have hcoord : ∀ i : Fin m, |(6 * r) * ((γ_idx i : ℕ) : ℝ)| ≤ R₀ := by
              intro i
              rw [abs_of_nonneg (by positivity)]
              have hle_L : ((γ_idx i : ℕ) : ℝ) ≤ (L_pack : ℝ) := by
                exact_mod_cast le_of_lt (γ_idx i).2
              have hfl : (L_pack : ℝ) ≤ R₀ / (6 * r) := Nat.floor_le (by positivity)
              have := (le_div_iff₀ (by positivity : 0 < 6 * r)).mp (hle_L.trans hfl)
              linarith
            calc frobNorm (linComb e (fun i ↦ (6 * r) * ((γ_idx i : ℕ) : ℝ)))
                ≤ (m : ℝ) * R₀ := frobNorm_linComb_le_of_abs_le he_on hR₀_pos.le hcoord
              _ = 1 / 10 := by dsimp [R₀]; field_simp [hm_r.ne']
          have hlip := (exp_biLipschitz_tenth (hx_tenth α) (hx_tenth β)).1
          have hsep_nat : (1 : ℝ) ≤ |((α i₀ : ℕ) : ℝ) - ((β i₀ : ℕ) : ℝ)| := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi₀) with hlt | hgt
            · have h1 : ((α i₀ : ℕ) : ℝ) + 1 ≤ ((β i₀ : ℕ) : ℝ) := by exact_mod_cast hlt
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              linarith
            · have h1 : ((β i₀ : ℕ) : ℝ) + 1 ≤ ((α i₀ : ℕ) : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonneg (by linarith)]
              linarith
          have hsep : 3 * r ≤ frobNorm (((gridPt α).1 : Matrix (Fin d) (Fin d) ℂ) -
              ((gridPt β).1 : Matrix (Fin d) (Fin d) ℂ)) := by
            change 3 * r ≤ frobNorm (NormedSpace.exp (linComb e xα) - NormedSpace.exp (linComb e xβ))
            have habs := abs_le_frobNorm_linComb he_on (xα - xβ) i₀
            rw [← linComb_sub] at habs
            have hx_diff : |(xα - xβ) i₀| = (6 * r) * |((α i₀ : ℕ) : ℝ) - ((β i₀ : ℕ) : ℝ)| := by
              change |(6 * r) * ((α i₀ : ℕ) : ℝ) - (6 * r) * ((β i₀ : ℕ) : ℝ)| = _
              rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
            have h6r : 6 * r ≤ |(xα - xβ) i₀| := by
              rw [hx_diff]
              calc 6 * r = (6 * r) * 1 := (mul_one _).symm
                _ ≤ (6 * r) * |((α i₀ : ℕ) : ℝ) - ((β i₀ : ℕ) : ℝ)| :=
                    mul_le_mul_of_nonneg_left hsep_nat (by positivity)
            linarith
          have htri : frobNorm (((gridPt α).1 : Matrix (Fin d) (Fin d) ℂ) -
              ((gridPt β).1 : Matrix (Fin d) (Fin d) ℂ)) ≤ 2 * r := by
            have hid : ((gridPt α).1 : Matrix (Fin d) (Fin d) ℂ) - (gridPt β).1.1 =
                ((gridPt α).1.1 - h.1.1) + (h.1.1 - (gridPt β).1.1) := by ext i j; simp
            rw [hid]
            have h1 := frobNorm_add_le ((gridPt α).1.1 - h.1.1) (h.1.1 - (gridPt β).1.1)
            rw [frobNorm_sub_rev (gridPt α).1.1 h.1.1] at h1
            have ha : frobNorm (h.1.1 - (gridPt α).1.1) ≤ r := hα
            have hb : frobNorm (h.1.1 - (gridPt β).1.1) ≤ r := hβ
            linarith
          linarith
        have hsum_le_one : ((L_pack : ℝ) ^ m) * (probHaar H).real (haarBall H r) ≤ 1 := by
          calc ((L_pack : ℝ) ^ m) * (probHaar H).real (haarBall H r)
              = ∑ _α : Fin m → Fin L_pack, (probHaar H).real (haarBall H r) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            _ = ∑ α : Fin m → Fin L_pack, (probHaar H).real (haarBallAt H (gridPt α) r) :=
                  Finset.sum_congr rfl fun α _ ↦ (probHaar_haarBallAt H (gridPt α) r).symm
            _ = (probHaar H).real (⋃ α : Fin m → Fin L_pack, haarBallAt H (gridPt α) r) :=
                  (measureReal_iUnion_fintype hdisj
                    (fun α ↦ measurableSet_haarBallAt H (gridPt α) r)).symm
            _ ≤ (probHaar H).real Set.univ := measureReal_mono (Set.subset_univ _)
            _ = 1 := probHaar_real_univ H
        have hLm_ge : (R₀ / (12 * r)) ^ m ≤ (L_pack : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) hL_lower m
        have hprod_le : (R₀ / (12 * r)) ^ m * (probHaar H).real (haarBall H r) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hLm_ge measureReal_nonneg).trans hsum_le_one
        have hpos_den : 0 < (R₀ / (12 * r)) ^ m := by positivity
        have hdiv := (le_div_iff₀ hpos_den).mpr (by linarith :
          (probHaar H).real (haarBall H r) * (R₀ / (12 * r)) ^ m ≤ 1)
        calc (probHaar H).real (haarBall H r)
            ≤ 1 / (R₀ / (12 * r)) ^ m := hdiv
          _ = C_hi * r ^ m := by
              dsimp only [C_hi]
              rw [← mul_pow, one_div, ← inv_pow]
              congr 1
              field_simp [hR₀_pos.ne', hr0.ne']
      · have hr_gt : R₀ / 6 < r := not_le.mp hr_small
        have h1_le : 1 ≤ (12 / R₀) * r := by
          rw [div_mul_eq_mul_div, one_le_div hR₀_pos]
          have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)).mp hr_gt
          linarith
        have hpow1 : 1 ≤ ((12 / R₀) * r) ^ m := one_le_pow₀ h1_le
        calc (probHaar H).real (haarBall H r)
            ≤ (probHaar H).real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := probHaar_real_univ H
          _ ≤ ((12 / R₀) * r) ^ m := hpow1
          _ = C_hi * r ^ m := by dsimp [C_hi]; rw [mul_pow]
    refine ⟨C_hi, hChi_pos, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [zero_pow hm_pos.ne', mul_zero]
      have hle_seq : ∀ n : ℕ,
          (probHaar H).real (haarBall H 0) ≤ C_hi * (1 / (n + 1 : ℝ)) := by
        intro n
        have hn_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hn_le1 : 1 / (n + 1 : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hpow_le : (1 / (n + 1 : ℝ)) ^ m ≤ 1 / (n + 1 : ℝ) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          rw [hk, pow_succ']
          calc (1 / (n + 1 : ℝ)) * (1 / (n + 1 : ℝ)) ^ k
              ≤ (1 / (n + 1 : ℝ)) * 1 ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn_pos.le hn_le1 k) hn_pos.le
            _ = 1 / (n + 1 : ℝ) := by simp
        calc (probHaar H).real (haarBall H 0)
            ≤ (probHaar H).real (haarBall H (1 / (n + 1 : ℝ))) :=
              measureReal_mono fun g hg ↦ le_trans hg hn_pos.le
          _ ≤ C_hi * (1 / (n + 1 : ℝ)) ^ m := hpos_r _ hn_pos
          _ ≤ C_hi * (1 / (n + 1 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hChi_pos.le
      by_contra hgt0
      push Not at hgt0
      obtain ⟨n, hn⟩ := exists_nat_gt (C_hi / (probHaar H).real (haarBall H 0))
      have hn1 : C_hi / (probHaar H).real (haarBall H 0) < (n + 1 : ℝ) := by linarith
      have hmul_lt : C_hi < (probHaar H).real (haarBall H 0) * (n + 1 : ℝ) := by
        have := (div_lt_iff₀ hgt0).mp hn1
        linarith
      have hseq_n := hle_seq n
      have hmul_le := mul_le_mul_of_nonneg_right hseq_n (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))
      have hrhs : C_hi * (1 / (n + 1 : ℝ)) * (n + 1 : ℝ) = C_hi := by
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    · exact hpos_r r hr_pos

/-! ### 5.4 Laplace Single-Link Integral `JintH_bounds` & Continuous Tent Kernel `tentKw` -/

/-- Single-link Laplace Wilson integral `∫ g : H, exp(-γ * unitaryDefect g) ∂(probHaar H)`. -/
def JintH [CompactSpace H] (γ : ℝ) : ℝ :=
  ∫ g : H, Real.exp (-γ * unitaryDefect g.1) ∂(probHaar H)

lemma continuous_unitaryDefect_H : Continuous (fun g : H ↦ unitaryDefect g.1) := by
  have heq : (fun g : H ↦ unitaryDefect g.1) =
      fun g : H ↦ (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - g.1.1) ^ 2 := by
    funext g
    exact unitaryDefect_eq_half_frobNorm_sub_sq g.1
  rw [heq]
  exact continuous_const.mul ((continuous_frobNorm.comp
    (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))).pow 2)

lemma frobNorm_one_le_dim : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ (d : ℝ) := by
  have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq]
    unfold frobInner
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace, Matrix.diag,
      Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Complex.natCast_re]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
  nlinarith [frobNorm_nonneg (1 : Matrix (Fin d) (Fin d) ℂ), Nat.cast_nonneg (α := ℝ) d]

lemma unitary_sub_one_frobNorm_le (u : Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm ((u : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ 2 * (d : ℝ) := by
  have h1 : frobNorm (u.1 - 1) ≤ frobNorm u.1 + frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) :=
    frobNorm_sub_le u.1 1
  have hu : frobNorm u.1 = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simpa using frobNorm_unitary_mul_left u (1 : Matrix (Fin d) (Fin d) ℂ)
  linarith [frobNorm_one_le_dim (d := d)]

lemma JintH_pos [CompactSpace H] (γ : ℝ) : 0 < JintH H γ := by
  unfold JintH
  set c_low : ℝ := Real.exp (-|γ| * (2 * (d : ℝ) ^ 2))
  have hc_pos : 0 < c_low := Real.exp_pos _
  have hpt : ∀ g : H, c_low ≤ Real.exp (-γ * unitaryDefect g.1) := by
    intro g
    apply Real.exp_le_exp.mpr
    have hdef_le : unitaryDefect g.1 ≤ 2 * (d : ℝ) ^ 2 := by
      rw [unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
      have hb := unitary_sub_one_frobNorm_le g.1
      have hsq : frobNorm (g.1.1 - 1) ^ 2 ≤ (2 * (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hb 2
      linarith
    have h1 : -|γ| * unitaryDefect g.1 ≤ -γ * unitaryDefect g.1 := by
      have hle : -|γ| ≤ -γ := neg_le_neg (le_abs_self γ)
      exact mul_le_mul_of_nonneg_right hle (unitaryDefect_nonneg g.1)
    have h2 : -|γ| * (2 * (d : ℝ) ^ 2) ≤ -|γ| * unitaryDefect g.1 := by
      have := mul_le_mul_of_nonneg_left hdef_le (abs_nonneg γ)
      linarith
    linarith
  have hcont : Continuous (fun g : H ↦ Real.exp (-γ * unitaryDefect g.1)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_unitaryDefect_H H))
  have hint : Integrable (fun g : H ↦ Real.exp (-γ * unitaryDefect g.1)) (probHaar H) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := MeasureTheory.integral_mono (integrable_const c_low) hint hpt
  rw [MeasureTheory.integral_const, probHaar_real_univ H, smul_eq_mul, one_mul] at hmono
  exact lt_of_lt_of_le hc_pos hmono

lemma geom_four_fifths_sum_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (4 / 5 : ℝ) ^ k ≤ 5 := by
  have hid : ∀ n : ℕ, ∑ k ∈ Finset.range n, (4 / 5 : ℝ) ^ k = 5 - 5 * (4 / 5 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid N]
  have hnn : 0 ≤ 5 * (4 / 5 : ℝ) ^ N := by positivity
  linarith

/-- **Headline Laplace Single-Link Integral Bounds (`JintH_bounds`):**
    For every compact closed subgroup `H ≤ U(d)` with `m = Module.finrank ℝ (lieTangent H hClosed)`,
    there exist `c_J1 > 0` and `c_J2 > 0` such that for all `γ ≥ 1`:
    `c_J1 * (Real.sqrt γ)⁻¹ ^ m ≤ JintH H γ ∧ JintH H γ ≤ c_J2 * (Real.sqrt γ)⁻¹ ^ m`. -/
theorem JintH_bounds [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    ∃ c_J1 > 0, ∃ c_J2 > 0, ∀ γ : ℝ, 1 ≤ γ →
      c_J1 * (Real.sqrt γ)⁻¹ ^ (Module.finrank ℝ (lieTangent H hClosed)) ≤ JintH H γ ∧
      JintH H γ ≤ c_J2 * (Real.sqrt γ)⁻¹ ^ (Module.finrank ℝ (lieTangent H hClosed)) := by
  set m : ℕ := Module.finrank ℝ (lieTangent H hClosed)
  obtain ⟨C_lo, hClo_pos, hlo⟩ := haarBall_lower_regular H hClosed
  obtain ⟨C_hi, hChi_pos, hhi⟩ := haarBall_upper_regular H hClosed
  set M_const : ℝ := (m ! : ℝ) * 4 ^ m * Real.exp (1 / 4)
  have hM_pos : 0 < M_const := by
    dsimp [M_const]
    have hfac : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  refine ⟨C_lo * Real.exp (-1 / 2), by positivity, C_hi * (5 * M_const), by positivity, ?_⟩
  intro γ hγ1
  have hγ_pos : 0 < γ := by linarith
  set s : ℝ := Real.sqrt γ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hγ_pos
  have hs_ge1 : 1 ≤ s := (Real.le_sqrt zero_le_one hγ_pos.le).mpr (by norm_num; exact hγ1)
  have hs_sq : s ^ 2 = γ := Real.sq_sqrt hγ_pos.le
  have hcont : Continuous (fun g : H ↦ Real.exp (-γ * unitaryDefect g.1)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_unitaryDefect_H H))
  have hint : Integrable (fun g : H ↦ Real.exp (-γ * unitaryDefect g.1)) (probHaar H) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · have hr_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have hr_le1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
    have hpt : ∀ g : H,
        (haarBall H s⁻¹).indicator (fun _ : H ↦ Real.exp (-1 / 2)) g ≤
          Real.exp (-γ * unitaryDefect g.1) := by
      intro g
      by_cases hg : g ∈ haarBall H s⁻¹
      · rw [Set.indicator_of_mem hg]
        apply Real.exp_le_exp.mpr
        have hfn : frobNorm (g.1.1 - 1) ≤ s⁻¹ := hg
        have hdef : unitaryDefect g.1 ≤ (1 / 2 : ℝ) * (s⁻¹) ^ 2 := by
          rw [unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (frobNorm_nonneg _) hfn 2) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hdef hγ_pos.le
        have hgs : γ * ((1 / 2 : ℝ) * (s⁻¹) ^ 2) = 1 / 2 := by
          rw [← hs_sq]
          field_simp [hs_pos.ne']
        linarith
      · rw [Set.indicator_of_notMem hg]
        exact (Real.exp_pos _).le
    have hind_int : Integrable ((haarBall H s⁻¹).indicator (fun _ : H ↦ Real.exp (-1 / 2)))
        (probHaar H) :=
      (integrable_const _).indicator (measurableSet_haarBall H s⁻¹)
    have hmono := MeasureTheory.integral_mono hind_int hint hpt
    rw [MeasureTheory.integral_indicator_const _ (measurableSet_haarBall H s⁻¹), smul_eq_mul]
      at hmono
    have hball_lo := hlo s⁻¹ hr_pos hr_le1
    calc (C_lo * Real.exp (-1 / 2)) * s⁻¹ ^ m
        = (C_lo * s⁻¹ ^ m) * Real.exp (-1 / 2) := by ring
      _ ≤ (probHaar H).real (haarBall H s⁻¹) * Real.exp (-1 / 2) :=
          mul_le_mul_of_nonneg_right hball_lo (Real.exp_pos _).le
      _ ≤ JintH H γ := hmono
  · set N_cut : ℕ := Nat.floor (s * (2 * (d : ℝ) + 1)) + 1
    let stepFn : ℕ → H → ℝ := fun k ↦
      (haarBall H (((k + 1 : ℝ)) * s⁻¹)).indicator (fun _ : H ↦ Real.exp (-(k : ℝ) / 2))
    have hstep_int : ∀ k : ℕ, Integrable (stepFn k) (probHaar H) := fun k ↦
      (integrable_const _).indicator (measurableSet_haarBall H _)
    have hpt_up : ∀ g : H, Real.exp (-γ * unitaryDefect g.1) ≤
        ∑ k ∈ Finset.range N_cut, stepFn k g := by
      intro g
      set x : ℝ := s * frobNorm (g.1.1 - 1)
      have hx_nn : 0 ≤ x := mul_nonneg hs_pos.le (frobNorm_nonneg _)
      set k₀ : ℕ := Nat.floor x
      have hk₀_mem : k₀ ∈ Finset.range N_cut := by
        rw [Finset.mem_range]
        have hx_le : x ≤ s * (2 * (d : ℝ) + 1) := by
          dsimp [x]
          have hb := unitary_sub_one_frobNorm_le g.1
          exact mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        have hfl_le : k₀ ≤ Nat.floor (s * (2 * (d : ℝ) + 1)) := Nat.floor_mono hx_le
        omega
      have hg_in : g ∈ haarBall H (((k₀ + 1 : ℝ)) * s⁻¹) := by
        change frobNorm (g.1.1 - 1) ≤ (k₀ + 1 : ℝ) * s⁻¹
        have hlt : x < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one x
        have := (le_div_iff₀ hs_pos).mpr (by dsimp [x] at hlt; linarith :
          frobNorm (g.1.1 - 1) * s ≤ (k₀ + 1 : ℝ))
        rwa [div_eq_mul_inv] at this
      have hexp_le : Real.exp (-γ * unitaryDefect g.1) ≤ Real.exp (-(k₀ : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        have hge : (k₀ : ℝ) ≤ x := Nat.floor_le hx_nn
        have hsq_ge : (k₀ : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hge 2
        have hx_sq : x ^ 2 = 2 * (γ * unitaryDefect g.1) := by
          dsimp [x]
          rw [unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev, mul_pow, hs_sq]
          ring
        have hk_le_sq : (k₀ : ℝ) ≤ (k₀ : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
          · rw [hk0]; simp
          · have h1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hkpos
            nlinarith
        linarith
      have hterm_nn : ∀ k ∈ Finset.range N_cut, 0 ≤ stepFn k g := by
        intro k _
        dsimp [stepFn]
        by_cases hmem : g ∈ haarBall H (((k + 1 : ℝ)) * s⁻¹)
        · rw [Set.indicator_of_mem hmem]; exact (Real.exp_pos _).le
        · rw [Set.indicator_of_notMem hmem]
      calc Real.exp (-γ * unitaryDefect g.1)
          ≤ stepFn k₀ g := by
            dsimp [stepFn]
            rwa [Set.indicator_of_mem hg_in]
        _ ≤ ∑ k ∈ Finset.range N_cut, stepFn k g :=
            Finset.single_le_sum hterm_nn hk₀_mem
    have hsum_int : Integrable (fun g : H ↦ ∑ k ∈ Finset.range N_cut, stepFn k g) (probHaar H) :=
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hstep_int k
    have hmono := MeasureTheory.integral_mono hint hsum_int hpt_up
    have hint_eq : (∫ g : H, ∑ k ∈ Finset.range N_cut, stepFn k g ∂(probHaar H)) =
        ∑ k ∈ Finset.range N_cut,
          (probHaar H).real (haarBall H (((k + 1 : ℝ)) * s⁻¹)) * Real.exp (-(k : ℝ) / 2) := by
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hstep_int k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [stepFn]
      rw [MeasureTheory.integral_indicator_const _ (measurableSet_haarBall H _), smul_eq_mul]
    have hpoly_exp : ∀ k : ℕ,
        (k + 1 : ℝ) ^ m * Real.exp (-(k : ℝ) / 2) ≤ M_const * (4 / 5 : ℝ) ^ k := by
      intro k
      set u : ℝ := (k + 1 : ℝ) / 4
      have hu_nn : 0 ≤ u := by positivity
      have htsum_term : (m ! : ℝ)⁻¹ * u ^ m ≤ Real.exp u := by
        have hhs := real_exp_hasSum u
        rw [← hhs.tsum_eq]
        exact hhs.summable.le_tsum m fun j _ ↦ by positivity
      have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hpow_u : (k + 1 : ℝ) ^ m ≤ (m ! : ℝ) * 4 ^ m * Real.exp u := by
        have hc_nn : 0 ≤ (m ! : ℝ) * 4 ^ m := by positivity
        have hmul := mul_le_mul_of_nonneg_left htsum_term hc_nn
        have hleft : ((m ! : ℝ) * 4 ^ m) * ((m ! : ℝ)⁻¹ * u ^ m) = (k + 1 : ℝ) ^ m := by
          dsimp [u]
          rw [div_pow]
          field_simp [hfac_pos.ne']
        rwa [hleft] at hmul
      have hexp_split : Real.exp u * Real.exp (-(k : ℝ) / 2) =
          Real.exp (1 / 4) * (Real.exp (-1 / 4)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [u]
        ring
      have hexp_45 : Real.exp (-1 / 4) ≤ 4 / 5 := by
        have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
          linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have hmul : (5 / 4 : ℝ) * Real.exp (-1 / 4) ≤ 1 := by
          calc (5 / 4 : ℝ) * Real.exp (-1 / 4)
              ≤ Real.exp (1 / 4) * Real.exp (-1 / 4) :=
                mul_le_mul_of_nonneg_right h14 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; norm_num
        linarith
      calc (k + 1 : ℝ) ^ m * Real.exp (-(k : ℝ) / 2)
          ≤ ((m ! : ℝ) * 4 ^ m * Real.exp u) * Real.exp (-(k : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hpow_u (Real.exp_pos _).le
        _ = ((m ! : ℝ) * 4 ^ m) * (Real.exp u * Real.exp (-(k : ℝ) / 2)) := by ring
        _ = M_const * (Real.exp (-1 / 4)) ^ k := by rw [hexp_split]; dsimp [M_const]; ring
        _ ≤ M_const * (4 / 5 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.exp_pos _).le hexp_45 k) hM_pos.le
    calc JintH H γ
        ≤ ∑ k ∈ Finset.range N_cut,
            (probHaar H).real (haarBall H (((k + 1 : ℝ)) * s⁻¹)) * Real.exp (-(k : ℝ) / 2) := by
          rwa [hint_eq] at hmono
      _ ≤ ∑ k ∈ Finset.range N_cut,
            (C_hi * (((k + 1 : ℝ)) * s⁻¹) ^ m) * Real.exp (-(k : ℝ) / 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hhi _ (by positivity)) (Real.exp_pos _).le
      _ = (C_hi * s⁻¹ ^ m) * ∑ k ∈ Finset.range N_cut,
            (k + 1 : ℝ) ^ m * Real.exp (-(k : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow]
          ring
      _ ≤ (C_hi * s⁻¹ ^ m) * ∑ k ∈ Finset.range N_cut, M_const * (4 / 5 : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ hpoly_exp k) (by positivity)
      _ = (C_hi * s⁻¹ ^ m) * (M_const * ∑ k ∈ Finset.range N_cut, (4 / 5 : ℝ) ^ k) := by
          rw [← Finset.mul_sum]
      _ ≤ (C_hi * s⁻¹ ^ m) * (M_const * 5) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (geom_four_fifths_sum_le N_cut) hM_pos.le) (by positivity)
      _ = (C_hi * (5 * M_const)) * s⁻¹ ^ m := by ring

/-- Continuous compactly-supported Frobenius tent kernel around `c : H` at inverse-width `√γ`. -/
def tentKw (γ : ℝ) (c g : H) : ℝ :=
  max 0 (1 - Real.sqrt γ * frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (c.1 : Matrix (Fin d) (Fin d) ℂ)))

/-- Defect-weighted tent kernel `unitaryDefect(g c⁻¹) * tentKw γ c g`. -/
def tentMw (γ : ℝ) (c g : H) : ℝ :=
  unitaryDefect (g * c⁻¹).1 * tentKw H γ c g

/-- Single-link Haar integral of `tentKw` around `1 : H`. -/
def Jtent [CompactSpace H] (γ : ℝ) : ℝ :=
  ∫ g : H, tentKw H γ 1 g ∂(probHaar H)

/-- Single-link Haar defect first moment of `tentKw` around `1 : H`. -/
def Mtent [CompactSpace H] (γ : ℝ) : ℝ :=
  ∫ g : H, tentMw H γ 1 g ∂(probHaar H)

lemma tentKw_nonneg (γ : ℝ) (c g : H) : 0 ≤ tentKw H γ c g :=
  le_max_left 0 _

lemma tentKw_le_one (γ : ℝ) (c g : H) : tentKw H γ c g ≤ 1 := by
  unfold tentKw
  refine max_le zero_le_one ?_
  have hnn : 0 ≤ Real.sqrt γ * frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - c.1.1) :=
    mul_nonneg (Real.sqrt_nonneg γ) (frobNorm_nonneg _)
  linarith

lemma continuous_tentKw (γ : ℝ) (c : H) : Continuous (tentKw H γ c) := by
  unfold tentKw
  exact continuous_const.max (continuous_const.sub (continuous_const.mul
    (continuous_frobNorm.comp
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))))

lemma tentKw_eq_mul_inv (γ : ℝ) (c g : H) :
    tentKw H γ c g = tentKw H γ 1 (g * c⁻¹) := by
  unfold tentKw
  congr 2
  have hid : ((g * c⁻¹).1 : Matrix (Fin d) (Fin d) ℂ) - (1 : H).1.1 =
      (g.1.1 - c.1.1) * (c⁻¹.1 : Matrix (Fin d) (Fin d) ℂ) := by
    change g.1.1 * (c.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ - 1 =
      (g.1.1 - c.1.1) * (c.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ
    rw [Matrix.sub_mul, unitary_mul_conjTranspose_self c.1]
  rw [hid, frobNorm_unitary_mul_right]

lemma tentMw_eq_mul_inv (γ : ℝ) (c g : H) :
    tentMw H γ c g = tentMw H γ 1 (g * c⁻¹) := by
  unfold tentMw
  rw [tentKw_eq_mul_inv H γ c g, inv_one, mul_one]

lemma continuous_tentMw (γ : ℝ) (c : H) : Continuous (tentMw H γ c) := by
  unfold tentMw
  exact ((continuous_unitaryDefect_H H).comp (continuous_id.mul continuous_const)).mul
    (continuous_tentKw H γ c)

lemma int_tentKw [CompactSpace H] (γ : ℝ) (c : H) :
    ∫ g : H, tentKw H γ c g ∂(probHaar H) = Jtent H γ := by
  simp_rw [tentKw_eq_mul_inv H γ c]
  exact MeasureTheory.integral_mul_right_eq_self (fun g : H ↦ tentKw H γ 1 g) c⁻¹

lemma int_tentMw [CompactSpace H] (γ : ℝ) (c : H) :
    ∫ g : H, tentMw H γ c g ∂(probHaar H) = Mtent H γ := by
  simp_rw [tentMw_eq_mul_inv H γ c]
  exact MeasureTheory.integral_mul_right_eq_self (fun g : H ↦ tentMw H γ 1 g) c⁻¹

lemma tentKw_pos_imp_frobNorm_lt {γ : ℝ} (hγ : 0 < γ) {c g : H}
    (hpos : 0 < tentKw H γ c g) :
    frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - (c.1 : Matrix (Fin d) (Fin d) ℂ)) <
      (Real.sqrt γ)⁻¹ := by
  unfold tentKw at hpos
  have hlt : 0 < 1 - Real.sqrt γ * frobNorm (g.1.1 - c.1.1) := by
    rcases max_choice 0 (1 - Real.sqrt γ * frobNorm (g.1.1 - c.1.1)) with h0 | h1
    · rw [h0] at hpos; exact absurd hpos (lt_irrefl 0)
    · rwa [h1] at hpos
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have := (lt_div_iff₀ hs).mpr (by linarith : frobNorm (g.1.1 - c.1.1) * Real.sqrt γ < 1)
  rwa [one_div] at this

lemma tentKw_disjoint_centers {γ : ℝ} (hγ : 0 < γ) {c₁ c₂ : H}
    (hsep : 2 * (Real.sqrt γ)⁻¹ ≤
      frobNorm ((c₁.1 : Matrix (Fin d) (Fin d) ℂ) - (c₂.1 : Matrix (Fin d) (Fin d) ℂ)))
    (g : H) :
    tentKw H γ c₁ g = 0 ∨ tentKw H γ c₂ g = 0 := by
  by_contra hboth
  push Not at hboth
  have h1 : 0 < tentKw H γ c₁ g :=
    lt_of_le_of_ne (tentKw_nonneg H γ c₁ g) hboth.1.symm
  have h2 : 0 < tentKw H γ c₂ g :=
    lt_of_le_of_ne (tentKw_nonneg H γ c₂ g) hboth.2.symm
  have hd1 := tentKw_pos_imp_frobNorm_lt H hγ h1
  have hd2 := tentKw_pos_imp_frobNorm_lt H hγ h2
  have htri : frobNorm (c₁.1.1 - c₂.1.1) ≤ frobNorm (g.1.1 - c₁.1.1) + frobNorm (g.1.1 - c₂.1.1) := by
    have hid : c₁.1.1 - c₂.1.1 = (c₁.1.1 - g.1.1) + (g.1.1 - c₂.1.1) := by ext i j; simp
    rw [hid]
    have ha := frobNorm_add_le (c₁.1.1 - g.1.1) (g.1.1 - c₂.1.1)
    rwa [frobNorm_sub_rev c₁.1.1 g.1.1] at ha
  linarith

/-- Strict positivity of `Jtent H γ` for every `γ : ℝ`. -/
lemma Jtent_pos [CompactSpace H] (γ : ℝ) : 0 < Jtent H γ := by
  by_cases hγ : 0 < γ
  · set r : ℝ := (2 * Real.sqrt γ)⁻¹
    have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hr : 0 < r := by positivity
    have hpt : ∀ g : H,
        (haarBall H r).indicator (fun _ : H ↦ (1 / 2 : ℝ)) g ≤ tentKw H γ 1 g := by
      intro g
      by_cases hg : g ∈ haarBall H r
      · rw [Set.indicator_of_mem hg]
        unfold tentKw
        refine le_max_of_le_right ?_
        have hfn : frobNorm (g.1.1 - 1) ≤ (2 * Real.sqrt γ)⁻¹ := hg
        have hmul := mul_le_mul_of_nonneg_left hfn hs.le
        have heq : Real.sqrt γ * (2 * Real.sqrt γ)⁻¹ = 1 / 2 := by
          field_simp [hs.ne']
        rw [heq] at hmul
        change (1 / 2 : ℝ) ≤ 1 - Real.sqrt γ * frobNorm (g.1.1 - 1)
        linarith
      · rw [Set.indicator_of_notMem hg]
        exact tentKw_nonneg H γ 1 g
    have hind : Integrable ((haarBall H r).indicator (fun _ : H ↦ (1 / 2 : ℝ))) (probHaar H) :=
      (integrable_const _).indicator (measurableSet_haarBall H r)
    have htint : Integrable (tentKw H γ 1) (probHaar H) :=
      (continuous_tentKw H γ 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmono := MeasureTheory.integral_mono hind htint hpt
    rw [MeasureTheory.integral_indicator_const _ (measurableSet_haarBall H r), smul_eq_mul] at hmono
    have hbp := probHaar_haarBall_pos H hr
    exact lt_of_lt_of_le (by positivity) hmono
  · have hsqrt0 : Real.sqrt γ = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hγ)
    have h1 : ∀ g : H, tentKw H γ 1 g = 1 := by
      intro g
      unfold tentKw
      rw [hsqrt0, zero_mul, sub_zero, max_eq_right zero_le_one]
    unfold Jtent
    simp_rw [h1]
    rw [MeasureTheory.integral_const, probHaar_real_univ H, smul_eq_mul, mul_one]
    exact zero_lt_one

/-- Lower bound on `Jtent H γ` for `1 ≤ γ` from lower Ahlfors `m`-regularity. -/
theorem Jtent_lower [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) :
    ∃ c_tent > 0, ∀ γ : ℝ, 1 ≤ γ →
      c_tent * (Real.sqrt γ)⁻¹ ^ (Module.finrank ℝ (lieTangent H hClosed)) ≤ Jtent H γ := by
  set m : ℕ := Module.finrank ℝ (lieTangent H hClosed)
  obtain ⟨C_lo, hClo_pos, hlo⟩ := haarBall_lower_regular H hClosed
  refine ⟨(1 / 2 : ℝ) * C_lo * ((1 / 2 : ℝ) ^ m), by positivity, fun γ hγ1 ↦ ?_⟩
  have hγ_pos : 0 < γ := by linarith
  have hs_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hs_ge1 : 1 ≤ Real.sqrt γ := (Real.le_sqrt zero_le_one hγ_pos.le).mpr (by norm_num; exact hγ1)
  set r : ℝ := (1 / 2 : ℝ) * (Real.sqrt γ)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by
    dsimp [r]
    have hi : (Real.sqrt γ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
    linarith
  have hpt : ∀ g : H,
      (haarBall H r).indicator (fun _ : H ↦ (1 / 2 : ℝ)) g ≤ tentKw H γ 1 g := by
    intro g
    by_cases hg : g ∈ haarBall H r
    · rw [Set.indicator_of_mem hg]
      unfold tentKw
      refine le_max_of_le_right ?_
      have hfn : frobNorm (g.1.1 - 1) ≤ r := hg
      have hmul := mul_le_mul_of_nonneg_left hfn hs_pos.le
      have heq : Real.sqrt γ * r = 1 / 2 := by
        dsimp [r]
        field_simp [hs_pos.ne']
      rw [heq] at hmul
      change (1 / 2 : ℝ) ≤ 1 - Real.sqrt γ * frobNorm (g.1.1 - 1)
      linarith
    · rw [Set.indicator_of_notMem hg]
      exact tentKw_nonneg H γ 1 g
  have hind : Integrable ((haarBall H r).indicator (fun _ : H ↦ (1 / 2 : ℝ))) (probHaar H) :=
    (integrable_const _).indicator (measurableSet_haarBall H r)
  have htint : Integrable (tentKw H γ 1) (probHaar H) :=
    (continuous_tentKw H γ 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := MeasureTheory.integral_mono hind htint hpt
  rw [MeasureTheory.integral_indicator_const _ (measurableSet_haarBall H r), smul_eq_mul] at hmono
  have hball := hlo r hr_pos hr_le1
  calc ((1 / 2 : ℝ) * C_lo * ((1 / 2 : ℝ) ^ m)) * (Real.sqrt γ)⁻¹ ^ m
      = (C_lo * r ^ m) * (1 / 2 : ℝ) := by dsimp [r]; rw [mul_pow]; ring
    _ ≤ (probHaar H).real (haarBall H r) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hball (by positivity)
    _ ≤ Jtent H γ := hmono

/-- Universal pointwise-derived first-moment bound `Mtent H γ ≤ (1 / (2 * γ)) * Jtent H γ`. -/
theorem Mtent_le [CompactSpace H] {γ : ℝ} (hγ : 0 < γ) :
    Mtent H γ ≤ (1 / (2 * γ)) * Jtent H γ := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hs_sq : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ.le
  have hpt : ∀ g : H, tentMw H γ 1 g ≤ (1 / (2 * γ)) * tentKw H γ 1 g := by
    intro g
    by_cases h0 : tentKw H γ 1 g = 0
    · unfold tentMw
      rw [h0, mul_zero, mul_zero]
    · have hpos : 0 < tentKw H γ 1 g :=
        lt_of_le_of_ne (tentKw_nonneg H γ 1 g) (Ne.symm h0)
      have hlt := tentKw_pos_imp_frobNorm_lt H hγ hpos
      have hdef : unitaryDefect (g * 1⁻¹).1 ≤ 1 / (2 * γ) := by
        rw [inv_one, mul_one, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
        have hsq : frobNorm (g.1.1 - 1) ^ 2 ≤ ((Real.sqrt γ)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hlt.le 2
        calc (1 / 2 : ℝ) * frobNorm (g.1.1 - 1) ^ 2
            ≤ (1 / 2 : ℝ) * ((Real.sqrt γ)⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 1 / (2 * γ) := by
              rw [inv_pow, hs_sq]
              ring
      unfold tentMw
      exact mul_le_mul_of_nonneg_right hdef (tentKw_nonneg H γ 1 g)
  have hm_int : Integrable (tentMw H γ 1) (probHaar H) :=
    (continuous_tentMw H γ 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht_int : Integrable (tentKw H γ 1) (probHaar H) :=
    (continuous_tentKw H γ 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold Mtent Jtent
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono hm_int (ht_int.const_mul _) hpt

end HaarBalls

/-! ## Section 6. Cartan Subalgebra, Seam Moduli, Universal Hot Witness, and `lastColdOf` -/

/-! ### 6.1 Finite-Dimensional Frobenius Orthogonal Projection & Compact Sphere Lower Bounds -/

section SubmoduleFrob

/-- Canonical Frobenius orthogonal projection `M_d(ℂ) → V` onto any `ℝ`-submodule `V ≤ M_d(ℂ)`. -/
def orthProjSub {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let e := Classical.choose (exists_frobOrthonormal_basis V)
  linComb e (fun i ↦ frobInner (e i).1 A)

lemma orthProjSub_mem {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (A : Matrix (Fin d) (Fin d) ℂ) : orthProjSub V A ∈ V :=
  linComb_mem _ _

lemma orthProjSub_eq_self {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ V) : orthProjSub V A = A :=
  ((Classical.choose_spec (exists_frobOrthonormal_basis V)).2 ⟨A, hA⟩).symm

lemma orthProjSub_orth {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ w ∈ V, frobInner w (A - orthProjSub V A) = 0 := by
  intro w hw
  set e := Classical.choose (exists_frobOrthonormal_basis V)
  have he_on : IsFrobOrthonormal e := (Classical.choose_spec (exists_frobOrthonormal_basis V)).1
  have hw_eq : w = linComb e (fun i ↦ frobInner (e i).1 w) :=
    (Classical.choose_spec (exists_frobOrthonormal_basis V)).2 ⟨w, hw⟩
  have hbasis : ∀ i : Fin (Module.finrank ℝ V),
      frobInner (e i).1 (A - orthProjSub V A) = 0 := by
    intro i
    change frobInner (e i).1 (A - linComb e (fun j ↦ frobInner (e j).1 A)) = 0
    rw [frobInner_sub_right, frobInner_orthonormal_linComb he_on i, sub_self]
  rw [hw_eq]
  unfold linComb
  rw [frobInner_sum_left_general]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [frobInner_smul_left, hbasis i, mul_zero]

lemma continuous_orthProjSub {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :
    Continuous (orthProjSub V) := by
  unfold orthProjSub linComb
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (continuous_frobInner_pair continuous_const continuous_id).smul continuous_const

lemma isClosed_submodule_matrix {d : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :
    IsClosed (V : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have heq : (V : Set (Matrix (Fin d) (Fin d) ℂ)) = {A | orthProjSub V A = A} := by
    ext A
    change A ∈ V ↔ orthProjSub V A = A
    exact ⟨orthProjSub_eq_self V, fun h ↦ h ▸ orthProjSub_mem V A⟩
  rw [heq]
  exact isClosed_eq (continuous_orthProjSub V) continuous_id

lemma finrank_le_of_le_matrix {d : ℕ} {S U : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hSU : S ≤ U) : Module.finrank ℝ S ≤ Module.finrank ℝ U := by
  obtain ⟨eS, heS, _⟩ := exists_frobOrthonormal_basis S
  let eU : Fin (Module.finrank ℝ S) → U := fun i ↦ ⟨(eS i).1, hSU (eS i).2⟩
  have heU : IsFrobOrthonormal eU := ⟨heS.1, heS.2⟩
  have hli := frobOrthonormal_linearIndependent heU
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

lemma finrank_lt_of_lt_matrix {d : ℕ} {S U : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hSU : S ≤ U) {w : Matrix (Fin d) (Fin d) ℂ} (hwU : w ∈ U) (hwS : w ∉ S) :
    Module.finrank ℝ S < Module.finrank ℝ U := by
  obtain ⟨eS, heS, _⟩ := exists_frobOrthonormal_basis S
  let eU : Fin (Module.finrank ℝ S) → U := fun i ↦ ⟨(eS i).1, hSU (eS i).2⟩
  have heU : IsFrobOrthonormal eU := ⟨heS.1, heS.2⟩
  set q : Matrix (Fin d) (Fin d) ℂ := w - orthProjSub S w
  have hqU : q ∈ U := U.sub_mem hwU (hSU (orthProjSub_mem S w))
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hwS
    rw [sub_eq_zero.mp h0]
    exact orthProjSub_mem S w
  have hq_pos : 0 < frobNorm q := frobNorm_pos_iff.mpr hq_ne
  let unorm : U := ⟨(frobNorm q)⁻¹ • q, U.smul_mem _ hqU⟩
  have hunorm_norm : frobNorm unorm.1 = 1 := by
    change frobNorm ((frobNorm q)⁻¹ • q) = 1
    rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
  have hunorm_orth : ∀ i : Fin (Module.finrank ℝ S), frobInner (eU i).1 unorm.1 = 0 := by
    intro i
    change frobInner (eS i).1 ((frobNorm q)⁻¹ • q) = 0
    rw [frobInner_smul_right, orthProjSub_orth S w (eS i).1 (eS i).2, mul_zero]
  have he' := isFrobOrthonormal_snoc heU hunorm_norm hunorm_orth
  have hcard := (frobOrthonormal_linearIndependent he').fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- Orthogonal complement `{X ∈ U | ∀ Y ∈ V, frobInner Y X = 0}` of `V` inside `U`. -/
def orthCompIn {d : ℕ} (U V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :
    Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | X ∈ U ∧ ∀ Y ∈ V, frobInner Y X = 0}
  zero_mem' := ⟨U.zero_mem, fun _ _ ↦ by simp⟩
  add_mem' {X₁ X₂} h₁ h₂ := ⟨U.add_mem h₁.1 h₂.1,
    fun Y hY ↦ by rw [frobInner_add_right, h₁.2 Y hY, h₂.2 Y hY, add_zero]⟩
  smul_mem' c {X} h := ⟨U.smul_mem c h.1,
    fun Y hY ↦ by rw [frobInner_smul_right, h.2 Y hY, mul_zero]⟩

lemma orthCompIn_le {d : ℕ} (U V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :
    orthCompIn U V ≤ U :=
  fun _ hX ↦ hX.1

lemma sub_orthProjSub_mem_orthCompIn {d : ℕ} {U V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hVU : V ≤ U) {X : Matrix (Fin d) (Fin d) ℂ} (hXU : X ∈ U) :
    X - orthProjSub V X ∈ orthCompIn U V :=
  ⟨U.sub_mem hXU (hVU (orthProjSub_mem V X)), orthProjSub_orth V X⟩

lemma finrank_add_orthCompIn {d : ℕ} {U V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (hVU : V ≤ U) :
    Module.finrank ℝ V + Module.finrank ℝ (orthCompIn U V) = Module.finrank ℝ U := by
  set r : ℕ := Module.finrank ℝ V
  set p : ℕ := Module.finrank ℝ (orthCompIn U V)
  obtain ⟨eV, heV, heV_span⟩ := exists_frobOrthonormal_basis V
  obtain ⟨eW, heW, heW_span⟩ := exists_frobOrthonormal_basis (orthCompIn U V)
  let eUW : Fin (r + p) → U :=
    Fin.addCases (fun i ↦ ⟨(eV i).1, hVU (eV i).2⟩) (fun j ↦ ⟨(eW j).1, (eW j).2.1⟩)
  have heUW : IsFrobOrthonormal eUW := by
    refine ⟨fun k ↦ Fin.addCases
      (fun i ↦ by simpa [eUW, Fin.addCases_left] using heV.1 i)
      (fun j ↦ by simpa [eUW, Fin.addCases_right] using heW.1 j) k, ?_⟩
    intro k₁ k₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁
    · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂
      · intro hij
        simp only [eUW, Fin.addCases_left]
        exact heV.2 i₁ i₂ fun h ↦ hij (congrArg (Fin.castAdd p) h)
      · intro _
        simp only [eUW, Fin.addCases_left, Fin.addCases_right]
        exact (eW j₂).2.2 (eV i₁).1 (eV i₁).2
    · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂
      · intro _
        simp only [eUW, Fin.addCases_right, Fin.addCases_left]
        rw [frobInner_symm]
        exact (eW j₁).2.2 (eV i₂).1 (eV i₂).2
      · intro hij
        simp only [eUW, Fin.addCases_right]
        exact heW.2 j₁ j₂ fun h ↦ hij (congrArg (Fin.natAdd r) h)
  have hli := frobOrthonormal_linearIndependent heUW
  have htop : Submodule.span ℝ (Set.range eUW) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    set P : Matrix (Fin d) (Fin d) ℂ := orthProjSub V u.1
    set Q : Matrix (Fin d) (Fin d) ℂ := u.1 - P
    have hPV : P ∈ V := orthProjSub_mem V u.1
    have hQW : Q ∈ orthCompIn U V := sub_orthProjSub_mem_orthCompIn hVU u.2
    have hP_eq := heV_span ⟨P, hPV⟩
    have hQ_eq := heW_span ⟨Q, hQW⟩
    let uP : U := ∑ i : Fin r, frobInner (eV i).1 P • eUW (Fin.castAdd p i)
    let uQ : U := ∑ j : Fin p, frobInner (eW j).1 Q • eUW (Fin.natAdd r j)
    have hu_eq : u = uP + uQ := by
      apply Subtype.ext
      change u.1 = uP.1 + uQ.1
      have huP_val : uP.1 = linComb eV (fun i ↦ frobInner (eV i).1 P) := by
        dsimp only [uP, linComb, r, p]
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SetLike.val_smul]
        dsimp only [eUW, r, p]
        rw [Fin.addCases_left]
      have huQ_val : uQ.1 = linComb eW (fun j ↦ frobInner (eW j).1 Q) := by
        dsimp only [uQ, linComb, r, p]
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [SetLike.val_smul]
        dsimp only [eUW, r, p]
        rw [Fin.addCases_right]
      rw [huP_val, huQ_val, ← hP_eq, ← hQ_eq]
      dsimp [Q]
      abel
    rw [hu_eq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd p i, rfl⟩)
    · exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.natAdd r j, rfl⟩)
  have hcard := finrank_span_eq_card hli
  rw [htop, finrank_top, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Any continuous `ℝ`-homogeneous map `f` with trivial kernel on `W ≤ M_d(ℂ)` satisfies a
    strictly positive Frobenius lower bound `c * frobNorm X ≤ frobNorm (f X)` on `W`. -/
lemma exists_pos_lower_bound_homog {d : ℕ} (W : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
    {f : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hf_cont : Continuous f)
    (hf_homog : ∀ (t : ℝ) (X : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (f (t • X)) = |t| * frobNorm (f X))
    (hf_inj : ∀ X ∈ W, f X = 0 → X = 0) :
    ∃ c > 0, ∀ X ∈ W, c * frobNorm X ≤ frobNorm (f X) := by
  obtain ⟨eW, heW, heW_span⟩ := exists_frobOrthonormal_basis W
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with h0 | hpos
  · refine ⟨1, one_pos, fun X hX ↦ ?_⟩
    have hX_eq := heW_span ⟨X, hX⟩
    have hX0 : X = 0 := by
      change X = linComb eW _ at hX_eq
      rw [hX_eq]
      unfold linComb
      have hempty : IsEmpty (Fin (Module.finrank ℝ W)) := by rw [h0]; infer_instance
      simp
    rw [hX0, frobNorm_zero, mul_zero]
    exact frobNorm_nonneg _
  · set S_W : Set (Matrix (Fin d) (Fin d) ℂ) := {X | X ∈ W ∧ frobNorm X = 1}
    have hcl_S : IsClosed S_W :=
      (isClosed_submodule_matrix W).inter (isClosed_eq continuous_frobNorm continuous_const)
    have hcomp_S : IsCompact S_W := by
      refine (isCompact_frob_closedBall 0 1).of_isClosed_subset hcl_S fun X hX ↦ ?_
      change frobNorm (X - 0) ≤ 1
      rw [sub_zero, hX.2]
    have hne_S : S_W.Nonempty := ⟨(eW ⟨0, hpos⟩).1, (eW ⟨0, hpos⟩).2, heW.1 ⟨0, hpos⟩⟩
    obtain ⟨X₀, hX₀_S, hmin⟩ :=
      hcomp_S.exists_isMinOn hne_S (continuous_frobNorm.comp hf_cont).continuousOn
    have hX₀_ne : X₀ ≠ 0 := by
      intro h0
      have h1 := hX₀_S.2
      rw [h0, frobNorm_zero] at h1
      norm_num at h1
    have hf₀_ne : f X₀ ≠ 0 := fun hf0 ↦ hX₀_ne (hf_inj X₀ hX₀_S.1 hf0)
    have hc_pos : 0 < frobNorm (f X₀) := frobNorm_pos_iff.mpr hf₀_ne
    refine ⟨frobNorm (f X₀), hc_pos, fun X hX ↦ ?_⟩
    by_cases hXz : X = 0
    · rw [hXz, frobNorm_zero, mul_zero]
      exact frobNorm_nonneg _
    · have hn_pos : 0 < frobNorm X := frobNorm_pos_iff.mpr hXz
      set U : Matrix (Fin d) (Fin d) ℂ := (frobNorm X)⁻¹ • X
      have hU_S : U ∈ S_W := by
        refine ⟨W.smul_mem _ hX, ?_⟩
        dsimp [U]
        rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
      have hle : frobNorm (f X₀) ≤ frobNorm (f U) := hmin hU_S
      dsimp [U] at hle
      rw [hf_homog, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
      calc frobNorm (f X₀) * frobNorm X
          = frobNorm X * frobNorm (f X₀) := mul_comm _ _
        _ ≤ frobNorm X * ((frobNorm X)⁻¹ * frobNorm (f X)) := hmul
        _ = frobNorm (f X) := by field_simp [hn_pos.ne']

end SubmoduleFrob

/-! ### 6.2 Maximal Abelian Subalgebra `𝔱` and Regular Element `Y_*` -/

section CartanSubalgebra

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- Predicate that `S` is a commutative subalgebra of `lieTangent H hClosed`. -/
def IsAbelianLieSub (S : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  S ≤ lieTangent H hClosed ∧ ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X

/-- Lie centralizer `{X ∈ lieTangent H hClosed | Y * X = X * Y}` of `Y` inside `lieTangent H`. -/
def centLie (Y : Matrix (Fin d) (Fin d) ℂ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | X ∈ lieTangent H hClosed ∧ Y * X = X * Y}
  zero_mem' := ⟨(lieTangent H hClosed).zero_mem, by simp⟩
  add_mem' {X₁ X₂} h₁ h₂ := ⟨(lieTangent H hClosed).add_mem h₁.1 h₂.1,
    by rw [Matrix.mul_add, Matrix.add_mul, h₁.2, h₂.2]⟩
  smul_mem' c {X} h := ⟨(lieTangent H hClosed).smul_mem c h.1,
    by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h.2]⟩

lemma centLie_le (Y : Matrix (Fin d) (Fin d) ℂ) :
    centLie H hClosed Y ≤ lieTangent H hClosed :=
  fun _ hX ↦ hX.1

private lemma cartan_perturbation_step {d : ℕ}
    (Y_star Z P Q : Matrix (Fin d) (Fin d) ℂ) (c_Y s : ℝ)
    (hcY_pos : 0 < c_Y) (hs_pos : 0 < s)
    (h2sZ : 2 * s * frobNorm Z ≤ c_Y / 2)
    (hYP : Y_star * P = P * Y_star)
    (hpert_comm : (Y_star + s • Z) * (P + Q) = (P + Q) * (Y_star + s • Z))
    (horth_AB : frobInner (Y_star * Q - Q * Y_star) (s • (Z * P - P * Z)) = 0)
    (hlb : c_Y * frobNorm Q ≤ frobNorm (Y_star * Q - Q * Y_star)) :
    Q = 0 ∧ Z * P = P * Z := by
  have hsum_AB :
      (Y_star * Q - Q * Y_star) + s • (Z * P - P * Z) = -(s • (Z * Q - Q * Z)) := by
    have h0 : (Y_star + s • Z) * (P + Q) - (P + Q) * (Y_star + s • Z) = 0 :=
      sub_eq_zero.mpr hpert_comm
    have hexp : (Y_star + s • Z) * (P + Q) - (P + Q) * (Y_star + s • Z) =
        (Y_star * P - P * Y_star) +
          ((Y_star * Q - Q * Y_star) + s • (Z * P - P * Z)) +
          s • (Z * Q - Q * Z) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub, smul_add]
      abel
    rw [hexp, sub_eq_zero.mpr hYP, zero_add] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpyth := frob_pythagoras horth_AB
  rw [hsum_AB, frobNorm_neg, frobNorm_smul, abs_of_nonneg hs_pos.le] at hpyth
  have hZQ : frobNorm (Z * Q - Q * Z) ≤ 2 * frobNorm Z * frobNorm Q := by
    calc frobNorm (Z * Q - Q * Z)
        ≤ frobNorm (Z * Q) + frobNorm (Q * Z) := frobNorm_sub_le _ _
      _ ≤ frobNorm Z * frobNorm Q + frobNorm Q * frobNorm Z :=
          add_le_add (frobNorm_mul_le Z Q) (frobNorm_mul_le Q Z)
      _ = 2 * frobNorm Z * frobNorm Q := by ring
  have hrhs : (s * frobNorm (Z * Q - Q * Z)) ^ 2 ≤ (1 / 4) * (c_Y ^ 2 * frobNorm Q ^ 2) := by
    have h1 : s * frobNorm (Z * Q - Q * Z) ≤ (2 * s * frobNorm Z) * frobNorm Q := by
      have := mul_le_mul_of_nonneg_left hZQ hs_pos.le
      linarith
    have h2 : (2 * s * frobNorm Z) * frobNorm Q ≤ (c_Y / 2) * frobNorm Q :=
      mul_le_mul_of_nonneg_right h2sZ (frobNorm_nonneg Q)
    calc (s * frobNorm (Z * Q - Q * Z)) ^ 2
        ≤ ((c_Y / 2) * frobNorm Q) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hs_pos.le (frobNorm_nonneg _)) (h1.trans h2) 2
      _ = (1 / 4) * (c_Y ^ 2 * frobNorm Q ^ 2) := by ring
  have hlhs : c_Y ^ 2 * frobNorm Q ^ 2 ≤ frobNorm (Y_star * Q - Q * Y_star) ^ 2 := by
    calc c_Y ^ 2 * frobNorm Q ^ 2 = (c_Y * frobNorm Q) ^ 2 := by ring
      _ ≤ frobNorm (Y_star * Q - Q * Y_star) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hcY_pos.le (frobNorm_nonneg Q)) hlb 2
  have hQsq0 : frobNorm Q ^ 2 = 0 := by
    have hcY2 : 0 < c_Y ^ 2 := sq_pos_of_pos hcY_pos
    have hprod_le : c_Y ^ 2 * frobNorm Q ^ 2 ≤ 0 := by
      linarith [sq_nonneg (frobNorm (s • (Z * P - P * Z)))]
    have hprod_nn : 0 ≤ c_Y ^ 2 * frobNorm Q ^ 2 := mul_nonneg hcY2.le (sq_nonneg _)
    have hprod0 : c_Y ^ 2 * frobNorm Q ^ 2 = 0 := le_antisymm hprod_le hprod_nn
    exact (mul_eq_zero.mp hprod0).resolve_left hcY2.ne'
  have hQ_eq0 : Q = 0 := frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hQsq0)
  have hBsq0 : frobNorm (s • (Z * P - P * Z)) ^ 2 = 0 := by
    rw [hQsq0, mul_zero, mul_zero] at hrhs
    linarith [sq_nonneg (frobNorm (Y_star * Q - Q * Y_star)),
      sq_nonneg (frobNorm (s • (Z * P - P * Z)))]
  have hB_eq0 : s • (Z * P - P * Z) = 0 := frobNorm_eq_zero.mp (sq_eq_zero_iff.mp hBsq0)
  exact ⟨hQ_eq0, sub_eq_zero.mp ((smul_eq_zero.mp hB_eq0).resolve_left hs_pos.ne')⟩

/-- Existence of a maximal-dimension abelian subalgebra `𝔱 ≤ lieTangent H hClosed` (`1 ≤ r`)
    together with a regular element `Y_* ∈ 𝔱` satisfying `centLie H hClosed Y_* = 𝔱`. -/
theorem exists_cartan_regular
    (hm_pos : 1 ≤ Module.finrank ℝ (lieTangent H hClosed)) :
    ∃ (𝔱 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) (Y_star : Matrix (Fin d) (Fin d) ℂ),
      IsAbelianLieSub H hClosed 𝔱 ∧
      1 ≤ Module.finrank ℝ 𝔱 ∧
      Y_star ∈ 𝔱 ∧
      centLie H hClosed Y_star = 𝔱 := by
  classical
  obtain ⟨r, hr_ge1, 𝔱, h𝔱_ab, h𝔱_dim, h𝔱_max⟩ :
      ∃ r, 1 ≤ r ∧ ∃ 𝔱, IsAbelianLieSub H hClosed 𝔱 ∧ Module.finrank ℝ 𝔱 = r ∧
        ∀ S, IsAbelianLieSub H hClosed S → Module.finrank ℝ S ≤ r := by
    set 𝔤 := lieTangent H hClosed
    set m : ℕ := Module.finrank ℝ 𝔤
    obtain ⟨e𝔤, he𝔤, _⟩ := exists_frobOrthonormal_basis 𝔤
    set X₀ : Matrix (Fin d) (Fin d) ℂ := (e𝔤 ⟨0, hm_pos⟩).1
    have hX₀_mem : X₀ ∈ 𝔤 := (e𝔤 ⟨0, hm_pos⟩).2
    have hX₀_norm : frobNorm X₀ = 1 := he𝔤.1 ⟨0, hm_pos⟩
    set S₁ : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) := Submodule.span ℝ {X₀}
    have hS₁_le : S₁ ≤ 𝔤 := (Submodule.span_singleton_le_iff_mem X₀ 𝔤).mpr hX₀_mem
    have hS₁_ab : IsAbelianLieSub H hClosed S₁ := by
      refine ⟨hS₁_le, fun A hA B hB ↦ ?_⟩
      rcases Submodule.mem_span_singleton.mp hA with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hB with ⟨b, rfl⟩
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm a b]
    have hS₁_pos : 1 ≤ Module.finrank ℝ S₁ := by
      let v : Fin 1 → S₁ := fun _ ↦ ⟨X₀, Submodule.subset_span rfl⟩
      have hv : IsFrobOrthonormal v :=
        ⟨fun _ ↦ hX₀_norm, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
      have hcard := (frobOrthonormal_linearIndependent hv).fintype_card_le_finrank
      simpa using hcard
    set D_ab : Finset ℕ :=
      (Finset.range (m + 1)).filter (fun k ↦ ∃ S, IsAbelianLieSub H hClosed S ∧ Module.finrank ℝ S = k)
    have hS₁_in_D : Module.finrank ℝ S₁ ∈ D_ab := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (finrank_le_of_le_matrix hS₁_le), ⟨S₁, hS₁_ab, rfl⟩⟩
    have hD_ne : D_ab.Nonempty := ⟨Module.finrank ℝ S₁, hS₁_in_D⟩
    set r : ℕ := D_ab.max' hD_ne
    have hr_ge1 : 1 ≤ r := hS₁_pos.trans (Finset.le_max' D_ab _ hS₁_in_D)
    have hr_mem : r ∈ D_ab := Finset.max'_mem D_ab hD_ne
    obtain ⟨𝔱, h𝔱_ab, h𝔱_dim⟩ := (Finset.mem_filter.mp hr_mem).2
    refine ⟨r, hr_ge1, 𝔱, h𝔱_ab, h𝔱_dim, fun S hS ↦ ?_⟩
    refine Finset.le_max' D_ab (Module.finrank ℝ S) ?_
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (finrank_le_of_le_matrix hS.1), ⟨S, hS, rfl⟩⟩
  -- Self-centralizer property of maximal abelian `𝔱`
  have h𝔱_self_cent : ∀ Z ∈ lieTangent H hClosed, (∀ T ∈ 𝔱, T * Z = Z * T) → Z ∈ 𝔱 := by
    intro Z hZ hcommZ
    by_contra hZ_not
    set S' : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) := 𝔱 ⊔ Submodule.span ℝ {Z}
    have hS'_le : S' ≤ lieTangent H hClosed :=
      sup_le h𝔱_ab.1 ((Submodule.span_singleton_le_iff_mem Z _).mpr hZ)
    have hS'_ab : IsAbelianLieSub H hClosed S' := by
      refine ⟨hS'_le, fun A hA B hB ↦ ?_⟩
      rcases Submodule.mem_sup.mp hA with ⟨T₁, hT₁, Z₁, hZ₁, rfl⟩
      rcases Submodule.mem_sup.mp hB with ⟨T₂, hT₂, Z₂, hZ₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hZ₁ with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hZ₂ with ⟨b, rfl⟩
      have h12 : T₁ * T₂ = T₂ * T₁ := h𝔱_ab.2 T₁ hT₁ T₂ hT₂
      have h1Z : T₁ * Z = Z * T₁ := hcommZ T₁ hT₁
      have h2Z : T₂ * Z = Z * T₂ := hcommZ T₂ hT₂
      simp only [Matrix.add_mul, Matrix.mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_add, smul_smul]
      rw [h12, h1Z, h2Z, mul_comm a b]
      abel
    have hlt_dim : r < Module.finrank ℝ S' := by
      rw [← h𝔱_dim]
      exact finrank_lt_of_lt_matrix le_sup_left
        (Submodule.mem_sup_right (Submodule.subset_span rfl)) hZ_not
    have hle_dim := h𝔱_max S' hS'_ab
    omega
  -- Choose `Y_star ∈ 𝔱` minimizing `Module.finrank ℝ (centLie H hClosed Y)`
  obtain ⟨k_min, Y_star, hY_mem, hY_dim, hY_min⟩ :
      ∃ k_min Y_star, Y_star ∈ 𝔱 ∧ Module.finrank ℝ (centLie H hClosed Y_star) = k_min ∧
        ∀ Y ∈ 𝔱, k_min ≤ Module.finrank ℝ (centLie H hClosed Y) := by
    set m : ℕ := Module.finrank ℝ (lieTangent H hClosed)
    set D_cent : Finset ℕ :=
      (Finset.range (m + 1)).filter (fun k ↦ ∃ Y ∈ 𝔱, Module.finrank ℝ (centLie H hClosed Y) = k)
    have h0_in_Dc : Module.finrank ℝ (centLie H hClosed 0) ∈ D_cent := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (finrank_le_of_le_matrix (centLie_le H hClosed 0)),
        ⟨0, 𝔱.zero_mem, rfl⟩⟩
    have hDc_ne : D_cent.Nonempty := ⟨_, h0_in_Dc⟩
    set k_min : ℕ := D_cent.min' hDc_ne
    obtain ⟨Y_star, hY_mem, hY_dim⟩ := (Finset.mem_filter.mp (Finset.min'_mem D_cent hDc_ne)).2
    refine ⟨k_min, Y_star, hY_mem, hY_dim, fun Y hY ↦ ?_⟩
    refine Finset.min'_le D_cent _ ?_
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (finrank_le_of_le_matrix (centLie_le H hClosed Y)), ⟨Y, hY, rfl⟩⟩
  refine ⟨𝔱, Y_star, h𝔱_ab, h𝔱_dim ▸ hr_ge1, hY_mem, ?_⟩
  apply le_antisymm
  · -- Show `centLie H hClosed Y_star ≤ 𝔱`
    have hC_le : centLie H hClosed Y_star ≤ lieTangent H hClosed := centLie_le H hClosed Y_star
    have hY_skew : Y_starᴴ = -Y_star := (h𝔱_ab.1 hY_mem).1
    have hadY_in_Q : ∀ Q ∈ lieTangent H hClosed,
        Y_star * Q - Q * Y_star ∈ orthCompIn (lieTangent H hClosed) (centLie H hClosed Y_star) := by
      intro Q hQ
      refine ⟨lieTangent_commutator_mem (h𝔱_ab.1 hY_mem) hQ, fun P hP ↦ ?_⟩
      rw [frobInner_symm]
      have hskew := frobInner_commutator_skew hY_skew Q P
      have hYP0 : Y_star * P - P * Y_star = 0 := sub_eq_zero.mpr hP.2
      rw [hYP0, frobInner_zero_right, add_zero] at hskew
      exact hskew
    obtain ⟨c_Y, hcY_pos, hcY_lb⟩ := exists_pos_lower_bound_homog
      (orthCompIn (lieTangent H hClosed) (centLie H hClosed Y_star))
      (f := fun Q ↦ Y_star * Q - Q * Y_star)
      ((continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const))
      (fun t Q ↦ by
        have hlin : Y_star * (t • Q) - (t • Q) * Y_star = t • (Y_star * Q - Q * Y_star) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
        rw [hlin, frobNorm_smul])
      (fun Q hQ h0 ↦ by
        have hQC : Q ∈ centLie H hClosed Y_star := ⟨hQ.1, sub_eq_zero.mp h0⟩
        have horth := hQ.2 Q hQC
        rw [frobInner_self_eq_frobNorm_sq] at horth
        exact frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))
    have hcomm_all : ∀ Z ∈ 𝔱, ∀ P ∈ centLie H hClosed Y_star, Z * P = P * Z := by
      intro Z hZ
      have hYZ : Y_star * Z = Z * Y_star := h𝔱_ab.2 Y_star hY_mem Z hZ
      have hadZ_C : ∀ W ∈ centLie H hClosed Y_star,
          Z * W - W * Z ∈ centLie H hClosed Y_star := by
        intro W hW
        refine ⟨lieTangent_commutator_mem (h𝔱_ab.1 hZ) hW.1, ?_⟩
        calc Y_star * (Z * W - W * Z)
            = (Y_star * Z) * W - (Y_star * W) * Z := by
              rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (Z * Y_star) * W - (W * Y_star) * Z := by rw [hYZ, hW.2]
          _ = Z * (Y_star * W) - W * (Y_star * Z) := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc]
          _ = Z * (W * Y_star) - W * (Z * Y_star) := by rw [hW.2, hYZ]
          _ = (Z * W - W * Z) * Y_star := by
              rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      obtain ⟨s, hs_pos, h2sZ⟩ : ∃ s : ℝ, 0 < s ∧ 2 * s * frobNorm Z ≤ c_Y / 2 := by
        refine ⟨c_Y / (4 * (frobNorm Z + 1)), ?_, ?_⟩
        · have hden : 0 < 4 * (frobNorm Z + 1) := by linarith [frobNorm_nonneg Z]
          exact div_pos hcY_pos hden
        · have hden : 0 < frobNorm Z + 1 := by linarith [frobNorm_nonneg Z]
          have hle1 : frobNorm Z / (frobNorm Z + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) hden.le
          have hid : 2 * (c_Y / (4 * (frobNorm Z + 1))) * frobNorm Z =
              (c_Y / 2) * (frobNorm Z / (frobNorm Z + 1)) := by
            field_simp [hden.ne']
            ring
          rw [hid]
          nlinarith
      have hpert : ∀ X ∈ centLie H hClosed (Y_star + s • Z),
          X ∈ centLie H hClosed Y_star ∧ Z * X = X * Z := by
        intro X hX
        obtain ⟨P, Q, hPC, hQQ, hXPQ⟩ :
            ∃ P Q, P ∈ centLie H hClosed Y_star ∧
              Q ∈ orthCompIn (lieTangent H hClosed) (centLie H hClosed Y_star) ∧ X = P + Q :=
          ⟨orthProjSub (centLie H hClosed Y_star) X,
            X - orthProjSub (centLie H hClosed Y_star) X,
            orthProjSub_mem _ X, sub_orthProjSub_mem_orthCompIn hC_le hX.1, by abel⟩
        have had_Q := hadY_in_Q Q hQQ.1
        have had_C := (centLie H hClosed Y_star).smul_mem s (hadZ_C P hPC)
        have horth_AB : frobInner (Y_star * Q - Q * Y_star) (s • (Z * P - P * Z)) = 0 := by
          rw [frobInner_symm]
          exact had_Q.2 _ had_C
        have hcomm_PQ : (Y_star + s • Z) * (P + Q) = (P + Q) * (Y_star + s • Z) := by
          rw [← hXPQ]
          exact hX.2
        obtain ⟨hQ0, hZP⟩ := cartan_perturbation_step Y_star Z P Q c_Y s hcY_pos hs_pos h2sZ
          hPC.2 hcomm_PQ horth_AB (hcY_lb Q hQQ)
        have hXP : X = P := by rw [hXPQ, hQ0, add_zero]
        rw [hXP]
        exact ⟨hPC, hZP⟩
      intro P₀ hP₀
      by_contra hne
      have hsub_le : centLie H hClosed (Y_star + s • Z) ≤ centLie H hClosed Y_star :=
        fun X hX ↦ (hpert X hX).1
      have hP₀_not : P₀ ∉ centLie H hClosed (Y_star + s • Z) :=
        fun hmem ↦ hne (hpert P₀ hmem).2
      have hlt_dim : Module.finrank ℝ (centLie H hClosed (Y_star + s • Z)) <
          Module.finrank ℝ (centLie H hClosed Y_star) :=
        finrank_lt_of_lt_matrix hsub_le hP₀ hP₀_not
      have hmin_le := hY_min (Y_star + s • Z) (𝔱.add_mem hY_mem (𝔱.smul_mem s hZ))
      rw [hY_dim] at hlt_dim
      omega
    intro P hP
    exact h𝔱_self_cent P hP.1 fun T hT ↦ hcomm_all T hT P hP
  · -- `𝔱 ≤ centLie H hClosed Y_star`
    intro T hT
    exact ⟨h𝔱_ab.1 hT, h𝔱_ab.2 Y_star hY_mem T hT⟩

end CartanSubalgebra

/-! ### 6.3 Conjugated Commuting Seam Moduli Chart & Quantitative Lower-Lipschitz Bound -/

section SeamModuli

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- Exponential map from `(X : M_d(ℂ))` with `hX : X ∈ lieTangent H hClosed` directly into `H`. -/
def expH (X : Matrix (Fin d) (Fin d) ℂ) (hX : X ∈ lieTangent H hClosed) : H :=
  ⟨expUnitary X hX.1, lieTangent_exp_one_mem hX⟩

@[simp]
lemma expH_val_matrix (X : Matrix (Fin d) (Fin d) ℂ) (hX : X ∈ lieTangent H hClosed) :
    ((expH H hClosed X hX).1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp X := rfl

lemma expH_comm_of_comm {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ lieTangent H hClosed) (hY : Y ∈ lieTangent H hClosed)
    (hcomm : X * Y = Y * X) :
    expH H hClosed X hX * expH H hClosed Y hY =
      expH H hClosed Y hY * expH H hClosed X hX := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp X * NormedSpace.exp Y = NormedSpace.exp Y * NormedSpace.exp X
  have hc : Commute X Y := hcomm
  rw [← Matrix.exp_add_of_commute X Y hc, ← Matrix.exp_add_of_commute Y X hc.symm, add_comm]

/-- Conjugated commuting 4-tuple `(g * exp(Y_base μ + u μ) * g⁻¹)_μ` in `CommQuad4D H`. -/
def seamQuadOf {𝔱 𝔭 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (h𝔱 : IsAbelianLieSub H hClosed 𝔱) (h𝔭 : 𝔭 ≤ lieTangent H hClosed)
    {Y₀ : Matrix (Fin d) (Fin d) ℂ} (hY₀ : Y₀ ∈ 𝔱)
    (W : 𝔭) (u : Fin 4 → 𝔱) : Aperanton.Ekpyrosis.CommQuad4D H :=
  let g : H := expH H hClosed W.1 (h𝔭 W.2)
  let Yb : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ if μ = 0 then Y₀ else 0
  have hYb : ∀ μ : Fin 4, Yb μ ∈ 𝔱 := fun μ ↦ by
    dsimp [Yb]
    split_ifs
    · exact hY₀
    · exact 𝔱.zero_mem
  let t : Fin 4 → H := fun μ ↦
    expH H hClosed (Yb μ + (u μ).1) (h𝔱.1 (𝔱.add_mem (hYb μ) (u μ).2))
  ⟨fun μ ↦ g * t μ * g⁻¹, fun μ ν ↦ by
    have ht : t μ * t ν = t ν * t μ :=
      expH_comm_of_comm H hClosed _ _
        (h𝔱.2 _ (𝔱.add_mem (hYb μ) (u μ).2) _ (𝔱.add_mem (hYb ν) (u ν).2))
    calc (g * t μ * g⁻¹) * (g * t ν * g⁻¹)
        = g * (t μ * t ν) * g⁻¹ := by group
      _ = g * (t ν * t μ) * g⁻¹ := by rw [ht]
      _ = (g * t ν * g⁻¹) * (g * t μ * g⁻¹) := by group⟩

private lemma exp_sub_one_le_two_of_le_100 {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_100 : δ ≤ 1 / 100) (hX : frobNorm X ≤ δ) :
    frobNorm (NormedSpace.exp X - 1) ≤ 2 * δ := by
  have hexp2 : Real.exp (frobNorm X) ≤ 2 := exp_le_two_of_le_half (by linarith)
  have hprod : frobNorm X * Real.exp (frobNorm X) ≤ (1 / 100) * 2 :=
    mul_le_mul (hX.trans hδ_le_100) hexp2 (Real.exp_pos _).le (by positivity)
  calc frobNorm (NormedSpace.exp X - 1)
      ≤ frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)) := exp_sub_one_bound X
    _ ≤ δ * 2 := mul_le_mul hX (by linarith)
        (by linarith [mul_nonneg (frobNorm_nonneg X) (Real.exp_pos (frobNorm X)).le])
        hδ_pos.le
    _ = 2 * δ := by ring

private lemma exp_diff_rel_le_four_of_le_100 {d : ℕ} {X₁ X₂ : Matrix (Fin d) (Fin d) ℂ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_100 : δ ≤ 1 / 100)
    (h₁ : frobNorm X₁ ≤ δ) (h₂ : frobNorm X₂ ≤ δ) :
    frobNorm (NormedSpace.exp X₁ - NormedSpace.exp X₂ - (X₁ - X₂)) ≤
      4 * δ * frobNorm (X₁ - X₂) := by
  have hsum_le : frobNorm X₁ + frobNorm X₂ ≤ 2 * δ := by linarith
  have hexp_le : Real.exp (frobNorm X₁ + frobNorm X₂) ≤ 2 :=
    exp_le_two_of_le_half (by linarith)
  calc frobNorm (NormedSpace.exp X₁ - NormedSpace.exp X₂ - (X₁ - X₂))
      ≤ (frobNorm X₁ + frobNorm X₂) * Real.exp (frobNorm X₁ + frobNorm X₂) *
          frobNorm (X₁ - X₂) := exp_sub_exp_sub_linear_bound X₁ X₂
    _ ≤ ((2 * δ) * 2) * frobNorm (X₁ - X₂) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hsum_le hexp_le (Real.exp_pos _).le (by positivity))
          (frobNorm_nonneg _)
    _ = 4 * δ * frobNorm (X₁ - X₂) := by ring

private lemma unitary_conj_rel_bounds {d : ℕ}
    {W₁ W₂ : Matrix (Fin d) (Fin d) ℂ}
    (g₁ g₂ : Matrix.unitaryGroup (Fin d) ℂ)
    (hg₁ : g₁.1 = NormedSpace.exp W₁) (hg₂ : g₂.1 = NormedSpace.exp W₂)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_100 : δ ≤ 1 / 100)
    (hW₁ : frobNorm W₁ ≤ δ) (hW₂ : frobNorm W₂ ≤ δ) :
    frobNorm ((g₂⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * g₁.1 - 1 - (W₁ - W₂)) ≤
        6 * δ * frobNorm (W₁ - W₂) ∧
      frobNorm ((g₂⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * g₁.1 - 1) ≤
        2 * frobNorm (W₁ - W₂) := by
  set u₂_inv : Matrix (Fin d) (Fin d) ℂ := (g₂⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1
  have hRW : frobNorm (g₁.1 - g₂.1 - (W₁ - W₂)) ≤ 4 * δ * frobNorm (W₁ - W₂) := by
    rw [hg₁, hg₂]
    exact exp_diff_rel_le_four_of_le_100 hδ_pos hδ_le_100 hW₁ hW₂
  have hg₂_sub1 : frobNorm (u₂_inv - 1) ≤ 2 * δ := by
    have hconj : u₂_inv - 1 = (g₂.1 - 1)ᴴ := by
      change g₂.1ᴴ - 1 = (g₂.1 - 1)ᴴ
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hconj, frobNorm_conjTranspose, hg₂]
    exact exp_sub_one_le_two_of_le_100 hδ_pos hδ_le_100 hW₂
  have hid : u₂_inv * g₁.1 - 1 - (W₁ - W₂) =
      (u₂_inv - 1) * (W₁ - W₂) + u₂_inv * (g₁.1 - g₂.1 - (W₁ - W₂)) := by
    have hg2u : u₂_inv * g₂.1 = 1 := unitary_conjTranspose_mul_self g₂
    have h1 : (u₂_inv - 1) * (W₁ - W₂) = u₂_inv * (W₁ - W₂) - (W₁ - W₂) := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    have h2 : u₂_inv * (g₁.1 - g₂.1 - (W₁ - W₂)) =
        u₂_inv * g₁.1 - 1 - u₂_inv * (W₁ - W₂) := by
      rw [Matrix.mul_sub, Matrix.mul_sub, hg2u]
    rw [h1, h2]
    abel
  have hRE : frobNorm (u₂_inv * g₁.1 - 1 - (W₁ - W₂)) ≤ 6 * δ * frobNorm (W₁ - W₂) := by
    rw [hid]
    calc frobNorm ((u₂_inv - 1) * (W₁ - W₂) + u₂_inv * (g₁.1 - g₂.1 - (W₁ - W₂)))
        ≤ frobNorm ((u₂_inv - 1) * (W₁ - W₂)) +
            frobNorm (u₂_inv * (g₁.1 - g₂.1 - (W₁ - W₂))) := frobNorm_add_le _ _
      _ = frobNorm ((u₂_inv - 1) * (W₁ - W₂)) + frobNorm (g₁.1 - g₂.1 - (W₁ - W₂)) := by
          rw [frobNorm_unitary_mul_left (g₂⁻¹) _]
      _ ≤ 2 * δ * frobNorm (W₁ - W₂) + 4 * δ * frobNorm (W₁ - W₂) :=
          add_le_add
            ((frobNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right hg₂_sub1 (frobNorm_nonneg _)))
            hRW
      _ = 6 * δ * frobNorm (W₁ - W₂) := by ring
  refine ⟨hRE, ?_⟩
  have hid2 : u₂_inv * g₁.1 - 1 = (W₁ - W₂) + (u₂_inv * g₁.1 - 1 - (W₁ - W₂)) := by abel
  rw [hid2]
  have h6δ : 6 * δ ≤ 1 := by linarith
  calc frobNorm ((W₁ - W₂) + (u₂_inv * g₁.1 - 1 - (W₁ - W₂)))
      ≤ frobNorm (W₁ - W₂) + frobNorm (u₂_inv * g₁.1 - 1 - (W₁ - W₂)) := frobNorm_add_le _ _
    _ ≤ frobNorm (W₁ - W₂) + 6 * δ * frobNorm (W₁ - W₂) :=
        add_le_add le_rfl hRE
    _ ≤ frobNorm (W₁ - W₂) + 1 * frobNorm (W₁ - W₂) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h6δ (frobNorm_nonneg _))
    _ = 2 * frobNorm (W₁ - W₂) := by ring

private lemma seam_commutator_bound_away {d : ℕ}
    (E ΔW v₁ v₂ Δu : Matrix (Fin d) (Fin d) ℂ) {c₀ δ M : ℝ}
    (hc₀_le1 : c₀ ≤ 1) (hδ_pos : 0 < δ)
    (hE_sub1 : frobNorm (E - 1) ≤ 2 * frobNorm ΔW)
    (hRv : frobNorm (v₁ - v₂ - Δu) ≤ 4 * δ * frobNorm Δu)
    (hv₁ : frobNorm (v₁ - 1) ≤ 2 * δ)
    (hv₂ : frobNorm (v₂ - 1) ≤ 2 * δ)
    (hM_le : frobNorm ΔW + frobNorm Δu ≤ M) :
    (1 / 4) * c₀ * frobNorm Δu - 8 * δ * M ≤ frobNorm (E * v₁ - v₂ * E) := by
  have hid : Δu = (E * v₁ - v₂ * E) - (v₁ - v₂ - Δu) -
      (E - 1) * (v₁ - 1) + (v₂ - 1) * (E - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have htri1 := frobNorm_add_le
    ((E * v₁ - v₂ * E) - (v₁ - v₂ - Δu) - (E - 1) * (v₁ - 1)) ((v₂ - 1) * (E - 1))
  have htri2 := frobNorm_sub_le ((E * v₁ - v₂ * E) - (v₁ - v₂ - Δu)) ((E - 1) * (v₁ - 1))
  have htri3 := frobNorm_sub_le (E * v₁ - v₂ * E) (v₁ - v₂ - Δu)
  have hp1 : frobNorm ((E - 1) * (v₁ - 1)) ≤ 4 * δ * frobNorm ΔW := by
    calc frobNorm ((E - 1) * (v₁ - 1))
        ≤ frobNorm (E - 1) * frobNorm (v₁ - 1) := frobNorm_mul_le _ _
      _ ≤ (2 * frobNorm ΔW) * (2 * δ) :=
          mul_le_mul hE_sub1 hv₁ (frobNorm_nonneg _)
            (mul_nonneg zero_le_two (frobNorm_nonneg _))
      _ = 4 * δ * frobNorm ΔW := by ring
  have hp2 : frobNorm ((v₂ - 1) * (E - 1)) ≤ 4 * δ * frobNorm ΔW := by
    calc frobNorm ((v₂ - 1) * (E - 1))
        ≤ frobNorm (v₂ - 1) * frobNorm (E - 1) := frobNorm_mul_le _ _
      _ ≤ (2 * δ) * (2 * frobNorm ΔW) :=
          mul_le_mul hv₂ hE_sub1 (frobNorm_nonneg _) (by positivity)
      _ = 4 * δ * frobNorm ΔW := by ring
  have hnorm_Δu : frobNorm Δu ≤
      frobNorm (E * v₁ - v₂ * E) + 4 * δ * frobNorm Δu + 8 * δ * frobNorm ΔW := by
    rw [← hid] at htri1
    linarith
  have hsum_err : 4 * δ * frobNorm Δu + 8 * δ * frobNorm ΔW ≤ 8 * δ * M := by
    nlinarith [hδ_pos, frobNorm_nonneg Δu, frobNorm_nonneg ΔW]
  have hc_le : (1 / 4) * c₀ * frobNorm Δu ≤ frobNorm Δu := by
    nlinarith [hc₀_le1, frobNorm_nonneg Δu]
  linarith

private lemma seam_commutator_bound_zero {d : ℕ}
    (y₀_u : Matrix.unitaryGroup (Fin d) ℂ)
    (Y₀ E ΔW v₁ v₂ Δu₀ : Matrix (Fin d) (Fin d) ℂ) {c₀ δ M : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1) (hδ_pos : 0 < δ)
    (hRY : frobNorm (y₀_u.1 - 1 - Y₀) ≤ (1 / 16) * c₀)
    (hy₀_sub1 : frobNorm (y₀_u.1 - 1) ≤ 1 / 20)
    (horth : frobInner Δu₀ (ΔW * Y₀ - Y₀ * ΔW) = 0)
    (had_lb : c₀ * frobNorm ΔW ≤ frobNorm (ΔW * Y₀ - Y₀ * ΔW))
    (hRE : frobNorm (E - 1 - ΔW) ≤ 6 * δ * frobNorm ΔW)
    (hE_sub1 : frobNorm (E - 1) ≤ 2 * frobNorm ΔW)
    (hRv : frobNorm (v₁ - v₂ - Δu₀) ≤ 4 * δ * frobNorm Δu₀)
    (hv₁ : frobNorm (v₁ - 1) ≤ 2 * δ)
    (hv₂ : frobNorm (v₂ - 1) ≤ 2 * δ)
    (hM_le : frobNorm ΔW + frobNorm Δu₀ ≤ M) :
    (1 / 4) * c₀ * (frobNorm ΔW + frobNorm Δu₀) - 9 * δ * M ≤
      frobNorm (E * (y₀_u.1 * v₁) - (y₀_u.1 * v₂) * E) := by
  have hL₀_lb :
      (1 / 2) * frobNorm Δu₀ + (1 / 2) * c₀ * frobNorm ΔW ≤
        frobNorm (Δu₀ + (ΔW * Y₀ - Y₀ * ΔW)) := by
    have hpyth := frob_pythagoras horth
    have hsq_ad : (c₀ * frobNorm ΔW) ^ 2 ≤ frobNorm (ΔW * Y₀ - Y₀ * ΔW) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc₀_pos.le (frobNorm_nonneg _)) had_lb 2
    have hsq_sum : ((1 / 2) * frobNorm Δu₀ + (1 / 2) * c₀ * frobNorm ΔW) ^ 2 ≤
        frobNorm (Δu₀ + (ΔW * Y₀ - Y₀ * ΔW)) ^ 2 := by
      rw [hpyth]
      nlinarith [sq_nonneg (frobNorm Δu₀ - c₀ * frobNorm ΔW)]
    have hnn_lhs : 0 ≤ (1 / 2) * frobNorm Δu₀ + (1 / 2) * c₀ * frobNorm ΔW :=
      add_nonneg (mul_nonneg (by norm_num) (frobNorm_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) hc₀_pos.le) (frobNorm_nonneg _))
    have hrt := Real.sqrt_le_sqrt hsq_sum
    rwa [Real.sqrt_sq hnn_lhs, Real.sqrt_sq (frobNorm_nonneg _)] at hrt
  set R_Y : Matrix (Fin d) (Fin d) ℂ := y₀_u.1 - 1 - Y₀
  set R_E : Matrix (Fin d) (Fin d) ℂ := E - 1 - ΔW
  set R_v : Matrix (Fin d) (Fin d) ℂ := v₁ - v₂ - Δu₀
  set Err₁ : Matrix (Fin d) (Fin d) ℂ := ΔW * R_Y - R_Y * ΔW
  set Err₂ : Matrix (Fin d) (Fin d) ℂ := (y₀_u.1 - 1) * Δu₀
  set Err₃ : Matrix (Fin d) (Fin d) ℂ := y₀_u.1 * R_v
  set Err₄ : Matrix (Fin d) (Fin d) ℂ := R_E * (y₀_u.1 - 1) - (y₀_u.1 - 1) * R_E
  set Err₅ : Matrix (Fin d) (Fin d) ℂ :=
    ((E - 1) * y₀_u.1) * (v₁ - 1) - y₀_u.1 * ((v₂ - 1) * (E - 1))
  set Err : Matrix (Fin d) (Fin d) ℂ := Err₁ + Err₂ + Err₃ + Err₄ + Err₅
  have hid0 : Δu₀ + (ΔW * Y₀ - Y₀ * ΔW) =
      (E * (y₀_u.1 * v₁) - (y₀_u.1 * v₂) * E) - Err := by
    dsimp only [Err, Err₁, Err₂, Err₃, Err₄, Err₅, R_E, R_Y, R_v]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hErr₁ : frobNorm Err₁ ≤ (1 / 8) * c₀ * frobNorm ΔW := by
    calc frobNorm (ΔW * R_Y - R_Y * ΔW)
        ≤ frobNorm (ΔW * R_Y) + frobNorm (R_Y * ΔW) := frobNorm_sub_le _ _
      _ ≤ frobNorm ΔW * frobNorm R_Y + frobNorm R_Y * frobNorm ΔW :=
          add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
      _ = 2 * (frobNorm R_Y * frobNorm ΔW) := by ring
      _ ≤ 2 * (((1 / 16) * c₀) * frobNorm ΔW) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hRY (frobNorm_nonneg _)) zero_le_two
      _ = (1 / 8) * c₀ * frobNorm ΔW := by ring
  have hErr₂ : frobNorm Err₂ ≤ (1 / 20) * frobNorm Δu₀ :=
    (frobNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hy₀_sub1 (frobNorm_nonneg _))
  have hErr₃ : frobNorm Err₃ ≤ 4 * δ * frobNorm Δu₀ := by
    dsimp only [Err₃]
    rw [frobNorm_unitary_mul_left y₀_u R_v]
    exact hRv
  have hErr₄ : frobNorm Err₄ ≤ δ * frobNorm ΔW := by
    calc frobNorm (R_E * (y₀_u.1 - 1) - (y₀_u.1 - 1) * R_E)
        ≤ frobNorm (R_E * (y₀_u.1 - 1)) + frobNorm ((y₀_u.1 - 1) * R_E) := frobNorm_sub_le _ _
      _ ≤ frobNorm R_E * frobNorm (y₀_u.1 - 1) + frobNorm (y₀_u.1 - 1) * frobNorm R_E :=
          add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
      _ = 2 * (frobNorm (y₀_u.1 - 1) * frobNorm R_E) := by ring
      _ ≤ 2 * ((1 / 20) * (6 * δ * frobNorm ΔW)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hy₀_sub1 hRE (frobNorm_nonneg _) (by positivity)) zero_le_two
      _ = (3 / 5) * (δ * frobNorm ΔW) := by ring
      _ ≤ δ * frobNorm ΔW := by linarith [mul_nonneg hδ_pos.le (frobNorm_nonneg ΔW)]
  have hErr₅ : frobNorm Err₅ ≤ 8 * δ * frobNorm ΔW := by
    dsimp only [Err₅]
    have h1 := frobNorm_sub_le (((E - 1) * y₀_u.1) * (v₁ - 1))
      (y₀_u.1 * ((v₂ - 1) * (E - 1)))
    rw [frobNorm_unitary_mul_left y₀_u ((v₂ - 1) * (E - 1))] at h1
    have ha : frobNorm (((E - 1) * y₀_u.1) * (v₁ - 1)) ≤ 4 * δ * frobNorm ΔW := by
      calc frobNorm (((E - 1) * y₀_u.1) * (v₁ - 1))
          ≤ frobNorm ((E - 1) * y₀_u.1) * frobNorm (v₁ - 1) := frobNorm_mul_le _ _
        _ = frobNorm (E - 1) * frobNorm (v₁ - 1) := by
            rw [frobNorm_unitary_mul_right (E - 1) y₀_u]
        _ ≤ (2 * frobNorm ΔW) * (2 * δ) :=
            mul_le_mul hE_sub1 hv₁ (frobNorm_nonneg _)
              (mul_nonneg zero_le_two (frobNorm_nonneg _))
        _ = 4 * δ * frobNorm ΔW := by ring
    have hb : frobNorm ((v₂ - 1) * (E - 1)) ≤ 4 * δ * frobNorm ΔW := by
      calc frobNorm ((v₂ - 1) * (E - 1))
          ≤ frobNorm (v₂ - 1) * frobNorm (E - 1) := frobNorm_mul_le _ _
        _ ≤ (2 * δ) * (2 * frobNorm ΔW) :=
            mul_le_mul hv₂ hE_sub1 (frobNorm_nonneg _) (by positivity)
        _ = 4 * δ * frobNorm ΔW := by ring
    linarith
  have hErr_tot : frobNorm Err ≤
      (1 / 8) * c₀ * frobNorm ΔW + (1 / 20) * frobNorm Δu₀ + 9 * δ * M := by
    dsimp only [Err]
    have s1 := frobNorm_add_le (Err₁ + Err₂ + Err₃ + Err₄) Err₅
    have s2 := frobNorm_add_le (Err₁ + Err₂ + Err₃) Err₄
    have s3 := frobNorm_add_le (Err₁ + Err₂) Err₃
    have s4 := frobNorm_add_le Err₁ Err₂
    have hδM : 4 * δ * frobNorm Δu₀ + 9 * δ * frobNorm ΔW ≤ 9 * δ * M := by
      nlinarith [hδ_pos, frobNorm_nonneg Δu₀, frobNorm_nonneg ΔW]
    linarith
  have htri_main : frobNorm (Δu₀ + (ΔW * Y₀ - Y₀ * ΔW)) ≤
      frobNorm (E * (y₀_u.1 * v₁) - (y₀_u.1 * v₂) * E) + frobNorm Err := by
    have h := frobNorm_sub_le (E * (y₀_u.1 * v₁) - (y₀_u.1 * v₂) * E) Err
    rwa [← hid0] at h
  have hc_u0 : (1 / 4) * c₀ * frobNorm Δu₀ ≤ (9 / 20) * frobNorm Δu₀ := by
    nlinarith [hc₀_le1, frobNorm_nonneg Δu₀]
  have hc_W : (1 / 4) * c₀ * frobNorm ΔW ≤ (3 / 8) * c₀ * frobNorm ΔW := by
    nlinarith [hc₀_pos, frobNorm_nonneg ΔW]
  linarith

/-- Auxiliary lower-Lipschitz estimate for `seamQuadOf` given opaque parameters `(𝔱, 𝔭, Y₀, c₀, δ)`. -/
private lemma seamQuad_diff_bound_of_params
    {𝔱 𝔭 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)}
    (h𝔱 : IsAbelianLieSub H hClosed 𝔱) (h𝔭 : 𝔭 ≤ lieTangent H hClosed)
    {Y₀ : Matrix (Fin d) (Fin d) ℂ} (hY₀ : Y₀ ∈ 𝔱)
    {c₀ δ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1)
    (hδ_pos : 0 < δ) (hδ_le_100 : δ ≤ 1 / 100)
    (h33δ_le : 33 * δ ≤ (1 / 8) * c₀)
    (hRY_norm : frobNorm (NormedSpace.exp Y₀ - 1 - Y₀) ≤ (1 / 16) * c₀)
    (hy₀_sub1_norm : frobNorm (NormedSpace.exp Y₀ - 1) ≤ 1 / 20)
    (horth_𝔱𝔭 : ∀ T ∈ 𝔱, ∀ W ∈ 𝔭, frobInner T W = 0)
    (had_mem_𝔭 : ∀ T ∈ 𝔱, ∀ W ∈ 𝔭, W * T - T * W ∈ 𝔭)
    (hadY₀_lb : ∀ W ∈ 𝔭, c₀ * frobNorm W ≤ frobNorm (W * Y₀ - Y₀ * W))
    (W₁ W₂ : 𝔭) (u₁ u₂ : Fin 4 → 𝔱)
    (hW₁ : frobNorm W₁.1 ≤ δ) (hW₂ : frobNorm W₂.1 ≤ δ)
    (hu₁ : ∀ μ : Fin 4, frobNorm (u₁ μ).1 ≤ δ)
    (hu₂ : ∀ μ : Fin 4, frobNorm (u₂ μ).1 ≤ δ) :
    ∃ μ : Fin 4,
      (c₀ / 32) * (frobNorm (W₁.1 - W₂.1) + ∑ ν : Fin 4, frobNorm ((u₁ ν).1 - (u₂ ν).1)) ≤
        frobNorm (((seamQuadOf H hClosed h𝔱 h𝔭 hY₀ W₁ u₁).1 μ).1.1 -
          ((seamQuadOf H hClosed h𝔱 h𝔭 hY₀ W₂ u₂).1 μ).1.1) := by
  set y₀_u : Matrix.unitaryGroup (Fin d) ℂ := expUnitary Y₀ (h𝔱.1 hY₀).1
  set ΔW : Matrix (Fin d) (Fin d) ℂ := W₁.1 - W₂.1
  set Δu : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ (u₁ μ).1 - (u₂ μ).1
  set M : ℝ := frobNorm ΔW + ∑ ν : Fin 4, frobNorm (Δu ν)
  have hM_nn : 0 ≤ M :=
    add_nonneg (frobNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)
  set D₁ : Fin 4 → Matrix (Fin d) (Fin d) ℂ :=
    fun μ ↦ ((seamQuadOf H hClosed h𝔱 h𝔭 hY₀ W₁ u₁).1 μ).1.1
  set D₂ : Fin 4 → Matrix (Fin d) (Fin d) ℂ :=
    fun μ ↦ ((seamQuadOf H hClosed h𝔱 h𝔭 hY₀ W₂ u₂).1 μ).1.1
  set g₁ : Matrix.unitaryGroup (Fin d) ℂ := expUnitary W₁.1 (h𝔭 W₁.2).1
  set g₂ : Matrix.unitaryGroup (Fin d) ℂ := expUnitary W₂.1 (h𝔭 W₂.2).1
  set E : Matrix (Fin d) (Fin d) ℂ := (g₂⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * g₁.1
  set Yb : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ if μ = 0 then Y₀ else 0
  set t₁ : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ NormedSpace.exp (Yb μ + (u₁ μ).1)
  set t₂ : Fin 4 → Matrix (Fin d) (Fin d) ℂ := fun μ ↦ NormedSpace.exp (Yb μ + (u₂ μ).1)
  have hD_isom : ∀ μ : Fin 4, frobNorm (D₁ μ - D₂ μ) = frobNorm (E * t₁ μ - t₂ μ * E) := by
    intro μ
    have hD₁_eq : D₁ μ = g₁.1 * t₁ μ * g₁.1ᴴ := rfl
    have hD₂_eq : D₂ μ = g₂.1 * t₂ μ * g₂.1ᴴ := rfl
    have hid : (g₂⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 * (D₁ μ - D₂ μ) * g₁.1 =
        E * t₁ μ - t₂ μ * E := by
      change g₂.1ᴴ * (D₁ μ - D₂ μ) * g₁.1 = (g₂.1ᴴ * g₁.1) * t₁ μ - t₂ μ * (g₂.1ᴴ * g₁.1)
      rw [hD₁_eq, hD₂_eq, Matrix.mul_sub, Matrix.sub_mul]
      have h1 : g₂.1ᴴ * (g₁.1 * t₁ μ * g₁.1ᴴ) * g₁.1 =
          (g₂.1ᴴ * g₁.1) * t₁ μ * (g₁.1ᴴ * g₁.1) := by
        simp only [Matrix.mul_assoc]
      have h2 : g₂.1ᴴ * (g₂.1 * t₂ μ * g₂.1ᴴ) * g₁.1 =
          (g₂.1ᴴ * g₂.1) * t₂ μ * (g₂.1ᴴ * g₁.1) := by
        simp only [Matrix.mul_assoc]
      rw [h1, h2, unitary_conjTranspose_mul_self g₁, unitary_conjTranspose_mul_self g₂,
        Matrix.mul_one, Matrix.one_mul]
    rw [← hid, frobNorm_unitary_mul_right, frobNorm_unitary_mul_left]
  obtain ⟨hRE_norm, hE_sub1⟩ :=
    unitary_conj_rel_bounds g₁ g₂ rfl rfl hδ_pos hδ_le_100 hW₁ hW₂
  have hM_single : ∀ μ : Fin 4, frobNorm ΔW + frobNorm (Δu μ) ≤ M := by
    intro μ
    dsimp only [M]
    exact add_le_add le_rfl
      (Finset.single_le_sum (f := fun ν ↦ frobNorm (Δu ν))
        (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_univ μ))
  have hbound_ne0 : ∀ μ : Fin 4, μ ≠ 0 →
      (1 / 4) * c₀ * frobNorm (Δu μ) - 8 * δ * M ≤ frobNorm (D₁ μ - D₂ μ) := by
    intro μ hμ
    rw [hD_isom μ]
    have ht₁_eq : t₁ μ = NormedSpace.exp (u₁ μ).1 := by simp [t₁, Yb, hμ]
    have ht₂_eq : t₂ μ = NormedSpace.exp (u₂ μ).1 := by simp [t₂, Yb, hμ]
    rw [ht₁_eq, ht₂_eq]
    exact seam_commutator_bound_away E ΔW
      (NormedSpace.exp (u₁ μ).1) (NormedSpace.exp (u₂ μ).1) (Δu μ)
      hc₀_le1 hδ_pos hE_sub1
      (exp_diff_rel_le_four_of_le_100 hδ_pos hδ_le_100 (hu₁ μ) (hu₂ μ))
      (exp_sub_one_le_two_of_le_100 hδ_pos hδ_le_100 (hu₁ μ))
      (exp_sub_one_le_two_of_le_100 hδ_pos hδ_le_100 (hu₂ μ))
      (hM_single μ)
  have hbound_0 :
      (1 / 4) * c₀ * (frobNorm ΔW + frobNorm (Δu 0)) - 9 * δ * M ≤ frobNorm (D₁ 0 - D₂ 0) := by
    rw [hD_isom 0]
    have ht₁_0 : t₁ 0 = y₀_u.1 * NormedSpace.exp (u₁ 0).1 := by
      dsimp only [t₁, Yb, y₀_u]
      simp only [↓reduceIte]
      exact Matrix.exp_add_of_commute Y₀ (u₁ 0).1 (h𝔱.2 Y₀ hY₀ (u₁ 0).1 (u₁ 0).2)
    have ht₂_0 : t₂ 0 = y₀_u.1 * NormedSpace.exp (u₂ 0).1 := by
      dsimp only [t₂, Yb, y₀_u]
      simp only [↓reduceIte]
      exact Matrix.exp_add_of_commute Y₀ (u₂ 0).1 (h𝔱.2 Y₀ hY₀ (u₂ 0).1 (u₂ 0).2)
    rw [ht₁_0, ht₂_0]
    have hΔW_mem : ΔW ∈ 𝔭 := 𝔭.sub_mem W₁.2 W₂.2
    have hΔu0_mem : Δu 0 ∈ 𝔱 := 𝔱.sub_mem (u₁ 0).2 (u₂ 0).2
    have had_mem : ΔW * Y₀ - Y₀ * ΔW ∈ 𝔭 := had_mem_𝔭 Y₀ hY₀ ΔW hΔW_mem
    exact seam_commutator_bound_zero y₀_u Y₀ E ΔW
      (NormedSpace.exp (u₁ 0).1) (NormedSpace.exp (u₂ 0).1) (Δu 0)
      hc₀_pos hc₀_le1 hδ_pos hRY_norm hy₀_sub1_norm
      (horth_𝔱𝔭 (Δu 0) hΔu0_mem _ had_mem)
      (hadY₀_lb ΔW hΔW_mem)
      hRE_norm hE_sub1
      (exp_diff_rel_le_four_of_le_100 hδ_pos hδ_le_100 (hu₁ 0) (hu₂ 0))
      (exp_sub_one_le_two_of_le_100 hδ_pos hδ_le_100 (hu₁ 0))
      (exp_sub_one_le_two_of_le_100 hδ_pos hδ_le_100 (hu₂ 0))
      (hM_single 0)
  have hsum4 : (1 / 8) * c₀ * M ≤ ∑ μ : Fin 4, frobNorm (D₁ μ - D₂ μ) := by
    have hb1 := hbound_ne0 1 (by decide)
    have hb2 := hbound_ne0 2 (by decide)
    have hb3 := hbound_ne0 3 (by decide)
    have hcM : (1 / 4) * c₀ * M =
        (1 / 4) * c₀ * (frobNorm ΔW + frobNorm (Δu 0)) +
        (1 / 4) * c₀ * frobNorm (Δu 1) +
        (1 / 4) * c₀ * frobNorm (Δu 2) +
        (1 / 4) * c₀ * frobNorm (Δu 3) := by
      dsimp only [M]
      rw [Fin.sum_univ_four]
      ring
    rw [Fin.sum_univ_four]
    have h33M : 33 * δ * M ≤ (1 / 8) * c₀ * M :=
      mul_le_mul_of_nonneg_right h33δ_le hM_nn
    linarith
  by_contra hall_lt
  push Not at hall_lt
  have h0_lt := hall_lt 0
  have h1_lt := hall_lt 1
  have h2_lt := hall_lt 2
  have h3_lt := hall_lt 3
  rw [Fin.sum_univ_four] at hsum4
  linarith

/-- Quantitative lower-Lipschitz bound for `seamQuadOf` on the `δ`-cube of `𝔭 × 𝔱⁴`. -/
theorem seamQuad_lower_lipschitz
    (hm_pos : 1 ≤ Module.finrank ℝ (lieTangent H hClosed)) :
    ∃ (𝔱 𝔭 : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ))
      (h𝔱 : IsAbelianLieSub H hClosed 𝔱) (h𝔭 : 𝔭 ≤ lieTangent H hClosed)
      (Y₀ : Matrix (Fin d) (Fin d) ℂ) (hY₀ : Y₀ ∈ 𝔱)
      (c₀ δ : ℝ),
      1 ≤ Module.finrank ℝ 𝔱 ∧
      Module.finrank ℝ 𝔱 + Module.finrank ℝ 𝔭 = Module.finrank ℝ (lieTangent H hClosed) ∧
      0 < c₀ ∧ 0 < δ ∧
      ∀ (W₁ W₂ : 𝔭) (u₁ u₂ : Fin 4 → 𝔱),
        frobNorm W₁.1 ≤ δ → frobNorm W₂.1 ≤ δ →
        (∀ μ : Fin 4, frobNorm (u₁ μ).1 ≤ δ) →
        (∀ μ : Fin 4, frobNorm (u₂ μ).1 ≤ δ) →
        ∃ μ : Fin 4,
          (c₀ / 32) * (frobNorm (W₁.1 - W₂.1) + ∑ ν : Fin 4, frobNorm ((u₁ ν).1 - (u₂ ν).1)) ≤
            frobNorm (((seamQuadOf H hClosed h𝔱 h𝔭 hY₀ W₁ u₁).1 μ).1.1 -
              ((seamQuadOf H hClosed h𝔱 h𝔭 hY₀ W₂ u₂).1 μ).1.1) := by
  obtain ⟨𝔱, Y_star, h𝔱, hr1, hY_star, hcent_eq⟩ := exists_cartan_regular H hClosed hm_pos
  set 𝔤 := lieTangent H hClosed
  set 𝔭 := orthCompIn 𝔤 𝔱
  have h𝔭 : 𝔭 ≤ 𝔤 := orthCompIn_le 𝔤 𝔱
  have hdim_sum : Module.finrank ℝ 𝔱 + Module.finrank ℝ 𝔭 = Module.finrank ℝ 𝔤 :=
    finrank_add_orthCompIn h𝔱.1
  have had_mem_𝔭 : ∀ T ∈ 𝔱, ∀ W ∈ 𝔭, W * T - T * W ∈ 𝔭 := by
    intro T hT W hW
    refine ⟨lieTangent_commutator_mem hW.1 (h𝔱.1 hT), fun T' hT' ↦ ?_⟩
    have hsub : W * T - T * W = 0 - (T * W - W * T) := by abel
    rw [hsub, frobInner_sub_right, frobInner_zero_right, frobInner_symm T' (T * W - W * T)]
    have hskew := frobInner_commutator_skew (h𝔱.1 hT).1 W T'
    have hTT0 : T * T' - T' * T = 0 := sub_eq_zero.mpr (h𝔱.2 T hT T' hT')
    rw [hTT0, frobInner_zero_right, add_zero] at hskew
    linarith
  obtain ⟨c_star, hc_star_pos, hc_star_lb⟩ := exists_pos_lower_bound_homog 𝔭
    (f := fun W ↦ Y_star * W - W * Y_star)
    ((continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const))
    (fun t W ↦ by
      have hlin : Y_star * (t • W) - (t • W) * Y_star = t • (Y_star * W - W * Y_star) := by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
      rw [hlin, frobNorm_smul])
    (fun W hW h0 ↦ by
      have hW_cent : W ∈ centLie H hClosed Y_star := ⟨hW.1, sub_eq_zero.mp h0⟩
      rw [hcent_eq] at hW_cent
      have horth := hW.2 W hW_cent
      rw [frobInner_self_eq_frobNorm_sq] at horth
      exact frobNorm_eq_zero.mp (sq_eq_zero_iff.mp horth))
  set s₀ : ℝ :=
    min ((1 / 40) / (frobNorm Y_star + 1)) (c_star / (32 * (frobNorm Y_star + 1) ^ 2))
  have hden1 : 0 < frobNorm Y_star + 1 := by linarith [frobNorm_nonneg Y_star]
  have hs₀_pos : 0 < s₀ := by
    dsimp [s₀]
    exact lt_min (div_pos (by norm_num) hden1) (div_pos hc_star_pos (by positivity))
  set Y₀ : Matrix (Fin d) (Fin d) ℂ := s₀ • Y_star
  have hY₀ : Y₀ ∈ 𝔱 := 𝔱.smul_mem s₀ hY_star
  set c₀ : ℝ := min 1 (s₀ * c_star)
  have hc₀_pos : 0 < c₀ := lt_min one_pos (mul_pos hs₀_pos hc_star_pos)
  have hc₀_le1 : c₀ ≤ 1 := min_le_left 1 _
  have hc₀_le_sc : c₀ ≤ s₀ * c_star := min_le_right 1 _
  set δ : ℝ := min (1 / 100) (c₀ / 264)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc₀_pos (by norm_num))
  have hδ_le_100 : δ ≤ 1 / 100 := min_le_left _ _
  have h33δ_le : 33 * δ ≤ (1 / 8) * c₀ := by
    have hle : δ ≤ c₀ / 264 := min_le_right _ _
    linarith
  have hY₀_norm_le : frobNorm Y₀ ≤ 1 / 40 := by
    dsimp [Y₀]
    rw [frobNorm_smul, abs_of_nonneg hs₀_pos.le]
    have hs_le : s₀ ≤ (1 / 40) / (frobNorm Y_star + 1) := min_le_left _ _
    have hfrac : frobNorm Y_star / (frobNorm Y_star + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hden1.le
    calc s₀ * frobNorm Y_star
        ≤ ((1 / 40) / (frobNorm Y_star + 1)) * frobNorm Y_star :=
          mul_le_mul_of_nonneg_right hs_le (frobNorm_nonneg _)
      _ = (1 / 40) * (frobNorm Y_star / (frobNorm Y_star + 1)) := by ring
      _ ≤ 1 / 40 := by linarith
  have hY₀_sq_le : frobNorm Y₀ ^ 2 ≤ (1 / 32) * c₀ := by
    by_cases h1 : 1 ≤ s₀ * c_star
    · have hc0_eq : c₀ = 1 := min_eq_left h1
      rw [hc0_eq]
      have hsq : frobNorm Y₀ ^ 2 ≤ (1 / 40 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hY₀_norm_le 2
      linarith
    · have hc0_eq : c₀ = s₀ * c_star := min_eq_right (le_of_not_ge h1)
      rw [hc0_eq]
      dsimp [Y₀]
      rw [frobNorm_smul, abs_of_nonneg hs₀_pos.le, mul_pow]
      have hs_le : s₀ ≤ c_star / (32 * (frobNorm Y_star + 1) ^ 2) := min_le_right _ _
      have hsq_le : frobNorm Y_star ^ 2 ≤ (frobNorm Y_star + 1) ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) (by linarith) 2
      have hsub : s₀ * frobNorm Y_star ^ 2 ≤ c_star / 32 := by
        calc s₀ * frobNorm Y_star ^ 2
            ≤ (c_star / (32 * (frobNorm Y_star + 1) ^ 2)) * (frobNorm Y_star + 1) ^ 2 :=
              mul_le_mul hs_le hsq_le (sq_nonneg _)
                (div_nonneg hc_star_pos.le (by positivity))
          _ = c_star / 32 := by field_simp [hden1.ne']
      calc s₀ ^ 2 * frobNorm Y_star ^ 2
          = s₀ * (s₀ * frobNorm Y_star ^ 2) := by ring
        _ ≤ s₀ * (c_star / 32) := mul_le_mul_of_nonneg_left hsub hs₀_pos.le
        _ = (1 / 32) * (s₀ * c_star) := by ring
  have hexpY₀_le2 : Real.exp (frobNorm Y₀) ≤ 2 :=
    exp_le_two_of_le_half (by linarith)
  have hRY_norm : frobNorm (NormedSpace.exp Y₀ - 1 - Y₀) ≤ (1 / 16) * c₀ := by
    calc frobNorm (NormedSpace.exp Y₀ - 1 - Y₀)
        ≤ frobNorm Y₀ ^ 2 * Real.exp (frobNorm Y₀) := exp_sub_one_sub_self_bound Y₀
      _ ≤ ((1 / 32) * c₀) * 2 :=
          mul_le_mul hY₀_sq_le hexpY₀_le2 (Real.exp_pos _).le (by positivity)
      _ = (1 / 16) * c₀ := by ring
  have hy₀_sub1_norm : frobNorm (NormedSpace.exp Y₀ - 1) ≤ 1 / 20 := by
    have hprod : frobNorm Y₀ * Real.exp (frobNorm Y₀) ≤ (1 / 40) * 2 :=
      mul_le_mul hY₀_norm_le hexpY₀_le2 (Real.exp_pos _).le (by positivity)
    calc frobNorm (NormedSpace.exp Y₀ - 1)
        ≤ frobNorm Y₀ * (1 + frobNorm Y₀ * Real.exp (frobNorm Y₀)) := exp_sub_one_bound Y₀
      _ ≤ (1 / 40) * (1 + (1 / 40) * 2) :=
          mul_le_mul hY₀_norm_le (by linarith)
            (by linarith [mul_nonneg (frobNorm_nonneg Y₀) (Real.exp_pos (frobNorm Y₀)).le])
            (by positivity)
      _ ≤ 1 / 20 := by norm_num
  have hadY₀_lb : ∀ W ∈ 𝔭, c₀ * frobNorm W ≤ frobNorm (W * Y₀ - Y₀ * W) := by
    intro W hW
    have hneg : W * Y₀ - Y₀ * W = -(s₀ • (Y_star * W - W * Y_star)) := by
      dsimp [Y₀]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← smul_neg, neg_sub]
    rw [hneg, frobNorm_neg, frobNorm_smul, abs_of_nonneg hs₀_pos.le]
    calc c₀ * frobNorm W
        ≤ (s₀ * c_star) * frobNorm W :=
          mul_le_mul_of_nonneg_right hc₀_le_sc (frobNorm_nonneg W)
      _ = s₀ * (c_star * frobNorm W) := by ring
      _ ≤ s₀ * frobNorm (Y_star * W - W * Y_star) :=
          mul_le_mul_of_nonneg_left (hc_star_lb W hW) hs₀_pos.le
  exact ⟨𝔱, 𝔭, h𝔱, h𝔭, Y₀, hY₀, c₀, δ, hr1, hdim_sum, hc₀_pos, hδ_pos,
    fun W₁ W₂ u₁ u₂ hW₁ hW₂ hu₁ hu₂ ↦
      seamQuad_diff_bound_of_params H hClosed h𝔱 h𝔭 hY₀ hc₀_pos hc₀_le1 hδ_pos hδ_le_100
        h33δ_le hRY_norm hy₀_sub1_norm (fun T hT W hW ↦ hW.2 T hT)
        had_mem_𝔭 hadY₀_lb W₁ W₂ u₁ u₂ hW₁ hW₂ hu₁ hu₂⟩

end SeamModuli

/-! ### 6.4 Polymorphic Spanning-Tree Smearing, Tent Grid Packing, & Subgroup Hot Witness -/

section SubgroupHotWitness

/-- Canonical inclusion representation of any `H : Subgroup (U(d))`. -/
def subUnitaryRep {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) :
    ContUnitaryRep H d where
  ρ h := h.1.1
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary h := (Unitary.mem_iff.mp h.1.2).2
  ρ_cont i j := (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j

lemma charPlaq_subUnitaryRep_eq {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (g : H) :
    charPlaq H (subUnitaryRep H) g = (d : ℝ) - unitaryDefect g.1 := by
  unfold charPlaq ContUnitaryRep.char subUnitaryRep unitaryDefect
  dsimp
  ring

section PolymorphicTree

variable {H₀ : Type*} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CompactSpace H₀] [T2Space H₀] [SecondCountableTopology H₀]
  [MeasurableSpace H₀] [BorelSpace H₀]
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma gauge_measurePreserving_H (g : Site4D N → H₀) :
    MeasurePreserving (gaugeTransform4D g) (linkHaar4D H₀ N) (linkHaar4D H₀ N) := by
  unfold linkHaar4D
  have h : ∀ e : Link4D N, MeasurePreserving
      (fun u : H₀ ↦ g e.1 * u * (g (shiftSite4D e.1 e.2))⁻¹)
      (probHaar H₀) (probHaar H₀) := fun e ↦
    (measurePreserving_mul_right (probHaar H₀) (g (shiftSite4D e.1 e.2))⁻¹).comp
      (measurePreserving_mul_left (probHaar H₀) (g e.1))
  exact MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar H₀)
    (fun _ : Link4D N ↦ probHaar H₀) h

lemma gauge_single_other_H [DecidableEq (Site4D N)] (y : Site4D N) (h : H₀)
    (U : Link4D N → H₀) (e : Link4D N)
    (h1 : e.1 ≠ y) (h2 : shiftSite4D e.1 e.2 ≠ y) :
    gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U e = U e := by
  simp [gaugeTransform4D, Function.update_of_ne h1, Function.update_of_ne h2]

lemma gauge_single_into_H [DecidableEq (Site4D N)] (y : Site4D N) (h : H₀)
    (U : Link4D N → H₀) (e : Link4D N)
    (h1 : e.1 ≠ y) (h2 : shiftSite4D e.1 e.2 = y) :
    gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U e = U e * h⁻¹ := by
  simp [gaugeTransform4D, Function.update_of_ne h1, h2]

lemma one_site_smear_H [DecidableEq (Site4D N)] (y : Site4D N) (l : Link4D N)
    (hsrc : l.1 ≠ y) (htgt : shiftSite4D l.1 l.2 = y)
    (Φ : (Link4D N → H₀) → ℝ) (hΦ : Continuous Φ)
    (hinv : ∀ (h : H₀) (U : Link4D N → H₀),
      Φ (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U) = Φ U)
    (κ : H₀ → ℝ) (hκ : Continuous κ)
    (hκ1 : ∫ g : H₀, κ g ∂(probHaar H₀) = 1) :
    ∫ U, Φ U * κ (U l) ∂(linkHaar4D H₀ N) = ∫ U, Φ U ∂(linkHaar4D H₀ N) := by
  have key : ∀ h : H₀, ∫ U, Φ U * κ (U l) ∂(linkHaar4D H₀ N) =
      ∫ U, Φ U * κ (U l * h⁻¹) ∂(linkHaar4D H₀ N) := by
    intro h
    have mp := gauge_measurePreserving_H (N := N) (Function.update (1 : Site4D N → H₀) y h)
    have hc : Continuous fun U : Link4D N → H₀ ↦ Φ U * κ (U l) :=
      hΦ.mul (hκ.comp (continuous_apply l))
    calc ∫ U, Φ U * κ (U l) ∂(linkHaar4D H₀ N)
        = ∫ U, Φ U * κ (U l) ∂(Measure.map
            (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h))
            (linkHaar4D H₀ N)) := by rw [mp.map_eq]
      _ = ∫ U, Φ (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U) *
            κ (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U l)
            ∂(linkHaar4D H₀ N) :=
          MeasureTheory.integral_map mp.measurable.aemeasurable hc.aestronglyMeasurable
      _ = ∫ U, Φ U * κ (U l * h⁻¹) ∂(linkHaar4D H₀ N) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          change Φ (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U) *
            κ (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U l) =
            Φ U * κ (U l * h⁻¹)
          rw [hinv, gauge_single_into_H y h U l hsrc htgt]
  have hinner : ∀ a : H₀, ∫ h : H₀, κ (a * h⁻¹) ∂(probHaar H₀) = 1 := by
    intro a
    have e1 : ∫ h : H₀, κ (a * h⁻¹) ∂(probHaar H₀) =
        ∫ h : H₀, κ (a * h) ∂(probHaar H₀) :=
      MeasureTheory.integral_inv_eq_self (fun h : H₀ ↦ κ (a * h)) (probHaar H₀)
    rw [e1, MeasureTheory.integral_mul_left_eq_self (fun h : H₀ ↦ κ h) a, hκ1]
  have hjoint : Continuous (Function.uncurry fun (h : H₀) (U : Link4D N → H₀) ↦
      Φ U * κ (U l * h⁻¹)) := by
    refine (hΦ.comp continuous_snd).mul (hκ.comp ?_)
    exact ((continuous_apply l).comp continuous_snd).mul continuous_fst.inv
  have hint : Integrable (Function.uncurry fun (h : H₀) (U : Link4D N → H₀) ↦
      Φ U * κ (U l * h⁻¹)) ((probHaar H₀).prod (linkHaar4D H₀ N)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ U, Φ U * κ (U l) ∂(linkHaar4D H₀ N)
      = ∫ h : H₀, (∫ U, Φ U * κ (U l) ∂(linkHaar4D H₀ N)) ∂(probHaar H₀) := by
        rw [MeasureTheory.integral_const]
        simp
    _ = ∫ h : H₀, (∫ U, Φ U * κ (U l * h⁻¹) ∂(linkHaar4D H₀ N)) ∂(probHaar H₀) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall key)
    _ = ∫ U, (∫ h : H₀, Φ U * κ (U l * h⁻¹) ∂(probHaar H₀)) ∂(linkHaar4D H₀ N) :=
        MeasureTheory.integral_integral_swap hint
    _ = ∫ U, Φ U ∂(linkHaar4D H₀ N) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        change ∫ h : H₀, Φ U * κ (U l * h⁻¹) ∂(probHaar H₀) = Φ U
        rw [MeasureTheory.integral_const_mul, hinner, mul_one]

lemma smear_H (lk : Site4D N → Link4D N) (rk : Site4D N → ℕ)
    (F : (Link4D N → H₀) → ℝ) (hF : Continuous F)
    (hFinv : ∀ (g : Site4D N → H₀) (U : Link4D N → H₀), F (gaugeTransform4D g U) = F U)
    (κ : H₀ → ℝ) (hκ : Continuous κ)
    (hκ1 : ∫ g : H₀, κ g ∂(probHaar H₀) = 1) :
    ∀ (n : ℕ) (A : Finset (Site4D N)), A.card = n →
      (∀ y ∈ A, shiftSite4D (lk y).1 (lk y).2 = y ∧ rk (lk y).1 < rk y) →
      ∫ U, F U * ∏ y ∈ A, κ (U (lk y)) ∂(linkHaar4D H₀ N) =
        ∫ U, F U ∂(linkHaar4D H₀ N) := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    rw [Finset.card_eq_zero.mp hA]
    simp
  | succ n ih =>
    classical
    intro A hA hprop
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hyA, hymax⟩ := Finset.exists_max_image A rk hne
    obtain ⟨hytgt, hyrk⟩ := hprop y hyA
    have hysrc : (lk y).1 ≠ y := fun h ↦ lt_irrefl _ (h ▸ hyrk)
    have hsplit : ∀ U : Link4D N → H₀,
        F U * ∏ z ∈ A, κ (U (lk z)) =
          (F U * ∏ z ∈ A.erase y, κ (U (lk z))) * κ (U (lk y)) := fun U ↦ by
      rw [← Finset.mul_prod_erase A (fun z ↦ κ (U (lk z))) hyA]
      ring
    have hΦc : Continuous fun U : Link4D N → H₀ ↦ F U * ∏ z ∈ A.erase y, κ (U (lk z)) :=
      hF.mul (continuous_finsetProd _ fun z _ ↦ hκ.comp (continuous_apply (lk z)))
    have hΦinv : ∀ (h : H₀) (U : Link4D N → H₀),
        F (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U) *
          ∏ z ∈ A.erase y,
            κ (gaugeTransform4D (Function.update (1 : Site4D N → H₀) y h) U (lk z)) =
        F U * ∏ z ∈ A.erase y, κ (U (lk z)) := by
      intro h U
      rw [hFinv]
      congr 1
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hzA : z ∈ A := Finset.mem_of_mem_erase hz
      have hzy : z ≠ y := Finset.ne_of_mem_erase hz
      obtain ⟨hztgt, hzrk⟩ := hprop z hzA
      have h1 : (lk z).1 ≠ y := by
        intro hh
        have := hymax z hzA
        rw [hh] at hzrk
        omega
      have h2 : shiftSite4D (lk z).1 (lk z).2 ≠ y := by rw [hztgt]; exact hzy
      rw [gauge_single_other_H y h U (lk z) h1 h2]
    have hstep := one_site_smear_H y (lk y) hysrc hytgt
      (fun U ↦ F U * ∏ z ∈ A.erase y, κ (U (lk z))) hΦc hΦinv κ hκ hκ1
    have hcard : (A.erase y).card = n := by rw [Finset.card_erase_of_mem hyA, hA]; rfl
    calc ∫ U, F U * ∏ z ∈ A, κ (U (lk z)) ∂(linkHaar4D H₀ N)
        = ∫ U, (F U * ∏ z ∈ A.erase y, κ (U (lk z))) * κ (U (lk y)) ∂(linkHaar4D H₀ N) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsplit)
      _ = ∫ U, F U * ∏ z ∈ A.erase y, κ (U (lk z)) ∂(linkHaar4D H₀ N) := hstep
      _ = ∫ U, F U ∂(linkHaar4D H₀ N) :=
          ih (A.erase y) hcard (fun z hz ↦ hprop z (Finset.mem_of_mem_erase hz))

end PolymorphicTree

section LatticeTreeGeometry

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma zmod_pred_val_H {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) : (a - 1).val + 1 = a.val := by
  rcases Aperanton.Ekpyrosis.zmod_add_one_val_cases (a - 1) with ⟨_, h⟩ | ⟨_, h⟩
  · rw [sub_add_cancel] at h
    exact h.symm
  · rw [sub_add_cancel] at h
    exact absurd ((ZMod.val_eq_zero a).mp h) ha

def rk_H (y : Site4D N) : ℕ := ∑ μ : Fin 4, (y μ).val

def dirOf_H (y : Site4D N) : Fin 4 :=
  if h : ∃ μ, y μ ≠ 0 then Classical.choose h else 0

lemma dirOf_H_spec {y : Site4D N} (hy : y ≠ 0) : y (dirOf_H y) ≠ 0 := by
  by_cases h : ∃ μ, y μ ≠ 0
  · rw [dirOf_H, dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec h
  · exfalso
    apply hy
    ext μ
    by_contra hμ
    exact h ⟨μ, hμ⟩

def lk_H (y : Site4D N) : Link4D N :=
  (Function.update y (dirOf_H y) (y (dirOf_H y) - 1), dirOf_H y)

lemma lk_H_fst_dir (y : Site4D N) : (lk_H y).1 (dirOf_H y) = y (dirOf_H y) - 1 := by
  unfold lk_H; simp

lemma lk_H_fst_other (y : Site4D N) {ν : Fin 4} (h : ν ≠ dirOf_H y) : (lk_H y).1 ν = y ν := by
  unfold lk_H; simp [Function.update_of_ne h]

lemma lk_H_target (y : Site4D N) : shiftSite4D (lk_H y).1 (lk_H y).2 = y := by
  unfold lk_H shiftSite4D; simp

lemma rk_lk_H_lt {y : Site4D N} (hy : y ≠ 0) : rk_H (lk_H y).1 < rk_H y := by
  have hpred := zmod_pred_val_H (dirOf_H_spec hy)
  unfold rk_H
  apply Finset.sum_lt_sum
  · intro ν _
    by_cases h : ν = dirOf_H y
    · subst h; rw [lk_H_fst_dir]; omega
    · rw [lk_H_fst_other y h]
  · refine ⟨dirOf_H y, Finset.mem_univ _, ?_⟩
    rw [lk_H_fst_dir]; omega

def wraps_H (e : Link4D N) : Prop := (e.1 e.2).val + 1 = N e.2

lemma not_wraps_lk_H {y : Site4D N} (hy : y ≠ 0) : ¬ wraps_H (lk_H y) := by
  have hpred := zmod_pred_val_H (dirOf_H_spec hy)
  have hlt : (y (dirOf_H y)).val < N (dirOf_H y) := ZMod.val_lt _
  have hfst := lk_H_fst_dir y
  intro hw
  have hw' : ((lk_H y).1 (dirOf_H y)).val + 1 = N (dirOf_H y) := hw
  rw [hfst] at hw'
  omega

def wsite_H : Site4D N := fun ν ↦ ((N ν - 1 : ℕ) : ZMod (N ν))

lemma wraps_wsite_H (μ : Fin 4) : wraps_H ((wsite_H : Site4D N), μ) := by
  have hpos : 0 < N μ := Nat.pos_of_ne_zero (NeZero.ne (N μ))
  have hval : ((wsite_H : Site4D N) μ).val = N μ - 1 := by
    unfold wsite_H
    exact ZMod.val_natCast_of_lt (by omega)
  change ((wsite_H : Site4D N) μ).val + 1 = N μ
  omega

def treeSites_H [DecidableEq (Site4D N)] : Finset (Site4D N) := Finset.univ.erase 0

lemma ne_zero_of_mem_treeSites_H [DecidableEq (Site4D N)] {y : Site4D N}
    (hy : y ∈ (treeSites_H : Finset (Site4D N))) : y ≠ 0 :=
  Finset.ne_of_mem_erase hy

lemma card_treeSites_H [DecidableEq (Site4D N)] :
    (treeSites_H : Finset (Site4D N)).card = Fintype.card (Site4D N) - 1 := by
  unfold treeSites_H
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

lemma lk_H_injOn [DecidableEq (Site4D N)] :
    ∀ y ∈ (treeSites_H : Finset (Site4D N)), ∀ z ∈ (treeSites_H : Finset (Site4D N)),
      lk_H y = lk_H z → y = z := by
  intro y _ z _ h
  rw [← lk_H_target y, ← lk_H_target z, h]

def pl_H (p : Plaquette4D N) : Fin 4 → Link4D N :=
  ![(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2),
    (shiftSite4D p.1 p.2.1.2, p.2.1.1), (p.1, p.2.1.2)]

end LatticeTreeGeometry

section TentBoltzmannBounds

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma cutConn_wraps_H (Ω : Aperanton.Ekpyrosis.CommQuad4D H) {e : Link4D N} (h : wraps_H e) :
    Aperanton.Ekpyrosis.cutConn Ω e = Ω.1 e.2 := by
  have h' : (e.1 e.2).val + 1 = N e.2 := h
  unfold Aperanton.Ekpyrosis.cutConn
  simp only [h', ↓reduceIte]

lemma cutConn_not_wraps_H (Ω : Aperanton.Ekpyrosis.CommQuad4D H) {e : Link4D N}
    (h : ¬ wraps_H e) : Aperanton.Ekpyrosis.cutConn Ω e = 1 := by
  have h' : ¬ (e.1 e.2).val + 1 = N e.2 := h
  unfold Aperanton.Ekpyrosis.cutConn
  simp only [h', ↓reduceIte]

lemma cutConn_flat_H (Ω : Aperanton.Ekpyrosis.CommQuad4D H) (p : Plaquette4D N) :
    plaquetteHolonomy4D (Aperanton.Ekpyrosis.cutConn (N := N) Ω) p = 1 :=
  (Aperanton.Ekpyrosis.mem_flatConfig4D_iff_plaquetteHolonomy_one
    (Aperanton.Ekpyrosis.cutConn (N := N) Ω)).mp
    (fun x μ ν ↦ Aperanton.Ekpyrosis.cutConn_is_flat Ω x μ ν) p

lemma unitaryDefect_hol_le_H (Ω : Aperanton.Ekpyrosis.CommQuad4D H)
    (U : Link4D N → H) (p : Plaquette4D N) :
    unitaryDefect (plaquetteHolonomy4D U p).1 ≤
      4 * ∑ i : Fin 4,
        unitaryDefect (U (pl_H p i) * (Aperanton.Ekpyrosis.cutConn Ω (pl_H p i))⁻¹).1 := by
  set cc := Aperanton.Ekpyrosis.cutConn (N := N) Ω
  have hflatH : cc (p.1, p.2.1.1) * cc (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
      (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ * (cc (p.1, p.2.1.2))⁻¹ = 1 :=
    cutConn_flat_H H Ω p
  have hflatU : (cc (p.1, p.2.1.1)).1 * (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 *
      ((cc (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1)⁻¹ * ((cc (p.1, p.2.1.2)).1)⁻¹ = 1 :=
    congrArg Subtype.val hflatH
  have h := unitaryDefect_plaquette_le
    (U (p.1, p.2.1.1) * (cc (p.1, p.2.1.1))⁻¹).1
    (U (shiftSite4D p.1 p.2.1.1, p.2.1.2) * (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2))⁻¹).1
    (U (shiftSite4D p.1 p.2.1.2, p.2.1.1) * (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹).1
    (U (p.1, p.2.1.2) * (cc (p.1, p.2.1.2))⁻¹).1
    (cc (p.1, p.2.1.1)).1 (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1
    (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 (cc (p.1, p.2.1.2)).1 hflatU
  have heq_hol : ((U (p.1, p.2.1.1) * (cc (p.1, p.2.1.1))⁻¹).1 * (cc (p.1, p.2.1.1)).1) *
      ((U (shiftSite4D p.1 p.2.1.1, p.2.1.2) * (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2))⁻¹).1 *
        (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1) *
      ((U (shiftSite4D p.1 p.2.1.2, p.2.1.1) * (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹).1 *
        (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1)⁻¹ *
      ((U (p.1, p.2.1.2) * (cc (p.1, p.2.1.2))⁻¹).1 * (cc (p.1, p.2.1.2)).1)⁻¹ =
      (plaquetteHolonomy4D U p).1 := by
    change ((U (p.1, p.2.1.1)).1 * (cc (p.1, p.2.1.1)).1⁻¹ * (cc (p.1, p.2.1.1)).1) *
        ((U (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 *
          (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1⁻¹ *
          (cc (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1) *
        ((U (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1 *
          (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1⁻¹ *
          (cc (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1)⁻¹ *
        ((U (p.1, p.2.1.2)).1 * (cc (p.1, p.2.1.2)).1⁻¹ * (cc (p.1, p.2.1.2)).1)⁻¹ =
      (U (p.1, p.2.1.1)).1 * (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1 *
        (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1⁻¹ * (U (p.1, p.2.1.2)).1⁻¹
    simp only [inv_mul_cancel_right]
  rw [heq_hol] at h
  rw [Fin.sum_univ_four]
  exact h

def Rsum_H (Ω : Aperanton.Ekpyrosis.CommQuad4D H) (U : Link4D N → H) : ℝ :=
  ∑ p : Plaquette4D N, ∑ i : Fin 4,
    unitaryDefect (U (pl_H p i) * (Aperanton.Ekpyrosis.cutConn Ω (pl_H p i))⁻¹).1

lemma action_eq_H (β : ℝ) (U : Link4D N → H) :
    wilsonAction4D (charPlaq H (subUnitaryRep H)) β U =
      β * ((d : ℝ) * (Fintype.card (Plaquette4D N) : ℝ) -
        ∑ p : Plaquette4D N, unitaryDefect (plaquetteHolonomy4D U p).1) := by
  unfold wilsonAction4D
  congr 1
  rw [Finset.sum_congr rfl (fun p _ ↦ charPlaq_subUnitaryRep_eq H (plaquetteHolonomy4D U p)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma boltzmann_lower_H {β : ℝ} (hβ : 0 ≤ β) (Ω : Aperanton.Ekpyrosis.CommQuad4D H)
    (U : Link4D N → H) :
    Real.exp ((d : ℝ) * β * (Fintype.card (Plaquette4D N) : ℝ)) *
      (1 - 4 * β * Rsum_H H Ω U) ≤
      wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β U := by
  unfold wilsonBoltzmann4D
  rw [action_eq_H H]
  have hR : ∑ p : Plaquette4D N, unitaryDefect (plaquetteHolonomy4D U p).1 ≤
      4 * Rsum_H H Ω U := by
    unfold Rsum_H
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ unitaryDefect_hol_le_H H Ω U p
  set R := ∑ p : Plaquette4D N, unitaryDefect (plaquetteHolonomy4D U p).1
  set P : ℝ := (Fintype.card (Plaquette4D N) : ℝ)
  have hexp : Real.exp (β * ((d : ℝ) * P - R)) =
      Real.exp ((d : ℝ) * β * P) * Real.exp (-(β * R)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have h1 : 1 - β * R ≤ Real.exp (-(β * R)) := by
    linarith [Real.add_one_le_exp (-(β * R))]
  have h2 : 1 - 4 * β * Rsum_H H Ω U ≤ 1 - β * R := by
    have := mul_le_mul_of_nonneg_left hR hβ
    linarith
  exact mul_le_mul_of_nonneg_left (h2.trans h1) (Real.exp_pos _).le

def Gw_tent (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) (U : Link4D N → H) : ℝ :=
  ∏ l : Link4D N, tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω l) (U l)

lemma Gw_tent_nonneg (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) (U : Link4D N → H) :
    0 ≤ Gw_tent H γ Ω U :=
  Finset.prod_nonneg fun l _ ↦ tentKw_nonneg H γ _ _

lemma continuous_Gw_tent (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) :
    Continuous (Gw_tent (N := N) H γ Ω) := by
  unfold Gw_tent
  exact continuous_finsetProd _ fun l _ ↦
    (continuous_tentKw H γ _).comp (continuous_apply l)

lemma continuous_Rsum_H (Ω : Aperanton.Ekpyrosis.CommQuad4D H) :
    Continuous (Rsum_H (N := N) H Ω) := by
  unfold Rsum_H
  refine continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun i _ ↦ ?_
  exact (continuous_unitaryDefect_H H).comp ((continuous_apply (pl_H p i)).mul continuous_const)

lemma integral_Gw_tent (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) :
    ∫ U, Gw_tent H γ Ω U ∂(linkHaar4D H N) = Jtent H γ ^ Fintype.card (Link4D N) := by
  unfold Gw_tent linkHaar4D
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (l : Link4D N) (g : H) ↦ tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω l) g)]
  simp only [int_tentKw]
  rw [Finset.prod_const, Finset.card_univ]

lemma integral_defect_Gw_tent (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) (l₀ : Link4D N) :
    ∫ U, unitaryDefect (U l₀ * (Aperanton.Ekpyrosis.cutConn Ω l₀)⁻¹).1 * Gw_tent H γ Ω U
        ∂(linkHaar4D H N) =
      Mtent H γ * Jtent H γ ^ (Fintype.card (Link4D N) - 1) := by
  classical
  set cc := Aperanton.Ekpyrosis.cutConn (N := N) Ω
  have hpt : ∀ U : Link4D N → H,
      unitaryDefect (U l₀ * (cc l₀)⁻¹).1 * Gw_tent H γ Ω U =
      ∏ l : Link4D N,
        Function.update (fun l ↦ tentKw H γ (cc l)) l₀ (tentMw H γ (cc l₀)) l (U l) := by
    intro U
    unfold Gw_tent
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ tentKw H γ (cc l) (U l)) (Finset.mem_univ l₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun l ↦ Function.update (fun l ↦ tentKw H γ (cc l)) l₀ (tentMw H γ (cc l₀)) l (U l))
        (Finset.mem_univ l₀)]
    have hrest : ∏ l ∈ Finset.univ.erase l₀,
        Function.update (fun l ↦ tentKw H γ (cc l)) l₀ (tentMw H γ (cc l₀)) l (U l) =
        ∏ l ∈ Finset.univ.erase l₀, tentKw H γ (cc l) (U l) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hrest, Function.update_self]
    unfold tentMw
    rw [mul_assoc]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  unfold linkHaar4D
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (Function.update (fun l ↦ tentKw H γ (cc l)) l₀ (tentMw H γ (cc l₀)))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), Function.update_self,
    int_tentMw]
  have hrest : ∏ l ∈ Finset.univ.erase l₀, ∫ g : H,
      Function.update (fun l ↦ tentKw H γ (cc l)) l₀ (tentMw H γ (cc l₀)) l g ∂(probHaar H) =
      ∏ _l ∈ Finset.univ.erase l₀, Jtent H γ := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    exact int_tentKw H γ (cc l)
  rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ]

lemma integral_Rsum_Gw_tent (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) :
    ∫ U, Rsum_H H Ω U * Gw_tent H γ Ω U ∂(linkHaar4D H N) =
      (Fintype.card (Plaquette4D N) : ℝ) *
        (4 * (Mtent H γ * Jtent H γ ^ (Fintype.card (Link4D N) - 1))) := by
  have hI : ∀ l : Link4D N, Integrable
      (fun U : Link4D N → H ↦
        unitaryDefect (U l * (Aperanton.Ekpyrosis.cutConn Ω l)⁻¹).1 * Gw_tent H γ Ω U)
      (linkHaar4D H N) := fun l ↦
    integrable_continuous_linkHaar4D H
      (((continuous_unitaryDefect_H H).comp
        ((continuous_apply l).mul continuous_const)).mul (continuous_Gw_tent H γ Ω))
  have hexp : ∀ U : Link4D N → H, Rsum_H H Ω U * Gw_tent H γ Ω U =
      ∑ p : Plaquette4D N, ∑ i : Fin 4,
        unitaryDefect (U (pl_H p i) * (Aperanton.Ekpyrosis.cutConn Ω (pl_H p i))⁻¹).1 *
          Gw_tent H γ Ω U := by
    intro U
    unfold Rsum_H
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun p _ ↦ MeasureTheory.integrable_finsetSum Finset.univ (fun i _ ↦ hI (pl_H p i)))]
  have hp : ∀ p : Plaquette4D N,
      ∫ U, ∑ i : Fin 4,
        unitaryDefect (U (pl_H p i) * (Aperanton.Ekpyrosis.cutConn Ω (pl_H p i))⁻¹).1 *
          Gw_tent H γ Ω U ∂(linkHaar4D H N) =
      4 * (Mtent H γ * Jtent H γ ^ (Fintype.card (Link4D N) - 1)) := by
    intro p
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hI (pl_H p i)),
      Finset.sum_congr rfl (fun i _ ↦ integral_defect_Gw_tent H γ Ω (pl_H p i)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl (fun p _ ↦ hp p), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma per_quad_lower_H {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H) :
    Real.exp ((d : ℝ) * β * (Fintype.card (Plaquette4D N) : ℝ)) *
      (Jtent H γ ^ Fintype.card (Link4D N) -
        16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
          (Mtent H γ * Jtent H γ ^ (Fintype.card (Link4D N) - 1))) ≤
    ∫ U, wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β U * Gw_tent H γ Ω U
      ∂(linkHaar4D H N) := by
  have hGc := continuous_Gw_tent (N := N) H γ Ω
  have hRc := continuous_Rsum_H (N := N) H Ω
  have hFc : Continuous (wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β :
      (Link4D N → H) → ℝ) :=
    continuous_wilsonBoltzmann4D H (continuous_charPlaq H (subUnitaryRep H)) β
  have hGI : Integrable (fun U : Link4D N → H ↦ Gw_tent H γ Ω U) (linkHaar4D H N) :=
    integrable_continuous_linkHaar4D H hGc
  have hRGI : Integrable (fun U : Link4D N → H ↦ Rsum_H H Ω U * Gw_tent H γ Ω U)
      (linkHaar4D H N) :=
    integrable_continuous_linkHaar4D H (hRc.mul hGc)
  set P : ℝ := (Fintype.card (Plaquette4D N) : ℝ)
  have hpt : ∀ U : Link4D N → H,
      Real.exp ((d : ℝ) * β * P) * (Gw_tent H γ Ω U - 4 * β * (Rsum_H H Ω U * Gw_tent H γ Ω U)) ≤
        wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β U * Gw_tent H γ Ω U := by
    intro U
    have h := mul_le_mul_of_nonneg_right (boltzmann_lower_H H hβ Ω U) (Gw_tent_nonneg H γ Ω U)
    calc Real.exp ((d : ℝ) * β * P) *
          (Gw_tent H γ Ω U - 4 * β * (Rsum_H H Ω U * Gw_tent H γ Ω U))
        = Real.exp ((d : ℝ) * β * P) * (1 - 4 * β * Rsum_H H Ω U) * Gw_tent H γ Ω U := by ring
      _ ≤ wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β U * Gw_tent H γ Ω U := h
  have hLc : Continuous fun U : Link4D N → H ↦
      Real.exp ((d : ℝ) * β * P) *
        (Gw_tent H γ Ω U - 4 * β * (Rsum_H H Ω U * Gw_tent H γ Ω U)) :=
    continuous_const.mul (hGc.sub (continuous_const.mul (hRc.mul hGc)))
  calc Real.exp ((d : ℝ) * β * P) *
        (Jtent H γ ^ Fintype.card (Link4D N) -
          16 * β * P * (Mtent H γ * Jtent H γ ^ (Fintype.card (Link4D N) - 1)))
      = Real.exp ((d : ℝ) * β * P) *
          ((∫ U, Gw_tent H γ Ω U ∂(linkHaar4D H N)) -
            4 * β * ∫ U, Rsum_H H Ω U * Gw_tent H γ Ω U ∂(linkHaar4D H N)) := by
        rw [integral_Gw_tent, integral_Rsum_Gw_tent]
        ring
    _ = ∫ U, Real.exp ((d : ℝ) * β * P) *
          (Gw_tent H γ Ω U - 4 * β * (Rsum_H H Ω U * Gw_tent H γ Ω U)) ∂(linkHaar4D H N) := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub hGI (hRGI.const_mul (4 * β)),
          MeasureTheory.integral_const_mul]
    _ ≤ ∫ U, wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β U * Gw_tent H γ Ω U
          ∂(linkHaar4D H N) :=
        MeasureTheory.integral_mono (integrable_continuous_linkHaar4D H hLc)
          (integrable_continuous_linkHaar4D H (hFc.mul hGc)) hpt

lemma Gw_tent_le_H [DecidableEq (Site4D N)] (γ : ℝ) (Ω : Aperanton.Ekpyrosis.CommQuad4D H)
    (U : Link4D N → H) :
    Gw_tent H γ Ω U ≤
      (∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y))) *
        ∏ μ : Fin 4, tentKw H γ (Ω.1 μ) (U ((wsite_H : Site4D N), μ)) := by
  have hdisj : Disjoint ((treeSites_H : Finset (Site4D N)).image lk_H)
      ((Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite_H : Site4D N), μ))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨μ, _, hμ⟩ := Finset.mem_image.mp h2
    have hw : wraps_H (lk_H y) := hμ ▸ wraps_wsite_H μ
    exact not_wraps_lk_H (ne_zero_of_mem_treeSites_H hy) hw
  have hinj2 : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
      ((wsite_H : Site4D N), μ) = ((wsite_H : Site4D N), ν) → μ = ν :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have hsplit : Gw_tent H γ Ω U =
      (∏ l ∈ Finset.univ \ ((treeSites_H : Finset (Site4D N)).image lk_H ∪
          (Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite_H : Site4D N), μ))),
        tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω l) (U l)) *
      ((∏ y ∈ (treeSites_H : Finset (Site4D N)),
          tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω (lk_H y)) (U (lk_H y))) *
        ∏ μ : Fin 4,
          tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω ((wsite_H : Site4D N), μ))
            (U ((wsite_H : Site4D N), μ))) := by
    unfold Gw_tent
    rw [← Finset.prod_sdiff (Finset.subset_univ _), Finset.prod_union hdisj,
      Finset.prod_image lk_H_injOn, Finset.prod_image hinj2]
  have h1 : ∏ y ∈ (treeSites_H : Finset (Site4D N)),
      tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω (lk_H y)) (U (lk_H y)) =
      ∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y)) :=
    Finset.prod_congr rfl fun y hy ↦ by
      rw [cutConn_not_wraps_H H Ω (not_wraps_lk_H (ne_zero_of_mem_treeSites_H hy))]
  have h2 : ∏ μ : Fin 4,
      tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω ((wsite_H : Site4D N), μ))
        (U ((wsite_H : Site4D N), μ)) =
      ∏ μ : Fin 4, tentKw H γ (Ω.1 μ) (U ((wsite_H : Site4D N), μ)) :=
    Finset.prod_congr rfl fun μ _ ↦ by
      rw [cutConn_wraps_H H Ω (wraps_wsite_H μ)]
  rw [hsplit, h1, h2]
  have hle1 : ∏ l ∈ Finset.univ \ ((treeSites_H : Finset (Site4D N)).image lk_H ∪
          (Finset.univ : Finset (Fin 4)).image (fun μ : Fin 4 ↦ ((wsite_H : Site4D N), μ))),
        tentKw H γ (Aperanton.Ekpyrosis.cutConn Ω l) (U l) ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ ↦ tentKw_nonneg H γ _ _) (fun l _ ↦ tentKw_le_one H γ _ _)
  have hnn : 0 ≤ (∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y))) *
      ∏ μ : Fin 4, tentKw H γ (Ω.1 μ) (U ((wsite_H : Site4D N), μ)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ tentKw_nonneg H γ _ _)
      (Finset.prod_nonneg fun _ _ ↦ tentKw_nonneg H γ _ _)
  calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hle1 hnn
    _ = _ := one_mul _

end TentBoltzmannBounds

/-- Pointwise sum bound `∑ a ∈ s, f a ≤ 1` for pairwise-disjointly-supported `[0, 1]` functions. -/
lemma sum_disjoint_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf1 : ∀ a ∈ s, f a ≤ 1)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a = 0 ∨ f b = 0) :
    ∑ a ∈ s, f a ≤ 1 := by
  classical
  by_cases hex : ∃ a₀ ∈ s, f a₀ ≠ 0
  · obtain ⟨a₀, ha₀, hne₀⟩ := hex
    rw [← Finset.add_sum_erase s f ha₀]
    have hzero : ∑ b ∈ s.erase a₀, f b = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rcases hdisj a₀ ha₀ b (Finset.mem_of_mem_erase hb)
          (Ne.symm (Finset.ne_of_mem_erase hb)) with h0 | h0
      · exact absurd h0 hne₀
      · exact h0
    rw [hzero, add_zero]
    exact hf1 a₀ ha₀
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact zero_le_one

/-- Grid index type `(Fin p → Fin L_pack) × (Fin 4 → Fin r → Fin L_pack)` of cardinality `L_pack^(p + 4r)`. -/
abbrev SeamGrid (p r L_pack : ℕ) : Type :=
  (Fin p → Fin L_pack) × (Fin 4 → Fin r → Fin L_pack)

lemma card_seamGrid (p r L_pack : ℕ) :
    Fintype.card (SeamGrid p r L_pack) = L_pack ^ (p + 4 * r) := by
  unfold SeamGrid
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rw [← pow_mul, mul_comm r 4, ← pow_add]

lemma fin_val_sub_abs_ge_one {L_pack : ℕ} {i j : Fin L_pack} (hij : i ≠ j) :
    1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
  have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
    have hcast : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hle
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hle : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
    have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma card_site_half_H (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
  rw [card_site4D]
  simp [Fin.prod_univ_four, boxHalf4D]
  ring

lemma card_link_tree_split_H {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [DecidableEq (Site4D N)] :
    Fintype.card (Link4D N) =
      (treeSites_H : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) + 1 := by
  have hpos : 0 < Fintype.card (Site4D N) := Fintype.card_pos
  have h1 : Fintype.card (Link4D N) = 4 * Fintype.card (Site4D N) := by
    rw [card_link4D, card_site4D]
  rw [card_treeSites_H, h1]
  omega

lemma schur_form_H {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
    (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β (boxHalf4D L) /
      (Real.exp ((d : ℝ) * β * (48 * (L : ℝ) ^ 4)) * JintH H β ^ (24 * L ^ 4)) ≤
    Real.exp (swapDefect4D H (charPlaq H (subUnitaryRep H)) β L) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h := Aperanton.Ekpyrosis.wilsonPartition4D_div_schur_le_exp_swapDefect4D
    (G := H) (subUnitaryRep H) hβ hL
  have hI : ∫ g : H, Real.exp (β * charPlaq H (subUnitaryRep H) g) ∂(probHaar H) =
      Real.exp ((d : ℝ) * β) * JintH H β := by
    unfold JintH
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [charPlaq_subUnitaryRep_eq H g, ← Real.exp_add]
    congr 1
    ring
  have hpow : (Real.exp ((d : ℝ) * β) * JintH H β) ^ (24 * L ^ 4) =
      Real.exp (((24 * L ^ 4 : ℕ) : ℝ) * ((d : ℝ) * β)) * JintH H β ^ (24 * L ^ 4) := by
    rw [mul_pow, ← Real.exp_nat_mul ((d : ℝ) * β) (24 * L ^ 4)]
  have hexp : Real.exp (24 * (d : ℝ) * (L : ℝ) ^ 4 * β) *
      Real.exp (((24 * L ^ 4 : ℕ) : ℝ) * ((d : ℝ) * β)) =
      Real.exp ((d : ℝ) * β * (48 * (L : ℝ) ^ 4)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hden : Real.exp (24 * (d : ℝ) * (L : ℝ) ^ 4 * β) *
      (∫ g : H, Real.exp (β * charPlaq H (subUnitaryRep H) g) ∂(probHaar H)) ^ (24 * L ^ 4) =
      Real.exp ((d : ℝ) * β * (48 * (L : ℝ) ^ 4)) * JintH H β ^ (24 * L ^ 4) := by
    rw [hI, hpow, ← hexp]
    ring
  rwa [hden] at h

/-- **Quantitative Weak-Coupling Hot Growth on Any Positive-Dimensional Compact Closed Subgroup (`closedSubgroup_exp_swapDefect_ge`):**
    Whenever `H ≤ U(d)` is compact and closed with `1 ≤ Module.finrank ℝ (lieTangent H hClosed)`,
    for every `L > 0` there exists `c > 0` such that `c * √β ≤ exp(swapDefect4D H ... β L)` for all `β ≥ 1`. -/
theorem closedSubgroup_exp_swapDefect_ge {d : ℕ}
    (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) [CompactSpace H]
    (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (hm_pos : 1 ≤ Module.finrank ℝ (lieTangent H hClosed))
    {L : ℕ} (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * Real.sqrt β ≤
        Real.exp (swapDefect4D H (charPlaq H (subUnitaryRep H)) β L) := by
  classical
  haveI : NeZero L := ⟨hL.ne'⟩
  set N := boxHalf4D L
  set m : ℕ := Module.finrank ℝ (lieTangent H hClosed)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  obtain ⟨𝔱, 𝔭, h𝔱, h𝔭, Y₀, hY₀, c₀, δ, hr1, hdim_sum, hc₀_pos, hδ_pos, hlip⟩ :=
    seamQuad_lower_lipschitz H hClosed hm_pos
  set r : ℕ := Module.finrank ℝ 𝔱
  set p : ℕ := Module.finrank ℝ 𝔭
  have hrp_eq : r + p = m := hdim_sum
  have hp4r_eq : p + 4 * r = m + 3 * r := by omega
  obtain ⟨e𝔭, he𝔭, _⟩ := exists_frobOrthonormal_basis 𝔭
  obtain ⟨e𝔱, he𝔱, _⟩ := exists_frobOrthonormal_basis 𝔱
  obtain ⟨c_tent, hc_tent_pos, hJtent_lo⟩ := Jtent_lower H hClosed
  obtain ⟨c_J1, _, c_J2, hc_J2_pos, hJint_bds⟩ := JintH_bounds H hClosed
  set P : ℝ := 48 * (L : ℝ) ^ 4
  have hP_pos : 0 < P := by dsimp [P]; positivity
  set n_links3V : ℕ := 24 * L ^ 4
  set η_grid : ℝ := δ * c₀ / (64 * (m : ℝ))
  have hη_pos : 0 < η_grid := div_pos (mul_pos hδ_pos hc₀_pos) (by positivity)
  set K : ℝ := max (16 * P + 1) (max 1 ((2 / η_grid) ^ 2))
  have hK_ge1 : 1 ≤ K := le_trans (le_max_left 1 _) (le_max_right _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK_ge1
  have hK_16P : 16 * P < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hK_grid : (2 / η_grid) ^ 2 ≤ K := le_trans (le_max_right 1 _) (le_max_right _ _)
  set sK : ℝ := Real.sqrt K
  have hsK_pos : 0 < sK := Real.sqrt_pos.mpr hK_pos
  set C_final : ℝ :=
    ((1 / 2 : ℝ) * ((η_grid / 2) ^ (m + 3 * r)) * (c_tent ^ (n_links3V + 1)) *
      (sK ^ (m + 3 * r)) * ((sK⁻¹) ^ (m * (n_links3V + 1)))) / (c_J2 ^ n_links3V)
  refine ⟨C_final, by dsimp [C_final]; positivity, ?_⟩
  intro β hβ1
  have hβ_pos : 0 < β := lt_of_lt_of_le one_pos hβ1
  set γ : ℝ := K * β
  have hγ_ge_K : K ≤ γ := by dsimp [γ]; nlinarith
  have hγ_ge1 : 1 ≤ γ := hK_ge1.trans hγ_ge_K
  have hγ_pos : 0 < γ := lt_of_lt_of_le one_pos hγ_ge1
  set sβ : ℝ := Real.sqrt β
  have hsβ_pos : 0 < sβ := Real.sqrt_pos.mpr hβ_pos
  have hsβ_ge1 : 1 ≤ sβ := (Real.le_sqrt zero_le_one hβ_pos.le).mpr (by norm_num; exact hβ1)
  set sγ : ℝ := Real.sqrt γ
  have hsγ_pos : 0 < sγ := Real.sqrt_pos.mpr hγ_pos
  have hsγ_eq : sγ = sK * sβ := by
    dsimp [sγ, γ, sK, sβ]
    exact Real.sqrt_mul hK_pos.le β
  -- Grid size `L_pack` and step `h_step`
  set L_pack : ℕ := Nat.floor (η_grid * sγ)
  set h_step : ℝ := (64 / c₀) * sγ⁻¹
  have hh_step_pos : 0 < h_step := by dsimp [h_step]; positivity
  have hηsγ_ge2 : 2 ≤ η_grid * sγ := by
    have hsq_le : 2 / η_grid ≤ sγ := by
      have hle : (2 / η_grid) ^ 2 ≤ γ := hK_grid.trans hγ_ge_K
      exact (Real.le_sqrt (by positivity) hγ_pos.le).mpr hle
    have := (div_le_iff₀ hη_pos).mp hsq_le
    linarith
  have hLpack_le : (L_pack : ℝ) ≤ η_grid * sγ :=
    Nat.floor_le (by positivity)
  have hLpack_ge : (η_grid / 2) * sγ ≤ (L_pack : ℝ) := by
    have hlt : η_grid * sγ - 1 < (L_pack : ℝ) := by
      have h := Nat.lt_floor_add_one (η_grid * sγ)
      linarith
    linarith
  -- Construct the grid map `α ↦ Ω_grid α : CommQuad4D H`
  let W_grid : SeamGrid p r L_pack → 𝔭 := fun α ↦
    ⟨linComb e𝔭 (fun i ↦ ((α.1 i : ℕ) : ℝ) * h_step), linComb_mem e𝔭 _⟩
  let u_grid : SeamGrid p r L_pack → Fin 4 → 𝔱 := fun α μ ↦
    ⟨linComb e𝔱 (fun j ↦ ((α.2 μ j : ℕ) : ℝ) * h_step), linComb_mem e𝔱 _⟩
  let Ω_grid : SeamGrid p r L_pack → Aperanton.Ekpyrosis.CommQuad4D H := fun α ↦
    seamQuadOf H hClosed h𝔱 h𝔭 hY₀ (W_grid α) (u_grid α)
  have hmL_h_le_δ : (m : ℝ) * ((L_pack : ℝ) * h_step) ≤ δ := by
    calc (m : ℝ) * ((L_pack : ℝ) * h_step)
        ≤ (m : ℝ) * ((η_grid * sγ) * ((64 / c₀) * sγ⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hLpack_le hh_step_pos.le) hm_pos_r.le
      _ = δ := by
          dsimp [η_grid]
          field_simp [hc₀_pos.ne', hm_pos_r.ne', hsγ_pos.ne']
  have hW_in_δ : ∀ α : SeamGrid p r L_pack, frobNorm (W_grid α).1 ≤ δ := by
    intro α
    have hcoord : ∀ i : Fin p, |((α.1 i : ℕ) : ℝ) * h_step| ≤ (L_pack : ℝ) * h_step := by
      intro i
      rw [abs_of_nonneg (by positivity)]
      have hlt : ((α.1 i : ℕ) : ℝ) ≤ (L_pack : ℝ) := Nat.cast_le.mpr (α.1 i).isLt.le
      exact mul_le_mul_of_nonneg_right hlt hh_step_pos.le
    have h1 := frobNorm_linComb_le_of_abs_le he𝔭
      (mul_nonneg (Nat.cast_nonneg _) hh_step_pos.le) hcoord
    have hp_le_m : (p : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    calc frobNorm (W_grid α).1
        ≤ (p : ℝ) * ((L_pack : ℝ) * h_step) := h1
      _ ≤ (m : ℝ) * ((L_pack : ℝ) * h_step) :=
          mul_le_mul_of_nonneg_right hp_le_m (by positivity)
      _ ≤ δ := hmL_h_le_δ
  have hu_in_δ : ∀ (α : SeamGrid p r L_pack) (μ : Fin 4), frobNorm (u_grid α μ).1 ≤ δ := by
    intro α μ
    have hcoord : ∀ j : Fin r, |((α.2 μ j : ℕ) : ℝ) * h_step| ≤ (L_pack : ℝ) * h_step := by
      intro j
      rw [abs_of_nonneg (by positivity)]
      have hlt : ((α.2 μ j : ℕ) : ℝ) ≤ (L_pack : ℝ) := Nat.cast_le.mpr (α.2 μ j).isLt.le
      exact mul_le_mul_of_nonneg_right hlt hh_step_pos.le
    have h1 := frobNorm_linComb_le_of_abs_le he𝔱
      (mul_nonneg (Nat.cast_nonneg _) hh_step_pos.le) hcoord
    have hr_le_m : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    calc frobNorm (u_grid α μ).1
        ≤ (r : ℝ) * ((L_pack : ℝ) * h_step) := h1
      _ ≤ (m : ℝ) * ((L_pack : ℝ) * h_step) :=
          mul_le_mul_of_nonneg_right hr_le_m (by positivity)
      _ ≤ δ := hmL_h_le_δ
  -- Distinct grid points have separated seam holonomies by `≥ 2 * sγ⁻¹`
  have hgrid_sep : ∀ α₁ α₂ : SeamGrid p r L_pack, α₁ ≠ α₂ →
      ∃ μ : Fin 4,
        2 * sγ⁻¹ ≤ frobNorm (((Ω_grid α₁).1 μ).1.1 - ((Ω_grid α₂).1 μ).1.1) := by
    intro α₁ α₂ hne
    have hM_ge_h : h_step ≤ frobNorm ((W_grid α₁).1 - (W_grid α₂).1) +
        ∑ ν : Fin 4, frobNorm ((u_grid α₁ ν).1 - (u_grid α₂ ν).1) := by
      by_cases h1 : α₁.1 ≠ α₂.1
      · have hex_i : ∃ i : Fin p, α₁.1 i ≠ α₂.1 i := by
          by_contra hall
          push Not at hall
          exact h1 (funext hall)
        obtain ⟨i, hi⟩ := hex_i
        have hsub : (W_grid α₁).1 - (W_grid α₂).1 =
            linComb e𝔭 (fun k ↦ (((α₁.1 k : ℕ) : ℝ) - ((α₂.1 k : ℕ) : ℝ)) * h_step) := by
          change linComb e𝔭 _ - linComb e𝔭 _ = _
          rw [linComb_sub]
          refine congrArg (linComb e𝔭) (funext fun k ↦ ?_)
          simp [sub_mul]
        have habs := abs_le_frobNorm_linComb he𝔭
          (fun k ↦ (((α₁.1 k : ℕ) : ℝ) - ((α₂.1 k : ℕ) : ℝ)) * h_step) i
        rw [← hsub, abs_mul, abs_of_pos hh_step_pos] at habs
        have h1_le := fin_val_sub_abs_ge_one hi
        have hh_le_W : h_step ≤ frobNorm ((W_grid α₁).1 - (W_grid α₂).1) := by
          have := mul_le_mul_of_nonneg_right h1_le hh_step_pos.le
          linarith
        have hsum_nn : 0 ≤ ∑ ν : Fin 4, frobNorm ((u_grid α₁ ν).1 - (u_grid α₂ ν).1) :=
          Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _
        linarith
      · push Not at h1
        have h2 : α₁.2 ≠ α₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        have hex_μj : ∃ (μ₀ : Fin 4) (j : Fin r), α₁.2 μ₀ j ≠ α₂.2 μ₀ j := by
          by_contra hall
          push Not at hall
          exact h2 (funext fun μ₀ ↦ funext fun j ↦ hall μ₀ j)
        obtain ⟨μ₀, j, hμj⟩ := hex_μj
        have hsub : (u_grid α₁ μ₀).1 - (u_grid α₂ μ₀).1 =
            linComb e𝔱 (fun k ↦ (((α₁.2 μ₀ k : ℕ) : ℝ) - ((α₂.2 μ₀ k : ℕ) : ℝ)) * h_step) := by
          change linComb e𝔱 _ - linComb e𝔱 _ = _
          rw [linComb_sub]
          refine congrArg (linComb e𝔱) (funext fun k ↦ ?_)
          simp [sub_mul]
        have habs := abs_le_frobNorm_linComb he𝔱
          (fun k ↦ (((α₁.2 μ₀ k : ℕ) : ℝ) - ((α₂.2 μ₀ k : ℕ) : ℝ)) * h_step) j
        rw [← hsub, abs_mul, abs_of_pos hh_step_pos] at habs
        have h1_le := fin_val_sub_abs_ge_one hμj
        have hh_le_u : h_step ≤ frobNorm ((u_grid α₁ μ₀).1 - (u_grid α₂ μ₀).1) := by
          have := mul_le_mul_of_nonneg_right h1_le hh_step_pos.le
          linarith
        have hu_le_sum : frobNorm ((u_grid α₁ μ₀).1 - (u_grid α₂ μ₀).1) ≤
            ∑ ν : Fin 4, frobNorm ((u_grid α₁ ν).1 - (u_grid α₂ ν).1) :=
          Finset.single_le_sum (f := fun ν ↦ frobNorm ((u_grid α₁ ν).1 - (u_grid α₂ ν).1))
            (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_univ μ₀)
        linarith [frobNorm_nonneg ((W_grid α₁).1 - (W_grid α₂).1)]
    obtain ⟨μ, hμ_lb⟩ := hlip (W_grid α₁) (W_grid α₂) (u_grid α₁) (u_grid α₂)
      (hW_in_δ α₁) (hW_in_δ α₂) (hu_in_δ α₁) (hu_in_δ α₂)
    refine ⟨μ, ?_⟩
    have hc0_step : (c₀ / 32) * h_step = 2 * sγ⁻¹ := by
      dsimp [h_step]
      field_simp [hc₀_pos.ne']
      ring
    calc 2 * sγ⁻¹
        = (c₀ / 32) * h_step := hc0_step.symm
      _ ≤ (c₀ / 32) * (frobNorm ((W_grid α₁).1 - (W_grid α₂).1) +
            ∑ ν : Fin 4, frobNorm ((u_grid α₁ ν).1 - (u_grid α₂ ν).1)) :=
          mul_le_mul_of_nonneg_left hM_ge_h (by positivity)
      _ ≤ frobNorm (((Ω_grid α₁).1 μ).1.1 - ((Ω_grid α₂).1 μ).1.1) := hμ_lb
  -- Pointwise sum of `Gw_tent` over `SeamGrid` is at most the tree-link tent product
  have hsum_Gw_le : ∀ U : Link4D N → H,
      (∑ α : SeamGrid p r L_pack, Gw_tent H γ (Ω_grid α) U) ≤
        ∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y)) := by
    intro U
    set T_prod : ℝ := ∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y))
    have hT_nn : 0 ≤ T_prod := Finset.prod_nonneg fun _ _ ↦ tentKw_nonneg H γ _ _
    let S_seam : SeamGrid p r L_pack → ℝ := fun α ↦
      ∏ μ : Fin 4, tentKw H γ ((Ω_grid α).1 μ) (U ((wsite_H : Site4D N), μ))
    have hS_le1 : ∀ α ∈ (Finset.univ : Finset (SeamGrid p r L_pack)), S_seam α ≤ 1 :=
      fun α _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ tentKw_nonneg H γ _ _)
        (fun _ _ ↦ tentKw_le_one H γ _ _)
    have hS_disj : ∀ α₁ ∈ (Finset.univ : Finset (SeamGrid p r L_pack)),
        ∀ α₂ ∈ (Finset.univ : Finset (SeamGrid p r L_pack)),
          α₁ ≠ α₂ → S_seam α₁ = 0 ∨ S_seam α₂ = 0 := by
      intro α₁ _ α₂ _ hne
      obtain ⟨μ, hsep⟩ := hgrid_sep α₁ α₂ hne
      rcases tentKw_disjoint_centers H hγ_pos hsep (U ((wsite_H : Site4D N), μ)) with h0 | h0
      · exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ μ) h0)
      · exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ μ) h0)
    have hS_sum := sum_disjoint_le_one Finset.univ S_seam hS_le1 hS_disj
    calc ∑ α : SeamGrid p r L_pack, Gw_tent H γ (Ω_grid α) U
        ≤ ∑ α : SeamGrid p r L_pack, T_prod * S_seam α :=
          Finset.sum_le_sum fun α _ ↦ Gw_tent_le_H H γ (Ω_grid α) U
      _ = T_prod * ∑ α : SeamGrid p r L_pack, S_seam α := (Finset.mul_sum _ _ _).symm
      _ ≤ T_prod * 1 := mul_le_mul_of_nonneg_left hS_sum hT_nn
      _ = T_prod := mul_one _
  -- Integrate against `wilsonBoltzmann4D` and apply spanning-tree smearing
  set F_boltz : (Link4D N → H) → ℝ := wilsonBoltzmann4D (charPlaq H (subUnitaryRep H)) β
  have hFc : Continuous F_boltz :=
    continuous_wilsonBoltzmann4D H (continuous_charPlaq H (subUnitaryRep H)) β
  have hF_nn : ∀ U : Link4D N → H, 0 ≤ F_boltz U := fun _ ↦ (Real.exp_pos _).le
  set Jt : ℝ := Jtent H γ
  have hJt_pos : 0 < Jt := Jtent_pos H γ
  set tcard : ℕ := (treeSites_H : Finset (Site4D N)).card
  have hJtc_pos : 0 < Jt ^ tcard := pow_pos hJt_pos tcard
  have hκc : Continuous (fun g : H ↦ tentKw H γ 1 g / Jt) :=
    (continuous_tentKw H γ 1).div_const Jt
  have hκ1 : ∫ g : H, tentKw H γ 1 g / Jt ∂(probHaar H) = 1 := by
    rw [MeasureTheory.integral_div]
    exact div_self hJt_pos.ne'
  have hsm := smear_H (N := N) lk_H rk_H F_boltz hFc
    (fun g U ↦ wilsonBoltzmann4D_gauge_invariant (charPlaq H (subUnitaryRep H))
      (fun h u ↦ charPlaq_conj H (subUnitaryRep H) h u) β g U)
    (fun g : H ↦ tentKw H γ 1 g / Jt) hκc hκ1 tcard treeSites_H rfl
    (fun y hy ↦ ⟨lk_H_target y, rk_lk_H_lt (ne_zero_of_mem_treeSites_H hy)⟩)
  have htree_int :
      ∫ U, F_boltz U * (∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y)))
        ∂(linkHaar4D H N) =
      Jt ^ tcard * wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := by
    have hpt : ∀ U : Link4D N → H,
        F_boltz U * (∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y))) =
        Jt ^ tcard * (F_boltz U *
          ∏ y ∈ (treeSites_H : Finset (Site4D N)), (tentKw H γ 1 (U (lk_H y)) / Jt)) := by
      intro U
      rw [Finset.prod_div_distrib, Finset.prod_const]
      have hcancel := div_mul_cancel₀
        (∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y))) hJtc_pos.ne'
      linear_combination (-(F_boltz U)) * hcancel
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_const_mul, hsm]
    rfl
  -- Combine lower bound over `SeamGrid` with `htree_int`
  have hP_card : (Fintype.card (Plaquette4D N) : ℝ) = P := by
    dsimp [N, P]
    rw [card_plaquette4D_half L]
    push_cast
    ring
  have h3V_card : 3 * Fintype.card (Site4D N) = n_links3V := by
    dsimp [N, n_links3V]
    rw [card_site_half_H L]
    ring
  have hlink1 : Fintype.card (Link4D N) = tcard + n_links3V + 1 := by
    rw [card_link_tree_split_H, h3V_card]
  set LB_one : ℝ :=
    Real.exp ((d : ℝ) * β * P) *
      (Jt ^ Fintype.card (Link4D N) -
        16 * β * P * (Mtent H γ * Jt ^ (Fintype.card (Link4D N) - 1)))
  have hsum_int_ge :
      (L_pack : ℝ) ^ (m + 3 * r) * LB_one ≤
        Jt ^ tcard * wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := by
    have hcard_grid : (Fintype.card (SeamGrid p r L_pack) : ℝ) = (L_pack : ℝ) ^ (m + 3 * r) := by
      rw [card_seamGrid, hp4r_eq]
      push_cast
      rfl
    have hFG_int : ∀ α : SeamGrid p r L_pack,
        Integrable (fun U : Link4D N → H ↦ F_boltz U * Gw_tent H γ (Ω_grid α) U)
          (linkHaar4D H N) := fun α ↦
      integrable_continuous_linkHaar4D H (hFc.mul (continuous_Gw_tent H γ (Ω_grid α)))
    have htree_cont : Continuous (fun U : Link4D N → H ↦
        F_boltz U * ∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y))) :=
      hFc.mul (continuous_finsetProd _ fun y _ ↦
        (continuous_tentKw H γ 1).comp (continuous_apply (lk_H y)))
    calc (L_pack : ℝ) ^ (m + 3 * r) * LB_one
        = ∑ _α : SeamGrid p r L_pack, LB_one := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_grid]
      _ ≤ ∑ α : SeamGrid p r L_pack,
            ∫ U, F_boltz U * Gw_tent H γ (Ω_grid α) U ∂(linkHaar4D H N) := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            have hpq := per_quad_lower_H (N := N) H hβ_pos.le γ (Ω_grid α)
            rwa [hP_card] at hpq
      _ = ∫ U, (∑ α : SeamGrid p r L_pack, F_boltz U * Gw_tent H γ (Ω_grid α) U)
            ∂(linkHaar4D H N) :=
            (MeasureTheory.integral_finsetSum Finset.univ fun α _ ↦ hFG_int α).symm
      _ ≤ ∫ U, F_boltz U * (∏ y ∈ (treeSites_H : Finset (Site4D N)), tentKw H γ 1 (U (lk_H y)))
            ∂(linkHaar4D H N) := by
            refine MeasureTheory.integral_mono
              (MeasureTheory.integrable_finsetSum Finset.univ fun α _ ↦ hFG_int α)
              (integrable_continuous_linkHaar4D H htree_cont) fun U ↦ ?_
            change (∑ α : SeamGrid p r L_pack, F_boltz U * Gw_tent H γ (Ω_grid α) U) ≤ _
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hsum_Gw_le U) (hF_nn U)
      _ = Jt ^ tcard * wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := htree_int
  -- Cancel `Jt ^ tcard`
  have hpart_ge :
      (L_pack : ℝ) ^ (m + 3 * r) * Real.exp ((d : ℝ) * β * P) *
        (Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ)) ≤
      wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := by
    have hfactor : LB_one = Jt ^ tcard *
        (Real.exp ((d : ℝ) * β * P) * (Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ))) := by
      dsimp [LB_one]
      rw [hlink1, Nat.add_sub_cancel, pow_succ Jt (tcard + n_links3V), pow_add Jt tcard n_links3V]
      ring
    rw [hfactor] at hsum_int_ge
    refine le_of_mul_le_mul_left ?_ hJtc_pos
    linarith
  -- Apply `Mtent_le`, `Jtent_lower`, `JintH_bounds`, and `schur_form_H`
  have hhalf_Jt : (1 / 2 : ℝ) * Jt ≤ Jt - 16 * β * P * Mtent H γ := by
    have hM := Mtent_le H hγ_pos
    have h16 : 16 * β * P * Mtent H γ ≤ ((8 * P) / K) * Jt := by
      calc 16 * β * P * Mtent H γ
          ≤ 16 * β * P * ((1 / (2 * γ)) * Jt) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = ((8 * P) / K) * Jt := by
            dsimp [γ]
            field_simp [hK_pos.ne', hβ_pos.ne']
            ring
    have h8PK : (8 * P) / K ≤ 1 / 2 := by
      rw [div_le_iff₀ hK_pos]
      linarith
    have hle_half : ((8 * P) / K) * Jt ≤ (1 / 2 : ℝ) * Jt :=
      mul_le_mul_of_nonneg_right h8PK hJt_pos.le
    linarith
  have hJt_pow_lo :
      (c_tent ^ (n_links3V + 1)) * ((sγ⁻¹) ^ (m * (n_links3V + 1))) ≤ Jt ^ (n_links3V + 1) := by
    have hlo1 := hJtent_lo γ hγ_ge1
    have hpow := pow_le_pow_left₀ (by positivity) hlo1 (n_links3V + 1)
    rwa [mul_pow, ← pow_mul] at hpow
  have hLpack_pow_lo :
      ((η_grid / 2) ^ (m + 3 * r)) * (sγ ^ (m + 3 * r)) ≤ (L_pack : ℝ) ^ (m + 3 * r) := by
    have hpow := pow_le_pow_left₀ (by positivity) hLpack_ge (m + 3 * r)
    rwa [mul_pow] at hpow
  have hJint_pow_up :
      JintH H β ^ n_links3V ≤ (c_J2 ^ n_links3V) * ((sβ⁻¹) ^ (m * n_links3V)) := by
    have hup1 := (hJint_bds β hβ1).2
    have hpow := pow_le_pow_left₀ (JintH_pos H β).le hup1 n_links3V
    rwa [mul_pow, ← pow_mul] at hpow
  have hpart_ge2 :
      (1 / 2 : ℝ) * ((η_grid / 2) ^ (m + 3 * r)) * (c_tent ^ (n_links3V + 1)) *
        Real.exp ((d : ℝ) * β * P) * (sγ ^ (m + 3 * r)) * ((sγ⁻¹) ^ (m * (n_links3V + 1))) ≤
      wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := by
    have hstep1 : (1 / 2 : ℝ) * Jt ^ (n_links3V + 1) ≤
        Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ) := by
      calc (1 / 2 : ℝ) * Jt ^ (n_links3V + 1)
          = Jt ^ n_links3V * ((1 / 2 : ℝ) * Jt) := by rw [pow_succ]; ring
        _ ≤ Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ) :=
            mul_le_mul_of_nonneg_left hhalf_Jt (by positivity)
    have hstep2 : ((1 / 2 : ℝ) * (c_tent ^ (n_links3V + 1)) * ((sγ⁻¹) ^ (m * (n_links3V + 1)))) ≤
        Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ) := by
      calc (1 / 2 : ℝ) * (c_tent ^ (n_links3V + 1)) * ((sγ⁻¹) ^ (m * (n_links3V + 1)))
          = (1 / 2 : ℝ) * ((c_tent ^ (n_links3V + 1)) * ((sγ⁻¹) ^ (m * (n_links3V + 1)))) := by ring
        _ ≤ (1 / 2 : ℝ) * Jt ^ (n_links3V + 1) :=
            mul_le_mul_of_nonneg_left hJt_pow_lo (by positivity)
        _ ≤ Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ) := hstep1
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_right hLpack_pow_lo (Real.exp_pos ((d : ℝ) * β * P)).le)
      hstep2 (by positivity) (by positivity)
    calc (1 / 2 : ℝ) * ((η_grid / 2) ^ (m + 3 * r)) * (c_tent ^ (n_links3V + 1)) *
          Real.exp ((d : ℝ) * β * P) * (sγ ^ (m + 3 * r)) * ((sγ⁻¹) ^ (m * (n_links3V + 1)))
        = (((η_grid / 2) ^ (m + 3 * r)) * (sγ ^ (m + 3 * r)) * Real.exp ((d : ℝ) * β * P)) *
            ((1 / 2 : ℝ) * (c_tent ^ (n_links3V + 1)) * ((sγ⁻¹) ^ (m * (n_links3V + 1)))) := by ring
      _ ≤ ((L_pack : ℝ) ^ (m + 3 * r) * Real.exp ((d : ℝ) * β * P)) *
            (Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ)) := hmul
      _ = (L_pack : ℝ) ^ (m + 3 * r) * Real.exp ((d : ℝ) * β * P) *
            (Jt ^ n_links3V * (Jt - 16 * β * P * Mtent H γ)) := by ring
      _ ≤ wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := hpart_ge
  -- Exact cancellation of `sβ ^ (m * (n_links3V + 1))` against Schur denominator
  have hsβ_3r_ge : sβ ≤ sβ ^ (3 * r) := by
    have h1 : 1 ≤ 3 * r := by omega
    simpa using pow_le_pow_right₀ hsβ_ge1 h1
  have hexp_cancel :
      (sγ ^ (m + 3 * r)) * ((sγ⁻¹) ^ (m * (n_links3V + 1))) =
        (sK ^ (m + 3 * r)) * ((sK⁻¹) ^ (m * (n_links3V + 1))) *
          ((sβ⁻¹) ^ (m * n_links3V)) * (sβ ^ (3 * r)) := by
    rw [hsγ_eq, mul_inv, mul_pow, mul_pow]
    have hmul_split : m * (n_links3V + 1) = m * n_links3V + m := by ring
    rw [hmul_split, pow_add (sβ⁻¹) (m * n_links3V) m, pow_add sβ m (3 * r)]
    have hcancel_m : sβ ^ m * (sβ⁻¹) ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hsβ_pos.ne', one_pow]
    calc (sK ^ (m + 3 * r) * (sβ ^ m * sβ ^ (3 * r))) *
          ((sK⁻¹) ^ (m * n_links3V + m) * ((sβ⁻¹) ^ (m * n_links3V) * (sβ⁻¹) ^ m))
        = (sK ^ (m + 3 * r)) * ((sK⁻¹) ^ (m * n_links3V + m)) *
            ((sβ⁻¹) ^ (m * n_links3V)) * (sβ ^ (3 * r)) * (sβ ^ m * (sβ⁻¹) ^ m) := by ring
      _ = (sK ^ (m + 3 * r)) * ((sK⁻¹) ^ (m * n_links3V + m)) *
            ((sβ⁻¹) ^ (m * n_links3V)) * (sβ ^ (3 * r)) := by rw [hcancel_m, mul_one]
  have hden_pos : 0 < Real.exp ((d : ℝ) * β * P) * JintH H β ^ n_links3V :=
    mul_pos (Real.exp_pos _) (pow_pos (JintH_pos H β) _)
  have hdiv_ge : C_final * sβ ≤
      wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N /
        (Real.exp ((d : ℝ) * β * P) * JintH H β ^ n_links3V) := by
    rw [le_div_iff₀ hden_pos]
    calc (C_final * sβ) * (Real.exp ((d : ℝ) * β * P) * JintH H β ^ n_links3V)
        ≤ (C_final * (sβ ^ (3 * r))) *
            (Real.exp ((d : ℝ) * β * P) * ((c_J2 ^ n_links3V) * ((sβ⁻¹) ^ (m * n_links3V)))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hsβ_3r_ge (by dsimp [C_final]; positivity))
            (mul_le_mul_of_nonneg_left hJint_pow_up (Real.exp_pos _).le)
            hden_pos.le (by dsimp [C_final]; positivity)
      _ = (1 / 2 : ℝ) * ((η_grid / 2) ^ (m + 3 * r)) * (c_tent ^ (n_links3V + 1)) *
            Real.exp ((d : ℝ) * β * P) *
            ((sK ^ (m + 3 * r)) * ((sK⁻¹) ^ (m * (n_links3V + 1))) *
              ((sβ⁻¹) ^ (m * n_links3V)) * (sβ ^ (3 * r))) := by
          dsimp [C_final]
          have hcJ2_ne : c_J2 ^ n_links3V ≠ 0 := pow_ne_zero _ hc_J2_pos.ne'
          field_simp [hcJ2_ne]
      _ = (1 / 2 : ℝ) * ((η_grid / 2) ^ (m + 3 * r)) * (c_tent ^ (n_links3V + 1)) *
            Real.exp ((d : ℝ) * β * P) * (sγ ^ (m + 3 * r)) * ((sγ⁻¹) ^ (m * (n_links3V + 1))) := by
          rw [← hexp_cancel]
          ring
      _ ≤ wilsonPartition4D H (charPlaq H (subUnitaryRep H)) β N := hpart_ge2
  have hsch := schur_form_H H L hβ_pos.le
  exact hdiv_ge.trans hsch

end SubgroupHotWitness

/-! ### 6.5 Headline Universal Hot Witness, `lastColdOf`, and Slice Mass-Gap Transfer -/

section HeadlineHotAndLastCold

/-- **Universal Quantitative Hot Swap-Defect Growth (`general_exp_swapDefect_ge`):**
    For every compact connected simple Lie group `(G, L)` and every box side `N > 0`, there exists
    `c > 0` such that `c * √β ≤ exp(swapDefect4D G L.carrier.wilsonPlaq β N)` for all `β ≥ 1`. -/
theorem general_exp_swapDefect_ge {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * Real.sqrt β ≤ Real.exp (swapDefect4D G L.carrier.wilsonPlaq β N) := by
  have hm3 := three_le_finrank_lieTangent L
  have hm1 : 1 ≤ Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
    by omega
  obtain ⟨c, hc, hbound⟩ :=
    closedSubgroup_exp_swapDefect_ge (carrierRange L) (isClosed_carrierRange L) hm1 hN
  refine ⟨c, hc, fun β hβ1 ↦ ?_⟩
  rw [swapDefect4D_eq_carrierRange L β N]
  exact hbound β hβ1

/-- **Universal Hot Witness (`general_hot_witness`):**
    For every `(G, L : IsCompactConnectedSimpleLieGroup G)`, every `N > 0`, and every `b : ℝ`,
    there exists `β ≥ b` with `1 / 80 ≤ swapDefect4D G L.carrier.wilsonPlaq β N`. -/
theorem general_hot_witness {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) (hN : 0 < N) (b : ℝ) :
    ∃ β : ℝ, b ≤ β ∧ 1 / 80 ≤ swapDefect4D G L.carrier.wilsonPlaq β N := by
  obtain ⟨c, hc, hbound⟩ := general_exp_swapDefect_ge L hN
  set t : ℝ := Real.exp (1 / 80) / c
  have ht0 : 0 < t := by dsimp [t]; positivity
  set β : ℝ := max (max b 1) (t ^ 2)
  refine ⟨β, le_trans (le_max_left b 1) (le_max_left _ _), ?_⟩
  have hβ1 : 1 ≤ β := le_trans (le_max_right b 1) (le_max_left _ _)
  have hsq : t ≤ Real.sqrt β := (Real.le_sqrt' ht0).mpr (le_max_right _ _)
  have h1 := hbound β hβ1
  have hct : c * t = Real.exp (1 / 80) := by
    dsimp [t]
    field_simp [hc.ne']
  have h2 : Real.exp (1 / 80) ≤ c * Real.sqrt β := by
    rw [← hct]
    exact mul_le_mul_of_nonneg_left hsq hc.le
  exact Real.exp_le_exp.mp (h2.trans h1)

/-- Cold coupling set `{β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80}` for `(G, L)` at box side `N`. -/
def coldAtOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) : Set ℝ :=
  {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80}

lemma isClosed_coldAtOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) :
    IsClosed (coldAtOf G L N) :=
  isClosed_le (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
    continuous_const

lemma zero_mem_coldAtOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) :
    (0 : ℝ) ∈ coldAtOf G L N := by
  change swapDefect4D G L.carrier.wilsonPlaq 0 N ≤ 1 / 80
  rw [swapDefect4D_beta_zero]
  norm_num

lemma exists_hot_threshold_of (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N := by
  obtain ⟨c, hc, hb⟩ := general_exp_swapDefect_ge L hN
  refine ⟨max 1 ((Real.exp (1 / 80) / c) ^ 2), fun β hβ ↦ ?_⟩
  have h1 : 1 ≤ β := le_trans (le_max_left _ _) hβ.le
  have ht : (Real.exp (1 / 80) / c) ^ 2 < β := lt_of_le_of_lt (le_max_right _ _) hβ
  have hs : Real.exp (1 / 80) / c < Real.sqrt β := (Real.lt_sqrt (by positivity)).mpr ht
  have hlt : Real.exp (1 / 80) < c * Real.sqrt β := by rwa [div_lt_iff₀' hc] at hs
  exact Real.exp_lt_exp.mp (lt_of_lt_of_le hlt (hb β h1))

lemma bddAbove_coldAtOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    BddAbove (coldAtOf G L N) := by
  obtain ⟨b, hb⟩ := exists_hot_threshold_of G L hN
  refine ⟨b, fun β hβ ↦ ?_⟩
  by_contra hlt
  exact absurd hβ (not_le.mpr (hb β (not_le.mp hlt)))

/-- **Universal Last Cold Coupling (`lastColdOf G L N`):**
    `sSup {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80}`. -/
def lastColdOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) : ℝ :=
  sSup (coldAtOf G L N)

lemma lastColdOf_mem (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    lastColdOf G L N ∈ coldAtOf G L N :=
  (isClosed_coldAtOf G L N).csSup_mem ⟨0, zero_mem_coldAtOf G L N⟩ (bddAbove_coldAtOf G L hN)

lemma le_lastColdOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β : ℝ}
    (h : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) :
    β ≤ lastColdOf G L N :=
  le_csSup (bddAbove_coldAtOf G L hN) h

theorem hot_above_lastColdOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) {β : ℝ}
    (h : lastColdOf G L N < β) :
    1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N := by
  by_contra hle
  exact absurd (le_lastColdOf G L hN (not_lt.mp hle)) (not_le.mpr h)

/-- **Exact Bar Identity (`lastColdOf_bar`):**
    `swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N = 1 / 80` for every `(G, L)` and `N > 0`. -/
theorem lastColdOf_bar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N = 1 / 80 := by
  refine le_antisymm (lastColdOf_mem G L hN) ?_
  by_contra hlt
  have hlt' : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N < 1 / 80 := not_le.mp hlt
  have hopen : IsOpen {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
      continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (lastColdOf G L N) hlt'
  have hin : lastColdOf G L N + ε / 2 ∈ Metric.ball (lastColdOf G L N) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : lastColdOf G L N + ε / 2 - lastColdOf G L N = ε / 2 := by ring
    rw [this, abs_of_pos (by positivity)]
    linarith
  have hcold : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N + ε / 2) N < 1 / 80 :=
    hball hin
  have hhot := hot_above_lastColdOf G L hN (β := lastColdOf G L N + ε / 2) (by linarith)
  linarith

theorem lastColdOf_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    0 < lastColdOf G L N := by
  have h0 : swapDefect4D G L.carrier.wilsonPlaq 0 N < 1 / 80 := by
    rw [swapDefect4D_beta_zero]; norm_num
  have hopen : IsOpen {β : ℝ | swapDefect4D G L.carrier.wilsonPlaq β N < 1 / 80} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N)
      continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hin : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hcold : swapDefect4D G L.carrier.wilsonPlaq (ε / 2) N < 1 / 80 := hball hin
  have := le_lastColdOf G L hN hcold.le
  linarith

/-- **Universal Rung Monotonicity (`lastColdOf_le_thirteen`):**
    `lastColdOf G L N ≤ lastColdOf G L (13 * N)` for every `(G, L)` and every `N > 0`. -/
theorem lastColdOf_le_thirteen (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    lastColdOf G L N ≤ lastColdOf G L (13 * N) := by
  have h13 : 0 < 13 * N := Nat.mul_pos (by norm_num) hN
  refine csSup_le_csSup (bddAbove_coldAtOf G L h13) ⟨0, zero_mem_coldAtOf G L N⟩ fun β hβ ↦ ?_
  have hβ' : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 := hβ
  exact (Aperanton.SwapDefectEnlargement.carrier_thirteen L.carrier β N hβ').trans hβ'

/-- **Universal Far-Side Monotonicity (`lastColdOf_le_far`):**
    `lastColdOf G L N ≤ lastColdOf G L M` whenever `0 < N` and `32 * N ≤ M`. -/
theorem lastColdOf_le_far (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N M : ℕ} (hN : 0 < N) (hM : 32 * N ≤ M) :
    lastColdOf G L N ≤ lastColdOf G L M := by
  have hM_pos : 0 < M := by omega
  refine csSup_le_csSup (bddAbove_coldAtOf G L hM_pos) ⟨0, zero_mem_coldAtOf G L N⟩ fun β hβ ↦ ?_
  have hβ' : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 := hβ
  exact (Aperanton.SwapDefectEnlargement.carrier_far L.carrier β hN hβ' hM).1.trans hβ'

theorem lastColdOf_rung_monotone (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    Monotone (fun m : ℕ ↦ lastColdOf G L (rungN M m)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hsucc : rungN M (m + 1) = 13 * rungN M m := by unfold rungN; ring
  change lastColdOf G L (rungN M m) ≤ lastColdOf G L (rungN M (m + 1))
  rw [hsucc]
  exact lastColdOf_le_thirteen G L (rungN_pos hM m)

theorem general_monotone_bar_hitting_sequence (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    ∃ β : ℕ → ℝ, Monotone β ∧ (∀ m : ℕ, 0 < β m) ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β m) (rungN M m) = 1 / 80) ∧
      (∀ (m : ℕ) (b : ℝ), β m < b → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq b (rungN M m)) :=
  ⟨fun m ↦ lastColdOf G L (rungN M m),
    lastColdOf_rung_monotone G L hM,
    fun m ↦ lastColdOf_pos G L (rungN_pos hM m),
    fun m ↦ lastColdOf_bar G L (rungN_pos hM m),
    fun m b hb ↦ hot_above_lastColdOf G L (rungN_pos hM m) hb⟩

theorem general_coldWithARate_iff_lastColdOf_linear (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    (∃ c : ColdWithARate (swapDefect4D G L.carrier.wilsonPlaq), c.M = M) ↔
      ∃ (β_lo δ : ℝ), 0 < δ ∧ ∀ m : ℕ, β_lo + (m : ℝ) * δ ≤ lastColdOf G L (rungN M m) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.β_lo, c.δ, c.hδ, fun m ↦ ?_⟩
    have hcold := c.hcold m
    rw [hc] at hcold
    exact (c.hβ_lin m).trans (le_lastColdOf G L (rungN_pos hM m) hcold)
  · rintro ⟨β_lo, δ, hδ, h⟩
    exact ⟨{
      M := M
      hM := hM
      β_lo := β_lo
      δ := δ
      hδ := hδ
      β_cold := fun m ↦ lastColdOf G L (rungN M m)
      hβ_lin := h
      hcold := fun m ↦ lastColdOf_mem G L (rungN_pos hM m) }, rfl⟩

/-- Canonical `Type 0` gauge carrier `CompactNonAbelianGaugeCarrier (carrierRange L) L.repDim`
    canonically associated to any universe-polymorphic `(G, L)`. -/
def carrierRangeGaugeCarrier {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    CompactNonAbelianGaugeCarrier (carrierRange L) L.repDim where
  rep := carrierRangeRep L
  two_le_dim := L.hrepDim
  subspace_irred := carrierRangeRep_subspaceIrred L

/-- The universal rung coupling schedule `m ↦ lastColdOf G L (rungN M m)`. -/
def lastColdScheduleOf (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) : ℕ → ℝ :=
  fun m ↦ lastColdOf G L (rungN M m)

theorem cold_along_lastColdScheduleOf (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    swapDefect4D (carrierRange L) (carrierRangeGaugeCarrier L).wilsonPlaq
      (lastColdScheduleOf G L M m) (rungN M m) ≤ 1 / 80 := by
  change swapDefect4D (carrierRange L) (matrixPlaq L) (lastColdOf G L (rungN M m)) (rungN M m) ≤
    1 / 80
  rw [← swapDefect4D_eq_carrierRange L]
  exact lastColdOf_mem G L (rungN_pos hM m)

theorem bar_along_lastColdScheduleOf (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    swapDefect4D (carrierRange L) (carrierRangeGaugeCarrier L).wilsonPlaq
      (lastColdScheduleOf G L M m) (rungN M m) = 1 / 80 := by
  change swapDefect4D (carrierRange L) (matrixPlaq L) (lastColdOf G L (rungN M m)) (rungN M m) =
    1 / 80
  rw [← swapDefect4D_eq_carrierRange L]
  exact lastColdOf_bar G L (rungN_pos hM m)

/-- **Universal Slice Mass-Gap Transfer Along `lastColdScheduleOf` (`general_slice_gap_along_lastCold`):**
    For every `(G, L : IsCompactConnectedSimpleLieGroup G)`, every base side `M ≠ 0`, and every
    spacing `a_UV > 0`, the time-slice representation scheme of `carrierRangeGaugeCarrier L` along
    `lastColdScheduleOf G L M` satisfies `OSHasMassGap` with gap `(13 / 80) / (M * a_UV)`. -/
theorem general_slice_gap_along_lastCold {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap
      (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
        (lastColdScheduleOf G L M) M ha).datum.toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  RepresentationScheme.continuum_bridge_of_cold_rungs ha
    (fun β N ↦ ((carrierRangeGaugeCarrier L).interfaceICrit_swapDefect4D).hA_nonneg β N)
    (NeZero.pos M)
    (fun m ↦ cold_along_lastColdScheduleOf G L (NeZero.pos M) m)
    (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
      (lastColdScheduleOf G L M) M ha)

/-- Zero-schedule triviality fence for `carrierRangeGaugeCarrier L`: where rung defects tend to
    zero, the time-slice datum carries zero connected correlation across any `t > 0`. -/
theorem general_slice_trivial_zero_schedule {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : Aperanton.SliceFieldDatum4D.Obs (carrierRange L) M}
    (hx : x ∈ Aperanton.SliceFieldDatum4D.posAlg (carrierRange L) M) {t : ℝ} (ht : 0 < t) :
    Aperanton.SliceFieldDatum4D.ev (carrierRangeGaugeCarrier L) (fun _ : ℕ ↦ (0 : ℝ)) M ha
      (Aperanton.SliceFieldDatum4D.reflAlg x * Aperanton.SliceFieldDatum4D.transAlg t x) =
      (Aperanton.SliceFieldDatum4D.ev (carrierRangeGaugeCarrier L)
        (fun _ : ℕ ↦ (0 : ℝ)) M ha x) ^ 2 :=
  Aperanton.SliceFieldState4D.ev_trivial_of_defect_tendsto_zero
    (carrierRangeGaugeCarrier L) (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (by simp only [swapDefect4D_beta_zero]; exact tendsto_const_nhds) hx ht

end HeadlineHotAndLastCold

end

end Aperanton.SimpleLieMatrixReduction4D
