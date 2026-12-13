/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.SimpleLieKillingCasimir4D
import Aperanton.Anaklasis

/-!
# Topological `SimplyConnectedSpace` Universal Covers & 4D Wilson Pullbacks (`UC1`–`UC5`)

Serves `DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md`
(§2.4, rows `UC1`–`UC5`).

For every compact connected simple Lie group `(G, L : IsCompactConnectedSimpleLieGroup G)`, this
module constructs the opacity-hardened topological universal covering group `UnivCover L`:
1. **`UC1` (`UnivCover`, `univProj`, `univProj_ker_le_center`):** Bi-Lipschitz local logarithm
   `logH` on `ballH L (4 * chartRad0 L)`, convex radial path contractibility, pointwise group laws
   sealed behind `@[irreducible]` barriers, and sliding Hilton–Eckmann loop centrality.
2. **`UC2` (`instTopologicalSpaceUnivCover`, `instIsTopologicalGroupUnivCover`,
   `instSimplyConnectedSpaceUnivCover`):** Conjugation-invariant local exponential sheet topology,
   `[IsTopologicalGroup]`, `[T2Space]`, discrete central kernel, tautological interval homotopy
   lifting, and Mathlib `[SimplyConnectedSpace (UnivCover L)]`.
3. **`UC3` (`finite_univProj_ker`, `univCoverIsCompactConnectedSimpleLieGroup`):** Finite open-ball
   nerve generation of `(univProj L).ker`, Frobenius tent partition of unity and left-Haar
   averaging, `lieTangent_ideal_dichotomy` annihilation of real additive characters, Weyl's
   finiteness theorem, `[CompactSpace]`, `[SecondCountableTopology]`, `[BorelSpace]`, and
   `IsCompactConnectedSimpleLieGroup (UnivCover L)` with `quotientDatum.pi1Order = 1`.
4. **`UC4` (`exists_simplyConnected_universalCover_onto_group`,
   `simplyConnected_cover_of_cartanCover`):** Compact open-mapping & fiber-product identity
   component lift `univProjOntoGroup L : UnivCover L →* G` directly onto `G`, plus exact sheet
   cardinality `Nat.card p.ker = L.quotientDatum.pi1Order` for any `[SimplyConnectedSpace]`
   Cartan cover via Lagrange center duality `|π_1(G)| * |Z(G)| = |Z(G_sc)|`.
5. **`UC5` (`cover_pullback_wilsonAction4D_and_ymExpect4D_local`,
   `univCover_pullback_wilsonAction4D_and_ymExpect4D`):** Direct 4D `linkHaar4D` pushforward,
   center-sheet invariance of `wilsonAction4D` and `wilsonBoltzmann4D`, and exact
   `wilsonPartition4D` and `ymExpect4D` pullback on `T^4`.

## Scope, Attribution & Law 51 Candor

Classical attributions (`W = 0`): covering-space path-homotopy lifting, Hilton–Eckmann loop
commutativity, Pontryagin open mapping for compact Hausdorff groups, H. Weyl's theorem on the
finiteness of `π_1(G)` for compact simple Lie groups, and Lagrange center duality are classical.
The earning here is the complete, axiom-clean (`[propext, Classical.choice, Quot.sound]`),
zero-`sorry`, zero-`native_decide` Lean 4 formalization bound directly to the 4D Wilson lattice
measure (`linkHaar4D`, `wilsonAction4D`, `wilsonBoltzmann4D`, `wilsonPartition4D`, `ymExpect4D`).

What is NOT proved here: `(UNB)` (`EventuallyUnboundedCold`), `hoffB`, `hv_floor`, `hrot`,
`hUrsell4_lb`, or any inhabitant of `GroundedYangMills4D` or `ClayCompleteYangMills4D`. The
four-dimensional continuum Yang–Mills mass gap is not proved here.

## What this file does not prove

* The topological statement of this file is the instance `SimplyConnectedSpace (UnivCover L)`.
  The equality `(univCoverIsCompactConnectedSimpleLieGroup L).quotientDatum.pi1Order = 1` is not a
  second theorem about the cover: it holds by the definition of the datum.
* The quotient datum of the cover is `canonicalSimplyConnectedDatum c`, built from the order `c` of
  the centre of `UnivCover L` alone: its root is `typeG2` when `c = 1` and `typeA (c - 1)`
  otherwise, with `pi1Order := 1`. That root is a stand-in chosen so that the count of the centre
  holds. It is
  not the Lie type of the group: the cover of a group of type `B₂` (centre of order two) is recorded
  with the root `typeA 1`. Nothing that reads `quotientDatum.root` of the cover (rank, dimension,
  dual Coxeter number) reads a fact about the cover.
* The reason is in the structure `IsCompactConnectedSimpleLieGroup`: it ties `quotientDatum` to the
  group only through the order of the centre (`hCenter_card` and `hquot`). The root type and
  `pi1Order` of a datum are therefore labels. A hypothesis `L.quotientDatum.pi1Order = 1` does not
  say that `G` is simply connected; the hypothesis that says it is `SimplyConnectedSpace G`.
* The order of the kernel of `univProjOntoGroup L` is not computed here.
  `simplyConnected_cover_of_cartanCover` gives `Nat.card p.ker = L.quotientDatum.pi1Order` for a
  cover whose datum has the root of `L` (`hroot`) and whose centre is finite by its own structure.
  For `UnivCover L` the equality of roots `hroot` is not proved, by the point above.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

namespace Aperanton.PathHomotopyUniversalCover4D

open Filter Set Topology MeasureTheory Finset unitInterval
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D

noncomputable section

section UnivCoverConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-!
## Section 1: Local Exponential Ball, Logarithm, & Convex Path Contractibility
-/

/-- Positive local surjectivity threshold `δ₀(L) > 0` from `exists_ball_subset_exp_lieTangent`. -/
def expSurjDelta : ℝ :=
  Classical.choose (exists_ball_subset_exp_lieTangent (carrierRange L) (isClosed_carrierRange L))

lemma expSurjDelta_pos : 0 < expSurjDelta L :=
  (Classical.choose_spec
    (exists_ball_subset_exp_lieTangent (carrierRange L) (isClosed_carrierRange L))).1

lemma expSurjDelta_spec (h : carrierRange L)
    (hh : frobNorm (h.1.1 - 1) < expSurjDelta L) :
    ∃ (P : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (hP : P ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)),
      frobNorm P ≤ 2 * frobNorm (h.1.1 - 1) ∧
      h.1 = expUnitary P hP.1 :=
  (Classical.choose_spec
    (exists_ball_subset_exp_lieTangent (carrierRange L) (isClosed_carrierRange L))).2 h.1 h.2 hh

attribute [irreducible] expSurjDelta

/-- Canonical small radius `r₀(L) := min (expSurjDelta L / 8) (1 / 100)` (`0 < r₀ ≤ 1 / 100`). -/
def chartRad0 : ℝ := min (expSurjDelta L / 8) (1 / 100)

/-- Sheet radius `r₁(L) := chartRad0 L / 4` (`0 < r₁ ≤ 1 / 400`). -/
def sheetRad1 : ℝ := chartRad0 L / 4

/-- Nerve radius `r_nerve(L) := sheetRad1 L / 3` (`3 * r_nerve = sheetRad1 L`). -/
def nerveRad : ℝ := sheetRad1 L / 3

lemma chartRad0_pos : 0 < chartRad0 L :=
  lt_min (div_pos (expSurjDelta_pos L) (by norm_num)) (by norm_num)

lemma chartRad0_le_hundredth : chartRad0 L ≤ 1 / 100 := min_le_right _ _

lemma four_chartRad0_lt_delta : 4 * chartRad0 L < expSurjDelta L := by
  have hle : chartRad0 L ≤ expSurjDelta L / 8 := min_le_left _ _
  have hpos : 0 < expSurjDelta L := expSurjDelta_pos L
  linarith

lemma sheetRad1_pos : 0 < sheetRad1 L := div_pos (chartRad0_pos L) (by norm_num)

lemma sheetRad1_le_chartRad0 : sheetRad1 L ≤ chartRad0 L := by
  unfold sheetRad1; linarith [chartRad0_pos L]

lemma sheetRad1_le_four_chartRad0 : sheetRad1 L ≤ 4 * chartRad0 L := by
  unfold sheetRad1; linarith [chartRad0_pos L]

lemma nerveRad_pos : 0 < nerveRad L := div_pos (sheetRad1_pos L) (by norm_num)

lemma nerveRad_le_sheetRad1 : nerveRad L ≤ sheetRad1 L := by
  unfold nerveRad; linarith [sheetRad1_pos L]

/-- Frobenius distance to `1` on `carrierRange L`. -/
def distOneH (h : carrierRange L) : ℝ :=
  frobNorm (h.1.1 - 1)

lemma continuous_distOneH : Continuous (distOneH L) :=
  continuous_frobNorm.comp
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)

@[simp] lemma distOneH_one : distOneH L 1 = 0 := by
  unfold distOneH; change frobNorm ((1 : Matrix _ _ ℂ) - 1) = 0; simp

lemma distOneH_nonneg (h : carrierRange L) : 0 ≤ distOneH L h := frobNorm_nonneg _

lemma distOneH_inv (h : carrierRange L) : distOneH L h⁻¹ = distOneH L h := by
  unfold distOneH
  have hsub : (h⁻¹).1.1 - 1 = (h.1.1 - 1)ᴴ := by
    change h.1.1ᴴ - 1 = (h.1.1 - 1)ᴴ
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [hsub, frobNorm_conjTranspose]

lemma distOneH_mul_le (h₁ h₂ : carrierRange L) :
    distOneH L (h₁ * h₂) ≤ distOneH L h₁ + distOneH L h₂ := by
  unfold distOneH
  have hmul : (h₁ * h₂).1.1 - 1 = (h₁.1.1 - 1) * h₂.1.1 + (h₂.1.1 - 1) := by
    change h₁.1.1 * h₂.1.1 - 1 = (h₁.1.1 - 1) * h₂.1.1 + (h₂.1.1 - 1)
    rw [Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel]
  rw [hmul]
  calc frobNorm ((h₁.1.1 - 1) * h₂.1.1 + (h₂.1.1 - 1))
      ≤ frobNorm ((h₁.1.1 - 1) * h₂.1.1) + frobNorm (h₂.1.1 - 1) := frobNorm_add_le _ _
    _ = frobNorm (h₁.1.1 - 1) + frobNorm (h₂.1.1 - 1) := by
        rw [frobNorm_unitary_mul_right (h₁.1.1 - 1) h₂.1]

lemma distOneH_conj (g u : carrierRange L) :
    distOneH L (g * u * g⁻¹) = distOneH L u := by
  unfold distOneH
  have hconj : (g * u * g⁻¹).1.1 - 1 = g.1.1 * (u.1.1 - 1) * (g⁻¹).1.1 := by
    change g.1.1 * u.1.1 * g.1.1ᴴ - 1 = g.1.1 * (u.1.1 - 1) * g.1.1ᴴ
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      unitary_mul_conjTranspose_self g.1]
  rw [hconj, frobNorm_unitary_mul_right (g.1.1 * (u.1.1 - 1)) (g⁻¹).1,
    frobNorm_unitary_mul_left g.1 (u.1.1 - 1)]

/-- Open Frobenius ball `{h : carrierRange L | distOneH L h < r}`. -/
def ballH (r : ℝ) : Set (carrierRange L) := {h : carrierRange L | distOneH L h < r}

lemma ballH_mono {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) {h : carrierRange L} (hh : h ∈ ballH L r₁) :
    h ∈ ballH L r₂ :=
  lt_of_lt_of_le hh hle

lemma isOpen_ballH (r : ℝ) : IsOpen (ballH L r) :=
  isOpen_lt (continuous_distOneH L) continuous_const

lemma one_mem_ballH {r : ℝ} (hr : 0 < r) : (1 : carrierRange L) ∈ ballH L r := by
  change distOneH L 1 < r; simpa using hr

lemma inv_mem_ballH {r : ℝ} {h : carrierRange L} (hh : h ∈ ballH L r) :
    h⁻¹ ∈ ballH L r := by
  change distOneH L h⁻¹ < r; rwa [distOneH_inv]

lemma mul_mem_ballH {r₁ r₂ : ℝ} {h₁ h₂ : carrierRange L}
    (hh₁ : h₁ ∈ ballH L r₁) (hh₂ : h₂ ∈ ballH L r₂) :
    h₁ * h₂ ∈ ballH L (r₁ + r₂) :=
  (distOneH_mul_le L h₁ h₂).trans_lt (add_lt_add hh₁ hh₂)

lemma mul_mem_ball4_of_sheetRad1 {u v : carrierRange L}
    (hu : u ∈ ballH L (sheetRad1 L)) (hv : v ∈ ballH L (sheetRad1 L)) :
    u * v ∈ ballH L (4 * chartRad0 L) :=
  ballH_mono L (by unfold sheetRad1; linarith [chartRad0_pos L]) (mul_mem_ballH L hu hv)

lemma conj_mem_ballH {r : ℝ} (g : carrierRange L) {u : carrierRange L} (hu : u ∈ ballH L r) :
    g * u * g⁻¹ ∈ ballH L r := by
  change distOneH L (g * u * g⁻¹) < r; rwa [distOneH_conj]

/-- Exponential map `expH L : lieTangent (carrierRange L) → carrierRange L`. -/
def expH (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) : carrierRange L :=
  ⟨expUnitary X.1 X.2.1, lieTangent_exp_one_mem X.2⟩

@[simp] lemma expH_zero : expH L 0 = 1 := by
  apply Subtype.ext; exact expUnitary_zero

lemma expH_neg (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    expH L (-X) = (expH L X)⁻¹ := by
  apply Subtype.ext
  exact expUnitary_neg X.1 X.2.1

lemma continuous_expH :
    Continuous (expH L) := by
  have hind : Topology.IsInducing
      (fun h : carrierRange L ↦ (h.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  exact continuous_matrix_exp.comp continuous_subtype_val

lemma continuous_expH_of_matrix {Y : Type*} [TopologicalSpace Y]
    (f : Y → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hf : Continuous (fun y ↦ (f y).1)) :
    Continuous (fun y ↦ expH L (f y)) := by
  have hind : Topology.IsInducing
      (fun h : carrierRange L ↦ (h.1.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  exact continuous_matrix_exp.comp hf

lemma expH_conj (g : carrierRange L)
    (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    g * expH L X * g⁻¹ =
      expH L ⟨g.1.1 * X.1 * g.1.1ᴴ, lieTangent_ad_mem g.2 X.2⟩ := by
  apply Subtype.ext; apply Subtype.ext
  change g.1.1 * NormedSpace.exp X.1 * g.1.1ᴴ = NormedSpace.exp (g.1.1 * X.1 * g.1.1ᴴ)
  have hsmul : g.1.1 * X.1 * g.1.1ᴴ =
      (unitOfUnitary g.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * X.1 *
        ((unitOfUnitary g.1)⁻¹ : (Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ˣ) := rfl
  rw [hsmul, Matrix.exp_units_conj]; rfl

lemma expH_coe_mat (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    (expH L X).1.1 = NormedSpace.exp X.1 := rfl

lemma expH_coe_unitary (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    (expH L X).1 = expUnitary X.1 X.2.1 := rfl

attribute [irreducible] expH

/-- Unique local logarithm `logH L h` on `ballH L (4 * chartRad0 L)`. -/
lemma exists_unique_log_on_ball4 {h : carrierRange L} (hh : h ∈ ballH L (4 * chartRad0 L)) :
    ∃ (X : lieTangent (carrierRange L) (isClosed_carrierRange L)),
      frobNorm X.1 ≤ 2 * distOneH L h ∧
      frobNorm X.1 ≤ 1 / 10 ∧
      expH L X = h := by
  have hlt : distOneH L h < expSurjDelta L := lt_trans hh (four_chartRad0_lt_delta L)
  obtain ⟨P, hP, hPle, heq⟩ := expSurjDelta_spec L h hlt
  have h10 : frobNorm P ≤ 1 / 10 := by
    have h4 : distOneH L h < 4 * (1 / 100) :=
      lt_of_lt_of_le hh (mul_le_mul_of_nonneg_left (chartRad0_le_hundredth L) (by norm_num))
    change frobNorm (h.1.1 - 1) < 4 * (1 / 100) at h4
    linarith
  exact ⟨⟨P, hP⟩, hPle, h10, Subtype.ext ((expH_coe_unitary L ⟨P, hP⟩).trans heq.symm)⟩

lemma expH_inj_tenth {X Y : lieTangent (carrierRange L) (isClosed_carrierRange L)}
    (hX : frobNorm X.1 ≤ 1 / 10) (hY : frobNorm Y.1 ≤ 1 / 10)
    (heq : expH L X = expH L Y) : X = Y := by
  have hmat : NormedSpace.exp X.1 = NormedSpace.exp Y.1 :=
    (expH_coe_mat L X).symm.trans
      ((congrArg (fun u : carrierRange L ↦ u.1.1) heq).trans (expH_coe_mat L Y))
  have hlip := (exp_biLipschitz_tenth hX hY).1
  rw [hmat, sub_self, frobNorm_zero] at hlip
  have h0 : frobNorm (X.1 - Y.1) = 0 :=
    le_antisymm (by linarith) (frobNorm_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (frobNorm_eq_zero.mp h0))

/-- Local logarithm `logH L h hh : lieTangent (carrierRange L)` on
`ballH L (4 * chartRad0 L)`. -/
def logH (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) :
    lieTangent (carrierRange L) (isClosed_carrierRange L) :=
  Classical.choose (exists_unique_log_on_ball4 L hh)

lemma logH_spec (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) :
    frobNorm (logH L h hh).1 ≤ 2 * distOneH L h ∧
    frobNorm (logH L h hh).1 ≤ 1 / 10 ∧
    expH L (logH L h hh) = h :=
  Classical.choose_spec (exists_unique_log_on_ball4 L hh)

attribute [irreducible] logH

lemma logH_eq_of_expH {h : carrierRange L} (hh : h ∈ ballH L (4 * chartRad0 L))
    {X : lieTangent (carrierRange L) (isClosed_carrierRange L)}
    (hX : frobNorm X.1 ≤ 1 / 10) (hexp : expH L X = h) :
    logH L h hh = X :=
  expH_inj_tenth L (logH_spec L h hh).2.1 hX ((logH_spec L h hh).2.2.trans hexp.symm)

lemma logH_one :
    logH L 1 (one_mem_ballH L (mul_pos (by norm_num) (chartRad0_pos L))) = 0 :=
  logH_eq_of_expH L _ (by simp) (expH_zero L)

lemma logH_lip {h₁ h₂ : carrierRange L}
    (hh₁ : h₁ ∈ ballH L (4 * chartRad0 L)) (hh₂ : h₂ ∈ ballH L (4 * chartRad0 L)) :
    frobNorm ((logH L h₁ hh₁).1 - (logH L h₂ hh₂).1) ≤
      2 * frobNorm (h₁.1.1 - h₂.1.1) := by
  have hbi := (exp_biLipschitz_tenth (logH_spec L h₁ hh₁).2.1 (logH_spec L h₂ hh₂).2.1).1
  have he₁ : NormedSpace.exp (logH L h₁ hh₁).1 = h₁.1.1 :=
    (expH_coe_mat L _).symm.trans
      (congrArg (fun u : carrierRange L ↦ u.1.1) (logH_spec L h₁ hh₁).2.2)
  have he₂ : NormedSpace.exp (logH L h₂ hh₂).1 = h₂.1.1 :=
    (expH_coe_mat L _).symm.trans
      (congrArg (fun u : carrierRange L ↦ u.1.1) (logH_spec L h₂ hh₂).2.2)
  rw [he₁, he₂] at hbi
  linarith

lemma continuous_logH_on_ball4 :
    Continuous (fun x : ballH L (4 * chartRad0 L) ↦ logH L x.1 x.2) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  rw [continuous_iff_continuousAt]
  intro x₀
  apply tendsto_matrix_of_tendsto_frobNorm
  have hmat : Tendsto (fun x : ballH L (4 * chartRad0 L) ↦
      2 * frobNorm (x.1.1.1 - x₀.1.1.1)) (𝓝 x₀) (𝓝 0) := by
    have h0 : Tendsto (fun x : ballH L (4 * chartRad0 L) ↦
        x.1.1.1) (𝓝 x₀) (𝓝 x₀.1.1.1) :=
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_subtype_val).tendsto x₀
    have hm := (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_frobNorm_of_tendsto_matrix h0)
    rwa [mul_zero] at hm
  exact squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun x ↦ logH_lip L x.2 x₀.2) hmat

/-- Canonical radial exponential path `localPath L h hh : Path 1 h` on
`ballH L (4 * chartRad0 L)`. -/
def localPath (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) :
    Path (1 : carrierRange L) h where
  toFun t := expH L ((t : ℝ) • logH L h hh)
  continuous_toFun :=
    continuous_expH_of_matrix L (fun t : I ↦ (t : ℝ) • logH L h hh)
      (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp [(logH_spec L h hh).2.2]

lemma localPath_one :
    localPath L 1 (one_mem_ballH L (mul_pos (by norm_num) (chartRad0_pos L))) = Path.refl 1 := by
  ext t; simp [localPath, logH_one]

lemma distOneH_localPath_le (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) (t : I) :
    distOneH L (localPath L h hh t) ≤ 3 * distOneH L h := by
  unfold distOneH localPath
  let X := logH L h hh
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hX10 : frobNorm ((t : ℝ) • X.1) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_left (frobNorm_nonneg _) ht1).trans (logH_spec L h hh).2.1
  have hzero10 : frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ≤ 1 / 10 := by
    rw [frobNorm_zero]; norm_num
  have hbi := (exp_biLipschitz_tenth hX10 hzero10).2
  rw [NormedSpace.exp_zero, sub_zero, frobNorm_smul, abs_of_nonneg ht0] at hbi
  have hXle : frobNorm X.1 ≤ 2 * distOneH L h := (logH_spec L h hh).1
  have htX : (t : ℝ) * frobNorm X.1 ≤ frobNorm X.1 :=
    mul_le_of_le_one_left (frobNorm_nonneg _) ht1
  have hcoe : (((t : ℝ) • X).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = (t : ℝ) • X.1 := rfl
  change frobNorm ((expH L ((t : ℝ) • X)).1.1 - 1) ≤ 3 * distOneH L h
  rw [expH_coe_mat, hcoe]
  calc frobNorm (NormedSpace.exp ((t : ℝ) • X.1) - 1)
      ≤ 3 / 2 * ((t : ℝ) * frobNorm X.1) := hbi
    _ ≤ 3 / 2 * frobNorm X.1 := mul_le_mul_of_nonneg_left htX (by norm_num)
    _ ≤ 3 / 2 * (2 * distOneH L h) := mul_le_mul_of_nonneg_left hXle (by norm_num)
    _ = 3 * distOneH L h := by ring

/-- **Convex Path Contractibility in `ballH L (4 * chartRad0 L)`:**
Every path `γ : Path 1 h` lying inside `ballH L (4 * chartRad0 L)` is homotopic rel `{0, 1}` to
`localPath L h hh` via straight-line interpolation in `lieTangent (carrierRange L)`. -/
lemma path_homotopic_localPath_of_mem_ball4 {h : carrierRange L}
    (hh : h ∈ ballH L (4 * chartRad0 L))
    (γ : Path (1 : carrierRange L) h)
    (hγ : ∀ t : I, γ t ∈ ballH L (4 * chartRad0 L)) :
    Path.Homotopic γ (localPath L h hh) := by
  let γ_sub : I → ballH L (4 * chartRad0 L) := fun t ↦ ⟨γ t, hγ t⟩
  have hγ_sub_cont : Continuous γ_sub := γ.continuous.subtype_mk hγ
  let L_path : I → lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    fun t ↦ logH L (γ t) (hγ t)
  have hL_cont : Continuous L_path := (continuous_logH_on_ball4 L).comp hγ_sub_cont
  have hL0 : L_path 0 = 0 := by
    dsimp only [L_path]
    refine logH_eq_of_expH L (hγ 0) (by rw [Submodule.coe_zero, frobNorm_zero]; norm_num) ?_
    rw [expH_zero, γ.source]
  have hL1 : L_path 1 = logH L h hh := by
    dsimp only [L_path]
    exact logH_eq_of_expH L (hγ 1) (logH_spec L h hh).2.1
      ((logH_spec L h hh).2.2.trans γ.target.symm)
  let H_lie : I × I → lieTangent (carrierRange L) (isClosed_carrierRange L) := fun p ↦
    (1 - (p.1 : ℝ)) • L_path p.2 + (p.1 : ℝ) • ((p.2 : ℝ) • logH L h hh)
  let H_fun : I × I → carrierRange L := fun p ↦ expH L (H_lie p)
  have hH_cont : Continuous H_fun := by
    refine continuous_expH_of_matrix L H_lie ?_
    have hL_mat : Continuous (fun p : I × I ↦ (L_path p.2).1) :=
      (continuous_subtype_val.comp hL_cont).comp continuous_snd
    have hc1 : Continuous (fun p : I × I ↦ (1 : ℝ) - (p.1 : ℝ)) :=
      (continuous_const : Continuous fun _ : I × I ↦ (1 : ℝ)).sub
        (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous (fun p : I × I ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc3 : Continuous (fun p : I × I ↦ (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hX_const : Continuous (fun _ : I × I ↦ (logH L h hh).1) := continuous_const
    change Continuous (fun p : I × I ↦
      (1 - (p.1 : ℝ)) • (L_path p.2).1 + (p.1 : ℝ) • ((p.2 : ℝ) • (logH L h hh).1))
    exact (hc1.smul hL_mat).add (hc2.smul (hc3.smul hX_const))
  have hH0 : ∀ t : I, H_fun (0, t) = γ t := fun t ↦ by
    dsimp only [H_fun, H_lie]
    rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact (logH_spec L (γ t) (hγ t)).2.2
  have hH1 : ∀ t : I, H_fun (1, t) = localPath L h hh t := fun t ↦ by
    change expH L ((1 - ((1 : I) : ℝ)) • L_path t + ((1 : I) : ℝ) • ((t : ℝ) • logH L h hh)) =
      expH L ((t : ℝ) • logH L h hh)
    rw [Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  have hHp : ∀ (s t : I), t ∈ ({0, 1} : Set I) → H_fun (s, t) = γ t := fun s t ht ↦ by
    rcases ht with rfl | ht1
    · change expH L ((1 - (s : ℝ)) • L_path 0 + (s : ℝ) • (((0 : I) : ℝ) • logH L h hh)) = γ 0
      rw [hL0, smul_zero, Icc.coe_zero, zero_smul, smul_zero, add_zero, expH_zero, γ.source]
    · rw [Set.mem_singleton_iff] at ht1; subst t
      change expH L ((1 - (s : ℝ)) • L_path 1 + (s : ℝ) • (((1 : I) : ℝ) • logH L h hh)) = γ 1
      rw [Icc.coe_one, one_smul, hL1, ← add_smul, sub_add_cancel, one_smul,
        (logH_spec L h hh).2.2, γ.target]
  exact ⟨{
    toFun := H_fun
    continuous_toFun := hH_cont
    map_zero_left := hH0
    map_one_left := hH1
    prop' := hHp
  }⟩

end UnivCoverConstruction

/-!
## Section 2: Path-Connectedness of `carrierRange L` & Group Structure on `UnivCover L`
-/

/-- Pointwise product of two paths in a topological group. -/
private def pathMul {H₀ : Type*} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    {a₁ b₁ a₂ b₂ : H₀} (p : Path a₁ b₁) (q : Path a₂ b₂) : Path (a₁ * a₂) (b₁ * b₂) where
  toFun t := p t * q t
  continuous_toFun := p.continuous.mul q.continuous
  source' := by rw [p.source, q.source]
  target' := by rw [p.target, q.target]

/-- Pointwise inverse of a path in a topological group. -/
private def pathInv {H₀ : Type*} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    {a b : H₀} (p : Path a b) : Path a⁻¹ b⁻¹ where
  toFun t := (p t)⁻¹
  continuous_toFun := p.continuous.inv
  source' := by rw [p.source]
  target' := by rw [p.target]

/-- Pointwise product of two path homotopies in a topological group. -/
private def pathHomotopyMul {H₀ : Type*} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
    {a₁ b₁ a₂ b₂ : H₀} {p₁ p₂ : Path a₁ b₁} {q₁ q₂ : Path a₂ b₂}
    (Fp : Path.Homotopy p₁ p₂) (Fq : Path.Homotopy q₁ q₂) :
    Path.Homotopy (pathMul p₁ q₁) (pathMul p₂ q₂) where
  toFun x := Fp x * Fq x
  continuous_toFun := Fp.continuous.mul Fq.continuous
  map_zero_left t := by simp [pathMul]
  map_one_left t := by simp [pathMul]
  prop' s t ht := by
    rcases ht with rfl | ht1
    · simp [pathMul]
    · rw [Set.mem_singleton_iff] at ht1; subst ht1; simp [pathMul]

private lemma pathHomotopic_mul {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    [IsTopologicalGroup H₀] {a₁ b₁ a₂ b₂ : H₀} {p₁ p₂ : Path a₁ b₁} {q₁ q₂ : Path a₂ b₂}
    (hp : Path.Homotopic p₁ p₂) (hq : Path.Homotopic q₁ q₂) :
    Path.Homotopic (pathMul p₁ q₁) (pathMul p₂ q₂) :=
  hp.map2 pathHomotopyMul hq

private lemma pathHomotopic_inv {H₀ : Type*} [Group H₀] [TopologicalSpace H₀]
    [IsTopologicalGroup H₀] {a b : H₀} {p₁ p₂ : Path a b} (hp : Path.Homotopic p₁ p₂) :
    Path.Homotopic (pathInv p₁) (pathInv p₂) := by
  obtain ⟨F⟩ := hp
  exact ⟨{
    toFun := fun x ↦ (F x)⁻¹
    continuous_toFun := F.continuous.inv
    map_zero_left := fun t ↦ by simp [pathInv]
    map_one_left := fun t ↦ by simp [pathInv]
    prop' := fun s t ht ↦ by
      rcases ht with rfl | ht1
      · simp [pathInv]
      · rw [Set.mem_singleton_iff] at ht1; subst ht1; simp [pathInv]
  }⟩

section UnivCoverConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- `carrierRange L` is path-connected (`Subgroup.closure (ballH L (4 * chartRad0 L)) = ⊤`). -/
instance instPathConnectedSpaceCarrierRange : PathConnectedSpace (carrierRange L) := by
  have hr4 : 0 < 4 * chartRad0 L := mul_pos (by norm_num) (chartRad0_pos L)
  let J : Subgroup (carrierRange L) :=
    { carrier := {h | Joined 1 h}
      one_mem' := Joined.refl 1
      mul_mem' := fun {a b} ⟨pa⟩ ⟨pb⟩ ↦ ⟨(pathMul pa pb).cast (one_mul 1).symm rfl⟩
      inv_mem' := fun {a} ⟨pa⟩ ↦ ⟨(pathInv pa).cast inv_one.symm rfl⟩ }
  have hnhds : ballH L (4 * chartRad0 L) ∈ 𝓝 (1 : carrierRange L) :=
    (isOpen_ballH L _).mem_nhds (one_mem_ballH L hr4)
  have htop : Subgroup.closure (ballH L (4 * chartRad0 L)) = ⊤ :=
    subgroup_closure_eq_top_of_mem_nhds_one hnhds
  have hle : Subgroup.closure (ballH L (4 * chartRad0 L)) ≤ J :=
    (Subgroup.closure_le J).mpr fun h hh ↦ ⟨localPath L h hh⟩
  rw [htop] at hle
  exact {
    nonempty := ⟨1⟩
    joined := fun x y ↦ (hle (Subgroup.mem_top x)).symm.trans (hle (Subgroup.mem_top y))
  }

/-- **Topological Universal Covering Group `UnivCover L`:**
Elements are pairs `(endpoint, cls)` where `endpoint : carrierRange L` and
`cls : Path.Homotopic.Quotient 1 endpoint` is a homotopy class of paths from `1` to `endpoint`. -/
structure UnivCover : Type where
  endpoint : carrierRange L
  cls : Path.Homotopic.Quotient (1 : carrierRange L) endpoint

lemma univCover_ext {x y : UnivCover L} (he : x.endpoint = y.endpoint) (hc : HEq x.cls y.cls) :
    x = y := by
  cases x; cases y; cases he; cases eq_of_heq hc; rfl

/-- Pointwise multiplication on `UnivCover L`. -/
def univMul (x y : UnivCover L) : UnivCover L where
  endpoint := x.endpoint * y.endpoint
  cls := Quotient.map₂
    (fun (p : Path (1 : carrierRange L) x.endpoint) (q : Path (1 : carrierRange L) y.endpoint) ↦
      (pathMul p q).cast (one_mul 1).symm rfl)
    (fun _ _ hp _ _ hq ↦ Path.Homotopic.pathCast (pathHomotopic_mul hp hq) (one_mul 1).symm rfl)
    x.cls y.cls

/-- Pointwise identity on `UnivCover L`. -/
def univOne : UnivCover L where
  endpoint := 1
  cls := Path.Homotopic.Quotient.refl 1

/-- Pointwise inverse on `UnivCover L`. -/
def univInv (x : UnivCover L) : UnivCover L where
  endpoint := x.endpoint⁻¹
  cls := Quotient.map
    (fun (p : Path (1 : carrierRange L) x.endpoint) ↦ (pathInv p).cast inv_one.symm rfl)
    (fun _ _ hp ↦ Path.Homotopic.pathCast (pathHomotopic_inv hp) inv_one.symm rfl)
    x.cls

instance instGroupUnivCover : Group (UnivCover L) where
  mul := univMul L
  one := univOne L
  inv := univInv L
  mul_assoc a b c := by
    rcases a with ⟨ha, ca⟩; rcases b with ⟨hb, cb⟩; rcases c with ⟨hc, cc⟩
    induction ca using Path.Homotopic.Quotient.ind with | mk pa =>
    induction cb using Path.Homotopic.Quotient.ind with | mk pb =>
    induction cc using Path.Homotopic.Quotient.ind with | mk pc =>
    refine univCover_ext L (mul_assoc ha hb hc) ?_
    exact Path.Homotopic.hpath_hext fun t ↦ mul_assoc (pa t) (pb t) (pc t)
  one_mul a := by
    rcases a with ⟨ha, ca⟩
    induction ca using Path.Homotopic.Quotient.ind with | mk pa =>
    refine univCover_ext L (one_mul ha) ?_
    exact Path.Homotopic.hpath_hext fun t ↦ one_mul (pa t)
  mul_one a := by
    rcases a with ⟨ha, ca⟩
    induction ca using Path.Homotopic.Quotient.ind with | mk pa =>
    refine univCover_ext L (mul_one ha) ?_
    exact Path.Homotopic.hpath_hext fun t ↦ mul_one (pa t)
  inv_mul_cancel a := by
    rcases a with ⟨ha, ca⟩
    induction ca using Path.Homotopic.Quotient.ind with | mk pa =>
    refine univCover_ext L (inv_mul_cancel ha) ?_
    exact Path.Homotopic.hpath_hext fun t ↦ inv_mul_cancel (pa t)

@[simp] lemma univCover_one_endpoint : (1 : UnivCover L).endpoint = 1 := rfl
@[simp] lemma univCover_mul_endpoint (x y : UnivCover L) :
    (x * y).endpoint = x.endpoint * y.endpoint := rfl
@[simp] lemma univCover_inv_endpoint (x : UnivCover L) :
    (x⁻¹).endpoint = x.endpoint⁻¹ := rfl

/-- Canonical covering group homomorphism `univProj L : UnivCover L →* carrierRange L`. -/
def univProj : UnivCover L →* carrierRange L where
  toFun := UnivCover.endpoint
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma univProj_apply (x : UnivCover L) : univProj L x = x.endpoint := rfl

lemma surjective_univProj : Function.Surjective (univProj L) := by
  intro h
  obtain ⟨p⟩ := PathConnectedSpace.joined (1 : carrierRange L) h
  exact ⟨⟨h, Path.Homotopic.Quotient.mk p⟩, rfl⟩

end UnivCoverConstruction

/-!
## Section 3: Sliding Hilton–Eckmann Homotopy (`univProj.ker ≤ Subgroup.center (UnivCover L)`)
-/

private def slideAlpha (s t : I) : I :=
  ⟨min 1 ((1 + (s : ℝ)) * (t : ℝ)),
    le_min zero_le_one (mul_nonneg (by linarith [s.2.1]) t.2.1),
    min_le_left _ _⟩

private def slideUpper (s t : I) : I :=
  ⟨max 0 ((1 + (s : ℝ)) * (t : ℝ) - (s : ℝ)),
    le_max_left _ _,
    max_le zero_le_one (by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2])⟩

private lemma continuous_slideAlpha : Continuous (fun p : I × I ↦ slideAlpha p.1 p.2) :=
  (continuous_const.min
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private lemma continuous_slideUpper : Continuous (fun p : I × I ↦ slideUpper p.1 p.2) :=
  (continuous_const.max
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).sub
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _

section UnivCoverConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **Hilton–Eckmann Centrality (`univProj_ker_le_center`):**
Every loop class `z ∈ (univProj L).ker` commutes with every element of `UnivCover L`. -/
theorem univProj_ker_le_center : (univProj L).ker ≤ Subgroup.center (UnivCover L) := by
  rintro ⟨hz, cz⟩ hz_ker
  have hz1 : hz = 1 := hz_ker
  subst hz1
  rw [Subgroup.mem_center_iff]
  rintro ⟨hx, cx⟩
  induction cz using Path.Homotopic.Quotient.ind with | mk ω =>
  induction cx using Path.Homotopic.Quotient.ind with | mk p =>
  refine univCover_ext L (by simp) ?_
  -- Slide `p * ω` to `t ≤ 1/2 ↦ ω(2t)`, `t ≥ 1/2 ↦ p(2t - 1)`, then unslide to `ω * p`.
  let midPath : Path (1 : carrierRange L) hx := {
    toFun := fun t ↦ p (slideUpper 1 t) * ω (slideAlpha 1 t)
    continuous_toFun :=
      (p.continuous.comp (continuous_slideUpper.comp (Continuous.prodMk_right 1))).mul
      (ω.continuous.comp (continuous_slideAlpha.comp (Continuous.prodMk_right 1)))
    source' := by
      have hb : slideUpper 1 0 = 0 := Subtype.ext (by simp [slideUpper])
      have ha : slideAlpha 1 0 = 0 := Subtype.ext (by simp [slideAlpha])
      rw [hb, ha, p.source, ω.source, one_mul]
    target' := by
      have hb : slideUpper 1 1 = 1 := Subtype.ext (by simp [slideUpper])
      have ha : slideAlpha 1 1 = 1 := Subtype.ext (by simp [slideAlpha])
      rw [hb, ha, p.target, ω.target, mul_one]
  }
  have h1 : Path.Homotopic ((pathMul p ω).cast (one_mul 1).symm (mul_one hx).symm) midPath := by
    refine ⟨{
      toFun := fun q : I × I ↦ p (slideUpper q.1 q.2) * ω (slideAlpha q.1 q.2)
      continuous_toFun := (p.continuous.comp continuous_slideUpper).mul
        (ω.continuous.comp continuous_slideAlpha)
      map_zero_left := fun t ↦ by
        have hb : slideUpper 0 t = t := Subtype.ext (by
          simp only [slideUpper, Icc.coe_zero, add_zero, one_mul, sub_zero]
          exact max_eq_right t.2.1)
        have ha : slideAlpha 0 t = t := Subtype.ext (by
          simp only [slideAlpha, Icc.coe_zero, add_zero, one_mul]
          exact min_eq_right t.2.2)
        simp [pathMul, hb, ha]
      map_one_left := fun t ↦ rfl
      prop' := fun s t ht ↦ by
        rcases ht with rfl | ht1
        · have hb : slideUpper s 0 = 0 := Subtype.ext (by
            simp only [slideUpper, Icc.coe_zero, mul_zero, zero_sub]
            exact max_eq_left (by linarith [s.2.1]))
          have ha : slideAlpha s 0 = 0 := Subtype.ext (by simp [slideAlpha])
          simp [hb, ha]
        · rw [Set.mem_singleton_iff] at ht1; subst ht1
          have hb : slideUpper s 1 = 1 := Subtype.ext (by simp [slideUpper])
          have ha : slideAlpha s 1 = 1 := Subtype.ext (by
            simp only [slideAlpha, Icc.coe_one, mul_one]
            exact min_eq_left (by linarith [s.2.1]))
          simp [hb, ha]
    }⟩
  have hmid_eq : ∀ t : I, midPath t = ω (slideAlpha 1 t) * p (slideUpper 1 t) := by
    intro t
    change p (slideUpper 1 t) * ω (slideAlpha 1 t) = ω (slideAlpha 1 t) * p (slideUpper 1 t)
    rcases le_total ((t : ℝ)) (1 / 2) with hle | hge
    · have hb : slideUpper 1 t = 0 := Subtype.ext (by
        simp only [slideUpper, Icc.coe_one, Icc.coe_zero]
        exact max_eq_left (by linarith))
      rw [hb, p.source, one_mul, mul_one]
    · have ha : slideAlpha 1 t = 1 := Subtype.ext (by
        simp only [slideAlpha, Icc.coe_one]
        exact min_eq_left (by linarith))
      rw [ha, ω.target, one_mul, mul_one]
  have h2 : Path.Homotopic midPath ((pathMul ω p).cast (one_mul 1).symm (one_mul hx).symm) := by
    refine ⟨{
      toFun := fun q : I × I ↦ ω (slideAlpha (σ q.1) q.2) * p (slideUpper (σ q.1) q.2)
      continuous_toFun :=
        (ω.continuous.comp (continuous_slideAlpha.comp
          ((continuous_symm.comp continuous_fst).prodMk continuous_snd))).mul
        (p.continuous.comp (continuous_slideUpper.comp
          ((continuous_symm.comp continuous_fst).prodMk continuous_snd)))
      map_zero_left := fun t ↦ by
        simp only [symm_zero]
        exact (hmid_eq t).symm
      map_one_left := fun t ↦ by
        have hb : slideUpper 0 t = t := Subtype.ext (by
          simp only [slideUpper, Icc.coe_zero, add_zero, one_mul, sub_zero]
          exact max_eq_right t.2.1)
        have ha : slideAlpha 0 t = t := Subtype.ext (by
          simp only [slideAlpha, Icc.coe_zero, add_zero, one_mul]
          exact min_eq_right t.2.2)
        simp [pathMul, hb, ha]
      prop' := fun s t ht ↦ by
        rcases ht with rfl | ht1
        · have hb : slideUpper (σ s) 0 = 0 := Subtype.ext (by
            simp only [slideUpper, Icc.coe_zero, mul_zero, zero_sub]
            exact max_eq_left (by linarith [(σ s).2.1]))
          have ha : slideAlpha (σ s) 0 = 0 := Subtype.ext (by simp [slideAlpha])
          simp [hb, ha]
        · rw [Set.mem_singleton_iff] at ht1; subst ht1
          have hb : slideUpper (σ s) 1 = 1 := Subtype.ext (by simp [slideUpper])
          have ha : slideAlpha (σ s) 1 = 1 := Subtype.ext (by
            simp only [slideAlpha, Icc.coe_one, mul_one]
            exact min_eq_left (by linarith [(σ s).2.1]))
          simp [hb, ha]
    }⟩
  have hhom : Path.Homotopic ((pathMul p ω).cast (one_mul 1).symm (mul_one hx).symm)
      ((pathMul ω p).cast (one_mul 1).symm (one_mul hx).symm) := h1.trans h2
  have hq_eq : Path.Homotopic.Quotient.mk ((pathMul p ω).cast (one_mul 1).symm (mul_one hx).symm) =
      Path.Homotopic.Quotient.mk ((pathMul ω p).cast (one_mul 1).symm (one_mul hx).symm) :=
    Path.Homotopic.Quotient.eq.mpr hhom
  have heq1 : HEq (Path.Homotopic.Quotient.mk ((pathMul p ω).cast (one_mul 1).symm rfl))
      (Path.Homotopic.Quotient.mk ((pathMul p ω).cast (one_mul 1).symm (mul_one hx).symm)) :=
    Path.Homotopic.hpath_hext fun _ ↦ rfl
  have heq2 :
      HEq (Path.Homotopic.Quotient.mk ((pathMul ω p).cast (one_mul 1).symm (one_mul hx).symm))
        (Path.Homotopic.Quotient.mk ((pathMul ω p).cast (one_mul 1).symm rfl)) :=
    Path.Homotopic.hpath_hext fun _ ↦ rfl
  exact heq1.trans ((heq_of_eq hq_eq).trans heq2)

private lemma univOne_mk :
    (1 : UnivCover L) = ⟨1, Path.Homotopic.Quotient.mk (Path.refl 1)⟩ := rfl

private lemma univMul_mk {a b : carrierRange L}
    (p : Path (1 : carrierRange L) a) (q : Path (1 : carrierRange L) b) :
    (⟨a, Path.Homotopic.Quotient.mk p⟩ : UnivCover L) * ⟨b, Path.Homotopic.Quotient.mk q⟩ =
      ⟨a * b, Path.Homotopic.Quotient.mk ((pathMul p q).cast (one_mul 1).symm rfl)⟩ := rfl

private lemma univInv_mk {a : carrierRange L}
    (p : Path (1 : carrierRange L) a) :
    (⟨a, Path.Homotopic.Quotient.mk p⟩ : UnivCover L)⁻¹ =
      ⟨a⁻¹, Path.Homotopic.Quotient.mk ((pathInv p).cast inv_one.symm rfl)⟩ := rfl

attribute [irreducible] univMul univOne univInv

/-!
## Section 4: Local Exponential Section `localLift`, Sheet Topology, & `[T2Space]`
-/

/-- Canonical local section `localLift L h hh : UnivCover L` for `h ∈ ballH L (4 * chartRad0 L)`. -/
def localLift (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) : UnivCover L :=
  ⟨h, Path.Homotopic.Quotient.mk (localPath L h hh)⟩

@[simp] lemma univProj_localLift (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) :
    univProj L (localLift L h hh) = h := rfl

@[simp] lemma localLift_endpoint (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) :
    (localLift L h hh).endpoint = h := rfl

private lemma localLift_def (h : carrierRange L) (hh : h ∈ ballH L (4 * chartRad0 L)) :
    localLift L h hh = ⟨h, Path.Homotopic.Quotient.mk (localPath L h hh)⟩ := rfl

lemma localLift_one :
    localLift L 1 (one_mem_ballH L (mul_pos (by norm_num) (chartRad0_pos L))) = 1 := by
  rw [univOne_mk]
  refine univCover_ext L rfl (heq_of_eq ?_)
  simp only [localLift, localPath_one]

lemma localLift_irrel {h₁ h₂ : carrierRange L} (heq : h₁ = h₂)
    (hh₁ : h₁ ∈ ballH L (4 * chartRad0 L)) (hh₂ : h₂ ∈ ballH L (4 * chartRad0 L)) :
    localLift L h₁ hh₁ = localLift L h₂ hh₂ := by
  subst heq; rfl

/-- Local multiplicativity: for `u, v ∈ ballH L (sheetRad1 L)`,
`localLift u * localLift v = localLift (u * v)`. -/
lemma localLift_mul {u v : carrierRange L}
    (hu : u ∈ ballH L (sheetRad1 L)) (hv : v ∈ ballH L (sheetRad1 L)) :
    localLift L u (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu) *
      localLift L v (ballH_mono L (sheetRad1_le_four_chartRad0 L) hv) =
      localLift L (u * v) (mul_mem_ball4_of_sheetRad1 L hu hv) := by
  set hu4 : u ∈ ballH L (4 * chartRad0 L) := ballH_mono L (sheetRad1_le_four_chartRad0 L) hu
  set hv4 : v ∈ ballH L (4 * chartRad0 L) := ballH_mono L (sheetRad1_le_four_chartRad0 L) hv
  dsimp only [localLift]
  rw [univMul_mk]
  refine univCover_ext L rfl (heq_of_eq (Path.Homotopic.Quotient.eq.mpr ?_))
  refine path_homotopic_localPath_of_mem_ball4 L (mul_mem_ball4_of_sheetRad1 L hu hv) _ fun t ↦ ?_
  change distOneH L (localPath L u hu4 t * localPath L v hv4 t) < 4 * chartRad0 L
  have h1 := distOneH_localPath_le L u hu4 t
  have h2 := distOneH_localPath_le L v hv4 t
  have hm := distOneH_mul_le L (localPath L u hu4 t) (localPath L v hv4 t)
  have hu' : distOneH L u < chartRad0 L / 4 := hu
  have hv' : distOneH L v < chartRad0 L / 4 := hv
  linarith [chartRad0_pos L]

lemma localLift_inv {u : carrierRange L} (hu : u ∈ ballH L (sheetRad1 L)) :
    (localLift L u (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu))⁻¹ =
      localLift L u⁻¹ (ballH_mono L (sheetRad1_le_four_chartRad0 L) (inv_mem_ballH L hu)) := by
  apply mul_left_cancel (a := localLift L u (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu))
  rw [mul_inv_cancel, localLift_mul L hu (inv_mem_ballH L hu)]
  exact ((localLift_irrel L (mul_inv_cancel u) _ _).trans (localLift_one L)).symm

/-- Conjugation equivariance: for every `x : UnivCover L` and every `u ∈ ballH L (sheetRad1 L)`,
`x * localLift u * x⁻¹ = localLift (x.endpoint * u * x.endpoint⁻¹)`. -/
lemma conj_localLift (x : UnivCover L) {u : carrierRange L}
    (hu : u ∈ ballH L (sheetRad1 L)) :
    x * localLift L u (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu) * x⁻¹ =
      localLift L (x.endpoint * u * x.endpoint⁻¹)
        (ballH_mono L (sheetRad1_le_four_chartRad0 L) (conj_mem_ballH L x.endpoint hu)) := by
  rcases x with ⟨hx, cx⟩
  induction cx using Path.Homotopic.Quotient.ind with | mk p =>
  set hu4 : u ∈ ballH L (4 * chartRad0 L) := ballH_mono L (sheetRad1_le_four_chartRad0 L) hu
  set hc4 : hx * u * hx⁻¹ ∈ ballH L (4 * chartRad0 L) :=
    ballH_mono L (sheetRad1_le_four_chartRad0 L) (conj_mem_ballH L hx hu)
  dsimp only [localLift]
  rw [univMul_mk, univInv_mk, univMul_mk]
  refine univCover_ext L rfl ?_
  let q : Path (1 : carrierRange L) (hx * u * hx⁻¹) := {
    toFun := fun t ↦ p t * localPath L u hu4 t * (p t)⁻¹
    continuous_toFun := (p.continuous.mul (localPath L u hu4).continuous).mul p.continuous.inv
    source' := by simp
    target' := by simp
  }
  have hq_ball : ∀ t : I, q t ∈ ballH L (4 * chartRad0 L) := by
    intro t
    change distOneH L (p t * localPath L u hu4 t * (p t)⁻¹) < 4 * chartRad0 L
    rw [distOneH_conj L (p t)]
    have hle := distOneH_localPath_le L u hu4 t
    have hu' : distOneH L u < chartRad0 L / 4 := hu
    linarith [chartRad0_pos L]
  have hhom : Path.Homotopic q (localPath L (hx * u * hx⁻¹) hc4) :=
    path_homotopic_localPath_of_mem_ball4 L hc4 q hq_ball
  have heq_lhs : HEq
      (Path.Homotopic.Quotient.mk
        ((pathMul ((pathMul p (localPath L u hu4)).cast (one_mul 1).symm rfl)
          ((pathInv p).cast inv_one.symm rfl)).cast (one_mul 1).symm rfl))
      (Path.Homotopic.Quotient.mk q) :=
    Path.Homotopic.hpath_hext fun _ ↦ rfl
  exact heq_lhs.trans (heq_of_eq (Path.Homotopic.Quotient.eq.mpr hhom))

attribute [irreducible] localLift

/-- Local open sheet around `x : UnivCover L` of radius `r`:
`sheetU L x r := {y | ∃ u ∈ ballH L r, ∃ hu4, y = x * localLift L u hu4}`. -/
def sheetU (x : UnivCover L) (r : ℝ) : Set (UnivCover L) :=
  {y : UnivCover L | ∃ (u : carrierRange L) (_ : u ∈ ballH L r)
    (hu4 : u ∈ ballH L (4 * chartRad0 L)), y = x * localLift L u hu4}

lemma self_mem_sheetU (x : UnivCover L) {r : ℝ} (hr : 0 < r) :
    x ∈ sheetU L x r :=
  ⟨1, one_mem_ballH L hr, one_mem_ballH L (mul_pos (by norm_num) (chartRad0_pos L)),
    by rw [localLift_one, mul_one]⟩

lemma sheetU_mono {x : UnivCover L} {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    sheetU L x r₁ ⊆ sheetU L x r₂ := by
  rintro y ⟨u, hu, hu4, rfl⟩
  exact ⟨u, lt_of_lt_of_le hu hle, hu4, rfl⟩

/-- Sheet-generated topological space structure on `UnivCover L`. -/
instance instTopologicalSpaceUnivCover : TopologicalSpace (UnivCover L) where
  IsOpen Ω := ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ r ≤ sheetRad1 L ∧ sheetU L x r ⊆ Ω
  isOpen_univ := fun x _ ↦ ⟨sheetRad1 L, sheetRad1_pos L, le_rfl, subset_univ _⟩
  isOpen_inter := fun Ω₁ Ω₂ h₁ h₂ x ⟨hx₁, hx₂⟩ ↦ by
    obtain ⟨r₁, hr₁_pos, hr₁_le, hs₁⟩ := h₁ x hx₁
    obtain ⟨r₂, hr₂_pos, hr₂_le, hs₂⟩ := h₂ x hx₂
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans hr₁_le, fun y hy ↦ ⟨?_, ?_⟩⟩
    · exact hs₁ (sheetU_mono L (min_le_left _ _) hy)
    · exact hs₂ (sheetU_mono L (min_le_right _ _) hy)
  isOpen_sUnion := fun S hS x ⟨Ω, hΩS, hxΩ⟩ ↦ by
    obtain ⟨r, hr_pos, hr_le, hs⟩ := hS Ω hΩS x hxΩ
    exact ⟨r, hr_pos, hr_le, fun y hy ↦ ⟨Ω, hΩS, hs hy⟩⟩

lemma isOpen_sheetU (x : UnivCover L) {r : ℝ} (hr_le : r ≤ sheetRad1 L) :
    IsOpen (sheetU L x r) := by
  rintro y ⟨u₀, hu₀_r, hu₀_4, rfl⟩
  have hr' : 0 < r - distOneH L u₀ := sub_pos.mpr hu₀_r
  have hr'_le : r - distOneH L u₀ ≤ sheetRad1 L := by
    linarith [distOneH_nonneg L u₀]
  refine ⟨r - distOneH L u₀, hr', hr'_le, ?_⟩
  rintro z ⟨v, hv_r', hv_4, rfl⟩
  have hu₀_s1 : u₀ ∈ ballH L (sheetRad1 L) := ballH_mono L hr_le hu₀_r
  have hv_s1 : v ∈ ballH L (sheetRad1 L) := ballH_mono L hr'_le hv_r'
  have huv_r : u₀ * v ∈ ballH L r := by
    have hm := distOneH_mul_le L u₀ v
    have hv' : distOneH L v < r - distOneH L u₀ := hv_r'
    change distOneH L (u₀ * v) < r; linarith
  have huv_4 : u₀ * v ∈ ballH L (4 * chartRad0 L) :=
    ballH_mono L (hr_le.trans (sheetRad1_le_four_chartRad0 L)) huv_r
  refine ⟨u₀ * v, huv_r, huv_4, ?_⟩
  rw [mul_assoc,
    localLift_irrel L rfl hu₀_4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu₀_s1),
    localLift_irrel L rfl hv_4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hv_s1),
    localLift_mul L hu₀_s1 hv_s1]

lemma sheetU_mem_nhds (x : UnivCover L) {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ sheetRad1 L) :
    sheetU L x r ∈ 𝓝 x :=
  (isOpen_sheetU L x hr_le).mem_nhds (self_mem_sheetU L x hr_pos)

lemma nhds_univCover_iff {x : UnivCover L} {S : Set (UnivCover L)} :
    S ∈ 𝓝 x ↔ ∃ r : ℝ, 0 < r ∧ r ≤ sheetRad1 L ∧ sheetU L x r ⊆ S := by
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨Ω, hΩS, hΩ_open, hxΩ⟩
    obtain ⟨r, hr_pos, hr_le, hs⟩ := hΩ_open x hxΩ
    exact ⟨r, hr_pos, hr_le, hs.trans hΩS⟩
  · rintro ⟨r, hr_pos, hr_le, hs⟩
    exact ⟨sheetU L x r, hs, isOpen_sheetU L x hr_le, self_mem_sheetU L x hr_pos⟩

instance instIsTopologicalGroupUnivCover : IsTopologicalGroup (UnivCover L) where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    rw [ContinuousAt]
    intro S hS
    obtain ⟨r, hr_pos, hr_le, hs⟩ := (nhds_univCover_iff L).mp hS
    have hr2_pos : 0 < r / 2 := half_pos hr_pos
    have hr2_le : r / 2 ≤ sheetRad1 L := by linarith
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (prod_mem_nhds (sheetU_mem_nhds L x hr2_pos hr2_le) (sheetU_mem_nhds L y hr2_pos hr2_le)) ?_
    rintro ⟨x', y'⟩ ⟨⟨u, hu, hu4, rfl⟩, ⟨v, hv, hv4, rfl⟩⟩
    apply hs
    have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hr2_le hu
    have hv_s1 : v ∈ ballH L (sheetRad1 L) := ballH_mono L hr2_le hv
    set u_conj : carrierRange L := y.endpoint⁻¹ * u * y.endpoint
    have huc_r2 : u_conj ∈ ballH L (r / 2) := by
      simpa [u_conj] using conj_mem_ballH L y.endpoint⁻¹ hu
    have huc_s1 : u_conj ∈ ballH L (sheetRad1 L) := ballH_mono L hr2_le huc_r2
    have hprod_r : u_conj * v ∈ ballH L r := by
      simpa [add_halves] using mul_mem_ballH L huc_r2 hv
    have hprod_4 : u_conj * v ∈ ballH L (4 * chartRad0 L) :=
      ballH_mono L (hr_le.trans (sheetRad1_le_four_chartRad0 L)) hprod_r
    refine ⟨u_conj * v, hprod_r, hprod_4, ?_⟩
    have hconj_eq : y⁻¹ * localLift L u hu4 * (y⁻¹)⁻¹ =
        localLift L u_conj (ballH_mono L (sheetRad1_le_four_chartRad0 L) huc_s1) := by
      rw [localLift_irrel L rfl hu4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu_s1)]
      exact (conj_localLift L y⁻¹ hu_s1).trans
        (localLift_irrel L
          (by dsimp only [u_conj]; simp only [univCover_inv_endpoint, inv_inv]) _ _)
    have hswap : localLift L u hu4 * y =
        y * localLift L u_conj (ballH_mono L (sheetRad1_le_four_chartRad0 L) huc_s1) := by
      rw [← hconj_eq]; group
    calc (x * localLift L u hu4) * (y * localLift L v hv4)
        = x * (localLift L u hu4 * y) * localLift L v hv4 := by group
      _ = (x * y) * (localLift L u_conj (ballH_mono L (sheetRad1_le_four_chartRad0 L) huc_s1) *
            localLift L v (ballH_mono L (sheetRad1_le_four_chartRad0 L) hv_s1)) := by
            rw [hswap,
              localLift_irrel L rfl hv4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hv_s1)]
            group
      _ = (x * y) * localLift L (u_conj * v) hprod_4 := by
            rw [localLift_mul L huc_s1 hv_s1]
  continuous_inv := by
    rw [continuous_iff_continuousAt]
    intro x S hS
    obtain ⟨r, hr_pos, hr_le, hs⟩ := (nhds_univCover_iff L).mp hS
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (sheetU_mem_nhds L x hr_pos hr_le) ?_
    rintro y ⟨u, hu, hu4, rfl⟩
    apply hs
    have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hr_le hu
    set w : carrierRange L := x.endpoint * u⁻¹ * x.endpoint⁻¹
    have hw_r : w ∈ ballH L r := conj_mem_ballH L x.endpoint (inv_mem_ballH L hu)
    have hw_4 : w ∈ ballH L (4 * chartRad0 L) :=
      ballH_mono L (hr_le.trans (sheetRad1_le_four_chartRad0 L)) hw_r
    refine ⟨w, hw_r, hw_4, ?_⟩
    have h2 : (localLift L u hu4)⁻¹ =
        localLift L u⁻¹ (ballH_mono L (sheetRad1_le_four_chartRad0 L) (inv_mem_ballH L hu_s1)) := by
      rw [localLift_irrel L rfl hu4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu_s1)]
      exact localLift_inv L hu_s1
    have h3 :
        x * localLift L u⁻¹
          (ballH_mono L (sheetRad1_le_four_chartRad0 L) (inv_mem_ballH L hu_s1)) * x⁻¹ =
        localLift L w hw_4 :=
      conj_localLift L x (inv_mem_ballH L hu_s1)
    calc (x * localLift L u hu4)⁻¹
        = x⁻¹ * (x * (localLift L u hu4)⁻¹ * x⁻¹) := by group
      _ = x⁻¹ * localLift L w hw_4 := by rw [h2, h3]

lemma continuous_univProj : Continuous (univProj L) := by
  rw [continuous_iff_continuousAt]
  intro x V hV
  have hpre : (fun u : carrierRange L ↦ x.endpoint * u) ⁻¹' V ∈ 𝓝 (1 : carrierRange L) := by
    have hc : Continuous (fun u : carrierRange L ↦ x.endpoint * u) :=
      continuous_const.mul continuous_id
    exact hc.continuousAt (by simpa using hV)
  -- Find Frobenius ball inside `hpre` using compactness of `{u : H | distOneH u ≥ r}`
  have hex_r : ∃ r : ℝ, 0 < r ∧ r ≤ sheetRad1 L ∧
      ballH L r ⊆ (fun u : carrierRange L ↦ x.endpoint * u) ⁻¹' V := by
    obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hpre
    by_cases hall : (Uᶜ : Set (carrierRange L)) = ∅
    · refine ⟨sheetRad1 L, sheetRad1_pos L, le_rfl, fun u _ ↦ hU_sub ?_⟩
      by_contra hnu; have : u ∈ Uᶜ := hnu; rw [hall] at this; exact this
    · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hall
      have hK_comp : IsCompact (Uᶜ : Set (carrierRange L)) := hU_open.isClosed_compl.isCompact
      obtain ⟨umin, humin_mem, humin_min⟩ :=
        hK_comp.exists_isMinOn ⟨u₀, hu₀⟩ (continuous_distOneH L).continuousOn
      have hpos_min : 0 < distOneH L umin := by
        rcases eq_or_lt_of_le (distOneH_nonneg L umin) with heq | hlt
        · exfalso
          have h1 : umin = 1 := by
            apply Subtype.ext; apply Subtype.ext
            exact sub_eq_zero.mp (frobNorm_eq_zero.mp heq.symm)
          rw [h1] at humin_mem; exact humin_mem h1U
        · exact hlt
      refine ⟨min (distOneH L umin) (sheetRad1 L), lt_min hpos_min (sheetRad1_pos L),
        min_le_right _ _, fun u hu ↦ hU_sub ?_⟩
      by_contra hnu
      have hge : distOneH L umin ≤ distOneH L u := humin_min hnu
      have hlt : distOneH L u < distOneH L umin := ballH_mono L (min_le_left _ _) hu
      linarith
  obtain ⟨r, hr_pos, hr_le, hball_sub⟩ := hex_r
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (sheetU_mem_nhds L x hr_pos hr_le) ?_
  rintro y ⟨u, hu, hu4, rfl⟩
  change univProj L (x * localLift L u hu4) ∈ V
  rw [map_mul, univProj_apply, univProj_localLift]
  exact hball_sub hu

lemma isOpenMap_univProj : IsOpenMap (univProj L) := by
  intro Ω hΩ
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hxΩ, rfl⟩
  obtain ⟨r, hr_pos, hr_le, hs⟩ := hΩ x hxΩ
  let V : Set (carrierRange L) := (fun u : carrierRange L ↦ x.endpoint * u) '' ballH L r
  have hV_open : IsOpen V := by
    have heq : V = (fun h : carrierRange L ↦ x.endpoint⁻¹ * h) ⁻¹' ballH L r := by
      ext h; simp only [V, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨u, hu, hxu⟩ ↦ by subst hxu; simpa [mul_assoc] using hu,
             fun hh ↦ ⟨x.endpoint⁻¹ * h, hh, by group⟩⟩
    rw [heq]
    exact (isOpen_ballH L r).preimage (continuous_const.mul continuous_id)
  refine ⟨V, ?_, hV_open, ⟨1, one_mem_ballH L hr_pos, mul_one _⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu4 : u ∈ ballH L (4 * chartRad0 L) :=
    ballH_mono L (hr_le.trans (sheetRad1_le_four_chartRad0 L)) hu
  refine ⟨x * localLift L u hu4, hs ⟨u, hu, hu4, rfl⟩, ?_⟩
  rw [map_mul, univProj_apply, univProj_localLift]

lemma continuous_localLift_on_ball (r : ℝ) (hr_le : r ≤ sheetRad1 L) :
    Continuous (fun u : ballH L r ↦
      localLift L u.1 (ballH_mono L (hr_le.trans (sheetRad1_le_four_chartRad0 L)) u.2)) := by
  rw [continuous_iff_continuousAt]
  intro u₀ S hS
  obtain ⟨ρ, hρ_pos, hρ_le, hs⟩ := (nhds_univCover_iff L).mp hS
  let W : Set (ballH L r) := {u : ballH L r | u₀.1⁻¹ * u.1 ∈ ballH L ρ}
  have hW_open : IsOpen W :=
    (isOpen_ballH L ρ).preimage (continuous_const.mul continuous_subtype_val)
  have hu₀W : u₀ ∈ W := by change u₀.1⁻¹ * u₀.1 ∈ ballH L ρ; simpa using one_mem_ballH L hρ_pos
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hW_open.mem_nhds hu₀W) fun u huW ↦ hs ?_
  set v : carrierRange L := u₀.1⁻¹ * u.1
  have hv_ρ : v ∈ ballH L ρ := huW
  have hv_s1 : v ∈ ballH L (sheetRad1 L) := ballH_mono L hρ_le hv_ρ
  have hu₀_s1 : u₀.1 ∈ ballH L (sheetRad1 L) := ballH_mono L hr_le u₀.2
  have hv_4 : v ∈ ballH L (4 * chartRad0 L) :=
    ballH_mono L (sheetRad1_le_four_chartRad0 L) hv_s1
  refine ⟨v, hv_ρ, hv_4, ?_⟩
  have hm := localLift_mul L hu₀_s1 hv_s1
  have huv_eq : u₀.1 * v = u.1 := by dsimp [v]; group
  exact (localLift_irrel L huv_eq.symm _ _).trans hm.symm

/-- Discreteness of `Γ = (univProj L).ker`: `sheetU L 1 (sheetRad1 L) ∩ Γ = {1}`. -/
lemma sheetU_one_inter_ker_eq_singleton :
    sheetU L 1 (sheetRad1 L) ∩ ((univProj L).ker : Set (UnivCover L)) = {1} := by
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, hu, hu4, rfl⟩, hz_ker⟩
    simp only [one_mul, univProj_localLift] at hz_ker ⊢
    subst hz_ker
    exact localLift_one L
  · rintro rfl
    exact ⟨self_mem_sheetU L 1 (sheetRad1_pos L), (univProj L).map_one⟩

instance instT2SpaceUnivCover : T2Space (UnivCover L) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hep : x.endpoint = y.endpoint
  · refine ⟨sheetU L x (sheetRad1 L), sheetU L y (sheetRad1 L),
      isOpen_sheetU L x le_rfl,
      isOpen_sheetU L y le_rfl,
      self_mem_sheetU L x (sheetRad1_pos L),
      self_mem_sheetU L y (sheetRad1_pos L),
      Set.disjoint_left.mpr ?_⟩
    rintro z ⟨u, hu, hu4, rfl⟩ ⟨v, hv, hv4, hzv⟩
    have hproj : x.endpoint * u = y.endpoint * v := by
      simpa only [map_mul, univProj_apply, localLift_endpoint] using congrArg (univProj L) hzv
    rw [hep] at hproj
    have huv : u = v := mul_left_cancel hproj
    subst huv
    have hll : localLift L u hu4 = localLift L u hv4 := localLift_irrel L rfl hu4 hv4
    rw [hll] at hzv
    exact hxy (mul_right_cancel hzv)
  · obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hep
    exact ⟨(univProj L) ⁻¹' U, (univProj L) ⁻¹' V,
      hU.preimage (continuous_univProj L), hV.preimage (continuous_univProj L),
      hxU, hyV, hdisj.preimage _⟩

end UnivCoverConstruction

/-!
## Section 5: Tautological Homotopy Lifting & `[SimplyConnectedSpace (UnivCover L)]`
-/

private def scaleI (s t : I) : I :=
  ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.2.1 t.2.1, (mul_le_of_le_one_left t.2.1 s.2.2).trans t.2.2⟩

private lemma continuous_scaleI : Continuous (fun p : I × I ↦ scaleI p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private lemma exists_open_nhds_prod_univ_subset {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]
    {Ω : Set (A × B)} (hΩ : IsOpen Ω) (a₀ : A) (hslice : ∀ b : B, (a₀, b) ∈ Ω) :
    ∃ U : Set A, IsOpen U ∧ a₀ ∈ U ∧ (∀ a ∈ U, ∀ b : B, (a, b) ∈ Ω) := by
  classical
  have hpt : ∀ b : B, ∃ (U : Set A) (V : Set B),
      IsOpen U ∧ a₀ ∈ U ∧ IsOpen V ∧ b ∈ V ∧ U ×ˢ V ⊆ Ω := fun b ↦ by
    obtain ⟨U, V, hU, hV, haU, hbV, hsub⟩ := isOpen_prod_iff.mp hΩ a₀ b (hslice b)
    exact ⟨U, V, hU, haU, hV, hbV, hsub⟩
  choose U_b V_b hU_open ha_U hV_open hb_V hUV_sub using hpt
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover V_b hV_open
    (fun b _ ↦ Set.mem_iUnion.mpr ⟨b, hb_V b⟩)
  refine ⟨⋂ b ∈ F, U_b b, isOpen_biInter_finset (fun b _ ↦ hU_open b),
    Set.mem_biInter fun b _ ↦ ha_U b, fun a ha b ↦ ?_⟩
  obtain ⟨b₀, hb₀F, hbV₀⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ b))
  exact hUV_sub b₀ ⟨(Set.mem_iInter.mp (Set.mem_iInter.mp ha b₀)) hb₀F, hbV₀⟩

section UnivCoverConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- Prefix path `t ↦ F (x, t)` of a continuous basepoint-preserving family `F : X × I → H`. -/
def tautLiftPrefix {X : Type*} [TopologicalSpace X] (F : X × I → carrierRange L)
    (hF_cont : Continuous F) (hF0 : ∀ x : X, F (x, 0) = 1) (x : X) :
    Path (1 : carrierRange L) (F (x, 1)) where
  toFun t := F (x, t)
  continuous_toFun := hF_cont.comp (Continuous.prodMk_right x)
  source' := hF0 x
  target' := rfl

/-- Tautological lift `tautLiftMap L F : X → UnivCover L` of a basepoint-preserving family. -/
def tautLiftMap {X : Type*} [TopologicalSpace X] (F : X × I → carrierRange L)
    (hF_cont : Continuous F) (hF0 : ∀ x : X, F (x, 0) = 1) (x : X) : UnivCover L :=
  ⟨F (x, 1), Path.Homotopic.Quotient.mk (tautLiftPrefix L F hF_cont hF0 x)⟩

private lemma univMul_mk_cls {a b : carrierRange L}
    (p : Path (1 : carrierRange L) a) (q : Path (1 : carrierRange L) b) :
    HEq (Path.Homotopic.Quotient.mk (pathMul p q))
      ((⟨a, Path.Homotopic.Quotient.mk p⟩ : UnivCover L) *
        ⟨b, Path.Homotopic.Quotient.mk q⟩).cls := by
  rw [univMul_mk]
  exact Path.Homotopic.hpath_hext fun _ ↦ rfl

/-- Compactness of `I` makes `tautLiftMap L F` continuous in `x : X` for every continuous `F`. -/
lemma continuous_tautLiftMap {X : Type*} [TopologicalSpace X] (F : X × I → carrierRange L)
    (hF_cont : Continuous F) (hF0 : ∀ x : X, F (x, 0) = 1) :
    Continuous (tautLiftMap L F hF_cont hF0) := by
  rw [continuous_iff_continuousAt]
  intro x₀ S hS
  obtain ⟨r, hr_pos, hr_le, hs⟩ := (nhds_univCover_iff L).mp hS
  let Δ : X × I → carrierRange L := fun q ↦ (F (x₀, q.2))⁻¹ * F q
  have hΔ_cont : Continuous Δ :=
    ((hF_cont.comp (continuous_const.prodMk continuous_snd)).inv).mul hF_cont
  have hopen_tube : IsOpen (Δ ⁻¹' ballH L (4 * chartRad0 L)) :=
    (isOpen_ballH L _).preimage hΔ_cont
  have hslice_sub : ∀ t : I, (x₀, t) ∈ Δ ⁻¹' ballH L (4 * chartRad0 L) := fun t ↦ by
    change distOneH L ((F (x₀, t))⁻¹ * F (x₀, t)) < 4 * chartRad0 L
    rw [inv_mul_cancel]
    exact one_mem_ballH L (mul_pos (by norm_num) (chartRad0_pos L))
  obtain ⟨U_tube, hU_open, hx₀_U, hprod_sub⟩ :=
    exists_open_nhds_prod_univ_subset hopen_tube x₀ hslice_sub
  let U_end : Set X := {x : X | (F (x₀, 1))⁻¹ * F (x, 1) ∈ ballH L r}
  have hU_end_open : IsOpen U_end :=
    (isOpen_ballH L r).preimage
      (continuous_const.mul (hF_cont.comp (continuous_id.prodMk continuous_const)))
  have hx₀_end : x₀ ∈ U_end := by
    change distOneH L ((F (x₀, 1))⁻¹ * F (x₀, 1)) < r
    rw [inv_mul_cancel]; exact one_mem_ballH L hr_pos
  rw [Filter.mem_map]
  refine Filter.mem_of_superset
    (inter_mem (hU_open.mem_nhds hx₀_U) (hU_end_open.mem_nhds hx₀_end)) ?_
  rintro x ⟨hx_tube, hx_end⟩
  apply hs
  let u : carrierRange L := (F (x₀, 1))⁻¹ * F (x, 1)
  have hu_r : u ∈ ballH L r := hx_end
  have hu_4 : u ∈ ballH L (4 * chartRad0 L) :=
    ballH_mono L (hr_le.trans (sheetRad1_le_four_chartRad0 L)) hu_r
  refine ⟨u, hu_r, hu_4, ?_⟩
  let q_diff : Path (1 : carrierRange L) u := {
    toFun := fun t ↦ (F (x₀, t))⁻¹ * F (x, t)
    continuous_toFun :=
      ((hF_cont.comp (Continuous.prodMk_right x₀)).inv).mul
        (hF_cont.comp (Continuous.prodMk_right x))
    source' := by rw [hF0 x₀, hF0 x, inv_one, one_mul]
    target' := rfl
  }
  have hq_ball : ∀ t : I, q_diff t ∈ ballH L (4 * chartRad0 L) :=
    fun t ↦ hprod_sub x hx_tube t
  have hhom : Path.Homotopic q_diff (localPath L u hu_4) :=
    path_homotopic_localPath_of_mem_ball4 L hu_4 q_diff hq_ball
  have hmul_hom : Path.Homotopic
      (pathMul (tautLiftPrefix L F hF_cont hF0 x₀) q_diff)
      (pathMul (tautLiftPrefix L F hF_cont hF0 x₀) (localPath L u hu_4)) :=
    pathHomotopic_mul (Path.Homotopic.refl _) hhom
  refine univCover_ext L (by
    simp only [tautLiftMap, univCover_mul_endpoint, localLift_endpoint, u]
    exact (mul_inv_cancel_left _ _).symm) ?_
  have heq_left : HEq (tautLiftMap L F hF_cont hF0 x).cls
      (Path.Homotopic.Quotient.mk (pathMul (tautLiftPrefix L F hF_cont hF0 x₀) q_diff)) :=
    Path.Homotopic.hpath_hext fun t ↦ by
      change F (x, t) = F (x₀, t) * ((F (x₀, t))⁻¹ * F (x, t))
      exact (mul_inv_cancel_left _ _).symm
  have heq_right : HEq
      (Path.Homotopic.Quotient.mk
        (pathMul (tautLiftPrefix L F hF_cont hF0 x₀) (localPath L u hu_4)))
      ((tautLiftMap L F hF_cont hF0 x₀ * localLift L u hu_4).cls) := by
    rw [localLift_def]
    exact univMul_mk_cls L (tautLiftPrefix L F hF_cont hF0 x₀) (localPath L u hu_4)
  exact heq_left.trans ((heq_of_eq (Path.Homotopic.Quotient.eq.mpr hmul_hom)).trans heq_right)

/-- Unique path lifting: any two continuous maps `f, g : Y → UnivCover L` from a connected space `Y`
with `univProj ∘ f = univProj ∘ g` that agree at one point `y₀ : Y` are globally equal. -/
lemma lift_unique_of_connected {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f g : Y → UnivCover L} (hf : Continuous f) (hg : Continuous g)
    (hproj : ∀ y : Y, univProj L (f y) = univProj L (g y))
    {y₀ : Y} (hy₀ : f y₀ = g y₀) : f = g := by
  let d : Y → (univProj L).ker := fun y ↦ ⟨(f y)⁻¹ * g y, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hproj y, inv_mul_cancel]⟩
  have hd_cont : Continuous d := (hf.inv.mul hg).subtype_mk _
  have h1_open : IsOpen ({(1 : (univProj L).ker)} : Set (univProj L).ker) := by
    rw [isOpen_induced_iff]
    refine ⟨sheetU L 1 (sheetRad1 L), isOpen_sheetU L 1 le_rfl, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    exact ⟨fun h ↦ (Set.mem_singleton_iff.mp
        (sheetU_one_inter_ker_eq_singleton L ▸ ⟨h, hz⟩)),
      fun h ↦ by rw [h]; exact self_mem_sheetU L 1 (sheetRad1_pos L)⟩
  have h1_closed : IsClosed ({(1 : (univProj L).ker)} : Set (univProj L).ker) := isClosed_singleton
  have hclopen : IsClopen (d ⁻¹' {(1 : (univProj L).ker)}) :=
    ⟨h1_closed.preimage hd_cont, h1_open.preimage hd_cont⟩
  have hy₀_mem : y₀ ∈ d ⁻¹' {(1 : (univProj L).ker)} := by
    simp [d, hy₀]
  have hall : d ⁻¹' {(1 : (univProj L).ker)} = Set.univ :=
    hclopen.eq_univ ⟨y₀, hy₀_mem⟩
  funext y
  have hy1 : d y = 1 := by
    have hm : y ∈ d ⁻¹' {(1 : (univProj L).ker)} := by rw [hall]; trivial
    exact Set.mem_singleton_iff.mp hm
  exact inv_mul_eq_one.mp (congrArg Subtype.val hy1)

/-- Tautological path lift of `p : Path 1 h` into `UnivCover L`, joining `1` to `⟨h, ⟦p⟧⟩`. -/
def liftPathFromOne {h : carrierRange L} (p : Path (1 : carrierRange L) h) :
    Path (1 : UnivCover L) ⟨h, Path.Homotopic.Quotient.mk p⟩ where
  toFun := tautLiftMap L (fun q : I × I ↦ p (scaleI q.1 q.2))
    (p.continuous.comp continuous_scaleI)
    (fun s ↦ by have : scaleI s 0 = 0 := Subtype.ext (mul_zero _); rw [this, p.source])
  continuous_toFun := continuous_tautLiftMap L _ _ _
  source' := by
    rw [univOne_mk]
    refine univCover_ext L (by
      have h0 : scaleI 0 1 = 0 := Subtype.ext (zero_mul _)
      simp only [tautLiftMap, h0, p.source]) ?_
    refine Path.Homotopic.hpath_hext fun t ↦ ?_
    have h0 : scaleI 0 t = 0 := Subtype.ext (zero_mul _)
    simp [tautLiftPrefix, h0]
  target' := by
    refine univCover_ext L (by
      have h1 : scaleI 1 1 = 1 := Subtype.ext (one_mul _)
      simp only [tautLiftMap, h1, p.target]) ?_
    refine Path.Homotopic.hpath_hext fun t ↦ ?_
    have h1 : scaleI 1 t = t := Subtype.ext (one_mul _)
    simp [tautLiftPrefix, h1]

instance instPathConnectedSpaceUnivCover : PathConnectedSpace (UnivCover L) where
  nonempty := ⟨1⟩
  joined := by
    have h1 : ∀ x : UnivCover L, Joined 1 x := by
      rintro ⟨hx, cx⟩
      induction cx using Path.Homotopic.Quotient.ind with | mk p =>
      exact ⟨liftPathFromOne L p⟩
    exact fun x y ↦ (h1 x).symm.trans (h1 y)

/-- **`SimplyConnectedSpace (UnivCover L)`:**
Every loop in `UnivCover L` projects to a null-homotopic loop in `carrierRange L` by unique path
lifting, and its tautological two-parameter homotopy lift contracts the loop in `UnivCover L`. -/
instance instSimplyConnectedSpaceUnivCover : SimplyConnectedSpace (UnivCover L) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, ?_⟩
  -- First prove loops at `1` are null-homotopic, then translate from arbitrary basepoint `x₀`.
  have hloop1 : ∀ γ : Path (1 : UnivCover L) 1, Path.Homotopic γ (Path.refl 1) := by
    intro γ
    let p : Path (1 : carrierRange L) 1 := {
      toFun := fun s ↦ univProj L (γ s)
      continuous_toFun := (continuous_univProj L).comp γ.continuous
      source' := by rw [γ.source, map_one]
      target' := by rw [γ.target, map_one]
    }
    let p_lift := liftPathFromOne L p
    have hfn_eq : (γ : I → UnivCover L) = (p_lift : I → UnivCover L) :=
      lift_unique_of_connected L γ.continuous p_lift.continuous
        (fun s ↦ by
          change univProj L (γ s) = p (scaleI s 1)
          have hs1 : scaleI s 1 = s := Subtype.ext (mul_one _)
          rw [hs1]; rfl)
        (by rw [γ.source, p_lift.source])
    have hend1 : (1 : UnivCover L) = ⟨1, Path.Homotopic.Quotient.mk p⟩ := by
      calc (1 : UnivCover L) = γ 1 := γ.target.symm
        _ = p_lift 1 := congrFun hfn_eq 1
        _ = ⟨1, Path.Homotopic.Quotient.mk p⟩ := p_lift.target
    rw [univOne_mk] at hend1
    have hp_null : Path.Homotopic p (Path.refl 1) :=
      Path.Homotopic.Quotient.eq.mp (eq_of_heq (UnivCover.mk.inj hend1).2).symm
    obtain ⟨F⟩ := hp_null
    let G_base : (I × I) × I → carrierRange L := fun q ↦ F (q.1.1, scaleI q.1.2 q.2)
    have hG_cont : Continuous G_base :=
      F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_scaleI.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have hG0 : ∀ q : I × I, G_base (q, 0) = 1 := fun q ↦ by
      have : scaleI q.2 0 = 0 := Subtype.ext (mul_zero _)
      dsimp only [G_base]; rw [this, F.source]
    refine ⟨{
      toContinuousMap :=
        ⟨tautLiftMap L G_base hG_cont hG0, continuous_tautLiftMap L G_base hG_cont hG0⟩
      map_zero_left := fun s ↦ by
        change tautLiftMap L G_base hG_cont hG0 (0, s) = γ s
        rw [congrFun hfn_eq s]
        refine univCover_ext L (by
          change F (0, scaleI s 1) = p (scaleI s 1)
          exact F.apply_zero (scaleI s 1)) ?_
        refine Path.Homotopic.hpath_hext fun t ↦ ?_
        change F (0, scaleI s t) = p (scaleI s t)
        exact F.apply_zero (scaleI s t)
      map_one_left := fun s ↦ by
        change tautLiftMap L G_base hG_cont hG0 (1, s) = (1 : UnivCover L)
        rw [univOne_mk]
        refine univCover_ext L (by
          change F (1, scaleI s 1) = 1
          exact F.apply_one (scaleI s 1)) ?_
        refine Path.Homotopic.hpath_hext fun t ↦ ?_
        change F (1, scaleI s t) = 1
        exact F.apply_one (scaleI s t)
      prop' := fun u s hs ↦ by
        change tautLiftMap L G_base hG_cont hG0 (u, s) = γ s
        rcases hs with rfl | hs1
        · rw [γ.source, univOne_mk]
          have hs01 : scaleI 0 1 = 0 := Subtype.ext (zero_mul _)
          refine univCover_ext L (by
              change F (u, scaleI 0 1) = 1
              rw [hs01, F.source]) ?_
          refine Path.Homotopic.hpath_hext fun t ↦ ?_
          have hs0t : scaleI 0 t = 0 := Subtype.ext (zero_mul _)
          change F (u, scaleI 0 t) = 1
          rw [hs0t, F.source]
        · rw [Set.mem_singleton_iff] at hs1; subst hs1
          rw [γ.target, univOne_mk]
          have hs11 : scaleI 1 1 = 1 := Subtype.ext (one_mul _)
          have hFu1 : G_base ((u, 1), 1) = 1 := by dsimp only [G_base]; rw [hs11, F.target]
          refine univCover_ext L (by dsimp only [tautLiftMap]; exact hFu1) ?_
          -- Slide `t ↦ F(u, t)` to `t ↦ F(1, t) = 1` along `v ↦ F((1 - v)*u + v, t)`.
          have hhom_u : Path.Homotopic
              ((tautLiftPrefix L G_base hG_cont hG0 (u, 1)).cast rfl hFu1.symm)
              (Path.refl (1 : carrierRange L)) := by
            let interpU : I → I := fun v ↦
              ⟨(1 - (v : ℝ)) * (u : ℝ) + (v : ℝ),
                add_nonneg (mul_nonneg (sub_nonneg.mpr v.2.2) u.2.1) v.2.1,
                by nlinarith [v.2.1, v.2.2, u.2.1, u.2.2]⟩
            have hinterp_cont : Continuous interpU :=
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                continuous_subtype_val).subtype_mk _
            refine ⟨{
              toContinuousMap := ⟨fun q : I × I ↦ F (interpU q.1, q.2),
                F.continuous.comp ((hinterp_cont.comp continuous_fst).prodMk continuous_snd)⟩
              map_zero_left := fun t ↦ by
                change F (interpU 0, t) = G_base ((u, 1), t)
                have hi0 : interpU 0 = u := Subtype.ext (by simp [interpU])
                have hst : scaleI 1 t = t := Subtype.ext (one_mul _)
                dsimp only [G_base]; rw [hi0, hst]
              map_one_left := fun t ↦ by
                change F (interpU 1, t) = 1
                have hi1 : interpU 1 = 1 := Subtype.ext (by simp [interpU])
                rw [hi1]; simp
              prop' := fun v t ht ↦ by
                change F (interpU v, t) =
                  ((tautLiftPrefix L G_base hG_cont hG0 (u, 1)).cast rfl hFu1.symm) t
                rcases ht with rfl | ht1
                · rw [F.source, Path.source]
                · rw [Set.mem_singleton_iff] at ht1; subst ht1
                  rw [F.target, Path.target]
            }⟩
          have hcast_heq : HEq
              (Path.Homotopic.Quotient.mk (tautLiftPrefix L G_base hG_cont hG0 (u, 1)))
              (Path.Homotopic.Quotient.mk
                ((tautLiftPrefix L G_base hG_cont hG0 (u, 1)).cast rfl hFu1.symm)) :=
            Path.Homotopic.hpath_hext fun _ ↦ rfl
          exact hcast_heq.trans (heq_of_eq (Path.Homotopic.Quotient.eq.mpr hhom_u))
    }⟩
  intro x₀ γ
  let γ₀ : Path (1 : UnivCover L) 1 := {
    toFun := fun t ↦ x₀⁻¹ * γ t
    continuous_toFun := continuous_const.mul γ.continuous
    source' := by rw [γ.source, inv_mul_cancel]
    target' := by rw [γ.target, inv_mul_cancel]
  }
  obtain ⟨H₀⟩ := hloop1 γ₀
  exact ⟨{
    toContinuousMap := ⟨fun q : I × I ↦ x₀ * H₀ q, continuous_const.mul H₀.continuous⟩
    map_zero_left := fun t ↦ by
      change x₀ * H₀ (0, t) = γ t
      rw [H₀.apply_zero]
      change x₀ * (x₀⁻¹ * γ t) = γ t
      group
    map_one_left := fun t ↦ by
      change x₀ * H₀ (1, t) = x₀
      rw [H₀.apply_one]
      exact mul_one x₀
    prop' := fun s t ht ↦ by
      change x₀ * H₀ (s, t) = γ t
      rcases ht with rfl | ht1
      · rw [H₀.source, mul_one, γ.source]
      · rw [Set.mem_singleton_iff] at ht1; subst ht1
        rw [H₀.target, mul_one, γ.target]
  }⟩

attribute [irreducible] tautLiftPrefix tautLiftMap liftPathFromOne

/-!
## Section 6: Finite Open-Ball Nerve Generation of `(univProj L).ker` & Torsion Criterion
-/

/-- Commutative group structure on the central covering kernel `(univProj L).ker`. -/
instance instCommGroupUnivProjKer : CommGroup (univProj L).ker :=
  { (univProj L).ker.toGroup with
    mul_comm := fun a b ↦ Subtype.ext
      (Subgroup.mem_center_iff.mp (univProj_ker_le_center L b.2) a.1) }

end UnivCoverConstruction

private lemma zpow_mod_nat_eq {M : Type*} [CommGroup M] (x : M) {n : ℕ} (hn : 0 < n)
    (hx : x ^ n = 1) (z : ℤ) :
    x ^ z = x ^ (z % (n : ℤ)).toNat := by
  have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmod_nn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hnZ
  have hdiv : (n : ℤ) * (z / (n : ℤ)) + z % (n : ℤ) = z := Int.mul_ediv_add_emod z (n : ℤ)
  have hxZ : x ^ (n : ℤ) = 1 := by rw [zpow_natCast, hx]
  calc x ^ z = x ^ ((n : ℤ) * (z / (n : ℤ)) + z % (n : ℤ)) := by rw [hdiv]
    _ = (x ^ (n : ℤ)) ^ (z / (n : ℤ)) * x ^ (z % (n : ℤ)) := by rw [zpow_add, zpow_mul]
    _ = x ^ (z % (n : ℤ)) := by rw [hxZ, one_zpow, one_mul]
    _ = x ^ (z % (n : ℤ)).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]

private lemma real_hom_zpow {M : Type*} [CommGroup M] {φ : M → ℝ}
    (h1 : φ 1 = 0) (hmul : ∀ a b : M, φ (a * b) = φ a + φ b) (x : M) (z : ℤ) :
    φ (x ^ z) = (z : ℝ) * φ x := by
  have hnat : ∀ k : ℕ, φ (x ^ k) = (k : ℝ) * φ x := by
    intro k; induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, hmul, ih]; push_cast; ring
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
  · simp [hnat k]
  · rw [zpow_neg, zpow_natCast]
    have hinv : φ ((x ^ k)⁻¹) + φ (x ^ k) = 0 := by rw [← hmul, inv_mul_cancel, h1]
    have hn : φ ((x ^ k)⁻¹) = -φ (x ^ k) := by linarith
    rw [hn, hnat k]; push_cast; ring

/-- One-generator Baer extension step for real-valued homomorphisms on subgroups of
a `CommGroup`. -/
private lemma extend_real_hom_step {M : Type*} [CommGroup M]
    (B : Subgroup M) (x : M) (φ : B → ℝ)
    (h1 : φ 1 = 0) (hmul : ∀ a b : B, φ (a * b) = φ a + φ b) :
    ∃ (B' : Subgroup M) (φ' : B' → ℝ),
      B ≤ B' ∧ x ∈ B' ∧ φ' 1 = 0 ∧
      (∀ a b : B', φ' (a * b) = φ' a + φ' b) ∧
      (∀ (b : M) (hb : b ∈ B) (hb' : b ∈ B'), φ' ⟨b, hb'⟩ = φ ⟨b, hb⟩) := by
  classical
  let B' : Subgroup M :=
    { carrier := {y : M | ∃ (b : B) (z : ℤ), y = b.1 * x ^ z}
      one_mem' := ⟨1, 0, by simp⟩
      mul_mem' := fun {y₁ y₂} ⟨b₁, z₁, hy₁⟩ ⟨b₂, z₂, hy₂⟩ ↦
        ⟨b₁ * b₂, z₁ + z₂, by
          rw [hy₁, hy₂, Subgroup.coe_mul, zpow_add]
          simp only [mul_assoc, mul_left_comm]⟩
      inv_mem' := fun {y} ⟨b, z, hy⟩ ↦
        ⟨b⁻¹, -z, by
          rw [hy, Subgroup.coe_inv, _root_.mul_inv_rev, zpow_neg]
          simp only [mul_comm]⟩ }
  have hB_le : B ≤ B' := fun b hb ↦ ⟨⟨b, hb⟩, 0, by simp⟩
  have hx_mem : x ∈ B' := ⟨1, 1, by simp⟩
  choose b_rep z_rep hrep using fun y : B' ↦ y.2
  by_cases hex : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ B
  · let _ : DecidablePred (fun n : ℕ ↦ 0 < n ∧ x ^ n ∈ B) := Classical.decPred _
    set k₀ : ℕ := Nat.find hex
    have hk₀_spec : 0 < k₀ ∧ x ^ k₀ ∈ B := Nat.find_spec hex
    have hk₀_pos : 0 < k₀ := hk₀_spec.1
    have hk₀_mem : x ^ k₀ ∈ B := hk₀_spec.2
    have hk₀_min : ∀ j : ℕ, j < k₀ → 0 < j → x ^ j ∉ B :=
      fun j hj hj0 hmem ↦ Nat.find_min hex hj ⟨hj0, hmem⟩
    set α : ℝ := φ ⟨x ^ k₀, hk₀_mem⟩ / (k₀ : ℝ)
    have hwell : ∀ (b₁ b₂ : B) (z₁ z₂ : ℤ),
        b₁.1 * x ^ z₁ = b₂.1 * x ^ z₂ →
        φ b₁ + (z₁ : ℝ) * α = φ b₂ + (z₂ : ℝ) * α := by
      intro b₁ b₂ z₁ z₂ heq
      set d : ℤ := z₁ - z₂
      have hxd : x ^ d = b₁.1⁻¹ * b₂.1 := by
        dsimp [d]; rw [zpow_sub, eq_inv_mul_iff_mul_eq]
        calc b₁.1 * (x ^ z₁ * (x ^ z₂)⁻¹) = (b₁.1 * x ^ z₁) * (x ^ z₂)⁻¹ := by group
          _ = (b₂.1 * x ^ z₂) * (x ^ z₂)⁻¹ := by rw [heq]
          _ = b₂.1 := by group
      have hxd_B : x ^ d ∈ B := hxd ▸ B.mul_mem (B.inv_mem b₁.2) b₂.2
      set q : ℤ := d / (k₀ : ℤ)
      set r : ℤ := d % (k₀ : ℤ)
      have hkZ_ne : (k₀ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀_pos.ne'
      have hdiv : (k₀ : ℤ) * q + r = d := Int.mul_ediv_add_emod d (k₀ : ℤ)
      have hr_nn : 0 ≤ r := Int.emod_nonneg d hkZ_ne
      have hr_lt : r < (k₀ : ℤ) := Int.emod_lt_of_pos d (Nat.cast_pos.mpr hk₀_pos)
      have hxkq_B : x ^ ((k₀ : ℤ) * q) ∈ B := by
        rw [zpow_mul, zpow_natCast]; exact B.zpow_mem hk₀_mem q
      have hxr_B : x ^ r ∈ B := by
        have h1 : x ^ r = x ^ d * (x ^ ((k₀ : ℤ) * q))⁻¹ := by
          rw [← hdiv, zpow_add]; group
        rw [h1]; exact B.mul_mem hxd_B (B.inv_mem hxkq_B)
      have hr0 : r = 0 := by
        have hr_nat : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr_nn).symm
        by_contra hr_ne
        have hr_pos_nat : 0 < r.toNat := by omega
        have hr_lt_nat : r.toNat < k₀ := by omega
        have hpow_B : x ^ r.toNat ∈ B := by
          rwa [hr_nat, zpow_natCast] at hxr_B
        exact hk₀_min r.toNat hr_lt_nat hr_pos_nat hpow_B
      have hd_eq : d = (k₀ : ℤ) * q := by linarith
      have hb₂_eq : b₂ = b₁ * ⟨x ^ k₀, hk₀_mem⟩ ^ q := by
        apply Subtype.ext
        change b₂.1 = b₁.1 * (x ^ k₀) ^ q
        rw [← zpow_natCast, ← zpow_mul, ← hd_eq, hxd]; group
      have hφ_b₂ : φ b₂ = φ b₁ + (q : ℝ) * φ ⟨x ^ k₀, hk₀_mem⟩ := by
        rw [hb₂_eq, hmul, real_hom_zpow h1 hmul]
      have hkR_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀_pos.ne'
      have hd_real : (z₁ : ℝ) - (z₂ : ℝ) = (k₀ : ℝ) * (q : ℝ) := by
        have := congrArg (fun n : ℤ ↦ (n : ℝ)) hd_eq
        dsimp [d] at this; push_cast at this; exact this
      have hz₁_eq : (z₁ : ℝ) = (z₂ : ℝ) + (k₀ : ℝ) * (q : ℝ) := by linarith [hd_real]
      rw [hφ_b₂, hz₁_eq]; dsimp only [α]
      field_simp [hkR_ne]
      ring
    let φ' : B' → ℝ := fun y ↦ φ (b_rep y) + (z_rep y : ℝ) * α
    refine ⟨B', φ', hB_le, hx_mem, ?_, ?_, ?_⟩
    · have h := hwell (b_rep 1) 1 (z_rep 1) 0 (by simpa using (hrep 1).symm)
      simpa [φ', h1] using h
    · intro u v
      have huv_eq : (b_rep (u * v)).1 * x ^ z_rep (u * v) =
          (b_rep u * b_rep v).1 * x ^ (z_rep u + z_rep v) := by
        rw [← hrep (u * v), Subgroup.coe_mul, hrep u, hrep v, Subgroup.coe_mul, zpow_add]
        simp only [mul_assoc, mul_left_comm]
      have hw :=
        hwell (b_rep (u * v)) (b_rep u * b_rep v) (z_rep (u * v)) (z_rep u + z_rep v) huv_eq
      dsimp [φ']
      rw [hw, hmul, Int.cast_add]; ring
    · intro b hb hb'
      have hw := hwell (b_rep ⟨b, hb'⟩) ⟨b, hb⟩ (z_rep ⟨b, hb'⟩) 0 (by
        simpa using (hrep ⟨b, hb'⟩).symm)
      simpa [φ'] using hw
  · push Not at hex
    have hwell : ∀ (b₁ b₂ : B) (z₁ z₂ : ℤ),
        b₁.1 * x ^ z₁ = b₂.1 * x ^ z₂ → b₁ = b₂ ∧ z₁ = z₂ := by
      intro b₁ b₂ z₁ z₂ heq
      have hz : z₁ = z₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · set k : ℕ := (z₂ - z₁).toNat
          have hk_pos : 0 < k := by omega
          have hxk : (x ^ k : M) = b₂.1⁻¹ * b₁.1 := by
            have hkZ : (k : ℤ) = z₂ - z₁ := Int.toNat_of_nonneg (by omega)
            rw [← zpow_natCast, hkZ, zpow_sub, eq_inv_mul_iff_mul_eq]
            calc b₂.1 * (x ^ z₂ * (x ^ z₁)⁻¹) = (b₂.1 * x ^ z₂) * (x ^ z₁)⁻¹ := by group
              _ = (b₁.1 * x ^ z₁) * (x ^ z₁)⁻¹ := by rw [← heq]
              _ = b₁.1 := by group
          exact hex k hk_pos (hxk ▸ B.mul_mem (B.inv_mem b₂.2) b₁.2)
        · set k : ℕ := (z₁ - z₂).toNat
          have hk_pos : 0 < k := by omega
          have hxk : (x ^ k : M) = b₁.1⁻¹ * b₂.1 := by
            have hkZ : (k : ℤ) = z₁ - z₂ := Int.toNat_of_nonneg (by omega)
            rw [← zpow_natCast, hkZ, zpow_sub, eq_inv_mul_iff_mul_eq]
            calc b₁.1 * (x ^ z₁ * (x ^ z₂)⁻¹) = (b₁.1 * x ^ z₁) * (x ^ z₂)⁻¹ := by group
              _ = (b₂.1 * x ^ z₂) * (x ^ z₂)⁻¹ := by rw [heq]
              _ = b₂.1 := by group
          exact hex k hk_pos (hxk ▸ B.mul_mem (B.inv_mem b₁.2) b₂.2)
      subst hz
      exact ⟨Subtype.ext (mul_right_cancel heq), rfl⟩
    let φ' : B' → ℝ := fun y ↦ φ (b_rep y)
    refine ⟨B', φ', hB_le, hx_mem, ?_, ?_, ?_⟩
    · have hw := (hwell (b_rep 1) 1 (z_rep 1) 0 (by simpa using (hrep 1).symm)).1
      dsimp [φ']; rw [hw, h1]
    · intro u v
      have huv_eq : (b_rep (u * v)).1 * x ^ z_rep (u * v) =
          (b_rep u * b_rep v).1 * x ^ (z_rep u + z_rep v) := by
        rw [← hrep (u * v), Subgroup.coe_mul, hrep u, hrep v, Subgroup.coe_mul, zpow_add]
        simp only [mul_assoc, mul_left_comm]
      have hw := (hwell _ _ _ _ huv_eq).1
      dsimp [φ']; rw [hw, hmul]
    · intro b hb hb'
      have hw := (hwell (b_rep ⟨b, hb'⟩) ⟨b, hb⟩ (z_rep ⟨b, hb'⟩) 0 (by
        simpa using (hrep ⟨b, hb'⟩).symm)).1
      dsimp [φ']; rw [hw]

/-- Finitely generated commutative group whose real-valued homomorphisms all vanish is finite. -/
private lemma finite_commGroup_of_fg_and_no_real_hom {M : Type*} [CommGroup M]
    (S : Finset M) (hgen : Subgroup.closure (S : Set M) = ⊤)
    (hno_hom : ∀ φ : M → ℝ, φ 1 = 0 → (∀ a b : M, φ (a * b) = φ a + φ b) → ∀ a : M, φ a = 0) :
    Finite M := by
  classical
  set m : ℕ := S.card
  let eS : Fin m ≃ S := S.equivFin.symm
  let g : Fin m → M := fun i ↦ (eS i).1
  by_cases htors : ∀ i : Fin m, ∃ n : ℕ, 0 < n ∧ (g i) ^ n = 1
  · choose n_ord hn_pos hn_pow using htors
    let _ : ∀ i : Fin m, NeZero (n_ord i) := fun i ↦ ⟨(hn_pos i).ne'⟩
    let evalFin : (∀ i : Fin m, Fin (n_ord i)) → M :=
      fun f ↦ ∏ i : Fin m, (g i) ^ (f i).val
    let K : Subgroup M :=
      { carrier := Set.range evalFin
        one_mem' := ⟨fun i ↦ ⟨0, hn_pos i⟩, by simp [evalFin]⟩
        mul_mem' := fun {a b} ⟨fa, hfa⟩ ⟨fb, hfb⟩ ↦
          ⟨fun i ↦ ⟨((fa i).val + (fb i).val) % n_ord i, Nat.mod_lt _ (hn_pos i)⟩, by
            subst hfa; subst hfb
            dsimp [evalFin]
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← pow_add]
            have h :=
              zpow_mod_nat_eq (g i) (hn_pos i) (hn_pow i) (((fa i).val + (fb i).val : ℕ) : ℤ)
            have hmod : ((((fa i).val + (fb i).val : ℕ) : ℤ) % (n_ord i : ℤ)).toNat =
                ((fa i).val + (fb i).val) % n_ord i := by omega
            rw [hmod, zpow_natCast] at h
            exact h.symm⟩
        inv_mem' := fun {a} ⟨fa, hfa⟩ ↦
          ⟨fun i ↦ ⟨((-((fa i).val : ℤ)) % (n_ord i : ℤ)).toNat, by
              have hlt := Int.emod_lt_of_pos (-((fa i).val : ℤ)) (Nat.cast_pos.mpr (hn_pos i))
              have hnn := Int.emod_nonneg (-((fa i).val : ℤ)) (Nat.cast_ne_zero.mpr (hn_pos i).ne')
              omega⟩, by
            subst hfa
            dsimp [evalFin]
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have h := zpow_mod_nat_eq (g i) (hn_pos i) (hn_pow i) (-((fa i).val : ℤ))
            rw [zpow_neg, zpow_natCast] at h
            exact h.symm⟩ }
    have hS_le : (S : Set M) ⊆ K := by
      intro x hxS
      let i₀ : Fin m := eS.symm ⟨x, hxS⟩
      have hgi₀ : g i₀ = x := congrArg Subtype.val (eS.apply_symm_apply ⟨x, hxS⟩)
      refine ⟨fun i ↦ if i = i₀ then ⟨1 % n_ord i, Nat.mod_lt _ (hn_pos i)⟩ else ⟨0, hn_pos i⟩, ?_⟩
      dsimp [evalFin]
      rw [Finset.prod_eq_single i₀]
      · simp only [↓reduceIte]
        have h1 : (g i₀) ^ (1 % n_ord i₀) = g i₀ := by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (hn_pos i₀)) with hord1 | hgt
          · rw [← hord1, Nat.mod_self, pow_zero]
            have hp1 := hn_pow i₀
            rw [← hord1, pow_one] at hp1
            exact hp1.symm
          · rw [Nat.mod_eq_of_lt hgt, pow_one]
        exact h1.trans hgi₀
      · intro j _ hj; simp [hj]
      · intro hm_abs; exact absurd (Finset.mem_univ i₀) hm_abs
    have hK_top : K = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le K).mpr hS_le)
    have hsurj : Function.Surjective evalFin := fun y ↦ by
      have hy : y ∈ K := hK_top ▸ Subgroup.mem_top y
      exact hy
    exact Finite.of_surjective evalFin hsurj
  · exfalso
    push Not at htors
    obtain ⟨i₀, hi₀_inf⟩ := htors
    set a₀ : M := g i₀
    -- Build initial subgroup `B₀ = zpowers a₀` with `φ₀ (a₀ ^ z) = z`
    let B₀ : Subgroup M := Subgroup.zpowers a₀
    have ha₀_zpow_inj : ∀ z₁ z₂ : ℤ, a₀ ^ z₁ = a₀ ^ z₂ → z₁ = z₂ := by
      intro z₁ z₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set k : ℕ := (z₂ - z₁).toNat
        have hk : 0 < k := by omega
        have hkZ : (k : ℤ) = z₂ - z₁ := Int.toNat_of_nonneg (by omega)
        have h1 : a₀ ^ k = 1 := by
          rw [← zpow_natCast, hkZ, zpow_sub, heq, mul_inv_cancel]
        exact hi₀_inf k hk h1
      · set k : ℕ := (z₁ - z₂).toNat
        have hk : 0 < k := by omega
        have hkZ : (k : ℤ) = z₁ - z₂ := Int.toNat_of_nonneg (by omega)
        have h1 : a₀ ^ k = 1 := by
          rw [← zpow_natCast, hkZ, zpow_sub, heq, mul_inv_cancel]
        exact hi₀_inf k hk h1
    choose z₀ hz₀ using fun b : B₀ ↦ Subgroup.mem_zpowers_iff.mp b.2
    let φ₀ : B₀ → ℝ := fun b ↦ (z₀ b : ℝ)
    have hφ₀_1 : φ₀ 1 = 0 := by
      have hz : z₀ 1 = 0 := ha₀_zpow_inj (z₀ 1) 0 (by simpa using hz₀ 1)
      simp [φ₀, hz]
    have hφ₀_mul : ∀ u v : B₀, φ₀ (u * v) = φ₀ u + φ₀ v := by
      intro u v
      have hz : z₀ (u * v) = z₀ u + z₀ v := ha₀_zpow_inj _ _ (by
        rw [hz₀ (u * v), Subgroup.coe_mul, ← hz₀ u, ← hz₀ v, ← zpow_add])
      simp [φ₀, hz]
    have hφ₀_a₀ : ∀ ha : a₀ ∈ B₀, φ₀ ⟨a₀, ha⟩ = 1 := fun ha ↦ by
      have hz : z₀ ⟨a₀, ha⟩ = 1 := ha₀_zpow_inj _ 1 (by simpa using hz₀ ⟨a₀, ha⟩)
      simp [φ₀, hz]
    -- Inductively extend across all `k ≤ m` generators
    have hext_k : ∀ k : ℕ, k ≤ m →
        ∃ (Bk : Subgroup M) (φk : Bk → ℝ),
          a₀ ∈ Bk ∧ (∀ j : Fin m, j.val < k → g j ∈ Bk) ∧
          φk 1 = 0 ∧ (∀ u v : Bk, φk (u * v) = φk u + φk v) ∧
          (∀ ha : a₀ ∈ Bk, φk ⟨a₀, ha⟩ = 1) := by
      intro k; induction k with
      | zero =>
          intro _
          exact ⟨B₀, φ₀, Subgroup.mem_zpowers a₀, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
            hφ₀_1, hφ₀_mul, hφ₀_a₀⟩
      | succ k ih =>
          intro hkm
          obtain ⟨Bk, φk, ha₀k, hgk, h1k, hmulk, hvalk⟩ := ih (by omega)
          let jk : Fin m := ⟨k, hkm⟩
          obtain ⟨Bk', φk', hle, hg_mem, h1', hmul', hext⟩ :=
            extend_real_hom_step Bk (g jk) φk h1k hmulk
          refine ⟨Bk', φk', hle ha₀k, ?_, h1', hmul',
            fun ha' ↦ (hext a₀ ha₀k ha').trans (hvalk ha₀k)⟩
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hle (hgk j hlt)
          · have hjeq : j = jk := Fin.ext heq
            exact hjeq ▸ hg_mem
    obtain ⟨Bm, φm, ha₀m, hgm, h1m, hmulm, hvalm⟩ := hext_k m le_rfl
    have hS_sub : (S : Set M) ⊆ Bm := by
      intro x hxS
      let j : Fin m := eS.symm ⟨x, hxS⟩
      have hgj : g j = x := congrArg Subtype.val (eS.apply_symm_apply ⟨x, hxS⟩)
      exact hgj ▸ hgm j j.isLt
    have hBm_top : Bm = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le Bm).mpr hS_sub)
    let Φ_all : M → ℝ := fun x ↦ φm ⟨x, hBm_top ▸ Subgroup.mem_top x⟩
    have hΦ1 : Φ_all 1 = 0 := h1m
    have hΦmul : ∀ x y : M, Φ_all (x * y) = Φ_all x + Φ_all y := fun x y ↦ by
      have hsub : (⟨x * y, hBm_top ▸ Subgroup.mem_top (x * y)⟩ : Bm) =
          ⟨x, hBm_top ▸ Subgroup.mem_top x⟩ * ⟨y, hBm_top ▸ Subgroup.mem_top y⟩ := rfl
      dsimp only [Φ_all]; rw [hsub]; exact hmulm _ _
    have hzero := hno_hom Φ_all hΦ1 hΦmul a₀
    have hone : Φ_all a₀ = 1 := hvalm _
    linarith

section UnivCoverConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- Finite open-ball nerve cover of `carrierRange L` and finite generation of `(univProj L).ker`. -/
lemma exists_nerve_cover_and_fg_ker :
    ∃ (A : Finset (carrierRange L)) (sSec : carrierRange L → UnivCover L),
      (1 : carrierRange L) ∈ A ∧
      sSec 1 = 1 ∧
      (∀ a : carrierRange L, univProj L (sSec a) = a) ∧
      (∀ h : carrierRange L, ∃ a ∈ A, a⁻¹ * h ∈ ballH L (nerveRad L)) ∧
      ∃ S_gen : Finset (univProj L).ker,
        Subgroup.closure (S_gen : Set (univProj L).ker) = ⊤ := by
  classical
  have hrn_pos : 0 < nerveRad L := nerveRad_pos L
  have hcov : (Set.univ : Set (carrierRange L)) ⊆
      ⋃ a : carrierRange L, {h : carrierRange L | a⁻¹ * h ∈ ballH L (nerveRad L)} := by
    intro h _
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    change h⁻¹ * h ∈ ballH L (nerveRad L)
    rw [inv_mul_cancel]; exact one_mem_ballH L hrn_pos
  obtain ⟨A₀, hA₀_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun a : carrierRange L ↦ {h : carrierRange L | a⁻¹ * h ∈ ballH L (nerveRad L)})
    (fun a ↦ (isOpen_ballH L _).preimage (continuous_const.mul continuous_id)) hcov
  let A : Finset (carrierRange L) := insert 1 A₀
  have h1A : (1 : carrierRange L) ∈ A := Finset.mem_insert_self 1 A₀
  have hA_cov : ∀ h : carrierRange L, ∃ a ∈ A, a⁻¹ * h ∈ ballH L (nerveRad L) := by
    intro h
    have hh := hA₀_cov (Set.mem_univ h)
    rw [Set.mem_iUnion₂] at hh
    obtain ⟨a, haA₀, hah⟩ := hh
    exact ⟨a, Finset.mem_insert_of_mem haA₀, hah⟩
  obtain ⟨rawSec, hrawSec⟩ := Classical.axiomOfChoice (surjective_univProj L)
  let sSec : carrierRange L → UnivCover L := fun a ↦ if a = 1 then 1 else rawSec a
  have hsSec1 : sSec 1 = 1 := by simp [sSec]
  have hsSec_proj : ∀ a : carrierRange L, univProj L (sSec a) = a := by
    intro a; dsimp only [sSec]; split_ifs with ha
    · subst ha; exact map_one _
    · exact hrawSec a
  -- Transition cocycle elements for pairs `(a, b) ∈ A ×ˢ A` with `a⁻¹ * b ∈ ballH L (sheetRad1 L)`
  let _ : DecidablePred (fun p : carrierRange L × carrierRange L ↦
      p.1⁻¹ * p.2 ∈ ballH L (sheetRad1 L)) := Classical.decPred _
  let pairs : Finset (carrierRange L × carrierRange L) :=
    (A ×ˢ A).filter (fun p ↦ p.1⁻¹ * p.2 ∈ ballH L (sheetRad1 L))
  have hr1_le4 : sheetRad1 L ≤ 4 * chartRad0 L := sheetRad1_le_four_chartRad0 L
  let cocycleOf : ∀ p : carrierRange L × carrierRange L,
      p.1⁻¹ * p.2 ∈ ballH L (sheetRad1 L) → (univProj L).ker :=
    fun p hp ↦ ⟨sSec p.1 * localLift L (p.1⁻¹ * p.2) (ballH_mono L hr1_le4 hp) * (sSec p.2)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hsSec_proj, hsSec_proj]
      simp only [univProj_apply, localLift_endpoint]
      group⟩
  let S_gen : Finset (univProj L).ker :=
    pairs.attach.image (fun q ↦ cocycleOf q.1 (((Finset.mem_filter (s := A ×ˢ A)).mp q.2).2))
  refine ⟨A, sSec, h1A, hsSec1, hsSec_proj, hA_cov, S_gen, ?_⟩
  rw [eq_top_iff]
  intro z _
  -- Symmetrized generating neighborhood `U_sym := {x | ∃ u ∈ ballH nerveRad, x = localLift u}`
  have hrn_le_s1 : nerveRad L ≤ sheetRad1 L := nerveRad_le_sheetRad1 L
  have hrn_le4 : nerveRad L ≤ 4 * chartRad0 L := hrn_le_s1.trans hr1_le4
  let U_sym : Set (UnivCover L) :=
    {w : UnivCover L | ∃ (u : carrierRange L) (hu : u ∈ ballH L (nerveRad L)),
      w = localLift L u (ballH_mono L hrn_le4 hu)}
  have hU_nhds : U_sym ∈ 𝓝 (1 : UnivCover L) := by
    refine Filter.mem_of_superset (sheetU_mem_nhds L 1 hrn_pos hrn_le_s1) ?_
    rintro w ⟨u, hu, _, rfl⟩
    exact ⟨u, hu, one_mul _⟩
  have hU_sym_inv : ∀ w ∈ U_sym, w⁻¹ ∈ U_sym := by
    rintro w ⟨u, hu, rfl⟩
    refine ⟨u⁻¹, inv_mem_ballH L hu, ?_⟩
    rw [localLift_irrel L rfl (ballH_mono L hrn_le4 hu)
      (ballH_mono L hr1_le4 (ballH_mono L hrn_le_s1 hu))]
    exact localLift_inv L (ballH_mono L hrn_le_s1 hu)
  -- Word subgroup `W` of finite products of elements of `U_sym` equals `⊤`
  let W : Subgroup (UnivCover L) :=
    { carrier := {x : UnivCover L | ∃ (l : List (UnivCover L)), (∀ w ∈ l, w ∈ U_sym) ∧ l.prod = x}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := fun {x y} ⟨lx, hlx, hpx⟩ ⟨ly, hly, hpy⟩ ↦
        ⟨lx ++ ly, fun w hw ↦ (List.mem_append.mp hw).elim (hlx w) (hly w),
          by rw [List.prod_append, hpx, hpy]⟩
      inv_mem' := fun {x} ⟨lx, hlx, hpx⟩ ↦
        ⟨(lx.map Inv.inv).reverse, fun w hw ↦ by
            rw [List.mem_reverse, List.mem_map] at hw
            obtain ⟨v, hv, rfl⟩ := hw
            exact hU_sym_inv v (hlx v hv),
          by
            have hrev : ∀ l : List (UnivCover L), ((l.map Inv.inv).reverse).prod = l.prod⁻¹ := by
              intro l; induction l with
              | nil => simp
              | cons head tail ih =>
                  rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
                    List.prod_nil, mul_one, ih, List.prod_cons, _root_.mul_inv_rev]
            rw [hrev, hpx]⟩ }
  have hW_top : W = ⊤ := by
    have hcl : Subgroup.closure U_sym = ⊤ := subgroup_closure_eq_top_of_mem_nhds_one hU_nhds
    exact eq_top_iff.mpr (hcl ▸ (Subgroup.closure_le W).mpr fun w hw ↦
      ⟨[w], fun v hv ↦ (List.mem_singleton.mp hv) ▸ hw, List.prod_singleton⟩)
  -- Track `l.prod = c * sSec a * localLift (a⁻¹ * h)` along any `U_sym`-word `l`
  have hword_track : ∀ (l : List (UnivCover L)), (∀ w ∈ l, w ∈ U_sym) →
      ∀ (a_end : carrierRange L), a_end ∈ A →
      ∀ (ha_ball : a_end⁻¹ * univProj L l.prod ∈ ballH L (nerveRad L)),
      ∃ c ∈ Subgroup.closure (S_gen : Set (univProj L).ker),
        l.prod = c.1 * sSec a_end *
          localLift L (a_end⁻¹ * univProj L l.prod)
            (ballH_mono L hrn_le4 ha_ball) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
        intro _ a_end ha_end ha_ball
        have h1_pair : ((1 : carrierRange L), a_end) ∈ pairs := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1A, ha_end⟩, ?_⟩
          have : (1 : carrierRange L)⁻¹ * a_end = (a_end⁻¹ * 1)⁻¹ := by group
          rw [this]
          exact ballH_mono L hrn_le_s1 (inv_mem_ballH L (by simpa using ha_ball))
        let c₁ : (univProj L).ker := cocycleOf (1, a_end) (Finset.mem_filter.mp h1_pair).2
        have hc₁_mem : c₁ ∈ Subgroup.closure (S_gen : Set (univProj L).ker) := by
          apply Subgroup.subset_closure
          exact Finset.mem_image.mpr ⟨⟨(1, a_end), h1_pair⟩, Finset.mem_attach _ _, rfl⟩
        refine ⟨c₁, hc₁_mem, ?_⟩
        have hinv_ball : a_end ∈ ballH L (sheetRad1 L) := by
          have : a_end = (a_end⁻¹ * 1)⁻¹ := by group
          rw [this]
          exact ballH_mono L hrn_le_s1 (inv_mem_ballH L (by simpa using ha_ball))
        have hc₁_mul : c₁.1 * sSec a_end =
            localLift L a_end (ballH_mono L hr1_le4 hinv_ball) := by
          dsimp only [c₁, cocycleOf]
          rw [hsSec1, one_mul, inv_mul_cancel_right]
          exact localLift_irrel L (by group) _ _
        have hprod_ll : localLift L a_end (ballH_mono L hr1_le4 hinv_ball) *
            localLift L (a_end⁻¹ * univProj L ([] : List (UnivCover L)).prod)
              (ballH_mono L hrn_le4 ha_ball) = 1 := by
          have hb2 : a_end⁻¹ * univProj L ([] : List (UnivCover L)).prod ∈ ballH L (sheetRad1 L) :=
            ballH_mono L hrn_le_s1 ha_ball
          rw [localLift_irrel L rfl (ballH_mono L hrn_le4 ha_ball) (ballH_mono L hr1_le4 hb2),
            localLift_mul L hinv_ball hb2]
          exact (localLift_irrel L (by simp) _ _).trans (localLift_one L)
        rw [hc₁_mul, hprod_ll, List.prod_nil]
    | append_singleton init w ih =>
        intro hw_all a_end ha_end ha_ball
        have hw_mem : w ∈ U_sym := hw_all w (by simp)
        obtain ⟨u, hu_rn, hw_eq⟩ := hw_mem
        set h_prev : carrierRange L := univProj L init.prod
        obtain ⟨a_prev, ha_prevA, ha_prev_ball⟩ := hA_cov h_prev
        obtain ⟨c_prev, hc_prev_mem, hinit_eq⟩ :=
          ih (fun v hv ↦ hw_all v (List.mem_append_left _ hv)) a_prev ha_prevA ha_prev_ball
        -- Check `a_prev⁻¹ * a_end ∈ ballH sheetRad1`
        have hstep_2rn : a_prev⁻¹ * (h_prev * u) ∈ ballH L (2 * nerveRad L) := by
          have heq : a_prev⁻¹ * (h_prev * u) = (a_prev⁻¹ * h_prev) * u := by group
          rw [heq]; simpa [two_mul] using mul_mem_ballH L ha_prev_ball hu_rn
        have hwp : univProj L (init ++ [w]).prod = h_prev * u := by
          rw [List.prod_append, List.prod_singleton, map_mul, hw_eq, univProj_localLift]
        have hend_rn : a_end⁻¹ * (h_prev * u) ∈ ballH L (nerveRad L) := by
          rwa [hwp] at ha_ball
        have hab_s1 : a_prev⁻¹ * a_end ∈ ballH L (sheetRad1 L) := by
          have heq : a_prev⁻¹ * a_end = (a_prev⁻¹ * (h_prev * u)) * (a_end⁻¹ * (h_prev * u))⁻¹ := by
            group
          rw [heq]
          have hm := mul_mem_ballH L hstep_2rn (inv_mem_ballH L hend_rn)
          have h3 : 2 * nerveRad L + nerveRad L = sheetRad1 L := by unfold nerveRad; ring
          rwa [h3] at hm
        have hpair : (a_prev, a_end) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_prevA, ha_end⟩, hab_s1⟩
        let γ_step : (univProj L).ker := cocycleOf (a_prev, a_end) hab_s1
        have hγ_mem : γ_step ∈ Subgroup.closure (S_gen : Set (univProj L).ker) :=
          Subgroup.subset_closure
            (Finset.mem_image.mpr ⟨⟨(a_prev, a_end), hpair⟩, Finset.mem_attach _ _, rfl⟩)
        refine ⟨c_prev * γ_step, Subgroup.mul_mem _ hc_prev_mem hγ_mem, ?_⟩
        conv_lhs => rw [List.prod_append, List.prod_singleton, hinit_eq, hw_eq]
        have hb_prev_s1 : a_prev⁻¹ * h_prev ∈ ballH L (sheetRad1 L) :=
          ballH_mono L hrn_le_s1 ha_prev_ball
        have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hrn_le_s1 hu_rn
        have hend_s1 : a_end⁻¹ * (h_prev * u) ∈ ballH L (sheetRad1 L) :=
          ballH_mono L hrn_le_s1 hend_rn
        have hstep_4 : (a_prev⁻¹ * h_prev) * u ∈ ballH L (4 * chartRad0 L) :=
          mul_mem_ball4_of_sheetRad1 L hb_prev_s1 hu_s1
        have hmul1 : localLift L (a_prev⁻¹ * h_prev) (ballH_mono L hrn_le4 ha_prev_ball) *
            localLift L u (ballH_mono L hrn_le4 hu_rn) =
            localLift L ((a_prev⁻¹ * h_prev) * u) hstep_4 := by
          rw [localLift_irrel L rfl (ballH_mono L hrn_le4 ha_prev_ball)
              (ballH_mono L hr1_le4 hb_prev_s1),
            localLift_irrel L rfl (ballH_mono L hrn_le4 hu_rn) (ballH_mono L hr1_le4 hu_s1)]
          exact localLift_mul L hb_prev_s1 hu_s1
        have hmul2 : localLift L (a_prev⁻¹ * a_end) (ballH_mono L hr1_le4 hab_s1) *
            localLift L (a_end⁻¹ * (h_prev * u)) (ballH_mono L hr1_le4 hend_s1) =
            localLift L ((a_prev⁻¹ * h_prev) * u) hstep_4 := by
          have hid : (a_prev⁻¹ * a_end) * (a_end⁻¹ * (h_prev * u)) =
              (a_prev⁻¹ * h_prev) * u := by group
          exact (localLift_mul L hab_s1 hend_s1).trans (localLift_irrel L hid _ _)
        let ll_prev := localLift L (a_prev⁻¹ * h_prev) (ballH_mono L hrn_le4 ha_prev_ball)
        let ll_u := localLift L u (ballH_mono L hrn_le4 hu_rn)
        let ll_ab := localLift L (a_prev⁻¹ * a_end) (ballH_mono L hr1_le4 hab_s1)
        let ll_end1 := localLift L (a_end⁻¹ * (h_prev * u)) (ballH_mono L hr1_le4 hend_s1)
        let ll_end := localLift L (a_end⁻¹ * univProj L (init ++ [w]).prod)
          (ballH_mono L hrn_le4 ha_ball)
        have hll_end : ll_end1 = ll_end :=
          localLift_irrel L (congrArg (a_end⁻¹ * ·) hwp.symm) _ _
        have hγ_apply : sSec a_prev * ll_ab = γ_step.1 * sSec a_end := by
          dsimp only [γ_step, cocycleOf, ll_ab]; group
        change c_prev.1 * sSec a_prev * ll_prev * ll_u =
          (c_prev * γ_step).1 * sSec a_end * ll_end
        calc c_prev.1 * sSec a_prev * ll_prev * ll_u
            = c_prev.1 * sSec a_prev * (ll_prev * ll_u) := by group
          _ = c_prev.1 * sSec a_prev * (ll_ab * ll_end1) := by
                dsimp only [ll_prev, ll_u, ll_ab, ll_end1]; rw [hmul1, ← hmul2]
          _ = c_prev.1 * (sSec a_prev * ll_ab) * ll_end1 := by group
          _ = (c_prev * γ_step).1 * sSec a_end * ll_end := by
                rw [hγ_apply, Subgroup.coe_mul, hll_end]; group
  have hz_W : z.1 ∈ W := hW_top ▸ Subgroup.mem_top z.1
  obtain ⟨lz, hlz, hpz⟩ := hz_W
  have hz_ball : (1 : carrierRange L)⁻¹ * univProj L lz.prod ∈ ballH L (nerveRad L) := by
    rw [hpz, z.2, inv_one, one_mul]
    exact one_mem_ballH L hrn_pos
  obtain ⟨c, hc_mem, hprod_eq⟩ := hword_track lz hlz 1 h1A hz_ball
  have hc_eq : z = c := by
    apply Subtype.ext
    rw [← hpz, hprod_eq, hsSec1, mul_one]
    have hll1 : localLift L ((1 : carrierRange L)⁻¹ * univProj L lz.prod)
        (ballH_mono L hrn_le4 hz_ball) = 1 := by
      have h1 : (1 : carrierRange L)⁻¹ * univProj L lz.prod = 1 := by
        rw [hpz, z.2, inv_one, one_mul]
      exact (localLift_irrel L h1 _ _).trans (localLift_one L)
    rw [hll1, mul_one]
  exact hc_eq ▸ hc_mem

/-!
## Section 7: Weyl's Fundamental-Group Finiteness Theorem (`Finite (univProj L).ker`)
-/

/-- Global exponential ray lift `expLift L X : UnivCover L` of `X : lieTangent (carrierRange L)`. -/
def expLiftPath (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    Path (1 : carrierRange L) (expH L X) where
  toFun t := expH L ((t : ℝ) • X)
  continuous_toFun :=
    continuous_expH_of_matrix L (fun t : I ↦ (t : ℝ) • X)
      (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

def expLift (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) : UnivCover L :=
  ⟨expH L X, Path.Homotopic.Quotient.mk (expLiftPath L X)⟩

@[simp] lemma expLift_zero : expLift L 0 = 1 := by
  rw [univOne_mk]
  refine univCover_ext L (expH_zero L) ?_
  exact Path.Homotopic.hpath_hext fun t ↦ by simp [expLiftPath]

lemma expLift_neg (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    expLift L (-X) = (expLift L X)⁻¹ := by
  dsimp only [expLift]
  rw [univInv_mk]
  refine univCover_ext L (expH_neg L X) ?_
  refine Path.Homotopic.hpath_hext fun t ↦ ?_
  change expH L ((t : ℝ) • (-X)) = (expH L ((t : ℝ) • X))⁻¹
  rw [smul_neg, expH_neg]

lemma expLift_nsmul (n : ℕ) (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    expLift L ((n : ℝ) • X) = (expLift L X) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hpow_k : (expH L X) ^ k = expH L ((k : ℝ) • X) := by
        apply Subtype.ext
        rw [Subgroup.coe_pow, expH_coe_unitary, expH_coe_unitary]
        exact (expUnitary_nsmul k X.1 X.2.1).symm
      have hpow_ep : (expH L X) ^ (k + 1) = expH L (((k + 1 : ℕ) : ℝ) • X) := by
        apply Subtype.ext
        rw [Subgroup.coe_pow, expH_coe_unitary, expH_coe_unitary]
        exact (expUnitary_nsmul (k + 1) X.1 X.2.1).symm
      rw [pow_succ, ← ih]
      dsimp only [expLift]
      rw [univMul_mk]
      refine univCover_ext L (by dsimp only; rw [← hpow_ep, pow_succ, hpow_k]) ?_
      refine Path.Homotopic.hpath_hext fun t ↦ ?_
      change expH L ((t : ℝ) • (((k + 1 : ℕ) : ℝ) • X)) =
        expH L ((t : ℝ) • ((k : ℝ) • X)) * expH L ((t : ℝ) • X)
      apply Subtype.ext; apply Subtype.ext
      let Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (t : ℝ) • X.1
      have hY : Yᴴ = -Y := skew_real_smul (t : ℝ) X.2.1
      have hcoe_pow : ∀ (u : Matrix.unitaryGroup (Fin L.repDim) ℂ) (m : ℕ),
          ((u ^ m : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
            (u : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ^ m := by
        intro u m; induction m with
        | zero => rfl
        | succ m ihm => rw [pow_succ, pow_succ, Submonoid.coe_mul, ihm]
      have he1 : NormedSpace.exp (((k + 1 : ℕ) : ℝ) • Y) = (NormedSpace.exp Y) ^ (k + 1) := by
        have h := congrArg Subtype.val (expUnitary_nsmul (k + 1) Y hY)
        rwa [expUnitary_val, hcoe_pow, expUnitary_val] at h
      have he2 : NormedSpace.exp ((k : ℝ) • Y) = (NormedSpace.exp Y) ^ k := by
        have h := congrArg Subtype.val (expUnitary_nsmul k Y hY)
        rwa [expUnitary_val, hcoe_pow, expUnitary_val] at h
      change (expH L ((t : ℝ) • (((k + 1 : ℕ) : ℝ) • X))).1.1 =
        (expH L ((t : ℝ) • ((k : ℝ) • X))).1.1 * (expH L ((t : ℝ) • X)).1.1
      rw [expH_coe_mat, expH_coe_mat, expH_coe_mat]
      change NormedSpace.exp ((t : ℝ) • (((k + 1 : ℕ) : ℝ) • X.1)) =
        NormedSpace.exp ((t : ℝ) • ((k : ℝ) • X.1)) * NormedSpace.exp Y
      rw [smul_comm (t : ℝ) ((k + 1 : ℕ) : ℝ) X.1, smul_comm (t : ℝ) (k : ℝ) X.1,
        he1, he2, pow_succ]

lemma expH_mem_sheetRad1_of_small {X : lieTangent (carrierRange L) (isClosed_carrierRange L)}
    (hX : frobNorm X.1 ≤ sheetRad1 L / 2) :
    expH L X ∈ ballH L (sheetRad1 L) := by
  have h10 : frobNorm X.1 ≤ 1 / 10 := by
    have h1 : sheetRad1 L ≤ chartRad0 L := sheetRad1_le_chartRad0 L
    have h2 : chartRad0 L ≤ 1 / 100 := chartRad0_le_hundredth L
    linarith [sheetRad1_pos L]
  have hzero10 : frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ≤ 1 / 10 := by
    rw [frobNorm_zero]; norm_num
  have hbi := (exp_biLipschitz_tenth h10 hzero10).2
  rw [NormedSpace.exp_zero, sub_zero] at hbi
  change distOneH L (expH L X) < sheetRad1 L
  unfold distOneH
  rw [expH_coe_mat]
  linarith [sheetRad1_pos L]

lemma expLift_eq_localLift_of_small {X : lieTangent (carrierRange L) (isClosed_carrierRange L)}
    (hX : frobNorm X.1 ≤ sheetRad1 L / 2) :
    expLift L X = localLift L (expH L X)
      (ballH_mono L (sheetRad1_le_four_chartRad0 L) (expH_mem_sheetRad1_of_small L hX)) := by
  let h4 : expH L X ∈ ballH L (4 * chartRad0 L) :=
    ballH_mono L (sheetRad1_le_four_chartRad0 L) (expH_mem_sheetRad1_of_small L hX)
  have h10 : frobNorm X.1 ≤ 1 / 10 := by
    have h1 : sheetRad1 L ≤ chartRad0 L := sheetRad1_le_chartRad0 L
    have h2 : chartRad0 L ≤ 1 / 100 := chartRad0_le_hundredth L
    linarith [sheetRad1_pos L]
  have hlog : logH L (expH L X) h4 = X := logH_eq_of_expH L h4 h10 rfl
  rw [localLift_def]
  refine univCover_ext L rfl ?_
  exact Path.Homotopic.hpath_hext fun t ↦ by simp [expLiftPath, localPath, hlog]

lemma conj_expLift (g : UnivCover L)
    (X : lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    g * expLift L X * g⁻¹ =
      expLift L ⟨g.endpoint.1.1 * X.1 * g.endpoint.1.1ᴴ,
        lieTangent_ad_mem g.endpoint.2 X.2⟩ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * frobNorm X.1 / sheetRad1 L)
  set K : ℕ := N + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  let Y : lieTangent (carrierRange L) (isClosed_carrierRange L) := (1 / (K : ℝ)) • X
  have hY_small : frobNorm Y.1 ≤ sheetRad1 L / 2 := by
    change frobNorm ((1 / (K : ℝ)) • X.1) ≤ sheetRad1 L / 2
    rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have hlt : 2 * frobNorm X.1 / sheetRad1 L < (K : ℝ) := by
      dsimp [K]; push_cast; linarith
    have hs1_pos : 0 < sheetRad1 L := sheetRad1_pos L
    rw [div_lt_iff₀ hs1_pos] at hlt
    rw [one_div_mul_eq_div, div_le_iff₀ hK_pos]
    linarith
  let Y_ad : lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    ⟨g.endpoint.1.1 * Y.1 * g.endpoint.1.1ᴴ, lieTangent_ad_mem g.endpoint.2 Y.2⟩
  have hY_ad_small : frobNorm Y_ad.1 ≤ sheetRad1 L / 2 := by
    change frobNorm (g.endpoint.1.1 * Y.1 * g.endpoint.1.1ᴴ) ≤ sheetRad1 L / 2
    have h1 : g.endpoint.1.1ᴴ = (g.endpoint⁻¹).1.1 := rfl
    rw [h1, frobNorm_unitary_mul_right (g.endpoint.1.1 * Y.1) (g.endpoint⁻¹).1,
      frobNorm_unitary_mul_left g.endpoint.1 Y.1]
    exact hY_small
  have hballY : expH L Y ∈ ballH L (sheetRad1 L) := expH_mem_sheetRad1_of_small L hY_small
  have hconj_Y : g * expLift L Y * g⁻¹ = expLift L Y_ad := by
    rw [expLift_eq_localLift_of_small L hY_small,
      conj_localLift L g hballY,
      expLift_eq_localLift_of_small L hY_ad_small]
    exact localLift_irrel L (expH_conj L g.endpoint Y) _ _
  have hKY : (K : ℝ) • Y = X := by
    dsimp [Y]; rw [smul_smul]; field_simp [hK_pos.ne']; exact one_smul ℝ X
  have hKY_ad : (K : ℝ) • Y_ad =
      ⟨g.endpoint.1.1 * X.1 * g.endpoint.1.1ᴴ, lieTangent_ad_mem g.endpoint.2 X.2⟩ := by
    apply Subtype.ext
    change (K : ℝ) • (g.endpoint.1.1 * ((1 / (K : ℝ)) • X.1) * g.endpoint.1.1ᴴ) = _
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    field_simp [hK_pos.ne']
    exact one_smul ℝ _
  have hpow_conj : ∀ (m : ℕ) (a : UnivCover L), (g * a * g⁻¹) ^ m = g * a ^ m * g⁻¹ := by
    intro m a; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; group
  calc g * expLift L X * g⁻¹
      = g * expLift L ((K : ℝ) • Y) * g⁻¹ := by rw [hKY]
    _ = g * (expLift L Y) ^ K * g⁻¹ := by rw [expLift_nsmul]
    _ = (g * expLift L Y * g⁻¹) ^ K := (hpow_conj K _).symm
    _ = (expLift L Y_ad) ^ K := by rw [hconj_Y]
    _ = expLift L ((K : ℝ) • Y_ad) := (expLift_nsmul L K Y_ad).symm
    _ = _ := by rw [hKY_ad]

attribute [irreducible] expLiftPath expLift

/-- Step 1 of Haar character extension: continuous tent partition of unity on `carrierRange L`. -/
private lemma exists_tent_partition_on_cover
    (A : Finset (carrierRange L))
    (hA_cov : ∀ h : carrierRange L, ∃ a ∈ A, a⁻¹ * h ∈ ballH L (nerveRad L)) :
    ∃ weightA : carrierRange L → carrierRange L → ℝ,
      (∀ a, Continuous (weightA a)) ∧
      (∀ h : carrierRange L, ∑ a ∈ A, weightA a h = 1) ∧
      (∀ a h, nerveRad L ≤ distOneH L (a⁻¹ * h) → weightA a h = 0) := by
  let tentA : carrierRange L → carrierRange L → ℝ :=
    fun a h ↦ max 0 (nerveRad L - distOneH L (a⁻¹ * h))
  have htent_cont : ∀ a, Continuous (tentA a) := fun a ↦
    continuous_const.max (continuous_const.sub ((continuous_distOneH L).comp
      (continuous_const.mul continuous_id)))
  have htent_nn : ∀ a h, 0 ≤ tentA a h := fun _ _ ↦ le_max_left _ _
  let tentSum : carrierRange L → ℝ := fun h ↦ ∑ a ∈ A, tentA a h
  have htentSum_cont : Continuous tentSum :=
    continuous_finsetSum A fun a _ ↦ htent_cont a
  have htentSum_pos : ∀ h : carrierRange L, 0 < tentSum h := by
    intro h
    obtain ⟨a₀, ha₀A, ha₀_ball⟩ := hA_cov h
    have ha₀_pos : 0 < tentA a₀ h := lt_max_of_lt_right (sub_pos.mpr ha₀_ball)
    exact lt_of_lt_of_le ha₀_pos (Finset.single_le_sum (fun a _ ↦ htent_nn a h) ha₀A)
  let weightA : carrierRange L → carrierRange L → ℝ := fun a h ↦ tentA a h / tentSum h
  refine ⟨weightA,
    fun a ↦ (htent_cont a).div htentSum_cont fun h ↦ (htentSum_pos h).ne',
    fun h ↦ by
      dsimp only [weightA]; rw [← Finset.sum_div]; exact div_self (htentSum_pos h).ne',
    fun a h hge ↦ ?_⟩
  have ht0 : tentA a h = 0 := by dsimp only [tentA]; exact max_eq_left (by linarith)
  dsimp only [weightA]; rw [ht0, zero_div]

/-- Step 2 of Haar character extension: continuous `(univProj L).ker`-equivariant function `Ψ₀`. -/
private lemma exists_ker_equivariant_on_univCover
    (A : Finset (carrierRange L))
    (sSec : carrierRange L → UnivCover L)
    (hsSec_proj : ∀ h : carrierRange L, univProj L (sSec h) = h)
    (hA_cov : ∀ h : carrierRange L, ∃ a ∈ A, a⁻¹ * h ∈ ballH L (nerveRad L))
    (φ : (univProj L).ker → ℝ)
    (hmul : ∀ a b : (univProj L).ker, φ (a * b) = φ a + φ b) :
    ∃ Ψ₀ : UnivCover L → ℝ,
      Continuous Ψ₀ ∧
      (∀ (γ : (univProj L).ker) (x : UnivCover L), Ψ₀ (γ.1 * x) = φ γ + Ψ₀ x) := by
  classical
  obtain ⟨weightA, hweight_cont, hweight_sum, hweight_zero⟩ :=
    exists_tent_partition_on_cover L A hA_cov
  have hrn_pos : 0 < nerveRad L := nerveRad_pos L
  have hr1_le4 : sheetRad1 L ≤ 4 * chartRad0 L := sheetRad1_le_four_chartRad0 L
  have hrn_s1 : nerveRad L ≤ sheetRad1 L := nerveRad_le_sheetRad1 L
  have h2rn_le_s1 : 2 * nerveRad L ≤ sheetRad1 L := by
    unfold nerveRad; linarith [sheetRad1_pos L]
  let kerElem : ∀ (a : carrierRange L) (x : UnivCover L),
      a⁻¹ * univProj L x ∈ ballH L (sheetRad1 L) → (univProj L).ker :=
    fun a x ha ↦
      ⟨x * (localLift L (a⁻¹ * univProj L x) (ballH_mono L hr1_le4 ha))⁻¹ * (sSec a)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hsSec_proj]
      simp only [univProj_apply, localLift_endpoint]
      group⟩
  let psiTerm : carrierRange L → UnivCover L → ℝ := fun a x ↦
    if ha : a⁻¹ * univProj L x ∈ ballH L (sheetRad1 L) then
      weightA a (univProj L x) * φ (kerElem a x ha)
    else 0
  have hpsi_cont : ∀ a : carrierRange L, Continuous (psiTerm a) := by
    intro a
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hlt2 : distOneH L (a⁻¹ * univProj L x₀) < 2 * nerveRad L
    · have hx₀_s1 : a⁻¹ * univProj L x₀ ∈ ballH L (sheetRad1 L) :=
        ballH_mono L h2rn_le_s1 hlt2
      let c₀ : (univProj L).ker := kerElem a x₀ hx₀_s1
      have heq_nhds : psiTerm a =ᶠ[𝓝 x₀] fun x ↦ weightA a (univProj L x) * φ c₀ := by
        refine Filter.mem_of_superset (sheetU_mem_nhds L x₀ hrn_pos hrn_s1) ?_
        rintro x ⟨u, hu_rn, hu4, rfl⟩
        have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hrn_s1 hu_rn
        have hid : a⁻¹ * univProj L (x₀ * localLift L u hu4) = (a⁻¹ * univProj L x₀) * u := by
          simp only [map_mul, univProj_apply, localLift_endpoint, mul_assoc]
        have hx_s1 : a⁻¹ * univProj L (x₀ * localLift L u hu4) ∈ ballH L (sheetRad1 L) := by
          rw [hid]
          have hm := mul_mem_ballH L hlt2 hu_rn
          have h3 : 2 * nerveRad L + nerveRad L = sheetRad1 L := by unfold nerveRad; ring
          rwa [h3] at hm
        change psiTerm a (x₀ * localLift L u hu4) =
          weightA a (univProj L (x₀ * localLift L u hu4)) * φ c₀
        dsimp only [psiTerm]
        rw [dite_eq_left hx_s1]
        have hker_eq : kerElem a (x₀ * localLift L u hu4) hx_s1 = c₀ := by
          apply Subtype.ext
          dsimp only [kerElem, c₀]
          have hll_prod : localLift L (a⁻¹ * univProj L (x₀ * localLift L u hu4))
              (ballH_mono L hr1_le4 hx_s1) =
              localLift L (a⁻¹ * univProj L x₀) (ballH_mono L hr1_le4 hx₀_s1) *
                localLift L u hu4 := by
            conv_rhs =>
              rw [localLift_irrel L rfl hu4 (ballH_mono L hr1_le4 hu_s1),
                localLift_mul L hx₀_s1 hu_s1]
            exact localLift_irrel L hid _ _
          rw [hll_prod, _root_.mul_inv_rev]; group
        rw [hker_eq]
      exact ContinuousAt.congr (((hweight_cont a).comp (continuous_univProj L)).mul
        continuous_const).continuousAt heq_nhds.symm
    · have hgt : nerveRad L < distOneH L (a⁻¹ * univProj L x₀) := by linarith
      let U_out : Set (UnivCover L) :=
        {x | nerveRad L < distOneH L (a⁻¹ * univProj L x)}
      have hU_open : IsOpen U_out :=
        isOpen_lt continuous_const
          ((continuous_distOneH L).comp (continuous_const.mul (continuous_univProj L)))
      have heq0 : psiTerm a =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
        refine Filter.mem_of_superset (hU_open.mem_nhds hgt) fun x hx ↦ ?_
        change psiTerm a x = 0
        dsimp only [psiTerm]
        split_ifs with ha
        · have hlt : nerveRad L < distOneH L (a⁻¹ * univProj L x) := hx
          rw [hweight_zero a (univProj L x) hlt.le, zero_mul]
        · rfl
      exact ContinuousAt.congr continuous_const.continuousAt heq0.symm
  let Ψ₀ : UnivCover L → ℝ := fun x ↦ ∑ a ∈ A, psiTerm a x
  refine ⟨Ψ₀, continuous_finsetSum A fun a _ ↦ hpsi_cont a, fun γ x ↦ ?_⟩
  have hproj_eq : univProj L (γ.1 * x) = univProj L x := by
    rw [map_mul, γ.2, one_mul]
  have hterm : ∀ a ∈ A, psiTerm a (γ.1 * x) = weightA a (univProj L x) * φ γ + psiTerm a x := by
    intro a _
    by_cases hlt_n : distOneH L (a⁻¹ * univProj L x) < nerveRad L
    · have ha_x : a⁻¹ * univProj L x ∈ ballH L (sheetRad1 L) := ballH_mono L hrn_s1 hlt_n
      have ha_gx : a⁻¹ * univProj L (γ.1 * x) ∈ ballH L (sheetRad1 L) := by rwa [hproj_eq]
      dsimp only [psiTerm]
      rw [dite_eq_left ha_gx, dite_eq_left ha_x, hproj_eq]
      have hker_mul : kerElem a (γ.1 * x) ha_gx = γ * kerElem a x ha_x := by
        apply Subtype.ext
        rw [Subgroup.coe_mul]
        dsimp only [kerElem]
        rw [localLift_irrel L (congrArg (a⁻¹ * ·) hproj_eq)
          (ballH_mono L hr1_le4 ha_gx) (ballH_mono L hr1_le4 ha_x)]
        group
      rw [hker_mul, hmul]; ring
    · have hw0 : weightA a (univProj L x) = 0 := hweight_zero a _ (not_lt.mp hlt_n)
      have hgx0 : psiTerm a (γ.1 * x) = 0 := by
        dsimp only [psiTerm]
        split_ifs with ha
        · rw [hproj_eq, hw0, zero_mul]
        · rfl
      have hx0 : psiTerm a x = 0 := by
        dsimp only [psiTerm]
        split_ifs with ha
        · rw [hw0, zero_mul]
        · rfl
      rw [hgx0, hx0, hw0]; ring
  dsimp only [Ψ₀]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    hweight_sum (univProj L x), one_mul]

/-- Step 3 of Haar character extension: jointly continuous difference kernel `δH` on `H × G_sc`. -/
private lemma exists_joint_continuous_diff_on_cover
    (sSec : carrierRange L → UnivCover L)
    (hsSec_proj : ∀ h : carrierRange L, univProj L (sSec h) = h)
    (φ : (univProj L).ker → ℝ)
    (Ψ₀ : UnivCover L → ℝ)
    (hΨ₀_cont : Continuous Ψ₀)
    (hΨ₀_equiv : ∀ (γ : (univProj L).ker) (x : UnivCover L), Ψ₀ (γ.1 * x) = φ γ + Ψ₀ x) :
    ∃ δH : UnivCover L → carrierRange L → ℝ,
      Continuous (fun p : carrierRange L × UnivCover L ↦ δH p.2 p.1) ∧
      (∀ h : carrierRange L, δH 1 h = 0) ∧
      (∀ (y₁ y₂ : UnivCover L) (h : carrierRange L),
        δH (y₁ * y₂) h = δH y₂ (y₁.endpoint⁻¹ * h) + δH y₁ h) ∧
      (∀ (γ : (univProj L).ker) (h : carrierRange L), δH γ.1 h = φ γ) := by
  have hr1_le4 : sheetRad1 L ≤ 4 * chartRad0 L := sheetRad1_le_four_chartRad0 L
  have hdiff_inv : ∀ (x₁ x₂ y : UnivCover L),
      univProj L x₁ = univProj L x₂ →
      Ψ₀ (x₁⁻¹ * y) - Ψ₀ (x₁⁻¹) = Ψ₀ (x₂⁻¹ * y) - Ψ₀ (x₂⁻¹) := by
    intro x₁ x₂ y hp
    let γ : (univProj L).ker := ⟨x₁⁻¹ * x₂, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hp, inv_mul_cancel]⟩
    have hx₁_inv : x₁⁻¹ = γ.1 * x₂⁻¹ := by dsimp only [γ]; group
    rw [hx₁_inv, mul_assoc, hΨ₀_equiv γ (x₂⁻¹ * y), hΨ₀_equiv γ (x₂⁻¹)]
    ring
  let δH : UnivCover L → carrierRange L → ℝ :=
    fun y h ↦ Ψ₀ ((sSec h)⁻¹ * y) - Ψ₀ ((sSec h)⁻¹)
  have hδH_joint_cont : Continuous (fun p : carrierRange L × UnivCover L ↦ δH p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨h₀, y₀⟩
    let V₀ : Set (carrierRange L) := {h | h₀⁻¹ * h ∈ ballH L (sheetRad1 L)}
    have hV₀_open : IsOpen V₀ :=
      (isOpen_ballH L _).preimage (continuous_const.mul continuous_id)
    have hh₀_V₀ : h₀ ∈ V₀ := by
      change h₀⁻¹ * h₀ ∈ ballH L (sheetRad1 L)
      rw [inv_mul_cancel]; exact one_mem_ballH L (sheetRad1_pos L)
    let xLoc : V₀ → UnivCover L := fun h ↦
      sSec h₀ * localLift L (h₀⁻¹ * h.1) (ballH_mono L hr1_le4 h.2)
    have hxLoc_cont : Continuous xLoc := by
      have hc_ball : Continuous (fun h : V₀ ↦ (⟨h₀⁻¹ * h.1, h.2⟩ : ballH L (sheetRad1 L))) :=
        (continuous_const.mul continuous_subtype_val).subtype_mk _
      exact continuous_const.mul
        ((continuous_localLift_on_ball L (sheetRad1 L) le_rfl).comp hc_ball)
    let f_loc : V₀ × UnivCover L → ℝ := fun q ↦ Ψ₀ ((xLoc q.1)⁻¹ * q.2) - Ψ₀ ((xLoc q.1)⁻¹)
    have hf_loc_cont : Continuous f_loc :=
      (hΨ₀_cont.comp (((hxLoc_cont.comp continuous_fst).inv).mul continuous_snd)).sub
        (hΨ₀_cont.comp ((hxLoc_cont.comp continuous_fst).inv))
    intro S hS
    have hS_loc : f_loc ⁻¹' S ∈ 𝓝 (⟨h₀, hh₀_V₀⟩, y₀) := hf_loc_cont.continuousAt (by
      have heq_pt : f_loc (⟨h₀, hh₀_V₀⟩, y₀) = δH y₀ h₀ :=
        hdiff_inv (xLoc ⟨h₀, hh₀_V₀⟩) (sSec h₀) y₀
          (by simp only [xLoc, map_mul, hsSec_proj, univProj_localLift, mul_inv_cancel_left])
      rwa [heq_pt])
    rw [nhds_prod_eq] at hS_loc ⊢
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := Filter.mem_prod_iff.mp hS_loc
    rw [nhds_subtype_eq_comap] at hU₁
    obtain ⟨W₁, hW₁_nhds, hW₁_sub⟩ := hU₁
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (inter_mem hW₁_nhds (hV₀_open.mem_nhds hh₀_V₀)) hU₂) ?_
    rintro ⟨h, y⟩ ⟨⟨hhW₁, hhV₀⟩, hyU₂⟩
    have hmem_loc : (⟨h, hhV₀⟩, y) ∈ f_loc ⁻¹' S := hsub ⟨hW₁_sub hhW₁, hyU₂⟩
    have heq_val : δH y h = f_loc (⟨h, hhV₀⟩, y) :=
      hdiff_inv (sSec h) (xLoc ⟨h, hhV₀⟩) y
        (by simp only [xLoc, map_mul, hsSec_proj, univProj_localLift, mul_inv_cancel_left])
    change δH y h ∈ S
    rwa [heq_val]
  refine ⟨δH, hδH_joint_cont, fun h ↦ by dsimp only [δH]; rw [mul_one, sub_self],
    fun y₁ y₂ h ↦ ?_, fun γ h ↦ ?_⟩
  · have hproj : univProj L (sSec (y₁.endpoint⁻¹ * h)) = univProj L (y₁⁻¹ * sSec h) := by
      rw [hsSec_proj, map_mul, map_inv, hsSec_proj]; simp only [univProj_apply]
    have h1 := hdiff_inv (sSec (y₁.endpoint⁻¹ * h)) (y₁⁻¹ * sSec h) y₂ hproj
    dsimp only [δH] at h1 ⊢
    rw [h1]
    have hinv1 : (y₁⁻¹ * sSec h)⁻¹ = (sSec h)⁻¹ * y₁ := by group
    rw [hinv1, mul_assoc]; ring
  · dsimp only [δH]
    have hcomm : (sSec h)⁻¹ * γ.1 = γ.1 * (sSec h)⁻¹ :=
      Subgroup.mem_center_iff.mp (univProj_ker_le_center L γ.2) ((sSec h)⁻¹)
    rw [hcomm, hΨ₀_equiv]; ring

/-- Partition-of-unity + left-Haar averaging extending an additive character on `(univProj L).ker`
to a continuous homomorphism `UnivCover L → ℝ`. -/
private lemma exists_haar_averaged_hom_on_univCover
    (φ : (univProj L).ker → ℝ)
    (hmul : ∀ a b : (univProj L).ker, φ (a * b) = φ a + φ b) :
    ∃ Φ : UnivCover L → ℝ,
      Continuous Φ ∧ Φ 1 = 0 ∧
      (∀ y₁ y₂ : UnivCover L, Φ (y₁ * y₂) = Φ y₁ + Φ y₂) ∧
      (∀ γ : (univProj L).ker, Φ γ.1 = φ γ) := by
  obtain ⟨A, sSec, _, _, hsSec_proj, hA_cov, _⟩ := exists_nerve_cover_and_fg_ker L
  obtain ⟨Ψ₀, hΨ₀_cont, hΨ₀_equiv⟩ :=
    exists_ker_equivariant_on_univCover L A sSec hsSec_proj hA_cov φ hmul
  obtain ⟨δH, hδH_joint_cont, hδH_one, hδH_coc, hδH_ker⟩ :=
    exists_joint_continuous_diff_on_cover L sSec hsSec_proj φ Ψ₀ hΨ₀_cont hΨ₀_equiv
  have hδH_cont : ∀ y : UnivCover L, Continuous (δH y) := fun y ↦
    hδH_joint_cont.comp (continuous_id.prodMk continuous_const)
  have hint_δH : ∀ y : UnivCover L, Integrable (δH y) (probHaar (carrierRange L)) := fun y ↦ by
    let fc : C(carrierRange L, ℝ) := ⟨δH y, hδH_cont y⟩
    refine (integrable_const ‖fc‖).mono' (hδH_cont y).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun h ↦ fc.norm_coe_le_norm h
  let Φ : UnivCover L → ℝ := fun y ↦ ∫ h : carrierRange L, δH y h ∂(probHaar (carrierRange L))
  have hΦ_one : Φ 1 = 0 := by
    dsimp only [Φ]
    simp_rw [hδH_one]
    exact MeasureTheory.integral_zero (carrierRange L) ℝ
  have hΦ_mul : ∀ y₁ y₂ : UnivCover L, Φ (y₁ * y₂) = Φ y₁ + Φ y₂ := by
    intro y₁ y₂
    have hint2 : Integrable (fun h ↦ δH y₂ (y₁.endpoint⁻¹ * h)) (probHaar (carrierRange L)) := by
      have hshift_cont : Continuous (fun h : carrierRange L ↦ δH y₂ (y₁.endpoint⁻¹ * h)) :=
        (hδH_cont y₂).comp (continuous_const.mul continuous_id)
      let fc : C(carrierRange L, ℝ) := ⟨fun h ↦ δH y₂ (y₁.endpoint⁻¹ * h), hshift_cont⟩
      refine (integrable_const ‖fc‖).mono' hshift_cont.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun h ↦ fc.norm_coe_le_norm h
    have hhaar : (∫ h : carrierRange L, δH y₂ (y₁.endpoint⁻¹ * h) ∂(probHaar (carrierRange L))) =
        Φ y₂ := by
      have hm : Measurable (fun h : carrierRange L ↦ y₁.endpoint⁻¹ * h) :=
        measurable_const_mul y₁.endpoint⁻¹
      have hmap : Measure.map (fun h : carrierRange L ↦ y₁.endpoint⁻¹ * h)
          (probHaar (carrierRange L)) = probHaar (carrierRange L) :=
        probHaar_mul_left (carrierRange L) y₁.endpoint⁻¹
      calc (∫ h : carrierRange L, δH y₂ (y₁.endpoint⁻¹ * h) ∂(probHaar (carrierRange L)))
          = ∫ u : carrierRange L, δH y₂ u
              ∂(Measure.map (fun h ↦ y₁.endpoint⁻¹ * h) (probHaar (carrierRange L))) :=
            (MeasureTheory.integral_map hm.aemeasurable
              (by rw [hmap]; exact (hδH_cont y₂).aestronglyMeasurable)).symm
        _ = Φ y₂ := by rw [hmap]
    dsimp only [Φ]
    simp_rw [hδH_coc y₁ y₂]
    rw [integral_add hint2 (hint_δH y₁), hhaar, add_comm]
  have hΦ_ker : ∀ γ : (univProj L).ker, Φ γ.1 = φ γ := by
    intro γ
    dsimp only [Φ]
    simp_rw [hδH_ker γ]
    rw [MeasureTheory.integral_const, Measure.real, probHaar_univ (carrierRange L),
      ENNReal.toReal_one, one_smul]
  have hΦ_cont1 : ContinuousAt Φ 1 := by
    rw [ContinuousAt, hΦ_one, Metric.tendsto_nhds]
    intro ε hε
    have hopen_eps : IsOpen {q : UnivCover L × carrierRange L | |δH q.1 q.2| < ε / 2} :=
      isOpen_lt (continuous_abs.comp (hδH_joint_cont.comp (continuous_snd.prodMk continuous_fst)))
        continuous_const
    have hsub_1 : ∀ h : carrierRange L,
        ((1 : UnivCover L), h) ∈ {q : UnivCover L × carrierRange L | |δH q.1 q.2| < ε / 2} := by
      intro h
      change |δH 1 h| < ε / 2
      rw [hδH_one h, abs_zero]; exact half_pos hε
    obtain ⟨V_1, hV_open, h1V, hprod_eps⟩ :=
      exists_open_nhds_prod_univ_subset hopen_eps 1 hsub_1
    refine Filter.mem_of_superset (hV_open.mem_nhds h1V) fun y hy ↦ ?_
    change dist (Φ y) 0 < ε
    rw [Real.dist_eq, sub_zero]
    have hb := MeasureTheory.norm_integral_le_of_norm_le_const
      (f := δH y) (μ := probHaar (carrierRange L)) (C := ε / 2)
      (Filter.Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs]
        exact le_of_lt (hprod_eps y hy h))
    rw [Real.norm_eq_abs, Measure.real, probHaar_univ (carrierRange L),
      ENNReal.toReal_one, mul_one] at hb
    linarith
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro y₀
    have heq : Φ = fun y ↦ Φ y₀ + Φ (y₀⁻¹ * y) := funext fun y ↦ by
      rw [← hΦ_mul, mul_inv_cancel_left]
    rw [heq]
    have hmul_c : ContinuousAt (fun y : UnivCover L ↦ y₀⁻¹ * y) y₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have hcomp : ContinuousAt (fun y : UnivCover L ↦ Φ (y₀⁻¹ * y)) y₀ := by
      refine ContinuousAt.comp (g := Φ) (f := fun y ↦ y₀⁻¹ * y) ?_ hmul_c
      rw [inv_mul_cancel]; exact hΦ_cont1
    exact continuousAt_const.add hcomp
  exact ⟨Φ, hΦ_cont, hΦ_one, hΦ_mul, hΦ_ker⟩

/-- Every continuous additive homomorphism `Φ : UnivCover L → ℝ` vanishes on `expLift L`. -/
private lemma expLift_ker_of_continuous_real_hom
    (Φ : UnivCover L → ℝ) (hΦ_cont : Continuous Φ) (hΦ_one : Φ 1 = 0)
    (hΦ_mul : ∀ y₁ y₂ : UnivCover L, Φ (y₁ * y₂) = Φ y₁ + Φ y₂) :
    ∀ X : lieTangent (carrierRange L) (isClosed_carrierRange L), Φ (expLift L X) = 0 := by
  have hr1_le4 : sheetRad1 L ≤ 4 * chartRad0 L := sheetRad1_le_four_chartRad0 L
  -- Step 4: Induced Lie-algebra functional `lam_fun X := Φ (expLift L X)` is `ℝ`-linear
  set 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  let lam_fun : 𝔤 → ℝ := fun X ↦ Φ (expLift L X)
  have hlam_zero : lam_fun 0 = 0 := by simp [lam_fun, hΦ_one]
  have hlam_nsmul : ∀ (n : ℕ) (X : 𝔤), lam_fun ((n : ℝ) • X) = (n : ℝ) * lam_fun X := by
    intro n X; dsimp only [lam_fun]; rw [expLift_nsmul]
    induction n with
    | zero => simp [hΦ_one]
    | succ k ih => rw [pow_succ, hΦ_mul, ih]; push_cast; ring
  have hlam_add : ∀ X Y : 𝔤, lam_fun (X + Y) = lam_fun X + lam_fun Y := by
    intro X Y
    by_contra hne
    set diff : ℝ := |lam_fun X + lam_fun Y - lam_fun (X + Y)|
    have hdiff_pos : 0 < diff := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hnhds_eps : {z : UnivCover L | |Φ z| < diff / 2} ∈ 𝓝 (1 : UnivCover L) := by
      have hopen : IsOpen {z : UnivCover L | |Φ z| < diff / 2} :=
        isOpen_lt (continuous_abs.comp hΦ_cont) continuous_const
      exact hopen.mem_nhds (by change |Φ 1| < diff / 2; rw [hΦ_one, abs_zero]; linarith)
    obtain ⟨r_ε, hr_ε_pos, hr_ε_le, hsheet_eps⟩ := (nhds_univCover_iff L).mp hnhds_eps
    set C_bch : ℝ := frobNorm X.1 * frobNorm Y.1 +
      frobNorm X.1 ^ 2 * Real.exp (frobNorm X.1) *
        (1 + frobNorm Y.1 * (1 + frobNorm Y.1 * Real.exp (frobNorm Y.1))) +
      (1 + frobNorm X.1) * (frobNorm Y.1 ^ 2 * Real.exp (frobNorm Y.1)) +
      (frobNorm X.1 + frobNorm Y.1) ^ 2 * Real.exp (frobNorm X.1 + frobNorm Y.1)
    have _hC_nn : 0 ≤ C_bch := by
      have hX0 := frobNorm_nonneg X.1
      have hY0 := frobNorm_nonneg Y.1
      dsimp only [C_bch]
      positivity
    obtain ⟨N, hN⟩ := exists_nat_gt
      (max (6 * (frobNorm X.1 + frobNorm Y.1) / sheetRad1 L)
           (2 * (C_bch + 1) / r_ε))
    set s : ℝ := 1 / (N + 1 : ℝ)
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hs_le1 : s ≤ 1 := by
      dsimp only [s]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have hN1_gt1 : 6 * (frobNorm X.1 + frobNorm Y.1) / sheetRad1 L < (N + 1 : ℝ) :=
      (le_max_left _ _).trans_lt (lt_trans hN (lt_add_one (N : ℝ)))
    have hN1_gt2 : 2 * (C_bch + 1) / r_ε < (N + 1 : ℝ) :=
      (le_max_right _ _).trans_lt (lt_trans hN (lt_add_one (N : ℝ)))
    have hs_sum : s * (frobNorm X.1 + frobNorm Y.1) ≤ sheetRad1 L / 6 := by
      have hs1_pos : 0 < sheetRad1 L := sheetRad1_pos L
      rw [div_lt_iff₀ hs1_pos] at hN1_gt1
      dsimp only [s]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith only [hN1_gt1]
    have hs_bch : s * C_bch < r_ε / 2 := by
      rw [div_lt_iff₀ hr_ε_pos] at hN1_gt2
      dsimp only [s]
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      nlinarith only [hN1_gt2, hr_ε_pos]
    let A_X : 𝔤 := s • X
    let B_Y : 𝔤 := s • Y
    let C_XY : 𝔤 := s • (X + Y)
    have hA_sm : frobNorm A_X.1 ≤ sheetRad1 L / 6 := by
      change frobNorm (s • X.1) ≤ _; rw [frobNorm_smul, abs_of_nonneg hs_pos.le]
      nlinarith only [hs_sum, hs_pos, frobNorm_nonneg Y.1]
    have hB_sm : frobNorm B_Y.1 ≤ sheetRad1 L / 6 := by
      change frobNorm (s • Y.1) ≤ _; rw [frobNorm_smul, abs_of_nonneg hs_pos.le]
      nlinarith only [hs_sum, hs_pos, frobNorm_nonneg X.1]
    have hC_sm : frobNorm C_XY.1 ≤ sheetRad1 L / 6 := by
      change frobNorm (s • (X.1 + Y.1)) ≤ _
      rw [frobNorm_smul, abs_of_nonneg hs_pos.le]
      have htri := frobNorm_add_le X.1 Y.1
      nlinarith only [hs_sum, hs_pos, htri]
    have hhalf_s1 : ∀ {Z : 𝔤}, frobNorm Z.1 ≤ sheetRad1 L / 6 →
        frobNorm Z.1 ≤ sheetRad1 L / 2 ∧ expH L Z ∈ ballH L (sheetRad1 L / 3) := by
      intro Z hZ
      refine ⟨by linarith only [hZ, sheetRad1_pos L], ?_⟩
      have h10 : frobNorm Z.1 ≤ 1 / 10 := by
        have h1 := sheetRad1_le_chartRad0 L
        have h2 := chartRad0_le_hundredth L
        linarith only [hZ, h1, h2, sheetRad1_pos L]
      have hz10 : frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ≤ 1 / 10 := by
        rw [frobNorm_zero]; norm_num
      have hbi := (exp_biLipschitz_tenth h10 hz10).2
      rw [NormedSpace.exp_zero, sub_zero] at hbi
      change distOneH L (expH L Z) < sheetRad1 L / 3
      unfold distOneH
      rw [expH_coe_mat]
      linarith [sheetRad1_pos L]
    let u := expH L A_X
    let v := expH L B_Y
    let w := expH L C_XY
    have hu_b := (hhalf_s1 hA_sm).2
    have hv_b := (hhalf_s1 hB_sm).2
    have hw_b := (hhalf_s1 hC_sm).2
    let d : carrierRange L := (u * v) * w⁻¹
    have hd_dist : distOneH L d ≤ s ^ 2 * C_bch := by
      unfold distOneH
      have hid : d.1.1 - 1 =
          (NormedSpace.exp (s • X.1) * NormedSpace.exp (s • Y.1) -
            NormedSpace.exp (s • (X.1 + Y.1))) * (w⁻¹).1.1 := by
        have hu_m : u.1.1 = NormedSpace.exp (s • X.1) := expH_coe_mat L A_X
        have hv_m : v.1.1 = NormedSpace.exp (s • Y.1) := expH_coe_mat L B_Y
        have hw_m : w.1.1 = NormedSpace.exp (s • (X.1 + Y.1)) := expH_coe_mat L C_XY
        have hw_inv : (w⁻¹).1.1 = w.1.1ᴴ := rfl
        change (u.1.1 * v.1.1) * (w⁻¹).1.1 - 1 = _
        rw [← hu_m, ← hv_m, ← hw_m, Matrix.sub_mul, hw_inv, unitary_mul_conjTranspose_self w.1]
      rw [hid, frobNorm_unitary_mul_right _ (w⁻¹).1]
      exact exp_mul_exp_sub_exp_add_bound X.1 Y.1 hs_pos.le hs_le1
    have hthird_s1 : sheetRad1 L / 3 ≤ sheetRad1 L := by linarith [sheetRad1_pos L]
    have hd_s1 : d ∈ ballH L (sheetRad1 L) := by
      have hm1 := mul_mem_ballH L hu_b hv_b
      have hm2 := mul_mem_ballH L hm1 (inv_mem_ballH L hw_b)
      exact ballH_mono L (by linarith [sheetRad1_pos L]) hm2
    have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hthird_s1 hu_b
    have hv_s1 : v ∈ ballH L (sheetRad1 L) := ballH_mono L hthird_s1 hv_b
    have hw_s1 : w ∈ ballH L (sheetRad1 L) := ballH_mono L hthird_s1 hw_b
    have hll_rel : localLift L u (ballH_mono L hr1_le4 hu_s1) *
        localLift L v (ballH_mono L hr1_le4 hv_s1) =
        localLift L d (ballH_mono L hr1_le4 hd_s1) *
        localLift L w (ballH_mono L hr1_le4 hw_s1) := by
      rw [localLift_mul L hu_s1 hv_s1, localLift_mul L hd_s1 hw_s1]
      exact localLift_irrel L (by dsimp only [d]; group) _ _
    have hexp_eq : Φ (expLift L A_X) + Φ (expLift L B_Y) - Φ (expLift L C_XY) =
        Φ (localLift L d (ballH_mono L hr1_le4 hd_s1)) := by
      rw [expLift_eq_localLift_of_small L (hhalf_s1 hA_sm).1,
        expLift_eq_localLift_of_small L (hhalf_s1 hB_sm).1,
        expLift_eq_localLift_of_small L (hhalf_s1 hC_sm).1]
      have hφ_rel := congrArg Φ hll_rel
      rw [hΦ_mul, hΦ_mul] at hφ_rel
      linarith
    have hscale : ∀ Z : 𝔤, ((N + 1 : ℕ) : ℝ) * Φ (expLift L (s • Z)) = lam_fun Z := by
      intro Z
      have hns := hlam_nsmul (N + 1) (s • Z)
      have hsm : ((N + 1 : ℕ) : ℝ) • (s • Z) = Z := by
        dsimp only [s]; rw [smul_smul]; push_cast
        have hne : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; exact one_smul ℝ Z
      dsimp only [lam_fun] at hns ⊢
      rw [hsm] at hns
      exact hns.symm
    -- Induction on `k ≤ N + 1`: `(localLift d) ^ k = localLift (d ^ k)` and `d ^ k ∈ ballH r_ε`
    have hpow_d : ∀ k : ℕ, k ≤ N + 1 →
        ∃ hdk : d ^ k ∈ ballH L r_ε,
          (localLift L d (ballH_mono L hr1_le4 hd_s1)) ^ k =
            localLift L (d ^ k) (ballH_mono L (hr_ε_le.trans hr1_le4) hdk) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨one_mem_ballH L hr_ε_pos, (localLift_one L).symm⟩
      | succ k ih =>
          intro hk_le
          obtain ⟨hdk_ε, hk_eq⟩ := ih (by omega)
          have hdk1_ε : d ^ (k + 1) ∈ ballH L r_ε := by
            have hup := unitary_pow_sub_frobNorm_le d.1 1 (k + 1)
            rw [one_pow] at hup
            have hk_cast : ((k + 1 : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hk_le
            have h1 : distOneH L (d ^ (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) * distOneH L d := hup
            have h2 : ((k + 1 : ℕ) : ℝ) * distOneH L d ≤ (N + 1 : ℝ) * (s ^ 2 * C_bch) :=
              mul_le_mul hk_cast hd_dist (distOneH_nonneg L d) (by positivity)
            have h3 : (N + 1 : ℝ) * (s ^ 2 * C_bch) = s * C_bch := by
              dsimp only [s]; have hne : (N : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne]
            change distOneH L (d ^ (k + 1)) < r_ε
            linarith
          refine ⟨hdk1_ε, ?_⟩
          rw [pow_succ, hk_eq]
          have hdk_s1 : d ^ k ∈ ballH L (sheetRad1 L) := ballH_mono L hr_ε_le hdk_ε
          exact (localLift_mul L hdk_s1 hd_s1).trans (localLift_irrel L (pow_succ d k).symm _ _)
    obtain ⟨hdN_ε, hpowN_eq⟩ := hpow_d (N + 1) le_rfl
    have hΦ_pow : ∀ (k : ℕ) (z : UnivCover L), Φ (z ^ k) = (k : ℝ) * Φ z := by
      intro k z; induction k with
      | zero => simp [hΦ_one]
      | succ k ih => rw [pow_succ, hΦ_mul, ih]; push_cast; ring
    have hdiff_eq : lam_fun X + lam_fun Y - lam_fun (X + Y) =
        Φ ((localLift L d (ballH_mono L hr1_le4 hd_s1)) ^ (N + 1)) := by
      rw [hΦ_pow, ← hexp_eq, mul_sub, mul_add, hscale X, hscale Y, hscale (X + Y)]
    have hmem_sheet : (localLift L d (ballH_mono L hr1_le4 hd_s1)) ^ (N + 1) ∈
        sheetU L 1 r_ε := by
      rw [hpowN_eq]
      exact ⟨d ^ (N + 1), hdN_ε, ballH_mono L (hr_ε_le.trans hr1_le4) hdN_ε,
        (one_mul _).symm⟩
    have hlt_half : |Φ ((localLift L d (ballH_mono L hr1_le4 hd_s1)) ^ (N + 1))| < diff / 2 :=
      hsheet_eps hmem_sheet
    rw [← hdiff_eq] at hlt_half
    dsimp only [diff] at hlt_half
    linarith
  have hlam_smul : ∀ (c : ℝ) (X : 𝔤), lam_fun (c • X) = c * lam_fun X := by
    intro c X
    let fX : ℝ → ℝ := fun t ↦ lam_fun (t • X)
    have hfX_add : ∀ a b : ℝ, fX (a + b) = fX a + fX b := fun a b ↦ by
      dsimp only [fX]; rw [add_smul, hlam_add]
    have hfX_zero : fX 0 = 0 := by dsimp only [fX]; rw [zero_smul, hlam_zero]
    have hfX_neg : ∀ a : ℝ, fX (-a) = -fX a := fun a ↦ by
      have h := hfX_add (-a) a
      rw [neg_add_cancel, hfX_zero] at h
      linarith
    have hfX_nat : ∀ n : ℕ, fX (n : ℝ) = (n : ℝ) * fX 1 := fun n ↦ by
      dsimp only [fX]; rw [one_smul]; exact hlam_nsmul n X
    have hfX_int : ∀ z : ℤ, fX (z : ℝ) = (z : ℝ) * fX 1 := by
      intro z; obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
      · exact_mod_cast hfX_nat n
      · push_cast; rw [hfX_neg, hfX_nat n]; ring
    have hfX_rat : ∀ q : ℚ, fX (q : ℝ) = (q : ℝ) * fX 1 := by
      intro q
      have hden_pos : 0 < q.den := q.pos
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have hmul_den : (q.den : ℝ) * fX (q : ℝ) = fX ((q.den : ℝ) * (q : ℝ)) := by
        have h := hlam_nsmul q.den ((q : ℝ) • X)
        dsimp only [fX]; rwa [smul_smul, eq_comm] at h
      have hq_num : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def, mul_div_cancel₀ _ hden_ne]
      exact mul_left_cancel₀ hden_ne (by
        rw [hmul_den, hq_num, hfX_int q.num, Rat.cast_def]
        field_simp [hden_ne])
    have hfX_cont0 : ContinuousAt fX 0 := by
      rw [ContinuousAt]
      have hf0 : fX 0 = 0 := by dsimp only [fX]; rw [zero_smul, hlam_zero]
      rw [hf0]
      let U_t : Set ℝ := {t : ℝ | |t| * (frobNorm X.1 + 1) < sheetRad1 L / 2 ∧
        expH L (t • X) ∈ ballH L (sheetRad1 L)}
      have hU_t_open : IsOpen U_t :=
        (isOpen_lt (continuous_abs.mul continuous_const) continuous_const).inter
          ((isOpen_ballH L _).preimage
            (continuous_expH_of_matrix L (fun t : ℝ ↦ t • X)
              (continuous_id.smul continuous_const)))
      have h0_Ut : (0 : ℝ) ∈ U_t :=
        ⟨by simp [sheetRad1_pos L], by simpa using one_mem_ballH L (sheetRad1_pos L)⟩
      let h_ball : U_t → ballH L (sheetRad1 L) := fun t ↦ ⟨expH L (t.1 • X), t.2.2⟩
      have hh_cont : Continuous h_ball :=
        (continuous_expH_of_matrix L (fun t : U_t ↦ t.1 • X)
          (continuous_subtype_val.smul continuous_const)).subtype_mk _
      let f_sub : U_t → ℝ := fun t ↦
        Φ (localLift L (h_ball t).1 (ballH_mono L hr1_le4 (h_ball t).2))
      have hf_sub_cont : Continuous f_sub :=
        hΦ_cont.comp ((continuous_localLift_on_ball L (sheetRad1 L) le_rfl).comp hh_cont)
      have hf_sub_0 : f_sub ⟨0, h0_Ut⟩ = 0 := by
        dsimp only [f_sub, h_ball]
        have h1 : expH L ((0 : ℝ) • X) = 1 := by rw [zero_smul, expH_zero]
        rw [localLift_irrel L h1 _ (one_mem_ballH L (mul_pos (by norm_num) (chartRad0_pos L))),
          localLift_one, hΦ_one]
      have htend_sub : Tendsto f_sub (𝓝 ⟨0, h0_Ut⟩) (𝓝 0) := by
        have hc : ContinuousAt f_sub ⟨0, h0_Ut⟩ := hf_sub_cont.continuousAt
        rw [ContinuousAt, hf_sub_0] at hc
        exact hc
      intro S hS
      have hpre := htend_sub hS
      rw [nhds_subtype_eq_comap] at hpre
      obtain ⟨W, hW_nhds, hW_sub⟩ := hpre
      rw [Filter.mem_map]
      refine Filter.mem_of_superset
        (inter_mem hW_nhds (hU_t_open.mem_nhds h0_Ut)) fun t ⟨htW, htU⟩ ↦ ?_
      have hsm : frobNorm ((t • X).1) ≤ sheetRad1 L / 2 := by
        change frobNorm (t • X.1) ≤ _; rw [frobNorm_smul]
        have := htU.1; nlinarith [abs_nonneg t]
      have heq_ft : fX t = f_sub ⟨t, htU⟩ := by
        dsimp only [fX, lam_fun, f_sub, h_ball]
        rw [expLift_eq_localLift_of_small L hsm]
      change fX t ∈ S; rw [heq_ft]; exact hW_sub htW
    have hfX_cont : Continuous fX := by
      rw [continuous_iff_continuousAt]
      intro t₀
      have heq : fX = fun t ↦ fX t₀ + fX (t - t₀) := funext fun t ↦ by
        rw [← hfX_add]; ring_nf
      rw [heq]
      have hsub_c : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ :=
        (continuous_id.sub continuous_const).continuousAt
      have hcomp : ContinuousAt (fun t : ℝ ↦ fX (t - t₀)) t₀ := by
        refine ContinuousAt.comp (g := fX) (f := fun t ↦ t - t₀) ?_ hsub_c
        rw [sub_self]; exact hfX_cont0
      exact Filter.Tendsto.add tendsto_const_nhds hcomp
    have hcl : IsClosed {t : ℝ | fX t = t * fX 1} :=
      isClosed_eq hfX_cont (continuous_id.mul continuous_const)
    have hrat_sub : Set.range (Rat.cast : ℚ → ℝ) ⊆ {t : ℝ | fX t = t * fX 1} := by
      rintro _ ⟨q, rfl⟩; exact hfX_rat q
    have hall : ∀ t : ℝ, fX t = t * fX 1 := fun t ↦ by
      have hm : t ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
        rw [Rat.denseRange_cast.closure_eq]; trivial
      exact closure_minimal hrat_sub hcl hm
    have hc := hall c
    dsimp only [fX] at hc
    rwa [one_smul] at hc
  let lam_lin : 𝔤 →ₗ[ℝ] ℝ :=
    { toFun := lam_fun, map_add' := hlam_add, map_smul' := hlam_smul }
  -- Step 5: `Ad`-invariance + `lieTangent_ideal_dichotomy L` forces `lam_lin = 0`
  have : FiniteDimensional ℝ 𝔤 := by
    have : FiniteDimensional ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := inferInstance
    infer_instance
  have hlam_cont : Continuous lam_lin := LinearMap.continuous_of_finiteDimensional lam_lin
  have hlam_ad : ∀ (h : carrierRange L) (X : 𝔤),
      lam_lin ⟨h.1.1 * X.1 * h.1.1ᴴ, lieTangent_ad_mem h.2 X.2⟩ = lam_lin X := by
    intro h X
    obtain ⟨g, hg⟩ := surjective_univProj L h
    change Φ (expLift L ⟨h.1.1 * X.1 * h.1.1ᴴ, _⟩) = Φ (expLift L X)
    have hconj : g * expLift L X * g⁻¹ =
        expLift L ⟨h.1.1 * X.1 * h.1.1ᴴ, lieTangent_ad_mem h.2 X.2⟩ := by
      have hc := conj_expLift L g X
      have hep : g.endpoint = h := hg
      subst hep; exact hc
    rw [← hconj, hΦ_mul, hΦ_mul]
    have hinv : Φ g + Φ g⁻¹ = 0 := by rw [← hΦ_mul, mul_inv_cancel, hΦ_one]
    linarith
  have hlam_comm : ∀ (Z X : 𝔤),
      lam_lin ⟨Z.1 * X.1 - X.1 * Z.1, lieTangent_commutator_mem Z.2 X.2⟩ = 0 := by
    intro Z X
    let seq : ℕ → 𝔤 := fun n ↦
      (n + 1 : ℝ) • (⟨(expH L ((1 / (n + 1 : ℝ)) • Z)).1.1 * X.1 *
        (expH L ((1 / (n + 1 : ℝ)) • Z)).1.1ᴴ,
        lieTangent_ad_mem (expH L ((1 / (n + 1 : ℝ)) • Z)).2 X.2⟩ - X)
    have hseq_zero : ∀ n : ℕ, lam_lin (seq n) = 0 := by
      intro n
      dsimp only [seq]
      rw [map_smul, map_sub, hlam_ad, sub_self, smul_zero]
    have hseq_tend : Tendsto seq atTop
        (𝓝 ⟨Z.1 * X.1 - X.1 * Z.1, lieTangent_commutator_mem Z.2 X.2⟩) := by
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      apply tendsto_matrix_of_tendsto_frobNorm
      set C_ad : ℝ := frobNorm Z.1 ^ 2 * frobNorm X.1 +
        frobNorm Z.1 ^ 2 * Real.exp (frobNorm Z.1) * frobNorm X.1 *
          (1 + frobNorm Z.1 * (1 + frobNorm Z.1 * Real.exp (frobNorm Z.1))) +
        (1 + frobNorm Z.1) * frobNorm X.1 * (frobNorm Z.1 ^ 2 * Real.exp (frobNorm Z.1))
      refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun n ↦ ?_)
        (tendsto_const_div_add_one_atTop_zero C_ad)
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hs0 : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
      have hs1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpos.le
      have hconj_eq : (expH L ((1 / (n + 1 : ℝ)) • Z)).1.1ᴴ =
          NormedSpace.exp (-((1 / (n + 1 : ℝ)) • Z.1)) := by
        rw [expH_coe_mat]
        change (NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z.1))ᴴ = _
        rw [← Matrix.exp_conjTranspose, skew_real_smul _ Z.2.1]
      change frobNorm ((n + 1 : ℝ) • ((expH L ((1 / (n + 1 : ℝ)) • Z)).1.1 * X.1 *
          (expH L ((1 / (n + 1 : ℝ)) • Z)).1.1ᴴ - X.1) - (Z.1 * X.1 - X.1 * Z.1)) ≤
        C_ad * (1 / (n + 1 : ℝ))
      have hid : (n + 1 : ℝ) • ((expH L ((1 / (n + 1 : ℝ)) • Z)).1.1 * X.1 *
            (expH L ((1 / (n + 1 : ℝ)) • Z)).1.1ᴴ - X.1) - (Z.1 * X.1 - X.1 * Z.1) =
          (n + 1 : ℝ) • ((NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z.1) * X.1) *
            NormedSpace.exp (-((1 / (n + 1 : ℝ)) • Z.1)) - X.1 -
            (1 / (n + 1 : ℝ)) • (Z.1 * X.1 - X.1 * Z.1)) := by
        rw [hconj_eq, expH_coe_mat]
        change (n + 1 : ℝ) • ((NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z.1) * X.1) *
            NormedSpace.exp (-((1 / (n + 1 : ℝ)) • Z.1)) - X.1) - (Z.1 * X.1 - X.1 * Z.1) = _
        simp only [smul_sub, smul_smul, mul_one_div_cancel hpos.ne', one_smul]
      rw [hid, frobNorm_smul, abs_of_nonneg hpos.le]
      have hb := ad_exp_sub_commutator_bound Z.1 X.1 hs0 hs1
      calc (n + 1 : ℝ) * frobNorm ((NormedSpace.exp ((1 / (n + 1 : ℝ)) • Z.1) * X.1) *
              NormedSpace.exp (-((1 / (n + 1 : ℝ)) • Z.1)) - X.1 -
              (1 / (n + 1 : ℝ)) • (Z.1 * X.1 - X.1 * Z.1))
          ≤ (n + 1 : ℝ) * ((1 / (n + 1 : ℝ)) ^ 2 * C_ad) :=
            mul_le_mul_of_nonneg_left hb hpos.le
        _ = C_ad * (1 / (n + 1 : ℝ)) := by field_simp [hpos.ne']
    have ht1 : Tendsto (fun n ↦ lam_lin (seq n)) atTop
        (𝓝 (lam_lin ⟨Z.1 * X.1 - X.1 * Z.1, lieTangent_commutator_mem Z.2 X.2⟩)) :=
      (hlam_cont.tendsto _).comp hseq_tend
    have ht0 : Tendsto (fun n ↦ lam_lin (seq n)) atTop (𝓝 0) := by
      simp_rw [hseq_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht0
  let I_ker : Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
    (LinearMap.ker lam_lin).map 𝔤.subtype
  have hI_le : I_ker ≤ 𝔤 := by rintro _ ⟨X, _, rfl⟩; exact X.2
  have hI_ideal : ∀ Z ∈ 𝔤, ∀ Y ∈ I_ker, Z * Y - Y * Z ∈ I_ker := by
    rintro Z hZ _ ⟨X, _, rfl⟩
    exact ⟨⟨Z * X.1 - X.1 * Z, lieTangent_commutator_mem hZ X.2⟩, hlam_comm ⟨Z, hZ⟩ X, rfl⟩
  have hI_eq_top : I_ker = 𝔤 := by
    rcases lieTangent_ideal_dichotomy L I_ker hI_le hI_ideal with hbot | htop
    · exfalso
      have hcomm_all : ∀ Z ∈ 𝔤, ∀ X ∈ 𝔤, Z * X = X * Z := by
        intro Z hZ X hX
        have hm : Z * X - X * Z ∈ I_ker :=
          ⟨⟨Z * X - X * Z, lieTangent_commutator_mem hZ hX⟩, hlam_comm ⟨Z, hZ⟩ ⟨X, hX⟩, rfl⟩
        rw [hbot, Submodule.mem_bot] at hm
        exact sub_eq_zero.mp hm
      have hall0 : 𝔤 = ⊥ := by
        rw [eq_bot_iff]; intro Z hZ; rw [Submodule.mem_bot]
        exact lieTangent_center_eq_bot L hZ (hcomm_all Z hZ)
      have hm3 : 3 ≤ Module.finrank ℝ 𝔤 := three_le_finrank_lieTangent L
      rw [hall0, finrank_bot] at hm3; omega
    · exact htop
  have hlam_eq_zero : ∀ X : 𝔤, lam_lin X = 0 := by
    intro X
    have hm : X.1 ∈ I_ker := by rw [hI_eq_top]; exact X.2
    obtain ⟨Y, hY_ker, hYX⟩ := hm
    have hXY : X = Y := Subtype.ext hYX.symm
    rw [hXY]; exact hY_ker
  exact hlam_eq_zero

/-- Every additive real character on `(univProj L).ker` vanishes identically. -/
theorem no_real_hom_on_univProj_ker
    (φ : (univProj L).ker → ℝ) (h1 : φ 1 = 0)
    (hmul : ∀ a b : (univProj L).ker, φ (a * b) = φ a + φ b) :
    ∀ γ : (univProj L).ker, φ γ = 0 := by
  classical
  obtain ⟨Φ, hΦ_cont, hΦ_one, hΦ_mul, hΦ_ker⟩ :=
    exists_haar_averaged_hom_on_univCover L φ hmul
  have hlam_eq_zero := expLift_ker_of_continuous_real_hom L Φ hΦ_cont hΦ_one hΦ_mul
  -- Step 6: `Φ = 0` on `sheetU L 1 (sheetRad1 L / 4)`, hence on `UnivCover L`, hence `φ = 0`
  let K_Φ : Subgroup (UnivCover L) :=
    { carrier := {y : UnivCover L | Φ y = 0}
      one_mem' := hΦ_one
      mul_mem' := fun {a b} ha hb ↦ by change Φ (a * b) = 0; rw [hΦ_mul, ha, hb, add_zero]
      inv_mem' := fun {a} ha ↦ by
        change Φ a⁻¹ = 0
        have h := hΦ_mul a⁻¹ a; rw [inv_mul_cancel, hΦ_one, ha, add_zero] at h; exact h.symm }
  have hr4_pos : 0 < sheetRad1 L / 4 := div_pos (sheetRad1_pos L) (by norm_num)
  have hr4_le : sheetRad1 L / 4 ≤ sheetRad1 L := by linarith [sheetRad1_pos L]
  have hsheet_sub : sheetU L 1 (sheetRad1 L / 4) ⊆ K_Φ := by
    rintro y ⟨u, hu, hu4, rfl⟩
    rw [one_mul]
    set X_u : lieTangent (carrierRange L) (isClosed_carrierRange L) := logH L u hu4
    have hXu_sm : frobNorm X_u.1 ≤ sheetRad1 L / 2 := by
      have hle := (logH_spec L u hu4).1
      have hu' : distOneH L u < sheetRad1 L / 4 := hu
      linarith
    have hexp_u : expH L X_u = u := (logH_spec L u hu4).2.2
    have hll_eq : localLift L u hu4 = expLift L X_u := by
      rw [expLift_eq_localLift_of_small L hXu_sm]
      exact localLift_irrel L hexp_u.symm _ _
    change Φ (localLift L u hu4) = 0
    rw [hll_eq]; exact hlam_eq_zero X_u
  have hK_top : K_Φ = ⊤ := by
    have hcl : Subgroup.closure (sheetU L 1 (sheetRad1 L / 4)) = ⊤ :=
      subgroup_closure_eq_top_of_mem_nhds_one (sheetU_mem_nhds L 1 hr4_pos hr4_le)
    exact eq_top_iff.mpr (hcl ▸ (Subgroup.closure_le K_Φ).mpr hsheet_sub)
  intro γ
  rcases eq_or_ne γ 1 with rfl | _
  · exact h1
  · rw [← hΦ_ker γ]
    have hm : γ.1 ∈ K_Φ := by rw [hK_top]; trivial
    exact hm

/-- **Weyl's Theorem (`instFiniteUnivProjKer`):**
The covering kernel `(univProj L).ker` is a finite commutative group. -/
instance instFiniteUnivProjKer : Finite (univProj L).ker := by
  obtain ⟨_, _, _, _, _, _, S_gen, hgen⟩ := exists_nerve_cover_and_fg_ker L
  exact finite_commGroup_of_fg_and_no_real_hom S_gen hgen (no_real_hom_on_univProj_ker L)

/-- **Weyl's Theorem (`finite_univProj_ker`):**
The covering kernel `((univProj L).ker : Set (UnivCover L))` is finite. -/
theorem finite_univProj_ker : ((univProj L).ker : Set (UnivCover L)).Finite :=
  (Set.finite_range (Subtype.val : (univProj L).ker → UnivCover L)).subset
    fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩

theorem setFinite_univProj_ker : ((univProj L).ker : Set (UnivCover L)).Finite :=
  finite_univProj_ker L

/-!
## Section 8: Compactness, Second Countability, & `IsCompactConnectedSimpleLieGroup`
-/

instance instCompactSpaceUnivCover : CompactSpace (UnivCover L) := by
  classical
  let _ : Fintype (univProj L).ker := Fintype.ofFinite _
  obtain ⟨_, sSec, _, _, hsSec_proj, _, _⟩ := exists_nerve_cover_and_fg_ker L
  have hr2_pos : 0 < sheetRad1 L / 2 := half_pos (sheetRad1_pos L)
  have hr1_le4 : sheetRad1 L ≤ 4 * chartRad0 L := sheetRad1_le_four_chartRad0 L
  have hcov : (Set.univ : Set (carrierRange L)) ⊆
      ⋃ a : carrierRange L, {h : carrierRange L | a⁻¹ * h ∈ ballH L (sheetRad1 L / 2)} := by
    intro h _
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    change h⁻¹ * h ∈ ballH L (sheetRad1 L / 2)
    rw [inv_mul_cancel]; exact one_mem_ballH L hr2_pos
  obtain ⟨Ac, hAc_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun a : carrierRange L ↦ {h : carrierRange L | a⁻¹ * h ∈ ballH L (sheetRad1 L / 2)})
    (fun a ↦ (isOpen_ballH L _).preimage (continuous_const.mul continuous_id)) hcov
  -- Closed ball of radius `sheetRad1 / 2` inside `ballH sheetRad1` is compact
  let clSub : Set (ballH L (sheetRad1 L)) :=
    {u : ballH L (sheetRad1 L) | distOneH L u.1 ≤ sheetRad1 L / 2}
  have hclSub_comp : IsCompact clSub := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' clSub = {h : carrierRange L | distOneH L h ≤ sheetRad1 L / 2} := by
      ext h
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hh
        have hh' : distOneH L h ≤ sheetRad1 L / 2 := hh
        exact ⟨⟨h, lt_of_le_of_lt hh' (by linarith [sheetRad1_pos L])⟩, hh', rfl⟩
    rw [himg]
    exact (isClosed_le (continuous_distOneH L) continuous_const).isCompact
  let K_loc : Set (UnivCover L) :=
    (fun u : ballH L (sheetRad1 L) ↦ localLift L u.1 (ballH_mono L hr1_le4 u.2)) '' clSub
  have hK_loc_comp : IsCompact K_loc :=
    hclSub_comp.image (continuous_localLift_on_ball L (sheetRad1 L) le_rfl)
  let K_tot : Set (UnivCover L) :=
    ⋃ a ∈ Ac, ⋃ γ ∈ (Finset.univ : Finset (univProj L).ker),
      (fun z : UnivCover L ↦ γ.1 * sSec a * z) '' K_loc
  have hK_tot_comp : IsCompact K_tot :=
    Ac.isCompact_biUnion fun a _ ↦
      Finset.univ.isCompact_biUnion fun γ _ ↦
        hK_loc_comp.image (continuous_const.mul continuous_id)
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (UnivCover L)) = K_tot := by
    ext x
    simp only [Set.mem_univ, true_iff, K_tot, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    have hh := hAc_cov (Set.mem_univ (univProj L x))
    rw [Set.mem_iUnion₂] at hh
    obtain ⟨a, haAc, hah⟩ := hh
    set u : carrierRange L := a⁻¹ * univProj L x
    have hu_half : distOneH L u ≤ sheetRad1 L / 2 := le_of_lt hah
    have hu_s1 : u ∈ ballH L (sheetRad1 L) := lt_of_le_of_lt hu_half (by linarith [sheetRad1_pos L])
    let γ : (univProj L).ker :=
      ⟨x * (localLift L u (ballH_mono L hr1_le4 hu_s1))⁻¹ * (sSec a)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hsSec_proj]
        simp only [univProj_apply, localLift_endpoint, u]
        group⟩
    refine ⟨a, haAc, γ, localLift L u (ballH_mono L hr1_le4 hu_s1),
      ⟨⟨u, hu_s1⟩, hu_half, rfl⟩, ?_⟩
    dsimp only [γ]; group
  rwa [huniv]

instance instSecondCountableTopologyUnivCover : SecondCountableTopology (UnivCover L) := by
  classical
  let _ : Fintype (univProj L).ker := Fintype.ofFinite _
  obtain ⟨A, sSec, _, _, hsSec_proj, hA_cov, _⟩ := exists_nerve_cover_and_fg_ker L
  have hr1_le4 : sheetRad1 L ≤ 4 * chartRad0 L := sheetRad1_le_four_chartRad0 L
  have hrn_s1 : nerveRad L ≤ sheetRad1 L := nerveRad_le_sheetRad1 L
  -- Each open sheet `sheetU L x (sheetRad1 L)` is second countable via `ballH L (sheetRad1 L)`
  have hsheet_sc : ∀ x : UnivCover L, SecondCountableTopology (sheetU L x (sheetRad1 L)) := by
    intro x
    have : SecondCountableTopology (ballH L (sheetRad1 L)) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    let φ_x : ballH L (sheetRad1 L) → sheetU L x (sheetRad1 L) := fun u ↦
      ⟨x * localLift L u.1 (ballH_mono L hr1_le4 u.2), ⟨u.1, u.2, _, rfl⟩⟩
    have hφ_cont : Continuous φ_x :=
      (continuous_const.mul (continuous_localLift_on_ball L (sheetRad1 L) le_rfl)).subtype_mk _
    have hφ_surj : Function.Surjective φ_x := by
      rintro ⟨y, u, hu, hu4, rfl⟩
      exact ⟨⟨u, hu⟩, Subtype.ext (congrArg (x * ·) (localLift_irrel L rfl _ hu4))⟩
    have hφ_open : IsOpenMap φ_x := by
      intro U hU
      rw [isOpen_induced_iff] at hU ⊢
      obtain ⟨V, hV_open, rfl⟩ := hU
      let W : Set (UnivCover L) :=
        {z | ∃ (u : carrierRange L) (hu : u ∈ ballH L (sheetRad1 L) ∩ V),
          z = x * localLift L u (ballH_mono L hr1_le4 hu.1)}
      have hW_open : IsOpen W := by
        rintro z ⟨u₀, ⟨hu₀_b, hu₀_V⟩, rfl⟩
        have hopen_bV : IsOpen (ballH L (sheetRad1 L) ∩ V) := (isOpen_ballH L _).inter hV_open
        have hpre : (fun v : carrierRange L ↦ u₀ * v) ⁻¹' (ballH L (sheetRad1 L) ∩ V) ∈
            𝓝 (1 : carrierRange L) := by
          have hc : Continuous (fun v : carrierRange L ↦ u₀ * v) :=
            continuous_const.mul continuous_id
          exact hc.continuousAt (by simpa using hopen_bV.mem_nhds ⟨hu₀_b, hu₀_V⟩)
        -- Use compactness to pick Frobenius ball `ballH ρ` inside `hpre`
        obtain ⟨O, hO_sub, hO_open, h1O⟩ := mem_nhds_iff.mp hpre
        have hex_ρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ sheetRad1 L ∧ ballH L ρ ⊆ O := by
          by_cases he : (Oᶜ : Set (carrierRange L)) = ∅
          · refine ⟨sheetRad1 L, sheetRad1_pos L, le_rfl, fun v _ ↦ by
              by_contra hnv; have : v ∈ Oᶜ := hnv; rw [he] at this; exact this⟩
          · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr he
            obtain ⟨wmin, hwmin_mem, hwmin_min⟩ :=
              hO_open.isClosed_compl.isCompact.exists_isMinOn ⟨w₀, hw₀⟩
                (continuous_distOneH L).continuousOn
            have hpos_w : 0 < distOneH L wmin := by
              rcases eq_or_lt_of_le (distOneH_nonneg L wmin) with h0 | hlt
              · exfalso
                have hw1 : wmin = 1 := Subtype.ext (Subtype.ext
                  (sub_eq_zero.mp (frobNorm_eq_zero.mp h0.symm)))
                rw [hw1] at hwmin_mem; exact hwmin_mem h1O
              · exact hlt
            refine ⟨min (distOneH L wmin) (sheetRad1 L), lt_min hpos_w (sheetRad1_pos L),
              min_le_right _ _, fun v hv ↦ by
              by_contra hnv
              have hge : distOneH L wmin ≤ distOneH L v := hwmin_min hnv
              have hv' : distOneH L v < min (distOneH L wmin) (sheetRad1 L) := hv
              have hlt := lt_of_lt_of_le hv' (min_le_left _ _)
              linarith⟩
        obtain ⟨ρ, hρ_pos, hρ_le, hρ_sub⟩ := hex_ρ
        refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
        rintro y ⟨v, hv_ρ, hv_4, rfl⟩
        have hv_s1 : v ∈ ballH L (sheetRad1 L) := ballH_mono L hρ_le hv_ρ
        have huv_mem : u₀ * v ∈ ballH L (sheetRad1 L) ∩ V := hO_sub (hρ_sub hv_ρ)
        refine ⟨u₀ * v, huv_mem, ?_⟩
        rw [mul_assoc, localLift_irrel L rfl hv_4 (ballH_mono L hr1_le4 hv_s1),
          localLift_mul L hu₀_b hv_s1]
      refine ⟨W, hW_open, ?_⟩
      ext ⟨z, hz_sh⟩
      constructor
      · rintro ⟨u, ⟨hu_b, hu_V⟩, rfl⟩
        exact ⟨⟨u, hu_b⟩, hu_V, rfl⟩
      · rintro ⟨⟨u, hu_b⟩, hu_V, hval⟩
        have hz : x * localLift L u (ballH_mono L hr1_le4 hu_b) = z := congrArg Subtype.val hval
        exact ⟨u, ⟨hu_b, hu_V⟩, hz.symm⟩
    obtain ⟨b, hb_cnt, _, hb_bas⟩ := TopologicalSpace.exists_countable_basis (ballH L (sheetRad1 L))
    let b' : Set (Set (sheetU L x (sheetRad1 L))) := (fun U ↦ φ_x '' U) '' b
    have hb'_bas : TopologicalSpace.IsTopologicalBasis b' := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨U, hUb, rfl⟩; exact hφ_open U (hb_bas.isOpen hUb)
      · intro y W hyW hW_open
        obtain ⟨u, rfl⟩ := hφ_surj y
        obtain ⟨U, hUb, huU, hU_sub⟩ :=
          (hb_bas.isOpen_iff.mp (hW_open.preimage hφ_cont)) u hyW
        exact ⟨φ_x '' U, ⟨U, hUb, rfl⟩, ⟨u, huU, rfl⟩, Set.image_subset_iff.mpr hU_sub⟩
    exact hb'_bas.secondCountableTopology (hb_cnt.image _)
  -- Assemble finite union of countable bases over `(a : A) × (γ : ker)`
  let idxType := A × (univProj L).ker
  let centerOf : idxType → UnivCover L := fun i ↦ i.2.1 * sSec i.1.1
  let B_i : ∀ i : idxType, Set (Set (sheetU L (centerOf i) (sheetRad1 L))) :=
    fun i ↦ @TopologicalSpace.countableBasis _ _ (hsheet_sc (centerOf i))
  let B_tot : Set (Set (UnivCover L)) :=
    ⋃ i : idxType, (fun W : Set (sheetU L (centerOf i) (sheetRad1 L)) ↦ Subtype.val '' W) '' B_i i
  have hB_cnt : B_tot.Countable := by
    refine Set.countable_iUnion fun i ↦ ?_
    have hc : (B_i i).Countable :=
      @TopologicalSpace.countable_countableBasis _ _ (hsheet_sc (centerOf i))
    exact hc.image _
  have hB_bas : TopologicalSpace.IsTopologicalBasis B_tot := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, W, hWB, rfl⟩
      have hbas := @TopologicalSpace.isBasis_countableBasis _ _ (hsheet_sc (centerOf i))
      exact (isOpen_sheetU L (centerOf i) le_rfl).isOpenMap_subtype_val W
        (hbas.isOpen hWB)
    · intro x Ω hxΩ hΩ_open
      obtain ⟨a, haA, hah⟩ := hA_cov (univProj L x)
      let u : carrierRange L := a⁻¹ * univProj L x
      have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hrn_s1 hah
      let γ : (univProj L).ker :=
        ⟨x * (localLift L u (ballH_mono L hr1_le4 hu_s1))⁻¹ * (sSec a)⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hsSec_proj]
          simp only [univProj_apply, localLift_endpoint, u]
          group⟩
      let i₀ : idxType := (⟨a, haA⟩, γ)
      have hx_sh : x ∈ sheetU L (centerOf i₀) (sheetRad1 L) :=
        ⟨u, hu_s1, ballH_mono L hr1_le4 hu_s1, by dsimp only [centerOf, i₀, γ]; group⟩
      have hbas := @TopologicalSpace.isBasis_countableBasis _ _ (hsheet_sc (centerOf i₀))
      have hpre_open :
          IsOpen ((Subtype.val : sheetU L (centerOf i₀) (sheetRad1 L) → UnivCover L) ⁻¹' Ω) :=
        hΩ_open.preimage continuous_subtype_val
      obtain ⟨W, hWB, hxW, hW_sub⟩ := (hbas.isOpen_iff.mp hpre_open) ⟨x, hx_sh⟩ hxΩ
      exact ⟨Subtype.val '' W, Set.mem_iUnion.mpr ⟨i₀, W, hWB, rfl⟩,
        ⟨⟨x, hx_sh⟩, hxW, rfl⟩, Set.image_subset_iff.mpr hW_sub⟩
  exact hB_bas.secondCountableTopology hB_cnt

instance instMeasurableSpaceUnivCover : MeasurableSpace (UnivCover L) := borel (UnivCover L)

instance instBorelSpaceUnivCover : BorelSpace (UnivCover L) := ⟨rfl⟩

/-- Exact center pullback:
`(Subgroup.center (carrierRange L)).comap (univProj L) = Subgroup.center (UnivCover L)`. -/
lemma comap_center_univProj_eq :
    (Subgroup.center (carrierRange L)).comap (univProj L) = Subgroup.center (UnivCover L) := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_center_iff]
  constructor
  · intro hgH y
    -- `z ↦ g⁻¹ * z * g * z⁻¹` maps connected `UnivCover L` into discrete `ker` with `1 ↦ 1`
    let commMap : UnivCover L → UnivCover L := fun z ↦ g⁻¹ * z * g * z⁻¹
    have hcomm_cont : Continuous commMap :=
      (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id.inv)
    have hproj1 : ∀ z : UnivCover L,
        univProj L (commMap z) = univProj L ((fun _ ↦ (1 : UnivCover L)) z) := by
      intro z
      dsimp only [commMap]
      simp only [map_mul, map_inv, map_one]
      have hz := hgH (univProj L z)
      calc (univProj L g)⁻¹ * univProj L z * univProj L g * (univProj L z)⁻¹
          = (univProj L g)⁻¹ * (univProj L z * univProj L g) * (univProj L z)⁻¹ := by
              rw [mul_assoc ((univProj L g)⁻¹)]
        _ = (univProj L g)⁻¹ * (univProj L g * univProj L z) * (univProj L z)⁻¹ := by rw [hz]
        _ = 1 := by group
    have heq_one := lift_unique_of_connected L hcomm_cont continuous_const hproj1
      (y₀ := (1 : UnivCover L)) (by dsimp only [commMap]; group)
    have hy1 : g⁻¹ * y * g * y⁻¹ = 1 := congrFun heq_one y
    calc y * g = g * (g⁻¹ * y * g * y⁻¹) * y := by group
      _ = g * y := by rw [hy1, mul_one]
  · intro hgU h
    obtain ⟨y, rfl⟩ := surjective_univProj L h
    simpa [map_mul] using congrArg (univProj L) (hgU y)

lemma finite_center_univCover : (Subgroup.center (UnivCover L) : Set (UnivCover L)).Finite := by
  classical
  have : Finite (Subgroup.center (carrierRange L)) := (finite_center_carrierRange L).to_subtype
  obtain ⟨_, sSec, _, _, hsSec_proj, _, _⟩ := exists_nerve_cover_and_fg_ker L
  -- Map `(zH, γ)` with `zH : center (carrierRange L)` and `γ : ker` onto `center (UnivCover L)`
  let f : Subgroup.center (carrierRange L) × (univProj L).ker → UnivCover L :=
    fun p ↦ p.2.1 * sSec p.1.1
  have hsub : (Subgroup.center (UnivCover L) : Set (UnivCover L)) ⊆ Set.range f := by
    intro z hz
    have hzH : univProj L z ∈ Subgroup.center (carrierRange L) := by
      rw [← Subgroup.mem_comap, comap_center_univProj_eq]; exact hz
    let γ : (univProj L).ker := ⟨z * (sSec (univProj L z))⁻¹, by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, hsSec_proj, mul_inv_cancel]⟩
    exact ⟨(⟨univProj L z, hzH⟩, γ), by dsimp only [f, γ]; group⟩
  exact (Set.finite_range f).subset hsub

instance instFiniteCenterUnivCover : Finite (Subgroup.center (UnivCover L)) := by
  have : Finite ((Subgroup.center (UnivCover L) : Set (UnivCover L))) :=
    (finite_center_univCover L).to_subtype
  exact Finite.of_injective
    (fun x : Subgroup.center (UnivCover L) ↦
      (⟨x.1, x.2⟩ : (Subgroup.center (UnivCover L) : Set (UnivCover L))))
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)

end UnivCoverConstruction

/-- Canonical `CentralQuotientDatum` with `pi1Order = 1` and `centerOrder = c` for any `1 ≤ c`. -/
def canonicalSimplyConnectedDatum (c : ℕ) (hc : 1 ≤ c) : CentralQuotientDatum :=
  if hc1 : c = 1 then
    { root := .typeG2
      hvalid := trivial
      pi1Order := 1
      centerOrder := c
      hquot := by subst hc1; rfl }
  else
    { root := .typeA (c - 1)
      hvalid := by change 1 ≤ c - 1; omega
      pi1Order := 1
      centerOrder := c
      hquot := by simp only [CompactSimpleRootType.centerOrderSimplyConnected]; omega }

@[simp] lemma canonicalSimplyConnectedDatum_pi1Order (c : ℕ) (hc : 1 ≤ c) :
    (canonicalSimplyConnectedDatum c hc).pi1Order = 1 := by
  unfold canonicalSimplyConnectedDatum; split_ifs <;> rfl

@[simp] lemma canonicalSimplyConnectedDatum_centerOrder (c : ℕ) (hc : 1 ≤ c) :
    (canonicalSimplyConnectedDatum c hc).centerOrder = c := by
  unfold canonicalSimplyConnectedDatum; split_ifs <;> rfl

private lemma isSimpleGroup_of_mulEquiv_local {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    (e : Q₁ ≃* Q₂) (h : IsSimpleGroup Q₁) : IsSimpleGroup Q₂ where
  exists_pair_ne := by
    obtain ⟨x, y, hne⟩ := h.exists_pair_ne
    exact ⟨e x, e y, fun heq ↦ hne (e.injective heq)⟩
  eq_bot_or_eq_top_of_normal := fun H hH ↦ by
    have : (H.comap e.toMonoidHom).Normal := hH.comap e.toMonoidHom
    rcases h.eq_bot_or_eq_top_of_normal (H.comap e.toMonoidHom) with hb | ht
    · left; rw [eq_bot_iff]; intro q hq
      have hm : e.symm q ∈ H.comap e.toMonoidHom := by
        change e (e.symm q) ∈ H; rwa [e.apply_symm_apply]
      rw [hb, Subgroup.mem_bot] at hm
      have hq1 : q = e 1 := by rw [← e.apply_symm_apply q, hm]
      rw [hq1, map_one]; exact Subgroup.one_mem ⊥
    · right; rw [eq_top_iff]; intro q _
      have hm : e.symm q ∈ H.comap e.toMonoidHom := ht ▸ Subgroup.mem_top _
      change e (e.symm q) ∈ H at hm; rwa [e.apply_symm_apply] at hm

section UnivCoverConstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **Main Structural Instance (`univCoverIsCompactConnectedSimpleLieGroup`):**
`UnivCover L` is a compact connected simple Lie group with `quotientDatum.pi1Order = 1`. -/
def univCoverIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup (UnivCover L) :=
  have hc_pos : 1 ≤ Nat.card (Subgroup.center (UnivCover L)) := Nat.card_pos
  { connected := inferInstance
    repDim := L.repDim
    hrepDim := L.hrepDim
    carrier :=
      { rep :=
          { ρ := fun x ↦ (carrierRangeRep L).ρ (univProj L x)
            ρ_one := by rw [map_one, (carrierRangeRep L).ρ_one]
            ρ_mul := fun x y ↦ by rw [map_mul, (carrierRangeRep L).ρ_mul]
            ρ_unitary := fun x ↦ (carrierRangeRep L).ρ_unitary (univProj L x)
            ρ_cont := fun i j ↦ ((carrierRangeRep L).ρ_cont i j).comp (continuous_univProj L) }
        two_le_dim := L.hrepDim
        subspace_irred := ⟨(carrierRangeRep_subspaceIrred L).1,
          fun W hW ↦ (carrierRangeRep_subspaceIrred L).2 W fun h v hv ↦ by
            obtain ⟨x, rfl⟩ := surjective_univProj L h
            exact hW x v hv⟩ }
    quotientDatum := canonicalSimplyConnectedDatum (Nat.card (Subgroup.center (UnivCover L))) hc_pos
    hCenter_finite := finite_center_univCover L
    hCenter_card := (canonicalSimplyConnectedDatum_centerOrder _ hc_pos).symm
    hClosedNormal_dichotomy := fun N hN hN_cl ↦ by
      -- `N.map (univProj L)` is compact (hence closed) normal in `carrierRange L`
      have hN_comp : IsCompact (N : Set (UnivCover L)) := hN_cl.isCompact
      let M : Subgroup (carrierRange L) := N.map (univProj L)
      have hM_norm : M.Normal := Subgroup.Normal.map hN (univProj L) (surjective_univProj L)
      have hM_cl : IsClosed (M : Set (carrierRange L)) := by
        have himg : (M : Set (carrierRange L)) = (univProj L) '' (N : Set (UnivCover L)) := rfl
        rw [himg]; exact (hN_comp.image (continuous_univProj L)).isClosed
      rcases closedNormal_dichotomy_carrierRange L M hM_norm hM_cl with hM_top | hM_cent
      · -- `N` has finite index in connected `UnivCover L`, hence `N = ⊤`
        left
        let _ : Fintype (univProj L).ker := Fintype.ofFinite _
        have huniv_cosets : (Set.univ : Set (UnivCover L)) =
            ⋃ γ : (univProj L).ker, (fun z : UnivCover L ↦ z * γ.1) '' (N : Set (UnivCover L)) := by
          ext x
          simp only [Set.mem_univ, true_iff, Set.mem_iUnion, Set.mem_image]
          have hxM : univProj L x ∈ M := hM_top ▸ Subgroup.mem_top _
          obtain ⟨n, hnN, hn_eq⟩ := hxM
          let γ : (univProj L).ker := ⟨n⁻¹ * x, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hn_eq, inv_mul_cancel]⟩
          exact ⟨γ, n, hnN, by dsimp only [γ]; group⟩
        -- Complement of `N` is the finite union of cosets `N * γ` not containing `1`
        let _ : DecidablePred (fun γ : (univProj L).ker ↦ γ.1 ∈ N) := Classical.decPred _
        have hcompl_eq : ((N : Set (UnivCover L))ᶜ) =
            ⋃ γ ∈ Finset.univ.filter (fun γ : (univProj L).ker ↦ γ.1 ∉ N),
              (fun z : UnivCover L ↦ z * γ.1) '' (N : Set (UnivCover L)) := by
          ext x
          simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, Set.mem_image]
          constructor
          · intro hxN
            have hx_all := Set.mem_univ x
            rw [huniv_cosets, Set.mem_iUnion] at hx_all
            obtain ⟨γ, n, hnN, rfl⟩ := hx_all
            refine ⟨γ, fun hγN ↦ hxN (N.mul_mem hnN hγN), n, hnN, rfl⟩
          · rintro ⟨γ, hγ_notN, n, hnN, rfl⟩ hxN
            exact hγ_notN (by have := N.mul_mem (N.inv_mem hnN) hxN; simpa using this)
        have hcompl_cl : IsClosed ((N : Set (UnivCover L))ᶜ) := by
          rw [hcompl_eq]
          exact (Finset.finite_toSet _).isClosed_biUnion fun γ _ ↦
            (hN_comp.image (continuous_id.mul continuous_const)).isClosed
        have hN_clopen : IsClopen (N : Set (UnivCover L)) :=
          ⟨hN_cl, isClosed_compl_iff.mp hcompl_cl⟩
        have hN_univ : (N : Set (UnivCover L)) = Set.univ := hN_clopen.eq_univ ⟨1, N.one_mem⟩
        exact eq_top_iff.mpr fun x _ ↦ by
          have hx : x ∈ (N : Set (UnivCover L)) := hN_univ.symm ▸ Set.mem_univ x
          exact hx
      · right
        rw [← comap_center_univProj_eq L]
        intro x hx
        exact hM_cent ⟨x, hx, rfl⟩
    hAdjointSimple := by
      -- `UnivCover L ⧸ Z(UnivCover L) ≃* G ⧸ Z(G)` via `carrierOnto L` and `univProj L`
      let φ_onto : G →* carrierRange L := carrierOnto L
      let e_G_H : G ⧸ Subgroup.center G ≃* carrierRange L ⧸ Subgroup.center (carrierRange L) := by
        let f : G →* carrierRange L ⧸ Subgroup.center (carrierRange L) :=
          (QuotientGroup.mk' (Subgroup.center (carrierRange L))).comp φ_onto
        have hf_surj : Function.Surjective f :=
          (QuotientGroup.mk'_surjective _).comp (surjective_carrierOnto L)
        have hf_ker : f.ker = Subgroup.center G := by
          have hc : f.ker =
              (QuotientGroup.mk' (Subgroup.center (carrierRange L))).ker.comap φ_onto :=
            Subgroup.ext fun _ ↦ Iff.rfl
          rw [hc, QuotientGroup.ker_mk', comap_center_carrierRange_eq L]
        exact (QuotientGroup.quotientMulEquivOfEq hf_ker).symm.trans
          (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
      let f_U_H : UnivCover L →* carrierRange L ⧸ Subgroup.center (carrierRange L) :=
        (QuotientGroup.mk' (Subgroup.center (carrierRange L))).comp (univProj L)
      have hfU_surj : Function.Surjective f_U_H :=
        (QuotientGroup.mk'_surjective _).comp (surjective_univProj L)
      have hfU_ker : f_U_H.ker = Subgroup.center (UnivCover L) := by
        have hc : f_U_H.ker =
            (QuotientGroup.mk' (Subgroup.center (carrierRange L))).ker.comap (univProj L) :=
          Subgroup.ext fun _ ↦ Iff.rfl
        rw [hc, QuotientGroup.ker_mk', comap_center_univProj_eq L]
      let e_U_H : UnivCover L ⧸ Subgroup.center (UnivCover L) ≃*
          carrierRange L ⧸ Subgroup.center (carrierRange L) :=
        (QuotientGroup.quotientMulEquivOfEq hfU_ker).symm.trans
          (QuotientGroup.quotientKerEquivOfSurjective f_U_H hfU_surj)
      exact isSimpleGroup_of_mulEquiv_local (e_G_H.trans e_U_H.symm) L.hAdjointSimple }

theorem probHaar_map_univProj :
    Measure.map (univProj L) (probHaar (UnivCover L)) = probHaar (carrierRange L) := by
  let μM : Measure (carrierRange L) := Measure.map (univProj L) (probHaar (UnivCover L))
  have hm : Measurable (univProj L) := (continuous_univProj L).measurable
  have hprob : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
    obtain ⟨ga, rfl⟩ := surjective_univProj L a
    dsimp only [μM]
    rw [Measure.map_map (measurable_const_mul (univProj L ga)) hm]
    have hcomp : (fun x : carrierRange L ↦ univProj L ga * x) ∘ univProj L =
        univProj L ∘ (fun g : UnivCover L ↦ ga * g) := by
      funext g
      exact ((univProj L).map_mul ga g).symm
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul ga),
      probHaar_mul_left (UnivCover L) ga]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob (carrierRange L) _ _ _ _ _ _ μM hleft hprob

@[simp] theorem univCover_quotientDatum_pi1Order :
    (univCoverIsCompactConnectedSimpleLieGroup L).quotientDatum.pi1Order = 1 :=
  canonicalSimplyConnectedDatum_pi1Order (Nat.card (Subgroup.center (UnivCover L))) Nat.card_pos

end UnivCoverConstruction

/-!
## Section 9: Universal Cover Lift Onto `G` & Exact Sheet Count on Cartan Covers (`UC4`)
-/

/-- Finite-cover Baire lemma: if a non-empty open set `U` is covered by finitely many closed sets,
at least one member of the cover has non-empty interior. -/
private lemma exists_nonempty_interior_of_finset_closed_cover {α B : Type*} [TopologicalSpace B]
    (F : Finset α) {K : α → Set B} (hK : ∀ a ∈ F, IsClosed (K a)) :
    ∀ {U : Set B}, IsOpen U → U.Nonempty → U ⊆ ⋃ a ∈ F, K a →
      ∃ a ∈ F, (interior (K a)).Nonempty := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      intro U _ ⟨b, hbU⟩ hsub
      have hb : b ∈ (⋃ a ∈ (∅ : Finset α), K a) := hsub hbU
      simp at hb
  | insert a₀ S _ ih =>
      intro U hU_open hU_ne hsub
      by_cases hU_in : U ⊆ K a₀
      · exact ⟨a₀, Finset.mem_insert_self a₀ S,
          hU_ne.mono (interior_maximal hU_in hU_open)⟩
      · obtain ⟨b, hbU, hb_not⟩ := Set.not_subset.mp hU_in
        let U' : Set B := U ∩ (K a₀)ᶜ
        have hU'_open : IsOpen U' :=
          hU_open.inter (hK a₀ (Finset.mem_insert_self a₀ S)).isOpen_compl
        have hU'_ne : U'.Nonempty := ⟨b, hbU, hb_not⟩
        have hU'_sub : U' ⊆ ⋃ a ∈ S, K a := by
          intro x ⟨hxU, hx_not⟩
          have hx_cov := hsub hxU
          rw [Finset.set_biUnion_insert, Set.mem_union] at hx_cov
          exact hx_cov.resolve_left hx_not
        obtain ⟨a, haS, hint⟩ := ih (fun a ha ↦ hK a (Finset.mem_insert_of_mem ha))
          hU'_open hU'_ne hU'_sub
        exact ⟨a, Finset.mem_insert_of_mem haS, hint⟩

/-- Pontryagin open-mapping theorem for compact Hausdorff topological groups (`W = 0`):
every continuous surjective homomorphism from a compact Hausdorff group onto a Hausdorff
topological group is an open map. -/
private lemma isOpenMap_of_compact_surjective_hom
    {E B : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (f : E →* B) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    IsOpenMap f := by
  have hnhds1 : ∀ U ∈ 𝓝 (1 : E), f '' U ∈ 𝓝 (1 : B) := by
    intro U hU
    have hmul_cont : Continuous (fun p : E × E ↦ p.1⁻¹ * p.2) :=
      continuous_fst.inv.mul continuous_snd
    have hpre : (fun p : E × E ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1 : E), (1 : E)) :=
      hmul_cont.continuousAt (by simpa using hU)
    rw [nhds_prod_eq] at hpre
    obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ := Filter.mem_prod_iff.mp hpre
    obtain ⟨C, hC_nhds, hC_closed, hC_sub⟩ :=
      exists_mem_nhds_isClosed_subset (inter_mem hW₁ hW₂)
    have hC_comp : IsCompact C := hC_closed.isCompact
    let O_C : Set E := interior C
    have h1_OC : (1 : E) ∈ O_C := mem_interior_iff_mem_nhds.mpr hC_nhds
    have hcov : (Set.univ : Set E) ⊆ ⋃ a : E, (fun x : E ↦ a⁻¹ * x) ⁻¹' O_C := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      change x⁻¹ * x ∈ O_C
      rwa [inv_mul_cancel]
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun a : E ↦ (fun x : E ↦ a⁻¹ * x) ⁻¹' O_C)
      (fun a ↦ isOpen_interior.preimage (continuous_const.mul continuous_id)) hcov
    let K : E → Set B := fun a ↦ f '' ((fun x : E ↦ a * x) '' C)
    have hK_closed : ∀ a ∈ F, IsClosed (K a) := fun a _ ↦
      ((hC_comp.image (continuous_const.mul continuous_id)).image hf_cont).isClosed
    have hB_cov : (Set.univ : Set B) ⊆ ⋃ a ∈ F, K a := by
      intro b _
      obtain ⟨x, rfl⟩ := hf_surj b
      obtain ⟨a, haF, hax⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x))
      refine Set.mem_iUnion₂.mpr ⟨a, haF, x, ⟨a⁻¹ * x, interior_subset hax, ?_⟩, rfl⟩
      exact mul_inv_cancel_left a x
    obtain ⟨a₀, _, b₀, hb₀⟩ :=
      exists_nonempty_interior_of_finset_closed_cover F hK_closed
        isOpen_univ ⟨1, Set.mem_univ 1⟩ hB_cov
    obtain ⟨_, ⟨c₀, hc₀C, rfl⟩, rfl⟩ := interior_subset hb₀
    let V_B : Set B := (fun b : B ↦ f (a₀ * c₀) * b) ⁻¹' interior (K a₀)
    have hV_open : IsOpen V_B := isOpen_interior.preimage (continuous_const.mul continuous_id)
    have h1_VB : (1 : B) ∈ V_B := by
      change f (a₀ * c₀) * 1 ∈ interior (K a₀)
      rwa [mul_one]
    refine Filter.mem_of_superset (hV_open.mem_nhds h1_VB) fun b hb ↦ ?_
    obtain ⟨_, ⟨c, hcC, rfl⟩, hfc_eq⟩ := interior_subset hb
    have hcancel : f c₀ * b = f c := by
      apply mul_left_cancel (a := f a₀)
      calc f a₀ * (f c₀ * b)
          = (f a₀ * f c₀) * b := (mul_assoc _ _ _).symm
        _ = f (a₀ * c₀) * b := by rw [← map_mul]
        _ = f (a₀ * c) := hfc_eq.symm
        _ = f a₀ * f c := map_mul f a₀ c
    have hb_eq : b = f (c₀⁻¹ * c) := by
      rw [map_mul, map_inv, ← hcancel, inv_mul_cancel_left]
    have hprod_U : c₀⁻¹ * c ∈ U := @hW_sub (c₀, c) ⟨(hC_sub hc₀C).1, (hC_sub hcC).2⟩
    exact ⟨c₀⁻¹ * c, hprod_U, hb_eq.symm⟩
  intro Ω hΩ
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxΩ, rfl⟩
  have hUx : (fun z : E ↦ x * z) ⁻¹' Ω ∈ 𝓝 (1 : E) :=
    (continuous_const.mul continuous_id).continuousAt (by simpa using hΩ.mem_nhds hxΩ)
  have hfUx : f '' ((fun z : E ↦ x * z) ⁻¹' Ω) ∈ 𝓝 (1 : B) := hnhds1 _ hUx
  have hshift : (fun b : B ↦ (f x)⁻¹ * b) ⁻¹' (f '' ((fun z : E ↦ x * z) ⁻¹' Ω)) ∈ 𝓝 (f x) :=
    (continuous_const.mul continuous_id).continuousAt (by simpa using hfUx)
  refine Filter.mem_of_superset hshift fun b hb ↦ ?_
  obtain ⟨z, hzΩ, hfz⟩ := hb
  refine ⟨x * z, hzΩ, ?_⟩
  rw [map_mul, hfz, mul_inv_cancel_left]

/-- Normalized Haar probability measure pushforward under any continuous surjective homomorphism
between compact Hausdorff second-countable Borel groups (`W = 0`). -/
private lemma compactGroup_pushforward_surjective_local
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    (π : G₁ →* G₂) (hcont : Continuous π) (hsurj : Function.Surjective π) :
    Measure.map π (probHaar G₁) = probHaar G₂ := by
  let μM : Measure G₂ := Measure.map π (probHaar G₁)
  have hm : Measurable π := hcont.measurable
  have hprob : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
    obtain ⟨ga, rfl⟩ := hsurj a
    dsimp only [μM]
    rw [Measure.map_map (measurable_const_mul (π ga)) hm]
    have hcomp : (fun x : G₂ ↦ π ga * x) ∘ π = π ∘ (fun g : G₁ ↦ ga * g) := by
      funext g; exact (π.map_mul ga g).symm
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul ga), probHaar_mul_left G₁ ga]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob G₂ _ _ _ _ _ _ μM hleft hprob

private def finPrefixProd {M : Type*} [Monoid M] (N : ℕ) (step : ∀ k : ℕ, k < N → M) :
    ∀ k : ℕ, k ≤ N → M
  | 0, _ => 1
  | k + 1, hk => finPrefixProd N step k (Nat.le_of_succ_le hk) * step k hk

@[simp] private lemma finPrefixProd_zero {M : Type*} [Monoid M] (N : ℕ)
    (step : ∀ k : ℕ, k < N → M) (h0 : 0 ≤ N) :
    finPrefixProd N step 0 h0 = 1 := rfl

@[simp] private lemma finPrefixProd_succ {M : Type*} [Monoid M] (N : ℕ)
    (step : ∀ k : ℕ, k < N → M) (k : ℕ) (hk : k + 1 ≤ N) :
    finPrefixProd N step (k + 1) hk =
      finPrefixProd N step k (Nat.le_of_succ_le hk) * step k hk := rfl

section UnivCoverOntoGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

private lemma mul_mem_sheetU_one {r₁ r₂ : ℝ} (hsum : r₁ + r₂ ≤ sheetRad1 L)
    {x y : UnivCover L} (hx : x ∈ sheetU L 1 r₁) (hy : y ∈ sheetU L 1 r₂) :
    x * y ∈ sheetU L 1 (r₁ + r₂) := by
  rcases hx with ⟨u, hu_r1, hu4, rfl⟩
  rcases hy with ⟨v, hv_r2, hv4, rfl⟩
  rw [one_mul, one_mul]
  have hv_lt : distOneH L v < r₂ := hv_r2
  have hu_lt : distOneH L u < r₁ := hu_r1
  have hr1_le : r₁ ≤ sheetRad1 L := by linarith [distOneH_nonneg L v]
  have hr2_le : r₂ ≤ sheetRad1 L := by linarith [distOneH_nonneg L u]
  have hu_s1 : u ∈ ballH L (sheetRad1 L) := ballH_mono L hr1_le hu_r1
  have hv_s1 : v ∈ ballH L (sheetRad1 L) := ballH_mono L hr2_le hv_r2
  have huv_r : u * v ∈ ballH L (r₁ + r₂) := mul_mem_ballH L hu_r1 hv_r2
  have huv_4 : u * v ∈ ballH L (4 * chartRad0 L) := mul_mem_ball4_of_sheetRad1 L hu_s1 hv_s1
  refine ⟨u * v, huv_r, huv_4, ?_⟩
  rw [one_mul,
    localLift_irrel L rfl hu4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hu_s1),
    localLift_irrel L rfl hv4 (ballH_mono L (sheetRad1_le_four_chartRad0 L) hv_s1),
    localLift_mul L hu_s1 hv_s1]

/-- Fiber-product subgroup `{(x, g) : UnivCover L × G | univProj L x = carrierOnto L g}`. -/
private def pullbackSubgroup : Subgroup (UnivCover L × G) where
  carrier := {p | univProj L p.1 = carrierOnto L p.2}
  one_mem' := by change univProj L 1 = carrierOnto L 1; rw [map_one, map_one]
  mul_mem' {a b} ha hb := by
    change univProj L (a.1 * b.1) = carrierOnto L (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' {a} ha := by
    change univProj L a.1⁻¹ = carrierOnto L a.2⁻¹
    rw [map_inv, map_inv, ha]

private lemma isClosed_pullbackSubgroup :
    IsClosed (pullbackSubgroup L : Set (UnivCover L × G)) :=
  isClosed_eq ((continuous_univProj L).comp continuous_fst)
    ((continuous_carrierOnto L).comp continuous_snd)

private instance instCompactSpacePullbackSubgroup : CompactSpace (pullbackSubgroup L) :=
  isCompact_iff_compactSpace.mp (isClosed_pullbackSubgroup L).isCompact

private def pullbackFst : pullbackSubgroup L →* UnivCover L where
  toFun p := p.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

private def pullbackSnd : pullbackSubgroup L →* G where
  toFun p := p.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma continuous_pullbackFst : Continuous (pullbackFst L) :=
  continuous_fst.comp continuous_subtype_val

private lemma continuous_pullbackSnd : Continuous (pullbackSnd L) :=
  continuous_snd.comp continuous_subtype_val

private lemma surjective_pullbackFst : Function.Surjective (pullbackFst L) := by
  intro x
  obtain ⟨g, hg⟩ := surjective_carrierOnto L (univProj L x)
  exact ⟨⟨(x, g), hg.symm⟩, rfl⟩

private lemma surjective_pullbackSnd : Function.Surjective (pullbackSnd L) := by
  intro g
  obtain ⟨x, hx⟩ := surjective_univProj L (carrierOnto L g)
  exact ⟨⟨(x, g), hx⟩, rfl⟩

private lemma finite_pullbackFst_ker : Finite (pullbackFst L).ker := by
  have _ : Finite (Subgroup.center G) := L.hCenter_finite.to_subtype
  let toZ : (pullbackFst L).ker → Subgroup.center G := fun k ↦
    ⟨k.1.1.2, by
      rw [← comap_center_carrierRange_eq L, Subgroup.mem_comap]
      have hk1 : k.1.1.1 = 1 := k.2
      have hrel : univProj L k.1.1.1 = carrierOnto L k.1.1.2 := k.1.2
      rw [hk1, map_one] at hrel
      rw [← hrel]
      exact Subgroup.one_mem _⟩
  have hinj : Function.Injective toZ := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext ?_ (congrArg Subtype.val hab)
    have ha1 : a.1.1.1 = 1 := a.2
    have hb1 : b.1.1.1 = 1 := b.2
    exact ha1.trans hb1.symm
  exact Finite.of_injective toZ hinj

/-- Local continuous multiplicative section `s_loc : sheetU L 1 (4 * r) → pullbackSubgroup L`
of `pullbackFst L`. -/
private lemma exists_local_section_pullbackFst :
    ∃ (W_P : Set (pullbackSubgroup L)) (r : ℝ) (hr_pos : 0 < r)
      (s_loc : sheetU L 1 (4 * r) → pullbackSubgroup L),
      IsOpen W_P ∧ (1 : pullbackSubgroup L) ∈ W_P ∧
      4 * r ≤ sheetRad1 L ∧
      (∀ y, s_loc y ∈ W_P) ∧
      (∀ y, pullbackFst L (s_loc y) = y.1) ∧
      (∀ (y : sheetU L 1 (4 * r)) (w : pullbackSubgroup L),
        w ∈ W_P → pullbackFst L w = y.1 → w = s_loc y) ∧
      (∀ h1, s_loc ⟨1, h1⟩ = 1) ∧
      Continuous s_loc ∧
      (∀ {x y : UnivCover L} (hx : x ∈ sheetU L 1 (2 * r)) (hy : y ∈ sheetU L 1 (2 * r))
        (hxy : x * y ∈ sheetU L 1 (4 * r)),
        s_loc ⟨x * y, hxy⟩ =
          s_loc ⟨x, sheetU_mono L (by linarith [hr_pos]) hx⟩ *
            s_loc ⟨y, sheetU_mono L (by linarith [hr_pos]) hy⟩) := by
  have _ : Finite (pullbackFst L).ker := finite_pullbackFst_ker L
  have hker_fin : (((pullbackFst L).ker : Set (pullbackSubgroup L)) \ {1}).Finite :=
    (Set.toFinite ((pullbackFst L).ker : Set (pullbackSubgroup L))).sdiff
  let W₀ : Set (pullbackSubgroup L) :=
    (((pullbackFst L).ker : Set (pullbackSubgroup L)) \ {1})ᶜ
  have hW₀_open : IsOpen W₀ := hker_fin.isClosed.isOpen_compl
  have h1_W₀ : (1 : pullbackSubgroup L) ∈ W₀ := fun h ↦ h.2 rfl
  have hW₀_ker : ∀ w ∈ W₀, w ∈ (pullbackFst L).ker → w = 1 := by
    intro w hw hwk
    by_contra hne
    exact hw ⟨hwk, hne⟩
  have hmul3_cont : Continuous
      (fun q : (pullbackSubgroup L × pullbackSubgroup L) × pullbackSubgroup L ↦
        q.1.1 * q.1.2 * q.2) :=
    ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst)).mul
      continuous_snd
  have hpre3 : (fun q : (pullbackSubgroup L × pullbackSubgroup L) × pullbackSubgroup L ↦
      q.1.1 * q.1.2 * q.2) ⁻¹' W₀ ∈ 𝓝 (((1, 1), 1)) :=
    hmul3_cont.continuousAt (by simpa using hW₀_open.mem_nhds h1_W₀)
  rw [nhds_prod_eq, nhds_prod_eq] at hpre3
  obtain ⟨U₁₂, hU₁₂, U₃, hU₃, hsub3⟩ := Filter.mem_prod_iff.mp hpre3
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub12⟩ := Filter.mem_prod_iff.mp hU₁₂
  let U_raw : Set (pullbackSubgroup L) := interior (U₁ ∩ U₂ ∩ U₃)
  let W_P : Set (pullbackSubgroup L) := U_raw ∩ Inv.inv ⁻¹' U_raw
  have hW_open : IsOpen W_P :=
    isOpen_interior.inter (isOpen_interior.preimage continuous_inv)
  have h1_Uraw : (1 : pullbackSubgroup L) ∈ U_raw :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem hU₁ hU₂) hU₃)
  have h1_W : (1 : pullbackSubgroup L) ∈ W_P := ⟨h1_Uraw, by simpa using h1_Uraw⟩
  have hW_inv : ∀ w ∈ W_P, w⁻¹ ∈ W_P := fun w ⟨hw1, hw2⟩ ↦ ⟨hw2, by simpa using hw1⟩
  have hW_mul3 : ∀ a ∈ W_P, ∀ b ∈ W_P, ∀ c ∈ W_P, a * b * c ∈ W₀ := by
    intro a ha b hb c hc
    have ha' := interior_subset ha.1
    have hb' := interior_subset hb.1
    have hc' := interior_subset hc.1
    exact @hsub3 ((a, b), c) ⟨@hsub12 (a, b) ⟨ha'.1.1, hb'.1.2⟩, hc'.2⟩
  have hopen_fst : IsOpenMap (pullbackFst L) :=
    isOpenMap_of_compact_surjective_hom (pullbackFst L)
      (continuous_pullbackFst L) (surjective_pullbackFst L)
  have himg_nhds : (pullbackFst L) '' W_P ∈ 𝓝 (1 : UnivCover L) :=
    (hopen_fst W_P hW_open).mem_nhds ⟨1, h1_W, map_one _⟩
  obtain ⟨r₀, hr₀_pos, hr₀_le, hsheet_sub⟩ := (nhds_univCover_iff L).mp himg_nhds
  set r : ℝ := r₀ / 4
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have h4r_eq : 4 * r = r₀ := by dsimp only [r]; ring
  have h4r_le : 4 * r ≤ sheetRad1 L := h4r_eq ▸ hr₀_le
  have hex_w : ∀ y : sheetU L 1 (4 * r), ∃ w ∈ W_P, pullbackFst L w = y.1 := by
    intro y
    have hy0 : y.1 ∈ sheetU L 1 r₀ := h4r_eq ▸ y.2
    exact hsheet_sub hy0
  choose s_loc hs_mem hs_fst using hex_w
  have hs_uniq : ∀ (y : sheetU L 1 (4 * r)) (w : pullbackSubgroup L),
      w ∈ W_P → pullbackFst L w = y.1 → w = s_loc y := by
    intro y w hw hfw
    have h3 : w⁻¹ * s_loc y * 1 ∈ W₀ := hW_mul3 w⁻¹ (hW_inv w hw) (s_loc y) (hs_mem y) 1 h1_W
    rw [mul_one] at h3
    have hk : w⁻¹ * s_loc y ∈ (pullbackFst L).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hfw, hs_fst y, inv_mul_cancel]
    exact inv_mul_eq_one.mp (hW₀_ker _ h3 hk)
  have hs_one : ∀ h1, s_loc ⟨1, h1⟩ = 1 := fun h1 ↦
    (hs_uniq ⟨1, h1⟩ 1 h1_W (map_one _)).symm
  have hs_cont : Continuous s_loc := ⟨fun O hO ↦ by
    have hpre_eq : s_loc ⁻¹' O =
        Subtype.val ⁻¹' ((pullbackFst L) '' (W_P ∩ O)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hyO
        exact ⟨s_loc y, ⟨hs_mem y, hyO⟩, hs_fst y⟩
      · rintro ⟨w, ⟨hwW, hwO⟩, hfw⟩
        rw [← hs_uniq y w hwW hfw]
        exact hwO
    rw [hpre_eq]
    exact (hopen_fst (W_P ∩ O) (hW_open.inter hO)).preimage continuous_subtype_val⟩
  refine ⟨W_P, r, hr_pos, s_loc, hW_open, h1_W, h4r_le, hs_mem, hs_fst,
    hs_uniq, hs_one, hs_cont, ?_⟩
  intro x y hx hy hxy
  set sx := s_loc ⟨x, sheetU_mono L (by linarith) hx⟩
  set sy := s_loc ⟨y, sheetU_mono L (by linarith) hy⟩
  set sxy := s_loc ⟨x * y, hxy⟩
  have hw0 : sx * sy * sxy⁻¹ ∈ W₀ :=
    hW_mul3 sx (hs_mem _) sy (hs_mem _) sxy⁻¹ (hW_inv _ (hs_mem _))
  have hker : sx * sy * sxy⁻¹ ∈ (pullbackFst L).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs_fst, hs_fst, hs_fst, mul_inv_cancel]
  exact (mul_inv_eq_one.mp (hW₀_ker _ hw0 hker)).symm

/-- Path-component subgroup `{w : pullbackSubgroup L | Joined 1 w}` projects bijectively onto
`UnivCover L` under `pullbackFst L` and is clopen (hence compact and open). -/
private def pullbackIdComp : Subgroup (pullbackSubgroup L) where
  carrier := {w | Joined 1 w}
  one_mem' := Joined.refl 1
  mul_mem' := fun {_ _} ⟨pa⟩ ⟨pb⟩ ↦ ⟨(pathMul pa pb).cast (one_mul 1).symm rfl⟩
  inv_mem' := fun {_} ⟨pa⟩ ↦ ⟨(pathInv pa).cast inv_one.symm rfl⟩

private lemma pullbackFst_idComp_clopen_and_bijective :
    IsOpen (pullbackIdComp L : Set (pullbackSubgroup L)) ∧
      IsCompact (pullbackIdComp L : Set (pullbackSubgroup L)) ∧
      Function.Bijective (fun p : pullbackIdComp L ↦ pullbackFst L p.1) := by
  obtain ⟨W_P, r, hr_pos, s_loc, hW_open, h1_W, h4r_le, hs_mem, hs_fst,
    hs_uniq, hs_one, hs_cont, hs_mul⟩ := exists_local_section_pullbackFst L
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hr2_le4 : r / 2 ≤ 4 * r := by linarith
  -- Every `y ∈ sheetU L 1 (r / 2)` lifts to `s_loc y ∈ pullbackIdComp L` along radial `logH` ray
  have hsheet_in_comp : ∀ (y : UnivCover L) (hy : y ∈ sheetU L 1 (r / 2)),
      s_loc ⟨y, sheetU_mono L hr2_le4 hy⟩ ∈ pullbackIdComp L := by
    intro y hy
    rcases hy with ⟨u, hu_r2, hu4, rfl⟩
    let X := logH L u hu4
    have hX_norm : frobNorm X.1 < r := by
      have h1 := (logH_spec L u hu4).1
      have h2 : distOneH L u < r / 2 := hu_r2
      linarith
    have hX_sm : ∀ t : I, frobNorm (((t : ℝ) • X).1) ≤ sheetRad1 L / 2 := fun t ↦ by
      rw [Submodule.coe_smul, frobNorm_smul, abs_of_nonneg t.2.1]
      have ht1 := mul_le_of_le_one_left (frobNorm_nonneg X.1) t.2.2
      linarith
    have hmem4 : ∀ t : I, expH L ((t : ℝ) • X) ∈ ballH L (4 * chartRad0 L) := fun t ↦
      ballH_mono L (sheetRad1_le_four_chartRad0 L) (expH_mem_sheetRad1_of_small L (hX_sm t))
    have hray_mem : ∀ t : I,
        1 * localLift L (expH L ((t : ℝ) • X)) (hmem4 t) ∈ sheetU L 1 (4 * r) := by
      intro t
      have ht_sm : frobNorm (((t : ℝ) • X).1) ≤ 2 * r := by
        rw [Submodule.coe_smul, frobNorm_smul, abs_of_nonneg t.2.1]
        have ht1 := mul_le_of_le_one_left (frobNorm_nonneg X.1) t.2.2
        linarith
      have h10 : frobNorm (((t : ℝ) • X).1) ≤ 1 / 10 := by
        have hs1 := sheetRad1_le_chartRad0 L
        have hc0 := chartRad0_le_hundredth L
        linarith
      have hz10 : frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ≤ 1 / 10 := by
        rw [frobNorm_zero]; norm_num
      have hbi := (exp_biLipschitz_tenth h10 hz10).2
      rw [NormedSpace.exp_zero, sub_zero] at hbi
      have hball : expH L ((t : ℝ) • X) ∈ ballH L (4 * r) := by
        change frobNorm ((expH L ((t : ℝ) • X)).1.1 - 1) < 4 * r
        rw [expH_coe_mat]; linarith
      exact ⟨expH L ((t : ℝ) • X), hball, hmem4 t, rfl⟩
    let raySub : I → sheetU L 1 (4 * r) := fun t ↦
      ⟨1 * localLift L (expH L ((t : ℝ) • X)) (hmem4 t), hray_mem t⟩
    have hray_cont : Continuous raySub := by
      refine Continuous.subtype_mk ?_ _
      let expSub : I → ballH L (sheetRad1 L) := fun t ↦
        ⟨expH L ((t : ℝ) • X), expH_mem_sheetRad1_of_small L (hX_sm t)⟩
      have hexp_cont : Continuous expSub :=
        (continuous_expH_of_matrix L (fun t : I ↦ (t : ℝ) • X)
          (continuous_subtype_val.smul continuous_const)).subtype_mk _
      exact continuous_const.mul
        ((continuous_localLift_on_ball L (sheetRad1 L) le_rfl).comp hexp_cont)
    exact ⟨{
      toFun := s_loc ∘ raySub
      continuous_toFun := hs_cont.comp hray_cont
      source' := by
        dsimp only [Function.comp_apply, raySub]
        have h0 : expH L (((0 : I) : ℝ) • X) = 1 := by simp
        have heq1 :
            1 * localLift L (expH L (((0 : I) : ℝ) • X)) (hmem4 0) = (1 : UnivCover L) := by
          rw [one_mul, ← localLift_one L]
          exact localLift_irrel L h0 (hmem4 0) _
        have hsub1 : (⟨1 * localLift L (expH L (((0 : I) : ℝ) • X)) (hmem4 0), hray_mem 0⟩ :
            sheetU L 1 (4 * r)) = ⟨1, self_mem_sheetU L 1 (by linarith)⟩ :=
          Subtype.ext heq1
        rw [hsub1, hs_one]
      target' := by
        dsimp only [Function.comp_apply, raySub]
        have h1 : expH L (((1 : I) : ℝ) • X) = u := by
          rw [Icc.coe_one, one_smul]; exact (logH_spec L u hu4).2.2
        congr 1; apply Subtype.ext
        exact congrArg (1 * ·) (localLift_irrel L h1 (hmem4 1) hu4)
    }⟩
  let W_open₀ : Set (pullbackSubgroup L) :=
    W_P ∩ (pullbackFst L) ⁻¹' sheetU L 1 (r / 2)
  have hW₀_open : IsOpen W_open₀ :=
    hW_open.inter ((isOpen_sheetU L 1 (by linarith)).preimage (continuous_pullbackFst L))
  have h1_W₀ : (1 : pullbackSubgroup L) ∈ W_open₀ :=
    ⟨h1_W, by simpa only [Set.mem_preimage, map_one] using self_mem_sheetU L 1 hr2_pos⟩
  have hW₀_sub : W_open₀ ⊆ (pullbackIdComp L : Set (pullbackSubgroup L)) := by
    intro w ⟨hwW, hw_sh⟩
    have hsw := hs_uniq ⟨pullbackFst L w, sheetU_mono L hr2_le4 hw_sh⟩ w hwW rfl
    rw [hsw]
    exact hsheet_in_comp (pullbackFst L w) hw_sh
  have hP₀_open : IsOpen (pullbackIdComp L : Set (pullbackSubgroup L)) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hnhds : (fun z : pullbackSubgroup L ↦ x⁻¹ * z) ⁻¹' W_open₀ ∈ 𝓝 x :=
      (continuous_const.mul continuous_id).continuousAt (by simpa using hW₀_open.mem_nhds h1_W₀)
    refine Filter.mem_of_superset hnhds fun z hz ↦ ?_
    have hxz : x⁻¹ * z ∈ pullbackIdComp L := hW₀_sub hz
    have hz_eq : z = x * (x⁻¹ * z) := by group
    rw [hz_eq]
    exact (pullbackIdComp L).mul_mem hx hxz
  have hP₀_closed : IsClosed (pullbackIdComp L : Set (pullbackSubgroup L)) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hnhds : (fun z : pullbackSubgroup L ↦ x⁻¹ * z) ⁻¹' W_open₀ ∈ 𝓝 x :=
      (continuous_const.mul continuous_id).continuousAt (by simpa using hW₀_open.mem_nhds h1_W₀)
    refine Filter.mem_of_superset hnhds fun z hz hzP₀ ↦ hx ?_
    have hxz : x⁻¹ * z ∈ pullbackIdComp L := hW₀_sub hz
    have hx_eq : x = z * (x⁻¹ * z)⁻¹ := by group
    rw [hx_eq]
    exact (pullbackIdComp L).mul_mem hzP₀ ((pullbackIdComp L).inv_mem hxz)
  refine ⟨hP₀_open, hP₀_closed.isCompact, ?_, ?_⟩
  · -- Injectivity via `SimplyConnectedSpace (UnivCover L)` + uniform grid telescoping on `I × I`
    intro p₁ p₂ hp_eq
    dsimp only at hp_eq
    suffices hker_triv : ∀ p₀ : pullbackIdComp L, pullbackFst L p₀.1 = 1 → p₀ = 1 by
      have h1 : pullbackFst L (p₁⁻¹ * p₂).1 = 1 := by
        change pullbackFst L (p₁.1⁻¹ * p₂.1) = 1
        rw [map_mul, map_inv, hp_eq, inv_mul_cancel]
      exact inv_mul_eq_one.mp (hker_triv (p₁⁻¹ * p₂) h1)
    intro p₀ hp₀_fst
    obtain ⟨γ_lift⟩ := p₀.2
    let γ : Path (1 : UnivCover L) 1 := (γ_lift.map (continuous_pullbackFst L)).cast
      (map_one (pullbackFst L)).symm hp₀_fst.symm
    have hloop_null : Path.Homotopic γ (Path.refl 1) :=
      (simply_connected_iff_loops_nullhomotopic.mp
        (inferInstance : SimplyConnectedSpace (UnivCover L))).2 1 γ
    obtain ⟨H⟩ := hloop_null
    let Ω_good : Set ((I × I) × (I × I)) :=
      {qp | (H qp.1)⁻¹ * H qp.2 ∈ sheetU L 1 r} ∩
      {qp | (γ_lift qp.1.2)⁻¹ * γ_lift qp.2.2 ∈ W_P}
    have hΩ_open : IsOpen Ω_good :=
      ((isOpen_sheetU L 1 (by linarith)).preimage
        (((H.continuous.comp continuous_fst).inv).mul (H.continuous.comp continuous_snd))).inter
      (hW_open.preimage
        (((γ_lift.continuous.comp (continuous_snd.comp continuous_fst)).inv).mul
          (γ_lift.continuous.comp (continuous_snd.comp continuous_snd))))
    have hdiag_Ω : ∀ q : I × I, (q, q) ∈ Ω_good := fun q ↦
      ⟨by change (H q)⁻¹ * H q ∈ sheetU L 1 r
          rw [inv_mul_cancel]; exact self_mem_sheetU L 1 hr_pos,
       by change (γ_lift q.2)⁻¹ * γ_lift q.2 ∈ W_P
          rw [inv_mul_cancel]; exact h1_W⟩
    let gridDist : (I × I) × (I × I) → ℝ := fun qp ↦
      |(qp.1.1 : ℝ) - (qp.2.1 : ℝ)| + |(qp.1.2 : ℝ) - (qp.2.2 : ℝ)|
    have hgd_cont : Continuous gridDist :=
      (continuous_abs.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).add
      (continuous_abs.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    have hex_η : ∃ η : ℝ, 0 < η ∧
        ∀ q₁ q₂ : I × I, gridDist (q₁, q₂) < η → (q₁, q₂) ∈ Ω_good := by
      by_cases hemp : (Ω_goodᶜ : Set ((I × I) × (I × I))) = ∅
      · refine ⟨1, zero_lt_one, fun q₁ q₂ _ ↦ ?_⟩
        by_contra hnot; have hm : (q₁, q₂) ∈ Ω_goodᶜ := hnot; rw [hemp] at hm; exact hm
      · obtain ⟨qp₀, hqp₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨qpm, hqpm_mem, hqpm_min⟩ :=
          hΩ_open.isClosed_compl.isCompact.exists_isMinOn ⟨qp₀, hqp₀⟩ hgd_cont.continuousOn
        have hpos_gd : 0 < gridDist qpm := by
          have hnn : 0 ≤ gridDist qpm := add_nonneg (abs_nonneg _) (abs_nonneg _)
          rcases eq_or_lt_of_le hnn with h0 | hlt
          · exfalso
            have h1 : (qpm.1.1 : ℝ) = (qpm.2.1 : ℝ) :=
              sub_eq_zero.mp (abs_eq_zero.mp (by
                linarith [abs_nonneg ((qpm.1.1 : ℝ) - qpm.2.1),
                  abs_nonneg ((qpm.1.2 : ℝ) - qpm.2.2)]))
            have h2 : (qpm.1.2 : ℝ) = (qpm.2.2 : ℝ) :=
              sub_eq_zero.mp (abs_eq_zero.mp (by
                linarith [abs_nonneg ((qpm.1.1 : ℝ) - qpm.2.1),
                  abs_nonneg ((qpm.1.2 : ℝ) - qpm.2.2)]))
            have heq_qp : qpm.1 = qpm.2 := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
            have hqpm_eq : qpm = (qpm.1, qpm.1) := Prod.ext rfl heq_qp.symm
            rw [hqpm_eq] at hqpm_mem
            exact hqpm_mem (hdiag_Ω qpm.1)
          · exact hlt
        refine ⟨gridDist qpm, hpos_gd, fun q₁ q₂ hlt ↦ ?_⟩
        by_contra hnot
        exact not_le_of_gt hlt (hqpm_min hnot)
    obtain ⟨η, hη_pos, hη_good⟩ := hex_η
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / η)
    set N : ℕ := M + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
    have h2N_lt : 2 / (N : ℝ) < η := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hη_pos] at hM
      have hMN : (M : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
      nlinarith
    let ptI : ℕ → I := fun k ↦
      ⟨min 1 ((k : ℝ) / (N : ℝ)),
        le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hN_pos.le),
        min_le_left _ _⟩
    have hptI_val : ∀ {k : ℕ}, k ≤ N → (ptI k : ℝ) = (k : ℝ) / (N : ℝ) := fun {k} hk ↦ by
      dsimp only [ptI]
      exact min_eq_right (div_le_one_of_le₀ (by exact_mod_cast hk) hN_pos.le)
    have hptI_zero : ptI 0 = 0 := Subtype.ext (by simp [ptI])
    have hptI_N : ptI N = 1 := Subtype.ext (by rw [hptI_val le_rfl, div_self hN_pos.ne']; rfl)
    have hadj_good : ∀ {j₁ j₂ k₁ k₂ : ℕ}, j₁ ≤ N → j₂ ≤ N → k₁ ≤ N → k₂ ≤ N →
        |(j₁ : ℝ) - (j₂ : ℝ)| ≤ 1 → |(k₁ : ℝ) - (k₂ : ℝ)| ≤ 1 →
        ((ptI j₁, ptI k₁), (ptI j₂, ptI k₂)) ∈ Ω_good := by
      intro j₁ j₂ k₁ k₂ hj₁ hj₂ hk₁ hk₂ hdj hdk
      apply hη_good
      dsimp only [gridDist]
      rw [hptI_val hj₁, hptI_val hj₂, hptI_val hk₁, hptI_val hk₂,
        ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hN_pos]
      have hle : (|(j₁ : ℝ) - j₂| + |(k₁ : ℝ) - k₂|) / (N : ℝ) ≤ 2 / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      rw [← add_div]
      exact lt_of_le_of_lt hle h2N_lt
    have hstep_mem : ∀ {j i : ℕ}, j ≤ N → i < N →
        (H (ptI j, ptI i))⁻¹ * H (ptI j, ptI (i + 1)) ∈ sheetU L 1 (4 * r) := by
      intro j i hj hi
      have hg :=
        (hadj_good hj hj (Nat.le_of_lt hi) hi (by simp) (by push_cast; norm_num)).1
      exact sheetU_mono L (by linarith) hg
    have hvert_mem : ∀ {j k : ℕ}, j < N → k ≤ N →
        (H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI k) ∈ sheetU L 1 (4 * r) := by
      intro j k hj hk
      have hg :=
        (hadj_good (Nat.le_of_lt hj) hj hk hk (by push_cast; norm_num) (by simp)).1
      exact sheetU_mono L (by linarith) hg
    let rowProd : ∀ (j : ℕ), j ≤ N → ∀ (k : ℕ), k ≤ N → pullbackSubgroup L :=
      fun j hj k hk ↦
        finPrefixProd N
          (fun i hi ↦ s_loc ⟨(H (ptI j, ptI i))⁻¹ * H (ptI j, ptI (i + 1)), hstep_mem hj hi⟩)
          k hk
    have rowProd_zero : ∀ (j : ℕ) (hj : j ≤ N) (h0 : 0 ≤ N), rowProd j hj 0 h0 = 1 :=
      fun _ _ _ ↦ rfl
    have rowProd_succ : ∀ (j : ℕ) (hj : j ≤ N) (k : ℕ) (hk : k + 1 ≤ N),
        rowProd j hj (k + 1) hk =
          rowProd j hj k (Nat.le_of_succ_le hk) *
            s_loc ⟨(H (ptI j, ptI k))⁻¹ * H (ptI j, ptI (k + 1)), hstep_mem hj hk⟩ :=
      fun _ _ _ _ ↦ rfl
    have hrow0 : ∀ (k : ℕ) (hk : k ≤ N), rowProd 0 (Nat.zero_le N) k hk = γ_lift (ptI k) := by
      intro k
      induction k with
      | zero => intro hk; rw [rowProd_zero 0 (Nat.zero_le N) hk, hptI_zero, γ_lift.source]
      | succ k ih =>
          intro hk
          rw [rowProd_succ 0 (Nat.zero_le N) k hk, ih (Nat.le_of_succ_le hk)]
          have hgW : (γ_lift (ptI k))⁻¹ * γ_lift (ptI (k + 1)) ∈ W_P :=
            (hadj_good (Nat.zero_le N) (Nat.zero_le N) (Nat.le_of_succ_le hk) hk
              (by simp) (by push_cast; norm_num)).2
          have hH0 : ∀ t : I, H (0, t) = pullbackFst L (γ_lift t) := fun t ↦ H.apply_zero t
          have hfst_eq : pullbackFst L ((γ_lift (ptI k))⁻¹ * γ_lift (ptI (k + 1))) =
              (H (ptI 0, ptI k))⁻¹ * H (ptI 0, ptI (k + 1)) := by
            rw [hptI_zero, hH0, hH0, map_mul, map_inv]
          have hsec_eq := hs_uniq ⟨_, hstep_mem (Nat.zero_le N) hk⟩
            ((γ_lift (ptI k))⁻¹ * γ_lift (ptI (k + 1))) hgW hfst_eq
          rw [← hsec_eq, mul_inv_cancel_left]
    have hrow_step : ∀ (j : ℕ) (hj : j < N) (k : ℕ) (hk : k ≤ N),
        rowProd j (Nat.le_of_lt hj) k hk *
          s_loc ⟨(H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI k), hvert_mem hj hk⟩ =
        rowProd (j + 1) hj k hk := by
      intro j hj k
      induction k with
      | zero =>
          intro hk
          rw [rowProd_zero j (Nat.le_of_lt hj) hk, rowProd_zero (j + 1) hj hk]
          have hsrc : (H (ptI j, ptI 0))⁻¹ * H (ptI (j + 1), ptI 0) = 1 := by
            rw [hptI_zero, H.source, H.source, inv_one, mul_one]
          have hsub1 : (⟨(H (ptI j, ptI 0))⁻¹ * H (ptI (j + 1), ptI 0), hvert_mem hj hk⟩ :
              sheetU L 1 (4 * r)) = ⟨1, self_mem_sheetU L 1 (by linarith)⟩ :=
            Subtype.ext hsrc
          rw [one_mul, hsub1, hs_one]
      | succ k ih =>
          intro hk
          rw [rowProd_succ j (Nat.le_of_lt hj) k hk, rowProd_succ (j + 1) hj k hk]
          have hk' : k ≤ N := Nat.le_of_succ_le hk
          have hs_top : (H (ptI j, ptI k))⁻¹ * H (ptI j, ptI (k + 1)) ∈ sheetU L 1 (2 * r) :=
            sheetU_mono L (by linarith)
              (hadj_good (Nat.le_of_lt hj) (Nat.le_of_lt hj) hk' hk
                (by simp) (by push_cast; norm_num)).1
          have hv_right :
              (H (ptI j, ptI (k + 1)))⁻¹ * H (ptI (j + 1), ptI (k + 1)) ∈ sheetU L 1 (2 * r) :=
            sheetU_mono L (by linarith)
              (hadj_good (Nat.le_of_lt hj) hj hk hk (by push_cast; norm_num) (by simp)).1
          have hv_left : (H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI k) ∈ sheetU L 1 (2 * r) :=
            sheetU_mono L (by linarith)
              (hadj_good (Nat.le_of_lt hj) hj hk' hk' (by push_cast; norm_num) (by simp)).1
          have hs_bot :
              (H (ptI (j + 1), ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)) ∈ sheetU L 1 (2 * r) :=
            sheetU_mono L (by linarith)
              (hadj_good hj hj hk' hk (by simp) (by push_cast; norm_num)).1
          have hdiag_mem :
              (H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)) ∈ sheetU L 1 (4 * r) := by
            have hm := mul_mem_sheetU_one L (by linarith) hs_top hv_right
            have hid : ((H (ptI j, ptI k))⁻¹ * H (ptI j, ptI (k + 1))) *
                ((H (ptI j, ptI (k + 1)))⁻¹ * H (ptI (j + 1), ptI (k + 1))) =
                (H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)) := by group
            rw [hid] at hm
            exact sheetU_mono L (by linarith) hm
          have hsq1 : s_loc ⟨_, hstep_mem (Nat.le_of_lt hj) hk⟩ * s_loc ⟨_, hvert_mem hj hk⟩ =
              s_loc ⟨(H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)), hdiag_mem⟩ := by
            have hid : ((H (ptI j, ptI k))⁻¹ * H (ptI j, ptI (k + 1))) *
                ((H (ptI j, ptI (k + 1)))⁻¹ * H (ptI (j + 1), ptI (k + 1))) =
                (H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)) := by group
            have hm1 := hs_mul hs_top hv_right (hid.symm ▸ hdiag_mem)
            have hsub_eq : (⟨((H (ptI j, ptI k))⁻¹ * H (ptI j, ptI (k + 1))) *
                ((H (ptI j, ptI (k + 1)))⁻¹ * H (ptI (j + 1), ptI (k + 1))),
                hid.symm ▸ hdiag_mem⟩ : sheetU L 1 (4 * r)) = ⟨_, hdiag_mem⟩ :=
              Subtype.ext hid
            rw [hsub_eq] at hm1
            exact hm1.symm
          have hsq2 : s_loc ⟨_, hvert_mem hj hk'⟩ * s_loc ⟨_, hstep_mem hj hk⟩ =
              s_loc ⟨(H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)), hdiag_mem⟩ := by
            have hid : ((H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI k)) *
                ((H (ptI (j + 1), ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1))) =
                (H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1)) := by group
            have hm2 := hs_mul hv_left hs_bot (hid.symm ▸ hdiag_mem)
            have hsub_eq : (⟨((H (ptI j, ptI k))⁻¹ * H (ptI (j + 1), ptI k)) *
                ((H (ptI (j + 1), ptI k))⁻¹ * H (ptI (j + 1), ptI (k + 1))),
                hid.symm ▸ hdiag_mem⟩ : sheetU L 1 (4 * r)) = ⟨_, hdiag_mem⟩ :=
              Subtype.ext hid
            rw [hsub_eq] at hm2
            exact hm2.symm
          calc rowProd j (Nat.le_of_lt hj) k hk' *
                s_loc ⟨_, hstep_mem (Nat.le_of_lt hj) hk⟩ * s_loc ⟨_, hvert_mem hj hk⟩
              = rowProd j (Nat.le_of_lt hj) k hk' *
                  (s_loc ⟨_, hstep_mem (Nat.le_of_lt hj) hk⟩ * s_loc ⟨_, hvert_mem hj hk⟩) :=
                mul_assoc _ _ _
            _ = rowProd j (Nat.le_of_lt hj) k hk' *
                  (s_loc ⟨_, hvert_mem hj hk'⟩ * s_loc ⟨_, hstep_mem hj hk⟩) := by
                rw [hsq1, ← hsq2]
            _ = (rowProd j (Nat.le_of_lt hj) k hk' * s_loc ⟨_, hvert_mem hj hk'⟩) *
                  s_loc ⟨_, hstep_mem hj hk⟩ := (mul_assoc _ _ _).symm
            _ = rowProd (j + 1) hj k hk' * s_loc ⟨_, hstep_mem hj hk⟩ := by rw [ih hk']
    have hrow_all : ∀ (j : ℕ) (hj : j ≤ N),
        rowProd 0 (Nat.zero_le N) N le_rfl = rowProd j hj N le_rfl := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
          intro hj
          rw [ih (Nat.le_of_succ_le hj), ← hrow_step j hj N le_rfl]
          have htgt : (H (ptI j, ptI N))⁻¹ * H (ptI (j + 1), ptI N) = 1 := by
            rw [hptI_N, H.target, H.target, inv_one, mul_one]
          have hsub1 : (⟨(H (ptI j, ptI N))⁻¹ * H (ptI (j + 1), ptI N), hvert_mem hj le_rfl⟩ :
              sheetU L 1 (4 * r)) = ⟨1, self_mem_sheetU L 1 (by linarith)⟩ :=
            Subtype.ext htgt
          rw [hsub1, hs_one, mul_one]
    have hrowN : ∀ (k : ℕ) (hk : k ≤ N), rowProd N le_rfl k hk = 1 := by
      intro k
      induction k with
      | zero => intro hk; exact rowProd_zero N le_rfl hk
      | succ k ih =>
          intro hk
          rw [rowProd_succ N le_rfl k hk, ih (Nat.le_of_succ_le hk), one_mul]
          have htop1 : (H (ptI N, ptI k))⁻¹ * H (ptI N, ptI (k + 1)) = 1 := by
            rw [hptI_N]
            have h1k : H (1, ptI k) = 1 := H.apply_one (ptI k)
            have h1k1 : H (1, ptI (k + 1)) = 1 := H.apply_one (ptI (k + 1))
            rw [h1k, h1k1, inv_one, mul_one]
          have hsub1 : (⟨(H (ptI N, ptI k))⁻¹ * H (ptI N, ptI (k + 1)), hstep_mem le_rfl hk⟩ :
              sheetU L 1 (4 * r)) = ⟨1, self_mem_sheetU L 1 (by linarith)⟩ :=
            Subtype.ext htop1
          rw [hsub1, hs_one]
    apply Subtype.ext
    calc p₀.1 = γ_lift (ptI N) := by rw [hptI_N, γ_lift.target]
      _ = rowProd 0 (Nat.zero_le N) N le_rfl := (hrow0 N le_rfl).symm
      _ = rowProd N le_rfl N le_rfl := hrow_all N le_rfl
      _ = 1 := hrowN N le_rfl
  · -- Surjectivity: image subgroup contains `sheetU L 1 (r / 2) ∈ 𝓝 1`
    let f_hom : pullbackIdComp L →* UnivCover L := (pullbackFst L).comp (pullbackIdComp L).subtype
    have hsub_sh : sheetU L 1 (r / 2) ⊆ (f_hom.range : Set (UnivCover L)) := by
      intro y hy
      exact ⟨⟨s_loc ⟨y, sheetU_mono L hr2_le4 hy⟩, hsheet_in_comp y hy⟩,
        hs_fst ⟨y, sheetU_mono L hr2_le4 hy⟩⟩
    have hcl : Subgroup.closure (sheetU L 1 (r / 2)) = ⊤ :=
      subgroup_closure_eq_top_of_mem_nhds_one (sheetU_mem_nhds L 1 hr2_pos (by linarith))
    have htop : f_hom.range = ⊤ :=
      eq_top_iff.mpr (hcl ▸ (Subgroup.closure_le f_hom.range).mpr hsub_sh)
    intro y
    have hy : y ∈ f_hom.range := htop ▸ Subgroup.mem_top y
    exact hy

/-- Canonical continuous surjective central covering homomorphism
`univProjOntoGroup L : UnivCover L →* G` lifting `univProj L` across `carrierOnto L`. -/
def univProjOntoGroup : UnivCover L →* G :=
  let e : pullbackIdComp L ≃* UnivCover L :=
    MulEquiv.ofBijective ((pullbackFst L).comp (pullbackIdComp L).subtype)
      (pullbackFst_idComp_clopen_and_bijective L).2.2
  (pullbackSnd L).comp ((pullbackIdComp L).subtype.comp e.symm.toMonoidHom)

lemma carrierOnto_comp_univProjOntoGroup :
    (carrierOnto L).comp (univProjOntoGroup L) = univProj L := by
  apply MonoidHom.ext
  intro x
  let e : pullbackIdComp L ≃* UnivCover L :=
    MulEquiv.ofBijective ((pullbackFst L).comp (pullbackIdComp L).subtype)
      (pullbackFst_idComp_clopen_and_bijective L).2.2
  let p : pullbackIdComp L := e.symm x
  have hp_fst : pullbackFst L p.1 = x := e.apply_symm_apply x
  have hp_rel : univProj L p.1.1.1 = carrierOnto L p.1.1.2 := p.1.2
  change carrierOnto L p.1.1.2 = univProj L x
  rw [← hp_rel, ← hp_fst]; rfl

lemma continuous_univProjOntoGroup : Continuous (univProjOntoGroup L) := by
  have _ : CompactSpace (pullbackIdComp L) :=
    isCompact_iff_compactSpace.mp (pullbackFst_idComp_clopen_and_bijective L).2.1
  let e : pullbackIdComp L ≃* UnivCover L :=
    MulEquiv.ofBijective ((pullbackFst L).comp (pullbackIdComp L).subtype)
      (pullbackFst_idComp_clopen_and_bijective L).2.2
  have he_cont : Continuous e := (continuous_pullbackFst L).comp continuous_subtype_val
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : e.symm ⁻¹' C = e '' C := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨p, hp, hpy⟩ ↦ hpy ▸ (e.symm_apply_apply p).symm ▸ hp⟩
    rw [heq]
    exact (hC.isCompact.image he_cont).isClosed
  exact (continuous_pullbackSnd L).comp (continuous_subtype_val.comp he_symm_cont)

lemma surjective_univProjOntoGroup : Function.Surjective (univProjOntoGroup L) := by
  have _ : ConnectedSpace G := L.connected
  have hP₀_open : IsOpen (pullbackIdComp L : Set (pullbackSubgroup L)) :=
    (pullbackFst_idComp_clopen_and_bijective L).1
  have hopen_snd : IsOpenMap (pullbackSnd L) :=
    isOpenMap_of_compact_surjective_hom (pullbackSnd L)
      (continuous_pullbackSnd L) (surjective_pullbackSnd L)
  have hrange_eq : ((univProjOntoGroup L).range : Set G) =
      (pullbackSnd L) '' (pullbackIdComp L : Set (pullbackSubgroup L)) := by
    let e : pullbackIdComp L ≃* UnivCover L :=
      MulEquiv.ofBijective ((pullbackFst L).comp (pullbackIdComp L).subtype)
        (pullbackFst_idComp_clopen_and_bijective L).2.2
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(e.symm x).1, (e.symm x).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e ⟨w, hw⟩, ?_⟩
      change pullbackSnd L (e.symm (e ⟨w, hw⟩)).1 = pullbackSnd L w
      rw [e.symm_apply_apply]
  have hnhds : ((univProjOntoGroup L).range : Set G) ∈ 𝓝 (1 : G) := by
    rw [hrange_eq]
    exact (hopen_snd _ hP₀_open).mem_nhds ⟨1, (pullbackIdComp L).one_mem, map_one _⟩
  have hcl : Subgroup.closure ((univProjOntoGroup L).range : Set G) = ⊤ :=
    subgroup_closure_eq_top_of_mem_nhds_one hnhds
  rw [Subgroup.closure_eq] at hcl
  intro g
  have hg : g ∈ (univProjOntoGroup L).range := hcl ▸ Subgroup.mem_top g
  exact hg

lemma univProjOntoGroup_ker_le_univProj_ker :
    (univProjOntoGroup L).ker ≤ (univProj L).ker := by
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [← carrierOnto_comp_univProjOntoGroup L, MonoidHom.comp_apply, hx, map_one]

theorem univProjOntoGroup_ker_le_center :
    (univProjOntoGroup L).ker ≤ Subgroup.center (UnivCover L) :=
  (univProjOntoGroup_ker_le_univProj_ker L).trans (univProj_ker_le_center L)

theorem finite_univProjOntoGroup_ker :
    ((univProjOntoGroup L).ker : Set (UnivCover L)).Finite :=
  (finite_univProj_ker L).subset (univProjOntoGroup_ker_le_univProj_ker L)

theorem probHaar_map_univProjOntoGroup :
    Measure.map (univProjOntoGroup L) (probHaar (UnivCover L)) = probHaar G :=
  compactGroup_pushforward_surjective_local (univProjOntoGroup L)
    (continuous_univProjOntoGroup L) (surjective_univProjOntoGroup L)

end UnivCoverOntoGroup

/-- **Universal Covering Group Onto `G`
(`exists_simplyConnected_universalCover_onto_group`, `UC4`):**
Every compact connected simple Lie group `(G, L)` admits a compact, Hausdorff, second-countable,
Borel, `[SimplyConnectedSpace]` universal covering Lie group `(G_sc, L_sc)` with
`L_sc.quotientDatum.pi1Order = 1` and a continuous surjective central covering homomorphism
`π : G_sc →* G` with finite central kernel and normalized Haar pushforward
`Measure.map π (probHaar G_sc) = probHaar G`. -/
theorem exists_simplyConnected_universalCover_onto_group
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (π : G_sc →* G),
      L_sc.quotientDatum.pi1Order = 1 ∧
      Continuous π ∧
      Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar G :=
  ⟨UnivCover L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    univCoverIsCompactConnectedSimpleLieGroup L,
    univProjOntoGroup L,
    univCover_quotientDatum_pi1Order L,
    continuous_univProjOntoGroup L,
    surjective_univProjOntoGroup L,
    univProjOntoGroup_ker_le_center L,
    finite_univProjOntoGroup_ker L,
    probHaar_map_univProjOntoGroup L⟩

/-- **Exact Topological Fundamental-Group Cardinality on Simply-Connected Cartan Covers
(`simplyConnected_cover_of_cartanCover`, `UC4`):**
Whenever `p : G_sc →* G` is a continuous surjective central cover from a `[SimplyConnectedSpace]`
compact connected simple Lie group `(G_sc, L_sc)` with
`L_sc.quotientDatum.root = L.quotientDatum.root` and `L_sc.quotientDatum.pi1Order = 1` onto
`(G, L)`, every loop in `G_sc` is null-homotopic,
`(Subgroup.center G).comap p = Subgroup.center G_sc`, `p.ker` is finite of exact sheet count
`Nat.card p.ker = L.quotientDatum.pi1Order`, and `Measure.map p (probHaar G_sc) = probHaar G`. -/
theorem simplyConnected_cover_of_cartanCover
    {G G_sc : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    (L : IsCompactConnectedSimpleLieGroup G)
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    (p : G_sc →* G)
    (hp_cont : Continuous p)
    (hp_surj : Function.Surjective p)
    (hp_cent : p.ker ≤ Subgroup.center G_sc)
    (hroot : L_sc.quotientDatum.root = L.quotientDatum.root)
    (hpi1 : L_sc.quotientDatum.pi1Order = 1) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
      (Subgroup.center G).comap p = Subgroup.center G_sc ∧
      (p.ker : Set G_sc).Finite ∧
      Nat.card (Subgroup.center G_sc) = Nat.card p.ker * Nat.card (Subgroup.center G) ∧
      Nat.card p.ker = L.quotientDatum.pi1Order ∧
      Measure.map p (probHaar G_sc) = probHaar G := by
  have hloops : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    (simply_connected_iff_loops_nullhomotopic.mp
      (inferInstance : SimplyConnectedSpace G_sc)).2 1
  have hker_fin : (p.ker : Set G_sc).Finite := L_sc.hCenter_finite.subset hp_cent
  -- Connectedness of `G_sc` + discreteness of finite `p.ker` forces `comap p (Z(G)) = Z(G_sc)`
  have _ : ConnectedSpace G_sc := L_sc.connected
  have h1_open : IsOpen ({(1 : p.ker)} : Set p.ker) := by
    have hdiff_cl : IsClosed ((p.ker : Set G_sc) \ {1}) := hker_fin.sdiff.isClosed
    rw [isOpen_induced_iff]
    refine ⟨((p.ker : Set G_sc) \ {1})ᶜ, hdiff_cl.isOpen_compl, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
    exact ⟨fun h ↦ by by_contra hne; exact h ⟨hz, hne⟩,
           fun h ⟨_, hne⟩ ↦ hne h⟩
  have hcomap : (Subgroup.center G).comap p = Subgroup.center G_sc := by
    ext g
    simp only [Subgroup.mem_comap, Subgroup.mem_center_iff]
    constructor
    · intro hgG y
      let commK : G_sc → p.ker := fun z ↦ ⟨g⁻¹ * z * g * z⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
        have hz := hgG (p z)
        calc (p g)⁻¹ * p z * p g * (p z)⁻¹
            = (p g)⁻¹ * (p z * p g) * (p z)⁻¹ := by rw [mul_assoc (p g)⁻¹]
          _ = (p g)⁻¹ * (p g * p z) * (p z)⁻¹ := by rw [hz]
          _ = 1 := by group⟩
      have hc_cont : Continuous commK :=
        (((continuous_const.mul continuous_id).mul continuous_const).mul
          continuous_id.inv).subtype_mk _
      have hclop : IsClopen (commK ⁻¹' {(1 : p.ker)}) :=
        ⟨isClosed_singleton.preimage hc_cont, h1_open.preimage hc_cont⟩
      have h1_mem : (1 : G_sc) ∈ commK ⁻¹' {(1 : p.ker)} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, commK]
        apply Subtype.ext; rw [Subgroup.coe_one]; group
      have hall := hclop.eq_univ ⟨1, h1_mem⟩
      have hy_mem : y ∈ commK ⁻¹' {(1 : p.ker)} := hall.symm ▸ Set.mem_univ y
      have hval1 : g⁻¹ * y * g * y⁻¹ = 1 :=
        congrArg Subtype.val (Set.mem_singleton_iff.mp hy_mem)
      calc y * g = g * (g⁻¹ * y * g * y⁻¹) * y := by group
        _ = g * y := by rw [hval1, mul_one]
    · intro hgG_sc h
      obtain ⟨y, rfl⟩ := hp_surj h
      simpa only [map_mul] using congrArg p (hgG_sc y)
  -- Restrict `p` to a surjective homomorphism `pZ : Subgroup.center G_sc →* Subgroup.center G`
  let pZ : Subgroup.center G_sc →* Subgroup.center G :=
    { toFun := fun z ↦ ⟨p z.1, by rw [← Subgroup.mem_comap, hcomap]; exact z.2⟩
      map_one' := Subtype.ext p.map_one
      map_mul' := fun a b ↦ Subtype.ext (p.map_mul a.1 b.1) }
  have hpZ_surj : Function.Surjective pZ := by
    intro z
    obtain ⟨g, hg⟩ := hp_surj z.1
    have hgZ : g ∈ Subgroup.center G_sc := by
      rw [← hcomap, Subgroup.mem_comap, hg]; exact z.2
    exact ⟨⟨g, hgZ⟩, Subtype.ext hg⟩
  let e_ker : p.ker ≃ pZ.ker :=
    { toFun := fun k ↦ ⟨⟨k.1, hp_cent k.2⟩, Subtype.ext k.2⟩
      invFun := fun k ↦ ⟨k.1.1, congrArg Subtype.val k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlag_Z : Nat.card (Subgroup.center G_sc) =
      Nat.card p.ker * Nat.card (Subgroup.center G) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup pZ.ker
    have hq_card : Nat.card (Subgroup.center G_sc ⧸ pZ.ker) = Nat.card (Subgroup.center G) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective pZ hpZ_surj).toEquiv
    have hk_card : Nat.card pZ.ker = Nat.card p.ker := (Nat.card_congr e_ker).symm
    rw [h1, hq_card, hk_card, mul_comm]
  have hcard_eq : Nat.card p.ker = L.quotientDatum.pi1Order := by
    have hZ_sc : Nat.card (Subgroup.center G_sc) =
        L.quotientDatum.root.centerOrderSimplyConnected := by
      rw [L_sc.hCenter_card]
      have hq := L_sc.quotientDatum.hquot
      rw [hpi1, one_mul, hroot] at hq
      exact hq
    have hZ_G : Nat.card (Subgroup.center G) = L.quotientDatum.centerOrder := L.hCenter_card
    have hprod_eq : Nat.card p.ker * L.quotientDatum.centerOrder =
        L.quotientDatum.pi1Order * L.quotientDatum.centerOrder := by
      rw [L.quotientDatum.hquot, ← hZ_G, ← hlag_Z, hZ_sc]
    have hc_pos : 0 < L.quotientDatum.centerOrder :=
      (central_quotient_lagrange_duality L.quotientDatum).2.1
    exact Nat.mul_right_cancel hc_pos hprod_eq
  exact ⟨hloops, hcomap, hker_fin, hlag_Z, hcard_eq,
    compactGroup_pushforward_surjective_local p hp_cont hp_surj⟩

/-!
## Section 10: Direct 4D Wilson Action, Link-Haar, & `ymExpect4D` Cover Pullbacks (`UC5`)
-/

/-- **4D Wilson Action, Link-Haar, & `ymExpect4D` Cover Pullback
(`cover_pullback_wilsonAction4D_and_ymExpect4D_local`, `UC5`):**
For any continuous surjective group homomorphism `π : G_sc →* G` between compact Hausdorff
second-countable Borel groups and any continuous single-plaquette action `s : G → ℝ` on a 4D
periodic lattice torus `Site4D N`:
1. `wilsonAction4D` and `wilsonBoltzmann4D` pull back identically along `fun U e ↦ π (U e)` to
   `s ∘ π` and are strictly invariant under arbitrary link-wise multiplication by `π.ker`-valued
   sheet configurations `Z : Link4D N → G_sc`;
2. `linkHaar4D G_sc N` pushes forward to `linkHaar4D G N` under `fun U e ↦ π (U e)`;
3. `wilsonPartition4D` and `ymExpect4D` of every continuous observable `F : (Link4D N → G) → ℝ`
   agree identically between `(G_sc, s ∘ π)` and `(G, s)`. -/
theorem cover_pullback_wilsonAction4D_and_ymExpect4D_local
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G_sc →* G) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (hs_cont : Continuous s) (β : ℝ) :
    (∀ U : Link4D N → G_sc,
      wilsonAction4D s β (fun e ↦ π (U e)) = wilsonAction4D (s ∘ π) β U ∧
      wilsonBoltzmann4D s β (fun e ↦ π (U e)) = wilsonBoltzmann4D (s ∘ π) β U) ∧
    (∀ (Z U : Link4D N → G_sc), (∀ e : Link4D N, Z e ∈ π.ker) →
      wilsonAction4D (s ∘ π) β (fun e ↦ Z e * U e) = wilsonAction4D (s ∘ π) β U ∧
      wilsonBoltzmann4D (s ∘ π) β (fun e ↦ Z e * U e) = wilsonBoltzmann4D (s ∘ π) β U) ∧
    Measure.map (fun (U : Link4D N → G_sc) (e : Link4D N) ↦ π (U e)) (linkHaar4D G_sc N) =
      linkHaar4D G N ∧
    wilsonPartition4D G_sc (s ∘ π) β N = wilsonPartition4D G s β N ∧
    (∀ (F : (Link4D N → G) → ℝ), Continuous F →
      ymExpect4D G_sc (s ∘ π) β N (fun U ↦ F (fun e ↦ π (U e))) =
        ymExpect4D G s β N F) := by
  have hplaq : ∀ (U : Link4D N → G_sc) (p : Plaquette4D N),
      plaquetteHolonomy4D (fun e ↦ π (U e)) p = π (plaquetteHolonomy4D U p) := by
    intro U p
    unfold plaquetteHolonomy4D
    simp only [map_mul, map_inv]
  have hact_pull : ∀ U : Link4D N → G_sc,
      wilsonAction4D s β (fun e ↦ π (U e)) = wilsonAction4D (s ∘ π) β U := by
    intro U
    unfold wilsonAction4D
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hplaq]; rfl
  have hboltz_pull : ∀ U : Link4D N → G_sc,
      wilsonBoltzmann4D s β (fun e ↦ π (U e)) = wilsonBoltzmann4D (s ∘ π) β U := by
    intro U
    unfold wilsonBoltzmann4D
    rw [hact_pull]
  have hsheet_inv : ∀ (Z U : Link4D N → G_sc), (∀ e : Link4D N, Z e ∈ π.ker) →
      wilsonAction4D (s ∘ π) β (fun e ↦ Z e * U e) = wilsonAction4D (s ∘ π) β U ∧
      wilsonBoltzmann4D (s ∘ π) β (fun e ↦ Z e * U e) = wilsonBoltzmann4D (s ∘ π) β U := by
    intro Z U hZ
    have hproj_eq : (fun e : Link4D N ↦ π (Z e * U e)) = (fun e ↦ π (U e)) := by
      funext e
      have h1 : π (Z e) = 1 := hZ e
      rw [map_mul, h1, one_mul]
    have ha : wilsonAction4D (s ∘ π) β (fun e ↦ Z e * U e) = wilsonAction4D (s ∘ π) β U := by
      rw [← hact_pull, hproj_eq, hact_pull]
    exact ⟨ha, by unfold wilsonBoltzmann4D; rw [ha]⟩
  let P_map : (Link4D N → G_sc) → (Link4D N → G) := fun U e ↦ π (U e)
  have hP_cont : Continuous P_map := continuous_pi fun e ↦ hπ_cont.comp (continuous_apply e)
  have hP_meas : Measurable P_map := hP_cont.measurable
  have hhaar1 : Measure.map π (probHaar G_sc) = probHaar G :=
    compactGroup_pushforward_surjective_local π hπ_cont hπ_surj
  have hlink_map : Measure.map P_map (linkHaar4D G_sc N) = linkHaar4D G N := by
    unfold linkHaar4D
    symm
    refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply hP_meas (MeasurableSet.univ_pi hA)]
    have hpre : P_map ⁻¹' (Set.univ.pi A) =
        Set.univ.pi (fun e : Link4D N ↦ π ⁻¹' (A e)) := by
      ext U; simp [P_map]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← Measure.map_apply hπ_cont.measurable (hA e), hhaar1]
  have hpart_eq : wilsonPartition4D G_sc (s ∘ π) β N = wilsonPartition4D G s β N := by
    have hint_m : AEStronglyMeasurable (wilsonBoltzmann4D s β)
        (Measure.map P_map (linkHaar4D G_sc N)) := by
      rw [hlink_map]
      exact (continuous_wilsonBoltzmann4D G hs_cont β).aestronglyMeasurable
    calc wilsonPartition4D G_sc (s ∘ π) β N
        = ∫ U : Link4D N → G_sc, wilsonBoltzmann4D s β (P_map U) ∂(linkHaar4D G_sc N) := by
            unfold wilsonPartition4D
            exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hboltz_pull U).symm)
      _ = ∫ V : Link4D N → G, wilsonBoltzmann4D s β V
            ∂(Measure.map P_map (linkHaar4D G_sc N)) :=
            (MeasureTheory.integral_map hP_meas.aemeasurable hint_m).symm
      _ = wilsonPartition4D G s β N := by rw [hlink_map]; rfl
  refine ⟨fun U ↦ ⟨hact_pull U, hboltz_pull U⟩, hsheet_inv, hlink_map, hpart_eq, ?_⟩
  intro F hF_cont
  unfold ymExpect4D
  rw [hpart_eq]
  congr 1
  have hint_F : AEStronglyMeasurable (fun V : Link4D N → G ↦ wilsonBoltzmann4D s β V * F V)
      (Measure.map P_map (linkHaar4D G_sc N)) := by
    rw [hlink_map]
    exact ((continuous_wilsonBoltzmann4D G hs_cont β).mul hF_cont).aestronglyMeasurable
  calc (∫ U : Link4D N → G_sc, wilsonBoltzmann4D (s ∘ π) β U * F (P_map U) ∂(linkHaar4D G_sc N))
      = ∫ U : Link4D N → G_sc, wilsonBoltzmann4D s β (P_map U) * F (P_map U)
          ∂(linkHaar4D G_sc N) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U ↦
            congrArg (· * F (P_map U)) (hboltz_pull U).symm)
    _ = ∫ V : Link4D N → G, wilsonBoltzmann4D s β V * F V
          ∂(Measure.map P_map (linkHaar4D G_sc N)) :=
          (MeasureTheory.integral_map hP_meas.aemeasurable hint_F).symm
    _ = ∫ V : Link4D N → G, wilsonBoltzmann4D s β V * F V ∂(linkHaar4D G N) := by
          rw [hlink_map]

/-- Direct instantiation of `cover_pullback_wilsonAction4D_and_ymExpect4D_local` onto `UnivCover L`
via `univProjOntoGroup L : UnivCover L →* G` for `L.carrier.wilsonPlaq` (`UC5`). -/
theorem univCover_pullback_wilsonAction4D_and_ymExpect4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β : ℝ) :
    let π := univProjOntoGroup L
    let s := L.carrier.wilsonPlaq
    Measure.map (fun (U : Link4D N → UnivCover L) (e : Link4D N) ↦ π (U e))
        (linkHaar4D (UnivCover L) N) = linkHaar4D G N ∧
      wilsonPartition4D (UnivCover L) (s ∘ π) β N = wilsonPartition4D G s β N ∧
      (∀ (F : (Link4D N → G) → ℝ), Continuous F →
        ymExpect4D (UnivCover L) (s ∘ π) β N (fun U ↦ F (fun e ↦ π (U e))) =
          ymExpect4D G s β N F) := by
  have hs_cont : Continuous L.carrier.wilsonPlaq := by
    unfold CompactNonAbelianGaugeCarrier.wilsonPlaq ContUnitaryRep.char Matrix.trace
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ L.carrier.rep.ρ_cont i i)
  have h := cover_pullback_wilsonAction4D_and_ymExpect4D_local
    (univProjOntoGroup L) (continuous_univProjOntoGroup L) (surjective_univProjOntoGroup L)
    N L.carrier.wilsonPlaq hs_cont β
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end

end Aperanton.PathHomotopyUniversalCover4D

