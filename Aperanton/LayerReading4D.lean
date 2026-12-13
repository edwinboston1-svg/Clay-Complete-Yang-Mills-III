/-
  Aperanton/LayerReading4D.lean -- THE READING ALONG THE LAYERS: THE CONNECTED REFLECTED PAIR OF A
  LAYER OF THE CUBE FIELD WITH ITSELF IS LOG-CONVEX IN THE TIME OF THE LAYER, AND THE PAIR OF THE
  LAYERS `0` AND `1` BOUNDS IT FROM BELOW AT EVERY LAYER.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 85.1 (staked before this module, commit 2cef8d30fd).  It is H3, H4 and the algebra of
  H6 of the chain of section 77 for the record's 5.1 (ii).  Seat iii-6f, 2026-11-19.

  On a torus with `N 0 = 2 n`, for the cube field, a weight `H ≥ 0` that does not read the time,
  `Γ = layerCov s β H (plaqCubeCellField s)`, `g l = Γ l l`, `S = Σ_σ layerWeight H 0 σ`:

   LR1  `layerCov_diag_nonneg`: `0 ≤ g l` for `l < n`.
   LR2  `layerCov_diag_logconvex`: `g (l + 1) ^ 2 ≤ g l * g (l + 1 + 1)` for `l + 1 + 1 < n`.
   LR3  `layerCov_diag_pow_reading`: `g 1 ^ i * g 0 ≤ g i * g 0 ^ i` for `i < n`.
   LR4  `layerCov_zero_one_sq_le`: `Γ 0 1 ^ 2 ≤ g 0 * g 1` for `1 < n`.
   LR5  `layerField_abs_le`, `layerCov_diag_le`: for `|s| ≤ s 1`, `0 < s 1`: `g t ≤ S_t ^ 2`.
   LR6  `layerCov_reading`: `Γ 0 1 ^ (2 i) ≤ g i * S ^ (2 (2 i - 1))` for `1 ≤ i < n`.
   LR7  `bumpCell_center_pos`: for the cube bump, the factor of the time and the weight of the
        axes of space are positive at the cell of the centre.

  The kernel's reading in the symbol frame (`ReflectedDecayReading4D.heightVar_logconvex`) asks the
  window `r a ≤ t₀`, which excludes the layer at the plane; this one starts at the layer `0`.  Its
  two lemmas on sequences are reused as they are (`DecayReading4D.pow_reading_le`).

  WHAT IS NOT PROVED.  A lower bound of `Γ 0 1` (that is H5: the static response, the tube and
  the reflection through a layer).  `0 ≤ Γ i j` at two times of opposite parity.  So no lower
  bound of `latVar` is here.  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional
  continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CubeBumpLayerForm4D
import Aperanton.ReflectedDecayReading4D
import Aperanton.OneStepCellPositive4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.LayerReading4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.SiteReflectionSchwarz4D Aperanton.CubeBumpLayerForm4D

noncomputable section

/-- **LR7. THE FACTORS OF THE CUBE BUMP AT THE CELL OF ITS CENTRE ARE POSITIVE.** -/
theorem bumpCell_center_pos (N : Fin 4 → ℕ) {a : ℝ} (ha : 0 < a) (r : ℝ) (hr : 0 < r)
    (c : Spacetime4) :
    0 < bumpCell (N 0) a r hr (c 0) (cellSite N a c 0) ∧
      0 < bumpProfile N a r hr c (cellSite N a c) := by
  have hpos := Aperanton.OneStep4D.cellCoeffR_pos (N := N) ha (cubeBump4D r hr c)
    (fun v ↦ cubeBump4D_re_nonneg r hr c v) c (cubeBump4D_re_center_pos r hr c)
  rw [cellCoeffR_cubeBump4D] at hpos
  have h1 := bumpCell_nonneg (N 0) a r hr (c 0) (cellSite N a c 0)
  have h2 := bumpProfile_nonneg N a r hr c (cellSite N a c)
  constructor
  · rcases h1.eq_or_lt with h | h
    · rw [← h, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact h
  · rcases h2.eq_or_lt with h | h
    · rw [← h, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact h

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. The site reflection at layers indexed by the natural numbers -/

/-- **LR1.** The connected reflected pair of a layer of time `l < n` with itself is not
negative. -/
theorem layerCov_diag_nonneg {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ) {l : ℕ} (hl : l < n) :
    0 ≤ layerCov s β H (plaqCubeCellField s) ((l : ℕ) : ZMod (N 0)) ((l : ℕ) : ZMod (N 0)) := by
  have h := layerCov_self_nonneg hN0 hn hs hs_conj hs_inv β H (k := (l : ℤ))
    (by exact_mod_cast Nat.zero_le l) (by exact_mod_cast hl)
  rw [Int.cast_natCast] at h
  exact h

/-- The Cauchy–Schwarz inequality of the site reflection for two layers of times `k, l < n`. -/
theorem layerCov_nat_sq_le {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ) {k l : ℕ} (hk : k < n)
    (hl : l < n) :
    layerCov s β H (plaqCubeCellField s) ((k : ℕ) : ZMod (N 0)) ((l : ℕ) : ZMod (N 0)) ^ 2 ≤
      layerCov s β H (plaqCubeCellField s) ((k : ℕ) : ZMod (N 0)) ((k : ℕ) : ZMod (N 0)) *
        layerCov s β H (plaqCubeCellField s) ((l : ℕ) : ZMod (N 0))
          ((l : ℕ) : ZMod (N 0)) := by
  have h := layerCov_sq_le hN0 hn hs hs_conj hs_inv β H (k := (k : ℤ)) (l := (l : ℤ))
    (by exact_mod_cast Nat.zero_le k) (by exact_mod_cast hk)
    (by exact_mod_cast Nat.zero_le l) (by exact_mod_cast hl)
  have ek : (((k : ℕ) : ℤ) : ZMod (N 0)) = ((k : ℕ) : ZMod (N 0)) := Int.cast_natCast k
  have el : (((l : ℕ) : ℤ) : ZMod (N 0)) = ((l : ℕ) : ZMod (N 0)) := Int.cast_natCast l
  rw [ek, el] at h
  exact h

/-- **LR2. THE DIAGONAL IS LOG-CONVEX IN THE TIME OF THE LAYER.** -/
theorem layerCov_diag_logconvex {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    {l : ℕ} (hl : l + 1 + 1 < n) :
    layerCov s β H (plaqCubeCellField s) ((l + 1 : ℕ) : ZMod (N 0))
        ((l + 1 : ℕ) : ZMod (N 0)) ^ 2 ≤
      layerCov s β H (plaqCubeCellField s) ((l : ℕ) : ZMod (N 0)) ((l : ℕ) : ZMod (N 0)) *
        layerCov s β H (plaqCubeCellField s) ((l + 1 + 1 : ℕ) : ZMod (N 0))
          ((l + 1 + 1 : ℕ) : ZMod (N 0)) := by
  have hcont : ∀ x : Site4D N, Continuous (plaqCubeCellField s x : (Link4D N → G) → ℝ) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov : ∀ (x v : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (x + v) (shiftConfig v U) = plaqCubeCellField s x U :=
    fun x v U ↦ plaqCubeCellField_shift s x v U
  have hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (cellRefl0 x) U = plaqCubeCellField s x (reflLinkConfig0 U) :=
    fun x U ↦ plaqCubeCellField_cellRefl0 s hs_conj hs_inv x U
  have hshift := layerCov_shift hs β hH hcont hcov hcell ((l : ℕ) : ZMod (N 0))
    ((l + 1 : ℕ) : ZMod (N 0))
  have e1 : ((l : ℕ) : ZMod (N 0)) + 1 = ((l + 1 : ℕ) : ZMod (N 0)) :=
    (Nat.cast_add_one l).symm
  have e2 : ((l + 1 : ℕ) : ZMod (N 0)) + 1 = ((l + 1 + 1 : ℕ) : ZMod (N 0)) :=
    (Nat.cast_add_one (l + 1)).symm
  rw [e1, e2] at hshift
  rw [hshift]
  exact layerCov_nat_sq_le hN0 hn hs hs_conj hs_inv β H (by omega) hl

/-- **LR3. TWO READINGS BOUND EVERY READING FROM BELOW**, along the layers. -/
theorem layerCov_diag_pow_reading {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    {i : ℕ} (hi : i < n) :
    layerCov s β H (plaqCubeCellField s) ((1 : ℕ) : ZMod (N 0)) ((1 : ℕ) : ZMod (N 0)) ^ i *
        layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0)) ((0 : ℕ) : ZMod (N 0)) ≤
      layerCov s β H (plaqCubeCellField s) ((i : ℕ) : ZMod (N 0)) ((i : ℕ) : ZMod (N 0)) *
        layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0))
          ((0 : ℕ) : ZMod (N 0)) ^ i :=
  Aperanton.DecayReading4D.pow_reading_le (J := i)
    (fun l : ℕ ↦ layerCov s β H (plaqCubeCellField s) ((l : ℕ) : ZMod (N 0))
      ((l : ℕ) : ZMod (N 0)))
    (fun k hk ↦ layerCov_diag_nonneg hN0 hn hs hs_conj hs_inv β H (lt_of_le_of_lt hk hi))
    (fun k hk ↦ layerCov_diag_logconvex hN0 hn hs hs_conj hs_inv β hH
      (lt_of_le_of_lt hk hi)) i le_rfl

/-- **LR4.** The pair of the layers `0` and `1`, squared, is at most the product of the two
diagonal pairs. -/
theorem layerCov_zero_one_sq_le {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 1 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ) :
    layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0)) ((1 : ℕ) : ZMod (N 0)) ^ 2 ≤
      layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0)) ((0 : ℕ) : ZMod (N 0)) *
        layerCov s β H (plaqCubeCellField s) ((1 : ℕ) : ZMod (N 0))
          ((1 : ℕ) : ZMod (N 0)) :=
  layerCov_nat_sq_le hN0 (by omega) hs hs_conj hs_inv β H (by omega) hn

/-! ## Part 2. The size of a layer field -/

lemma layerWeight_nonneg {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ)
    (t : ZMod (N 0)) (σ : Site4D N) : 0 ≤ layerWeight H t σ := by
  unfold layerWeight
  split_ifs with h
  · exact hH0 σ
  · exact le_refl 0

/-- **LR5 (the size).** A layer of the cube field is at most the total weight of the layer. -/
theorem layerField_abs_le (s : G → ℝ) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ) (t : ZMod (N 0))
    (U : Link4D N → G) :
    |layerField H (plaqCubeCellField s) t U| ≤ ∑ σ : Site4D N, layerWeight H t σ := by
  unfold layerField
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (layerWeight_nonneg hH0 t σ)]
  exact mul_le_of_le_one_right (layerWeight_nonneg hH0 t σ)
    (abs_plaqCubeCellField_le s habs hs1 σ U)

/-- **LR5.** The connected reflected pair of a layer of the cube field with itself is at most the
square of the total weight of the layer. -/
theorem layerCov_diag_le {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1)
    (hs1 : 0 < s 1) (β : ℝ) {H : Site4D N → ℝ} (hH0 : ∀ σ : Site4D N, 0 ≤ H σ)
    (t : ZMod (N 0)) :
    layerCov s β H (plaqCubeCellField s) t t ≤ (∑ σ : Site4D N, layerWeight H t σ) ^ 2 := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G
  have hL : Continuous (fun U : Link4D N → G ↦ layerField H (plaqCubeCellField s) t U) :=
    continuous_layerField H (fun x ↦ continuous_plaqCubeCellField hs x) t
  have hS0 : 0 ≤ ∑ σ : Site4D N, layerWeight H t σ :=
    Finset.sum_nonneg fun σ _ ↦ layerWeight_nonneg hH0 t σ
  have hprod : ∀ U : Link4D N → G,
      layerField H (plaqCubeCellField s) t (reflLinkConfig0 U) *
          layerField H (plaqCubeCellField s) t U ≤
        (∑ σ : Site4D N, layerWeight H t σ) ^ 2 := by
    intro U
    have h1 := layerField_abs_le s habs hs1 hH0 t (reflLinkConfig0 U)
    have h2 := layerField_abs_le s habs hs1 hH0 t U
    calc layerField H (plaqCubeCellField s) t (reflLinkConfig0 U) *
          layerField H (plaqCubeCellField s) t U
        ≤ |layerField H (plaqCubeCellField s) t (reflLinkConfig0 U) *
            layerField H (plaqCubeCellField s) t U| := le_abs_self _
      _ = |layerField H (plaqCubeCellField s) t (reflLinkConfig0 U)| *
            |layerField H (plaqCubeCellField s) t U| := abs_mul _ _
      _ ≤ (∑ σ : Site4D N, layerWeight H t σ) * (∑ σ : Site4D N, layerWeight H t σ) :=
          mul_le_mul h1 h2 (abs_nonneg _) hS0
      _ = (∑ σ : Site4D N, layerWeight H t σ) ^ 2 := (sq _).symm
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
    (F := fun U ↦ layerField H (plaqCubeCellField s) t (reflLinkConfig0 U) *
      layerField H (plaqCubeCellField s) t U)
    (F' := fun _ ↦ (∑ σ : Site4D N, layerWeight H t σ) ^ 2)
    ((hL.comp hθ).mul hL) continuous_const hprod
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N] at hmono
  have hsq : 0 ≤ ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) *
      ymExpect4D G s β N (layerField H (plaqCubeCellField s) t) := mul_self_nonneg _
  unfold layerCov
  linarith

/-! ## Part 3. The reading -/

/-- **LR6. THE READING.**  The pair of the layers `0` and `1` bounds the diagonal pair of every
layer `1 ≤ i < n` from below. -/
theorem layerCov_reading {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1) (β : ℝ)
    {H : Site4D N → ℝ} (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    (hH0 : ∀ σ : Site4D N, 0 ≤ H σ) {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    layerCov s β H (plaqCubeCellField s) ((0 : ℕ) : ZMod (N 0))
        ((1 : ℕ) : ZMod (N 0)) ^ (2 * i) ≤
      layerCov s β H (plaqCubeCellField s) ((i : ℕ) : ZMod (N 0)) ((i : ℕ) : ZMod (N 0)) *
        (∑ σ : Site4D N, layerWeight H ((0 : ℕ) : ZMod (N 0)) σ) ^ (2 * (2 * i - 1)) := by
  have h1n : 1 < n := lt_of_le_of_lt hi1 hin
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = layerCov s β H (plaqCubeCellField s)
      ((0 : ℕ) : ZMod (N 0)) ((1 : ℕ) : ZMod (N 0)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = layerCov s β H (plaqCubeCellField s)
      ((0 : ℕ) : ZMod (N 0)) ((0 : ℕ) : ZMod (N 0)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = layerCov s β H (plaqCubeCellField s)
      ((1 : ℕ) : ZMod (N 0)) ((1 : ℕ) : ZMod (N 0)) := ⟨_, rfl⟩
  obtain ⟨gi, hgi⟩ : ∃ gi : ℝ, gi = layerCov s β H (plaqCubeCellField s)
      ((i : ℕ) : ZMod (N 0)) ((i : ℕ) : ZMod (N 0)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ σ : Site4D N, layerWeight H ((0 : ℕ) : ZMod (N 0)) σ :=
    ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact layerCov_diag_nonneg hN0 hn hs hs_conj hs_inv β H hn
  have hgi0 : 0 ≤ gi := by
    rw [hgi]
    exact layerCov_diag_nonneg hN0 hn hs hs_conj hs_inv β H hin
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun σ _ ↦ layerWeight_nonneg hH0 _ σ
  have hxab : x ^ 2 ≤ a * b := by
    rw [hx, ha, hb]
    exact layerCov_zero_one_sq_le hN0 h1n hs hs_conj hs_inv β H
  have hread : b ^ i * a ≤ gi * a ^ i := by
    rw [hb, ha, hgi]
    exact layerCov_diag_pow_reading hN0 hn hs hs_conj hs_inv β hH hin
  have haS : a ≤ S ^ 2 := by
    rw [ha, hS]
    exact layerCov_diag_le hs habs hs1 β hH0 _
  rw [← hx, ← hgi, ← hS]
  have h2i : 2 * i = (2 * i - 1) + 1 := by omega
  rcases ha0.eq_or_lt with ha_zero | ha_pos
  · -- `a = 0`: then `x = 0`
    have hx0 : x ^ 2 ≤ 0 := by
      rw [← ha_zero, zero_mul] at hxab
      exact hxab
    have hx00 : x = 0 := by
      have := sq_nonneg x
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp (le_antisymm hx0 this)
    rw [hx00, zero_pow (by omega : 2 * i ≠ 0)]
    exact mul_nonneg hgi0 (pow_nonneg hS0 _)
  · -- `0 < a`
    have hstep1 : x ^ (2 * i) ≤ a ^ i * b ^ i := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg x) hxab i
    have hstep2 : x ^ (2 * i) * a ≤ gi * a ^ (2 * i - 1) * a := by
      have e : gi * a ^ (2 * i - 1) * a = a ^ i * (gi * a ^ i) := by
        have hpow : a ^ (2 * i - 1) * a = a ^ i * a ^ i := by
          rw [← pow_succ, ← h2i, two_mul, pow_add]
        calc gi * a ^ (2 * i - 1) * a = gi * (a ^ (2 * i - 1) * a) := by ring
          _ = gi * (a ^ i * a ^ i) := by rw [hpow]
          _ = a ^ i * (gi * a ^ i) := by ring
      rw [e]
      calc x ^ (2 * i) * a ≤ a ^ i * b ^ i * a :=
            mul_le_mul_of_nonneg_right hstep1 ha0
        _ = a ^ i * (b ^ i * a) := by ring
        _ ≤ a ^ i * (gi * a ^ i) :=
            mul_le_mul_of_nonneg_left hread (pow_nonneg ha0 i)
    have hstep3 : x ^ (2 * i) ≤ gi * a ^ (2 * i - 1) :=
      le_of_mul_le_mul_right hstep2 ha_pos
    have hstep4 : a ^ (2 * i - 1) ≤ S ^ (2 * (2 * i - 1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ ha0 haS _
    exact hstep3.trans (mul_le_mul_of_nonneg_left hstep4 hgi0)

end

end Aperanton.LayerReading4D

#print axioms Aperanton.LayerReading4D.bumpCell_center_pos
#print axioms Aperanton.LayerReading4D.layerCov_diag_nonneg
#print axioms Aperanton.LayerReading4D.layerCov_diag_logconvex
#print axioms Aperanton.LayerReading4D.layerCov_diag_pow_reading
#print axioms Aperanton.LayerReading4D.layerCov_zero_one_sq_le
#print axioms Aperanton.LayerReading4D.layerCov_diag_le
#print axioms Aperanton.LayerReading4D.layerCov_reading
