/-
  Aperanton/ClaySpecCellReflection4D.lean -- THE REFLECTION OF THE CELLS AND THE REFLECTION OF
  THE LATTICE: WHICH LATTICE FIELDS GIVE THE FIELD `hSchwinger_rp2` OF THE SPECIFICATION
  `GroundedYangMills4D` FROM THE REFLECTION POSITIVITY OF THE LATTICE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 10
  (staked before this module, commit f33c02eee3).

  The lattice Schwinger distribution reads the field of the site `k` on the cube
  `[k a, (k+1) a)⁴` (`LatticeSchwingerO4.cellIdx` is the floor), so the time reflection of `ℝ⁴`
  moves the cells by `ρ : k₀ ↦ -k₀ - 1`.  The site reflection of the lattice
  (`ContinuumRungBridge4D.reflLinkConfig0`, `θ` below) moves the plaquettes with a time side by
  `ρ` and the plaquettes of space by `k₀ ↦ -k₀` (`WilsonTimeSymmetries4D.reflPlaq0`).

  Part 1.  The cell reflection of the sites and the plaquette identity.
    `cellRefl0`, `cellRefl0_involutive`, `cellRefl0Equiv`.
    `s_plaquetteHolonomy4D_reflPlaq0`: `s (U_{reflPlaq0 p}(θ U)) = s (U_p(U))` for a class
       function with `s(u⁻¹) = s(u)` (the step inside
       `WilsonTimeSymmetries4D.wilsonAction4D_reflLinkConfig0`, stated plaquette by plaquette).

  Part 2.  The corner field, its mirror, and the cell field.
    `plaqUpperField`: the three plaquettes with a time side based at `x` and the three plaquettes
       of space based at `x + e₀`.
    `plaqSiteField_cellRefl0`: `plaqSiteField s (ρ x) U = plaqUpperField s x (θ U)`.
    `plaqUpperField_cellRefl0`: `plaqUpperField s (ρ x) U = plaqSiteField s x (θ U)`.
    `plaqCellField = (plaqSiteField + plaqUpperField) / 2`, and
    `plaqCellField_cellRefl0`: the cell field READS THE CELL,
       `plaqCellField s (ρ x) U = plaqCellField s x (θ U)`.
    `latticeFieldBlock_plaqCell`: the cell field satisfies the five fields of the structure on
       the lattice field, with the radius `1`.
    `plaqSiteField_not_readsCell`: on a torus with every side at least `2`, for a function with
       `s g ≠ s 1` and `s 1 ≠ 0`, the corner field does NOT read the cell.

  Part 3.  The lattice two-point function of a field that reads the cell.
    `latticeSchwinger_two_reflPair_nonneg`: on a torus with `N 0 = 2 n`, for a continuous field
       that reads the cell and reads the links within `r` steps, for a test function supported in
       `t₀ ≤ v₀`, `|v| ≤ R` with `r a ≤ t₀` and `R + r a < n a`:
       `0 ≤ Re (latticeSchwinger s β N a φ 2 (reflPair f))`, at every `β` of either sign.

  Part 4.  The field `hSchwinger_rp2` from the lattice origin.
    `rp2_of_lattice_origin`: for a schedule of even sides with `N_lat m · a_lat m → ∞` and
       `r_loc m · a_lat m → 0`, and fields that are continuous, local and read the cell: a limit
       of the lattice two-point Schwinger distributions at `reflPair f` has a non-negative real
       part.  No hypothesis on the couplings.
    `plaqCell_rp2_of_lattice_origin`: the same for the cell field of the plaquette function of a
       compact simple group, on any schedule of even sides with `a_lat m → 0` and
       `N_lat m · a_lat m → ∞`: every hypothesis but the convergence is discharged.

  What is NOT in this module.  The convergence of the lattice Schwinger distributions; whether the
  floor-convention two-point function of the corner field is reflection positive; a term of the
  structure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecFieldChecks4D
import Aperanton.WilsonTimeSymmetries4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecCellReflection4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D

noncomputable section

/-! ## Part 1. The cell reflection of the sites and the plaquette identity -/

/-- The reflection of the cells along the time axis: the site of the time coordinate `x₀` goes
to the site of the time coordinate `-x₀ - 1`. -/
def cellRefl0 {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N := Function.update x 0 (-x 0 - 1)

lemma cellRefl0_involutive {N : Fin 4 → ℕ} (x : Site4D N) : cellRefl0 (cellRefl0 x) = x := by
  funext ν
  by_cases hν : ν = 0
  · subst hν
    simp only [cellRefl0, Function.update_self]
    ring
  · simp [cellRefl0, hν]

/-- The cell reflection as a permutation of the sites. -/
def cellRefl0Equiv {N : Fin 4 → ℕ} : Site4D N ≃ Site4D N where
  toFun := cellRefl0
  invFun := cellRefl0
  left_inv := cellRefl0_involutive
  right_inv := cellRefl0_involutive

/-- **THE PLAQUETTE IDENTITY OF THE SITE REFLECTION**: a class function with `s(u⁻¹) = s(u)`
takes the same value on the plaquette `reflPlaq0 p` of the reflected configuration and on the
plaquette `p` of the configuration. -/
lemma s_plaquetteHolonomy4D_reflPlaq0 {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (U : Link4D N → G) (p : Plaquette4D N) :
    s (plaquetteHolonomy4D (reflLinkConfig0 U) (reflPlaq0 p)) = s (plaquetteHolonomy4D U p) := by
  rcases p with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    set x : Site4D N := Function.update y 0 (-y 0 - 1)
    have hperm : reflPlaq0 (y, ⟨(0, b), hab⟩) = (x, ⟨(0, b), hab⟩) := by
      simp only [reflPlaq0_apply, ↓reduceIte]; rfl
    rw [hperm]
    have hyx : Function.update x 0 (-x 0 - 1) = y := by
      ext ν
      by_cases hν : ν = 0
      · subst hν; simp only [x, Function.update_self]; ring
      · simp [x, hν]
    have hs1 : reflSite0 (shiftSite4D x 0) = y := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [reflSite0, shiftSite4D, x, Function.update_self]
        ring
      · simp [reflSite0, shiftSite4D, x, hν]
    have hs2 : Function.update (shiftSite4D x b) 0 (-(shiftSite4D x b 0) - 1) = shiftSite4D y b := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [shiftSite4D, Function.update_of_ne hb0.symm, Function.update_self, x]
        ring
      · by_cases hνb : ν = b
        · subst hνb
          simp [shiftSite4D, hb0, x]
        · simp [shiftSite4D, hν, hνb, x]
    have hs3 : reflSite0 x = shiftSite4D y 0 := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [reflSite0, shiftSite4D, x, Function.update_self]
        ring
      · simp [reflSite0, shiftSite4D, x, hν]
    have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (x, ⟨(0, b), hab⟩) =
        (U (y, 0))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(0, b), hab⟩))⁻¹ * (U (y, 0))⁻¹⁻¹ := by
      unfold plaquetteHolonomy4D reflLinkConfig0
      simp only [reflLinkPerm0_apply, hb0, ↓reduceIte, hyx, hs1, hs2, hs3]
      group
    rw [hhol, hs_conj (U (y, 0))⁻¹, hs_inv]
  · have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
    set x : Site4D N := reflSite0 y
    have hperm : reflPlaq0 (y, ⟨(a, b), hab⟩) = (x, ⟨(a, b), hab⟩) := by
      simp only [reflPlaq0_apply, ha, ↓reduceIte]; rfl
    rw [hperm]
    have hsa : reflSite0 (shiftSite4D x a) = shiftSite4D y a := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp [reflSite0, shiftSite4D, Ne.symm ha, x]
      · by_cases hνa : ν = a
        · subst hνa; simp [reflSite0, shiftSite4D, hν, x]
        · simp [reflSite0, shiftSite4D, hν, hνa, x]
    have hsb : reflSite0 (shiftSite4D x b) = shiftSite4D y b := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp [reflSite0, shiftSite4D, hb0.symm, x]
      · by_cases hνb : ν = b
        · subst hνb; simp [reflSite0, shiftSite4D, hν, x]
        · simp [reflSite0, shiftSite4D, hν, hνb, x]
    have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (x, ⟨(a, b), hab⟩) =
        plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩) := by
      unfold plaquetteHolonomy4D reflLinkConfig0
      simp only [reflLinkPerm0_apply, ha, hb0, ↓reduceIte, hsa, hsb, x, reflSite0_involutive]
    rw [hhol]

/-- The plaquettes of the corner at `ρ x` are the reflections of the plaquettes of the upper
corner at `x`. -/
lemma reflPlaq0_cellRefl0 {N : Fin 4 → ℕ} (x : Site4D N)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    reflPlaq0 (cellRefl0 x, pq) = (if pq.1.1 = 0 then x else shiftSite4D x 0, pq) := by
  rw [reflPlaq0_apply]
  by_cases h : pq.1.1 = 0
  · simp only [h, ↓reduceIte]
    congr 1
    exact cellRefl0_involutive x
  · simp only [h, ↓reduceIte]
    congr 1
    funext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, cellRefl0, shiftSite4D, Function.update_self]
      ring
    · simp [reflSite0, cellRefl0, shiftSite4D, hν]

/-- The plaquettes of the upper corner at `ρ x` are the reflections of the plaquettes of the
corner at `x`. -/
lemma reflPlaq0_upper_cellRefl0 {N : Fin 4 → ℕ} (x : Site4D N)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    reflPlaq0 (if pq.1.1 = 0 then cellRefl0 x else shiftSite4D (cellRefl0 x) 0, pq) = (x, pq) := by
  rw [reflPlaq0_apply]
  by_cases h : pq.1.1 = 0
  · simp only [h, ↓reduceIte]
    congr 1
    exact cellRefl0_involutive x
  · simp only [h, ↓reduceIte]
    congr 1
    funext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, cellRefl0, shiftSite4D, Function.update_self]
      ring
    · simp [reflSite0, cellRefl0, shiftSite4D, hν]

/-! ## Part 2. The corner field, its mirror and the cell field -/

section Fields

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The upper corner field at the site `x`: the mean of `s (U_p) / s 1` over the three plaquettes
with a time side based at `x` and the three plaquettes in the planes of space based at
`x + e₀`. -/
def plaqUpperField (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
    s (plaquetteHolonomy4D U (if pq.1.1 = 0 then x else shiftSite4D x 0, pq))) / (6 * s 1)

/-- The cell field at the site `x`: the mean of the corner field and of the upper corner
field. -/
def plaqCellField (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (plaqSiteField s x U + plaqUpperField s x U) / 2

/-- **THE REFLECTION OF THE CORNER FIELD IS THE UPPER CORNER FIELD.** -/
theorem plaqSiteField_cellRefl0 (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqSiteField s (cellRefl0 x) U = plaqUpperField s x (reflLinkConfig0 U) := by
  unfold plaqSiteField plaqUpperField
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [← s_plaquetteHolonomy4D_reflPlaq0 s hs_conj hs_inv U (cellRefl0 x, pq),
    reflPlaq0_cellRefl0]

/-- **THE REFLECTION OF THE UPPER CORNER FIELD IS THE CORNER FIELD.** -/
theorem plaqUpperField_cellRefl0 (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqUpperField s (cellRefl0 x) U = plaqSiteField s x (reflLinkConfig0 U) := by
  unfold plaqSiteField plaqUpperField
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [← s_plaquetteHolonomy4D_reflPlaq0 s hs_conj hs_inv U
    (if pq.1.1 = 0 then cellRefl0 x else shiftSite4D (cellRefl0 x) 0, pq),
    reflPlaq0_upper_cellRefl0]

/-- **THE CELL FIELD READS THE CELL.** -/
theorem plaqCellField_cellRefl0 (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqCellField s (cellRefl0 x) U = plaqCellField s x (reflLinkConfig0 U) := by
  unfold plaqCellField
  rw [plaqSiteField_cellRefl0 s hs_conj hs_inv, plaqUpperField_cellRefl0 s hs_conj hs_inv,
    add_comm]

lemma continuous_plaqUpperField {s : G → ℝ} (hs : Continuous s) {N : Fin 4 → ℕ} (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqUpperField s x U) := by
  unfold plaqUpperField
  exact (continuous_finsetSum _ fun pq _ ↦
    hs.comp (continuous_plaquetteHolonomy4D G _)).div_const _

lemma continuous_plaqCellField {s : G → ℝ} (hs : Continuous s) {N : Fin 4 → ℕ} (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqCellField s x U) := by
  unfold plaqCellField
  exact ((continuous_plaqSiteField hs x).add (continuous_plaqUpperField hs x)).div_const _

lemma plaqUpperField_shift (s : G → ℝ) {N : Fin 4 → ℕ} (x v : Site4D N) (U : Link4D N → G) :
    plaqUpperField s (x + v) (shiftConfig v U) = plaqUpperField s x U := by
  unfold plaqUpperField
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  by_cases h : pq.1.1 = 0
  · simp only [h, ↓reduceIte, plaquetteHolonomy4D_shiftConfig]
  · simp only [h, ↓reduceIte, shiftSite4D_add, plaquetteHolonomy4D_shiftConfig]

lemma plaqCellField_shift (s : G → ℝ) {N : Fin 4 → ℕ} (x v : Site4D N) (U : Link4D N → G) :
    plaqCellField s (x + v) (shiftConfig v U) = plaqCellField s x U := by
  unfold plaqCellField
  rw [plaqSiteField_shift, plaqUpperField_shift]

theorem plaqUpperField_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqUpperField C.wilsonPlaq x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqUpperField C.wilsonPlaq x U := by
  have hfun : (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      gaugeTransform4D g U := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  rw [hfun]
  unfold plaqUpperField
  simp only [plaquetteHolonomy4D_gaugeTransform, C.wilsonPlaq_conj]

theorem plaqCellField_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqCellField C.wilsonPlaq x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqCellField C.wilsonPlaq x U := by
  unfold plaqCellField
  rw [plaqSiteField_gauge_inv, plaqUpperField_gauge_inv]

/-- The site two steps up, one along the axis `0` and one along `μ`, is within one lattice step
in every direction. -/
lemma siteNear4D_shift_shift (N : Fin 4 → ℕ) (x : Site4D N) {μ : Fin 4} (hμ : μ ≠ 0) :
    SiteNear4D N 1 x (shiftSite4D (shiftSite4D x 0) μ) := by
  refine ⟨Pi.single 0 1 + Pi.single μ 1, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · by_cases h0 : ν = 0
    · subst h0
      simp [Pi.single_eq_of_ne (Ne.symm hμ)]
    · by_cases h : ν = μ
      · subst h
        simp [Pi.single_eq_of_ne h0]
      · simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h]
  · by_cases h0 : ν = 0
    · subst h0
      simp [shiftSite4D, Function.update_of_ne (Ne.symm hμ), Pi.single_eq_of_ne (Ne.symm hμ)]
    · by_cases h : ν = μ
      · subst h
        simp [shiftSite4D, Function.update_of_ne h0, Pi.single_eq_of_ne h0]
      · simp [shiftSite4D, Function.update_of_ne h0, Function.update_of_ne h,
          Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h]

/-- The upper corner field reads the links whose base site is within one lattice step. -/
theorem plaqUpperField_local (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqUpperField s x U = plaqUpperField s x V := by
  unfold plaqUpperField
  congr 1
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  congr 1
  by_cases h0 : pq.1.1 = 0
  · simp only [h0, ↓reduceIte, plaquetteHolonomy4D]
    rw [h (x, 0) (siteNear4D_self N 1 x),
      h (shiftSite4D x 0, pq.1.2) (siteNear4D_shift N x 0),
      h (shiftSite4D x pq.1.2, 0) (siteNear4D_shift N x pq.1.2),
      h (x, pq.1.2) (siteNear4D_self N 1 x)]
  · have h1 : pq.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) pq.2)
    simp only [h0, ↓reduceIte, plaquetteHolonomy4D]
    rw [h (shiftSite4D x 0, pq.1.1) (siteNear4D_shift N x 0),
      h (shiftSite4D (shiftSite4D x 0) pq.1.1, pq.1.2) (siteNear4D_shift_shift N x h0),
      h (shiftSite4D (shiftSite4D x 0) pq.1.2, pq.1.1) (siteNear4D_shift_shift N x h1),
      h (shiftSite4D x 0, pq.1.2) (siteNear4D_shift N x 0)]

theorem plaqCellField_local (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqCellField s x U = plaqCellField s x V := by
  unfold plaqCellField
  rw [plaqSiteField_local s x U V h, plaqUpperField_local s x U V h]

/-- **THE CELL FIELD SATISFIES THE FIELDS OF THE STRUCTURE ON THE LATTICE FIELD**, with the
radius `1`, on any tori and any spacings that tend to `0`. -/
theorem latticeFieldBlock_plaqCell
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ) (ha : Tendsto a_lat atTop (𝓝 0)) :
    LatticeFieldBlock (G := G) N_lat a_lat
      (fun m x U ↦ plaqCellField L.carrier.wilsonPlaq x U) (fun _ ↦ 1) := by
  refine ⟨fun m x g U ↦ plaqCellField_gauge_inv L.carrier x g U,
    fun m x v U ↦ plaqCellField_shift _ x v U, ?_,
    fun m x U V h ↦ plaqCellField_local _ x U V h,
    fun m x ↦ continuous_plaqCellField L.carrier.continuous_wilsonPlaq x⟩
  simpa using ha


/-! ### The corner field does not read the cell -/

/-- The sum over the six coordinate planes, written out. -/
lemma sum_planes (f : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) :
    ∑ pq, f pq = f ⟨(0, 1), by decide⟩ + f ⟨(0, 2), by decide⟩ + f ⟨(0, 3), by decide⟩ +
      f ⟨(1, 2), by decide⟩ + f ⟨(1, 3), by decide⟩ + f ⟨(2, 3), by decide⟩ := by
  have huniv : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
        ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [huniv]
  simp [Finset.sum_insert, add_assoc]

lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h2
  have h3 : ((1 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
  have h4 : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h3
  have h5 := Nat.le_of_dvd one_pos h4
  omega

lemma shiftSite4D_ne {N : Fin 4 → ℕ} (hN : ∀ μ, 2 ≤ N μ) (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ ≠ x := by
  intro h
  have h1 := congrFun h μ
  simp only [shiftSite4D, Function.update_self] at h1
  exact zmod_one_ne_zero (hN μ) (by linear_combination h1)

/-- **THE CORNER FIELD DOES NOT READ THE CELL.**  On a torus with every side at least `2`, for a
class function with `s(u⁻¹) = s(u)`, `s g ≠ s 1` at one element and `s 1 ≠ 0`, at every site
there is a configuration with `plaqSiteField s (ρ x) U ≠ plaqSiteField s x (θ U)`: the
reflection of the configuration that is `g` on the one link `(x, 1)` and `1` elsewhere. -/
theorem plaqSiteField_not_readsCell (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {N : Fin 4 → ℕ} (hN : ∀ μ, 2 ≤ N μ)
    (g : G) (hg : s g ≠ s 1) (h1 : s 1 ≠ 0) (x : Site4D N) :
    ∃ U : Link4D N → G,
      plaqSiteField s (cellRefl0 x) U ≠ plaqSiteField s x (reflLinkConfig0 U) := by
  classical
  let V : Link4D N → G := fun e ↦ if e = (x, (1 : Fin 4)) then g else 1
  have hV_far : ∀ (y : Site4D N) (ν : Fin 4), y ≠ x → V (y, ν) = 1 := by
    intro y ν hy
    have hne : ((y, ν) : Link4D N) ≠ (x, 1) := fun h ↦ hy (congrArg Prod.fst h)
    simp only [V, hne, ↓reduceIte]
  have hV_x : ∀ ν : Fin 4, V (x, ν) = if ν = 1 then g else 1 := by
    intro ν
    by_cases hν : ν = 1
    · subst hν
      simp [V]
    · have hne : ((x, ν) : Link4D N) ≠ (x, 1) := fun h ↦ hν (congrArg Prod.snd h)
      simp only [V, hne, hν, ↓reduceIte]
  have hne0 : shiftSite4D x 0 ≠ x := shiftSite4D_ne hN x 0
  have hne2 : ∀ a : Fin 4, a ≠ 0 → shiftSite4D (shiftSite4D x 0) a ≠ x := by
    intro a ha h
    have h0 := congrFun h 0
    simp only [shiftSite4D, Function.update_of_ne (Ne.symm ha), Function.update_self] at h0
    exact zmod_one_ne_zero (hN 0) (by linear_combination h0)
  have hsite : ∀ (a b : Fin 4) (hab : a < b),
      plaquetteHolonomy4D V (x, ⟨(a, b), hab⟩) =
        (if a = 1 then g else 1) * (if b = 1 then g else 1)⁻¹ := by
    intro a b hab
    simp only [plaquetteHolonomy4D]
    rw [hV_x a, hV_far _ b (shiftSite4D_ne hN x a), hV_far _ a (shiftSite4D_ne hN x b), hV_x b]
    simp
  have hup : ∀ (a b : Fin 4) (hab : a < b), a ≠ 0 →
      plaquetteHolonomy4D V (shiftSite4D x 0, ⟨(a, b), hab⟩) = 1 := by
    intro a b hab ha
    have hb : b ≠ 0 := fun hb0 ↦ by
      rw [hb0] at hab
      exact absurd hab (Fin.not_lt_zero a)
    simp only [plaquetteHolonomy4D]
    rw [hV_far _ a hne0, hV_far _ b (hne2 a ha), hV_far _ a (hne2 b hb), hV_far _ b hne0]
    simp
  have hS : plaqSiteField s x V = (s g⁻¹ + s 1 + s 1 + s g + s g + s 1) / (6 * s 1) := by
    unfold plaqSiteField
    rw [sum_planes]
    simp only [hsite]
    simp
  have hUp : plaqUpperField s x V = (s g⁻¹ + s 1 + s 1 + s 1 + s 1 + s 1) / (6 * s 1) := by
    unfold plaqUpperField
    rw [sum_planes]
    have e12 : plaquetteHolonomy4D V (shiftSite4D x 0, ⟨((1 : Fin 4), (2 : Fin 4)), by decide⟩) = 1 :=
      hup 1 2 (by decide) (by decide)
    have e13 : plaquetteHolonomy4D V (shiftSite4D x 0, ⟨((1 : Fin 4), (3 : Fin 4)), by decide⟩) = 1 :=
      hup 1 3 (by decide) (by decide)
    have e23 : plaquetteHolonomy4D V (shiftSite4D x 0, ⟨((2 : Fin 4), (3 : Fin 4)), by decide⟩) = 1 :=
      hup 2 3 (by decide) (by decide)
    simp [hsite, e12, e13, e23]
  refine ⟨reflLinkConfig0 V, ?_⟩
  rw [plaqSiteField_cellRefl0 s hs_conj hs_inv, reflLinkConfig0_involutive, hUp, hS]
  intro h
  apply hg
  have h6 : (6 * s 1) ≠ 0 := mul_ne_zero (by norm_num) h1
  rw [div_left_inj' h6] at h
  linarith

end Fields

/-! ## Part 3. The lattice two-point function of a field that reads the cell -/

section TwoPoint

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The site of the torus whose cell holds the point `v`. -/
def cellSite (N : Fin 4 → ℕ) (a : ℝ) (v : Spacetime4) : Site4D N :=
  idxSite N (fun μ ↦ ⌊v μ / a⌋)

lemma cellSite_apply (N : Fin 4 → ℕ) (a : ℝ) (v : Spacetime4) (μ : Fin 4) :
    cellSite N a v μ = ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) := rfl

/-- The indicator of the cell of the site `σ`. -/
def cellInd (N : Fin 4 → ℕ) (a : ℝ) (σ : Site4D N) (v : Spacetime4) : ℂ :=
  Set.indicator {k : Fin 4 → ℤ | idxSite N k = σ} (fun _ ↦ (1 : ℂ)) (fun μ ↦ ⌊v μ / a⌋)

lemma cellInd_of_eq {N : Fin 4 → ℕ} {a : ℝ} {σ : Site4D N} {v : Spacetime4}
    (h : cellSite N a v = σ) : cellInd N a σ v = 1 :=
  Set.indicator_of_mem (s := {k : Fin 4 → ℤ | idxSite N k = σ}) h _

lemma cellInd_of_ne {N : Fin 4 → ℕ} {a : ℝ} {σ : Site4D N} {v : Spacetime4}
    (h : cellSite N a v ≠ σ) : cellInd N a σ v = 0 :=
  Set.indicator_of_notMem (s := {k : Fin 4 → ℤ | idxSite N k = σ}) h _

lemma norm_cellInd_le (N : Fin 4 → ℕ) (a : ℝ) (σ : Site4D N) (v : Spacetime4) :
    ‖cellInd N a σ v‖ ≤ 1 := by
  by_cases h : cellSite N a v = σ
  · rw [cellInd_of_eq h, norm_one]
  · rw [cellInd_of_ne h, norm_zero]
    exact zero_le_one

lemma conj_cellInd (N : Fin 4 → ℕ) (a : ℝ) (σ : Site4D N) (v : Spacetime4) :
    (starRingEnd ℂ) (cellInd N a σ v) = cellInd N a σ v := by
  by_cases h : cellSite N a v = σ
  · rw [cellInd_of_eq h, map_one]
  · rw [cellInd_of_ne h, map_zero]

lemma measurable_cellInd (N : Fin 4 → ℕ) (a : ℝ) (σ : Site4D N) :
    Measurable (cellInd N a σ) := by
  have h1 : Measurable (fun v : Spacetime4 ↦ (fun μ ↦ ⌊v μ / a⌋ : Fin 4 → ℤ)) :=
    measurable_pi_iff.mpr fun μ ↦ by
      have hμ : Measurable (fun v : Spacetime4 ↦ v μ) := measurable_pi_apply μ
      exact Int.measurable_floor.comp (hμ.div_const a)
  exact (measurable_of_countable
    (Set.indicator {k : Fin 4 → ℤ | idxSite N k = σ} (fun _ ↦ (1 : ℂ)))).comp h1

lemma sum_cellInd_mul (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (v : Spacetime4)
    (g : Site4D N → ℂ) :
    ∑ σ : Site4D N, cellInd N a σ v * g σ = g (cellSite N a v) := by
  rw [Finset.sum_eq_single (cellSite N a v)]
  · rw [cellInd_of_eq rfl, one_mul]
  · intro σ _ hσ
    rw [cellInd_of_ne (Ne.symm hσ), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma integrable_mul_cellInd (N : Fin 4 → ℕ) (a : ℝ) (g : SchwartzMap Spacetime4 ℂ)
    (σ : Site4D N) : Integrable (fun v : Spacetime4 ↦ g v * cellInd N a σ v) := by
  refine (g.integrable (μ := volume)).mono
    (g.continuous.aestronglyMeasurable.mul (measurable_cellInd N a σ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_cellInd_le N a σ v)

lemma integrable_pair {g₀ g₁ : Spacetime4 → ℂ} (h0 : Integrable g₀) (h1 : Integrable g₁) :
    Integrable (fun x : SpacetimeN 2 ↦ g₀ (x 0) * g₁ (x 1)) := by
  have h := Integrable.fintype_prod (ι := Fin 2) (E := Spacetime4) (𝕜 := ℂ)
    (f := fun i : Fin 2 ↦ if i = 0 then g₀ else g₁)
    (μ := fun _ ↦ (volume : Measure Spacetime4))
    (fun i ↦ by split_ifs <;> assumption)
  have h' : Integrable (fun x : SpacetimeN 2 ↦ g₀ (x 0) * g₁ (x 1))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure Spacetime4)) := by
    simpa [Fin.prod_univ_two] using h
  exact h'

/-- The integral of a test function over the cell of the site `σ`. -/
def cellCoeff (N : Fin 4 → ℕ) (a : ℝ) (g : SchwartzMap Spacetime4 ℂ) (σ : Site4D N) : ℂ :=
  ∫ v : Spacetime4, g v * cellInd N a σ v

lemma cellCoeff_ne_zero_exists {N : Fin 4 → ℕ} {a : ℝ} {g : SchwartzMap Spacetime4 ℂ}
    {σ : Site4D N} (h : cellCoeff N a g σ ≠ 0) :
    ∃ v : Spacetime4, g v ≠ 0 ∧ cellSite N a v = σ := by
  by_contra hcon
  apply h
  unfold cellCoeff
  have hz : (fun v : Spacetime4 ↦ g v * cellInd N a σ v) = fun _ ↦ 0 := by
    funext v
    by_cases hg : g v = 0
    · rw [hg, zero_mul]
    · rw [cellInd_of_ne (fun hv ↦ hcon ⟨v, hg, hv⟩), mul_zero]
  rw [hz, integral_zero]

/-- The two-site kernel of a lattice field: the Wilson expectation of the product of the field
at two sites. -/
def pairKernel (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ τ : Site4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ φ σ U * φ τ U)

lemma siteCorr_two (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (x : SpacetimeN 2) :
    siteCorr s β N a φ 2 x = pairKernel s β N φ (cellSite N a (x 0)) (cellSite N a (x 1)) := by
  show ymExpect4D G s β N (fun U ↦ ∏ i : Fin 2, φ (idxSite N (cellIdx a 2 x i)) U) =
    ymExpect4D G s β N (fun U ↦ φ (cellSite N a (x 0)) U * φ (cellSite N a (x 1)) U)
  congr 1
  funext U
  exact Fin.prod_univ_two _

/-- **THE LATTICE TWO-POINT SCHWINGER DISTRIBUTION AT A PRODUCT TEST FUNCTION** is the double sum
over the sites of the two-site kernel against the integrals of the two factors over the
cells. -/
theorem latticeSchwinger_two_pair (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN 2) ℂ) (g₀ g₁ : SchwartzMap Spacetime4 ℂ)
    (hF : ∀ x : SpacetimeN 2, F x = g₀ (x 0) * g₁ (x 1)) :
    latticeSchwinger s β N a φ 2 F =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ((pairKernel s β N φ σ τ : ℝ) : ℂ) * (cellCoeff N a g₀ σ * cellCoeff N a g₁ τ) := by
  rw [latticeSchwinger_apply_siteCorr]
  have hpt : ∀ x : SpacetimeN 2, F x * ((siteCorr s β N a φ 2 x : ℝ) : ℂ) =
      ∑ σ : Site4D N, ∑ τ : Site4D N, ((pairKernel s β N φ σ τ : ℝ) : ℂ) *
        ((g₀ (x 0) * cellInd N a σ (x 0)) * (g₁ (x 1) * cellInd N a τ (x 1))) := by
    intro x
    have e1 : ∑ σ : Site4D N, ∑ τ : Site4D N, ((pairKernel s β N φ σ τ : ℝ) : ℂ) *
        ((g₀ (x 0) * cellInd N a σ (x 0)) * (g₁ (x 1) * cellInd N a τ (x 1))) =
        ∑ σ : Site4D N, cellInd N a σ (x 0) * (∑ τ : Site4D N, cellInd N a τ (x 1) *
          (((pairKernel s β N φ σ τ : ℝ) : ℂ) * (g₀ (x 0) * g₁ (x 1)))) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [e1, sum_cellInd_mul N a (x 0), sum_cellInd_mul N a (x 1), hF, siteCorr_two]
    ring
  have hint : ∀ σ τ : Site4D N, Integrable (fun x : SpacetimeN 2 ↦
      ((pairKernel s β N φ σ τ : ℝ) : ℂ) *
        ((g₀ (x 0) * cellInd N a σ (x 0)) * (g₁ (x 1) * cellInd N a τ (x 1)))) := fun σ τ ↦
    (integrable_pair (integrable_mul_cellInd N a g₀ σ)
      (integrable_mul_cellInd N a g₁ τ)).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun τ _ ↦ hint σ τ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_const_mul,
    integral_pair (fun v ↦ g₀ v * cellInd N a σ v) (fun v ↦ g₁ v * cellInd N a τ v)]
  rfl

/-! ### The reflection of the cells -/

lemma timeRefl_apply (v : Spacetime4) (μ : Fin 4) :
    timeReflEquiv4 v μ = if μ = 0 then -v 0 else v μ := rfl

lemma timeRefl_timeRefl (v : Spacetime4) : timeReflEquiv4 (timeReflEquiv4 v) = v := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp [timeRefl_apply]
  · simp [timeRefl_apply, hμ]

lemma floor_neg_div_of_not_int {t a : ℝ} (ha : 0 < a) (h : ∀ j : ℤ, t ≠ j * a) :
    ⌊-t / a⌋ = -⌊t / a⌋ - 1 := by
  rw [Int.floor_eq_iff]
  have h1 : (⌊t / a⌋ : ℝ) ≤ t / a := Int.floor_le _
  have h2 : t / a < ⌊t / a⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊t / a⌋ : ℝ) ≠ t / a := by
    intro heq
    apply h ⌊t / a⌋
    rw [heq, div_mul_cancel₀ _ ha.ne']
  have h4 : (⌊t / a⌋ : ℝ) < t / a := lt_of_le_of_ne h1 h3
  have h5 : -t / a = -(t / a) := neg_div a t
  rw [h5]
  push_cast
  constructor <;> linarith

/-- Off the hyperplanes of the lattice times, the time reflection of `ℝ⁴` moves the cells by the
cell reflection. -/
lemma cellSite_timeRefl {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a) {v : Spacetime4}
    (h : ∀ j : ℤ, v 0 ≠ j * a) :
    cellSite N a (timeReflEquiv4 v) = cellRefl0 (cellSite N a v) := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    rw [cellSite_apply, timeRefl_apply]
    simp only [↓reduceIte, cellRefl0, Function.update_self, cellSite_apply]
    rw [floor_neg_div_of_not_int ha h]
    push_cast
    ring
  · rw [cellSite_apply, timeRefl_apply]
    simp only [hμ, ↓reduceIte, cellRefl0, ne_eq, not_false_eq_true, Function.update_of_ne,
      cellSite_apply]

lemma cellInd_timeRefl {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a) (σ : Site4D N) {v : Spacetime4}
    (h : ∀ j : ℤ, v 0 ≠ j * a) :
    cellInd N a σ (timeReflEquiv4 v) = cellInd N a (cellRefl0 σ) v := by
  by_cases hσ : cellSite N a v = cellRefl0 σ
  · have h' : cellSite N a (timeReflEquiv4 v) = σ := by
      rw [cellSite_timeRefl ha h, hσ, cellRefl0_involutive]
    rw [cellInd_of_eq h', cellInd_of_eq hσ]
  · have h' : cellSite N a (timeReflEquiv4 v) ≠ σ := by
      intro h2
      apply hσ
      rw [← h2, cellSite_timeRefl ha h, cellRefl0_involutive]
    rw [cellInd_of_ne h', cellInd_of_ne hσ]

lemma ae_not_lattice_time (a : ℝ) : ∀ᵐ v : Spacetime4, ∀ j : ℤ, v 0 ≠ j * a := by
  rw [ae_all_iff]
  intro j
  exact Measure.ae_eval_ne (fun _ : Fin 4 ↦ (volume : Measure ℝ)) 0 ((j : ℝ) * a)

/-- The reflected conjugate of a one-point test function, `v ↦ conj (f (θ v))`: the first factor
of `reflPairOffDiag`. -/
def reflConj4 (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeReflEquiv4 f)

lemma reflConj4_apply (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    reflConj4 f v = (starRingEnd ℂ) (f (timeReflEquiv4 v)) := rfl

/-- **THE CELL INTEGRALS OF THE REFLECTED CONJUGATE** are the conjugates of the cell integrals at
the reflected cells. -/
theorem cellCoeff_reflConj4 {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap Spacetime4 ℂ) (σ : Site4D N) :
    cellCoeff N a (reflConj4 f) σ = (starRingEnd ℂ) (cellCoeff N a f (cellRefl0 σ)) := by
  unfold cellCoeff
  have h1 : ∫ v : Spacetime4, reflConj4 f v * cellInd N a σ v =
      ∫ v : Spacetime4, (starRingEnd ℂ) (f v) * cellInd N a σ (timeReflEquiv4 v) := by
    rw [← integral_timeRefl
      (fun v ↦ (starRingEnd ℂ) (f v) * cellInd N a σ (timeReflEquiv4 v))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show reflConj4 f v * cellInd N a σ v =
      (starRingEnd ℂ) (f (timeReflEquiv4 v)) * cellInd N a σ (timeReflEquiv4 (timeReflEquiv4 v))
    rw [timeRefl_timeRefl, reflConj4_apply]
  rw [h1, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [ae_not_lattice_time a] with v hv
  rw [map_mul, conj_cellInd, cellInd_timeRefl ha σ hv]

/-! ### The positivity -/

/-- A site whose cell meets the support of a test function supported in `t₀ ≤ v₀`, `|v| ≤ R`
has its time coordinate between `r` and `n - r`, when `r a ≤ t₀` and `R + r a < n a`. -/
lemma cellCoeff_ne_zero_time {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a) {n r : ℕ}
    {R t₀ : ℝ} {f : SchwartzMap Spacetime4 ℂ}
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (hR : 0 < R)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {σ : Site4D N} (hσ : cellCoeff N a f σ ≠ 0) :
    ∃ k : ℤ, (r : ℤ) ≤ k ∧ k + r < n ∧ σ 0 = ((k : ℤ) : ZMod (N 0)) := by
  obtain ⟨v, hfv, rfl⟩ := cellCoeff_ne_zero_exists hσ
  have ht : t₀ ≤ v 0 := hf_pos v hfv
  have hvR : v 0 ≤ R := by
    have h2 := hf_bdd v hfv
    rw [euclidNormSq4_eq] at h2
    by_contra hle
    have hgt : R < v 0 := not_le.mp hle
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), mul_pos hR hR,
      mul_lt_mul hgt hgt.le hR (lt_trans hR hgt).le]
  refine ⟨⌊v 0 / a⌋, ?_, ?_, rfl⟩
  · apply Int.le_floor.mpr
    push_cast
    rw [le_div_iff₀ ha]
    linarith
  · have h1 : (⌊v 0 / a⌋ : ℝ) ≤ v 0 / a := Int.floor_le _
    have h2 : v 0 / a < (n : ℝ) - r := by
      rw [div_lt_iff₀ ha]
      have h3 : ((n : ℝ) - r) * a = n * a - r * a := by ring
      rw [h3]
      linarith
    have h3 : (⌊v 0 / a⌋ : ℝ) + r < n := by linarith
    exact_mod_cast h3

/-- A link within `r` steps of a site whose time coordinate is between `r` and `n - r` is not in
the negative half of the torus of the time side `2 n`. -/
lemma not_isNegHalfLink_of_near {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n r : ℕ}
    (hN0 : N 0 = 2 * n) {σ : Site4D N} {k : ℤ} (hk_low : (r : ℤ) ≤ k) (hk_high : k + r < n)
    (hσ : σ 0 = ((k : ℤ) : ZMod (N 0))) {e : Link4D N} (he : SiteNear4D N r σ e.1) :
    ¬ isNegHalfLink n e := by
  obtain ⟨kk, hkk, hekk⟩ := he
  have hkk0 := abs_le.mp (hkk 0)
  have he0 : e.1 0 = ((k + kk 0 : ℤ) : ZMod (N 0)) := by
    rw [hekk 0, hσ]
    exact (Int.cast_add k (kk 0)).symm
  have hval : ((e.1 0).val : ℤ) = k + kk 0 := by
    rw [he0, ZMod.val_intCast]
    apply Int.emod_eq_of_lt
    · linarith
    · rw [hN0]
      push_cast
      linarith [Int.natCast_nonneg n]
  unfold isNegHalfLink
  split_ifs
  · intro hcon
    have h : (n : ℤ) ≤ ((e.1 0).val : ℤ) := by exact_mod_cast hcon
    linarith
  · intro hcon
    have h : (n : ℤ) < ((e.1 0).val : ℤ) := by exact_mod_cast hcon
    linarith

/-- **THE REFLECTED QUADRATIC FORM OF REAL WEIGHTS IN THE POSITIVE HALF IS NON-NEGATIVE**: the
site reflection positivity of the lattice, for the observable `∑ σ, w σ · φ σ`. -/
theorem reflected_form_nonneg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hφ_cont : ∀ x, Continuous (φ x))
    (w : Site4D N → ℝ)
    (hw : ∀ σ : Site4D N, w σ ≠ 0 → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → φ σ U = φ σ V) :
    0 ≤ ∑ σ : Site4D N, ∑ τ : Site4D N,
      ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) * (w σ * w τ) := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    continuous_reflLinkConfig0 G
  have hA_cont : Continuous (fun U : Link4D N → G ↦ ∑ σ : Site4D N, w σ * φ σ U) :=
    continuous_finsetSum _ fun σ _ ↦ continuous_const.mul (hφ_cont σ)
  have hA_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      (∑ σ : Site4D N, w σ * φ σ U) = ∑ σ : Site4D N, w σ * φ σ V := by
    intro U V hUV
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hwσ : w σ = 0
    · rw [hwσ, zero_mul, zero_mul]
    · rw [hw σ hwσ U V hUV]
  have hpos := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hA_cont hA_supp
  have hterm : ∀ σ τ : Site4D N, Continuous (fun U : Link4D N → G ↦
      (w σ * w τ) * (φ σ (reflLinkConfig0 U) * φ τ U)) := fun σ τ ↦
    continuous_const.mul (((hφ_cont σ).comp hθ).mul (hφ_cont τ))
  have hfun : (fun U : Link4D N → G ↦ (∑ σ : Site4D N, w σ * φ σ (reflLinkConfig0 U)) *
      (∑ σ : Site4D N, w σ * φ σ U)) =
      fun U ↦ ∑ σ : Site4D N, ∑ τ : Site4D N,
        (w σ * w τ) * (φ σ (reflLinkConfig0 U) * φ τ U) := by
    funext U
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  have h1 : ymExpect4D G s β N (fun U ↦ ∑ σ : Site4D N, ∑ τ : Site4D N,
        (w σ * w τ) * (φ σ (reflLinkConfig0 U) * φ τ U)) =
      ∑ σ : Site4D N, ymExpect4D G s β N (fun U ↦ ∑ τ : Site4D N,
        (w σ * w τ) * (φ σ (reflLinkConfig0 U) * φ τ U)) :=
    ymExpect4D_sum hs β Finset.univ _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦ hterm σ τ
  have h2 : ∀ σ : Site4D N, ymExpect4D G s β N (fun U ↦ ∑ τ : Site4D N,
        (w σ * w τ) * (φ σ (reflLinkConfig0 U) * φ τ U)) =
      ∑ τ : Site4D N, ymExpect4D G s β N (fun U ↦
        (w σ * w τ) * (φ σ (reflLinkConfig0 U) * φ τ U)) := fun σ ↦
    ymExpect4D_sum hs β Finset.univ _ fun τ _ ↦ hterm σ τ
  have heq : ymExpect4D G s β N (fun U ↦ (∑ σ : Site4D N, w σ * φ σ (reflLinkConfig0 U)) *
      (∑ σ : Site4D N, w σ * φ σ U)) =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) * (w σ * w τ) := by
    rw [hfun, h1]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [h2 σ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N]
    ring
  rw [← heq]
  exact hpos

/-- **THE LATTICE TWO-POINT FUNCTION OF A FIELD THAT READS THE CELL IS REFLECTION POSITIVE IN THE
FLOOR CONVENTION**, at every coupling of either sign: on a torus with `N 0 = 2 n`, for a
continuous field that reads the links within `r` steps and reads the cell, and a test function
supported in `t₀ ≤ v₀`, `|v| ≤ R` with `r a ≤ t₀` and `R + r a < n a`. -/
theorem latticeSchwinger_two_reflPair_nonneg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hφ_cont : ∀ x, Continuous (φ x))
    (r : ℕ)
    (hφ_local : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hφ_cell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) :
    0 ≤ (latticeSchwinger s β N a φ 2
      (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h0 : N 0 = 0 := by rw [hN0, h]
      exact (NeZero.ne (N 0)) h0
    · exact h
  -- the lattice Schwinger function as a double sum over the sites
  have hsum := latticeSchwinger_two_pair s β N a φ
    (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 (reflConj4 f) f
    (fun x ↦ reflPair_apply R hR t₀ ht₀ f hf_bdd hf_pos x)
  -- the reindexing by the cell reflection
  have hsum2 : latticeSchwinger s β N a φ 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        ((ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (cellCoeff N a f σ) * cellCoeff N a f τ) := by
    rw [hsum, ← Equiv.sum_comp cellRefl0Equiv]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    show ((pairKernel s β N φ (cellRefl0 σ) τ : ℝ) : ℂ) *
        (cellCoeff N a (reflConj4 f) (cellRefl0 σ) * cellCoeff N a f τ) = _
    rw [cellCoeff_reflConj4 ha, cellRefl0_involutive]
    have hK : pairKernel s β N φ (cellRefl0 σ) τ =
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) := by
      show ymExpect4D G s β N (fun U ↦ φ (cellRefl0 σ) U * φ τ U) = _
      simp only [hφ_cell]
    rw [hK]
  -- the support of the weights
  have hsupp : ∀ σ : Site4D N, cellCoeff N a f σ ≠ 0 → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → φ σ U = φ σ V := by
    intro σ hσ U V hUV
    obtain ⟨k, hk_low, hk_high, hk⟩ :=
      cellCoeff_ne_zero_time ha hf_bdd hR hf_pos hlow hhigh hσ
    exact hφ_local σ U V fun e he ↦
      hUV e (not_isNegHalfLink_of_near hN0 hk_low hk_high hk he)
  have hre := reflected_form_nonneg hN0 hn hs hs_conj hs_inv β φ hφ_cont
    (fun σ ↦ (cellCoeff N a f σ).re)
    (fun σ hσ ↦ hsupp σ fun h0 ↦ hσ (by rw [h0, Complex.zero_re]))
  have him := reflected_form_nonneg hN0 hn hs hs_conj hs_inv β φ hφ_cont
    (fun σ ↦ (cellCoeff N a f σ).im)
    (fun σ hσ ↦ hsupp σ fun h0 ↦ hσ (by rw [h0, Complex.zero_im]))
  have hsplit : (latticeSchwinger s β N a φ 2
      (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re =
      (∑ σ : Site4D N, ∑ τ : Site4D N,
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) *
          ((cellCoeff N a f σ).re * (cellCoeff N a f τ).re)) +
      (∑ σ : Site4D N, ∑ τ : Site4D N,
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) *
          ((cellCoeff N a f σ).im * (cellCoeff N a f τ).im)) := by
    rw [hsum2, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsplit]
  exact add_nonneg hre him

/-! ## Part 4. The field `hSchwinger_rp2` from the lattice origin -/

/-- **THE REFLECTION POSITIVITY OF THE LIMIT FROM THE LATTICE.**  For a schedule of even sides
with `N_lat m · a_lat m → ∞` and `r_loc m · a_lat m → 0`, and lattice fields that are continuous,
local with the radius `r_loc m` and read the cell: a limit of the lattice two-point Schwinger
distributions at the reflected pair of a test function supported at positive times has a
non-negative real part.  No hypothesis on the couplings. -/
theorem rp2_of_lattice_origin
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hφ_cell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (S₂ : ℂ)
    (hlim : Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2
          (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1)
      atTop (𝓝 S₂)) :
    0 ≤ S₂.re := by
  have hev1 : ∀ᶠ m : ℕ in atTop, (r_loc m : ℝ) * a_lat m ≤ t₀ :=
    hr.eventually (eventually_le_nhds ht₀)
  have hev2 : ∀ᶠ m : ℕ in atTop, (r_loc m : ℝ) * a_lat m < 1 :=
    hr.eventually (eventually_lt_nhds one_pos)
  have hev3 : ∀ᶠ m : ℕ in atTop, 2 * (R + 1) < (N_lat m : ℝ) * a_lat m :=
    hIR.eventually (eventually_gt_atTop _)
  have hre : Tendsto
      (fun m : ℕ ↦
        (haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2
          (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re)
      atTop (𝓝 S₂.re) :=
    (Complex.continuous_re.tendsto S₂).comp hlim
  refine ge_of_tendsto hre ?_
  filter_upwards [hev1, hev2, hev3] with m h1 h2 h3
  have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
  have hN0 : cube4 (N_lat m) 0 = 2 * (N_lat m / 2) :=
    (Nat.two_mul_div_two_of_even (hN_even m)).symm
  have hcast : (N_lat m : ℝ) = 2 * ((N_lat m / 2 : ℕ) : ℝ) := by
    have h := Nat.two_mul_div_two_of_even (hN_even m)
    exact_mod_cast h.symm
  have hhigh : R + (r_loc m : ℝ) * a_lat m < ((N_lat m / 2 : ℕ) : ℝ) * a_lat m := by
    rw [hcast] at h3
    linarith
  exact latticeSchwinger_two_reflPair_nonneg hN0 hs hs_conj hs_inv (β_lat m) (ha_pos m)
    (φ_lat m) (hφ_cont m) (r_loc m) (hφ_local m) (hφ_cell m) R hR t₀ ht₀ f hf_bdd hf_pos
    h1 hhigh


/-- **THE CELL FIELD OF A COMPACT SIMPLE GROUP: THE REFLECTION POSITIVITY OF THE LIMIT.**  For the
cell field of the plaquette function of the group, on any schedule of even sides with
`a_lat m → 0` and `N_lat m · a_lat m → ∞`, at any couplings: a limit of the lattice two-point
Schwinger distributions at the reflected pair of a test function supported at positive times has
a non-negative real part. -/
theorem plaqCell_rp2_of_lattice_origin
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (S₂ : ℂ)
    (hlim : Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (fun x U ↦ plaqCellField L.carrier.wilsonPlaq x U) 2
          (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1)
      atTop (𝓝 S₂)) :
    0 ≤ S₂.re := by
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact rp2_of_lattice_origin N_lat hN_pos hN_even a_lat ha_pos hIR β_lat
    L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    (fun m x U ↦ plaqCellField L.carrier.wilsonPlaq x U) (fun _ ↦ 1) hr
    (fun m x U V h ↦ plaqCellField_local _ x U V h)
    (fun m x ↦ continuous_plaqCellField L.carrier.continuous_wilsonPlaq x)
    (fun m x U ↦ plaqCellField_cellRefl0 _ L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv x U)
    R hR t₀ ht₀ f hf_bdd hf_pos S₂ hlim

end TwoPoint

end

end Aperanton.ClaySpecCellReflection4D

#print axioms Aperanton.ClaySpecCellReflection4D.s_plaquetteHolonomy4D_reflPlaq0
#print axioms Aperanton.ClaySpecCellReflection4D.plaqSiteField_cellRefl0
#print axioms Aperanton.ClaySpecCellReflection4D.plaqUpperField_cellRefl0
#print axioms Aperanton.ClaySpecCellReflection4D.plaqCellField_cellRefl0
#print axioms Aperanton.ClaySpecCellReflection4D.latticeFieldBlock_plaqCell
#print axioms Aperanton.ClaySpecCellReflection4D.plaqSiteField_not_readsCell
#print axioms Aperanton.ClaySpecCellReflection4D.latticeSchwinger_two_pair
#print axioms Aperanton.ClaySpecCellReflection4D.cellCoeff_reflConj4
#print axioms Aperanton.ClaySpecCellReflection4D.reflected_form_nonneg
#print axioms Aperanton.ClaySpecCellReflection4D.latticeSchwinger_two_reflPair_nonneg
#print axioms Aperanton.ClaySpecCellReflection4D.rp2_of_lattice_origin
#print axioms Aperanton.ClaySpecCellReflection4D.plaqCell_rp2_of_lattice_origin
