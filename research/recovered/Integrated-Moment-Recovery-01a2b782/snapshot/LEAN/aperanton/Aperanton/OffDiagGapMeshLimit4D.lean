/-
  Aperanton/OffDiagGapMeshLimit4D.lean -- THE GAP OF A LIMIT FROM A CONTRACTION INEQUALITY ASKED AT
  THE TIMES OF ONE MESH, WITH A CONSTANT THAT CONVERGES AND AN ADDED ERROR THAT TENDS TO ZERO; THE
  FIELD `hgap` OF A3 RELAXED TO THAT FORM, AND A3 WITH THE RELAXED FIELD.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 37 (staked before this module, commit 19c30c9750).  Seat iii-6f, 2026-11-17.

    ML1 `cluster_of_mesh`: for a datum `D` and `δ > 0`, a cluster bound at the times `n δ` with the
        constant `K x` gives the bound at every `t ≥ 0` with the constant `K x · e^{Δ δ}`.
    ML2 `osHasMassGap_of_mesh`: on that hypothesis, `OSHasMassGap D Δ`.
    ML3 `offDiag_hasMassGap_of_mesh_limit`: for a limit `S` of families `Sk`, a bound
        `≤ κ k · e^{−Δ nδ} + e k` eventually in `k`, with `κ k → K x` and `e k → 0`, gives the gap.
    ML4 `MeshContraction`, `offDiag_hasMassGap_of_meshContraction`: the relaxed field, with the
        variance of the member as the constant.
    ML5 `carrier_cube_laws_gap_ball_mesh`: the conclusions of `carrier_cube_laws_gap_ball` (A3
        with what its proof holds) on `hoffB`, `hrot` and the relaxed field.
    ML6 `meshContraction_of_exact`: the field `hgap` gives the relaxed field, at every `δ ≥ 0`.
    K-B1 `tele_hasMassGap_of_mesh`: the telegraph returns its own rate through ML4.
    K-B2 `coin_refuses_mesh`, `wave_refuses_mesh`: the fair sign and the wave meet the hypothesis
        of ML2 at no rate, mesh and constant.

  WHAT THIS IS NOT.  The relaxed field for a lattice: it is a hypothesis of ML5, as `hoffB` and
  `hrot` are, and none of the three is proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTimeGapCarrier4D
import Aperanton.OffDiagTelegraphControl4D
import Aperanton.OffDiagWaveGapless4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagGapMesh

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap

noncomputable section

/-! ## Part 1. A datum: from the times of a mesh to every time -/

section Datum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The part of `x` orthogonal to the vacuum. -/
def perp (D : OSData E) (x : E) : E := x - (D.S x D.u0) • D.u0

/-- The connected function of `x` is the form of its part orthogonal to the vacuum. -/
lemma connected_eq (D : OSData E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    D.S x (D.shift t x) - (D.S x D.u0) ^ 2 = D.S (perp D x) (D.shift t (perp D x)) := by
  have h1 : D.S D.u0 (D.shift t x) = D.S x D.u0 := by
    rw [← D.shift_symm ht, D.shift_u0 ht, D.S_symm]
  unfold perp
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.shift_u0 ht, D.S_u0, h1]
  ring

/-- The form of a vector against its shift is nonnegative and does not increase with the time. -/
lemma shift_form_nonneg_antitone (D : OSData E) (y : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ D.S y (D.shift t y) ∧ D.S y (D.shift t y) ≤ D.S y (D.shift s y) := by
  have ht : 0 ≤ t := le_trans hs hst
  have e1 : ∀ r : ℝ, 0 ≤ r →
      D.S y (D.shift r y) = D.S (D.shift (r / 2) y) (D.shift (r / 2) y) := by
    intro r hr
    have hr2 : (0 : ℝ) ≤ r / 2 := by positivity
    rw [os_shift_self_eq D hr2 y]
    have e : 2 * (r / 2) = r := by ring
    rw [e]
  refine ⟨by rw [e1 t ht]; exact D.S_nonneg _, ?_⟩
  rw [e1 t ht, e1 s hs]
  have h1 : (0 : ℝ) ≤ (t - s) / 2 := by linarith
  have h2 : (0 : ℝ) ≤ s / 2 := by linarith
  have hsplit : t / 2 = (t - s) / 2 + s / 2 := by ring
  rw [hsplit, D.shift_add h1 h2 y]
  exact os_shift_contraction D h1 (D.shift (s / 2) y)

/-- **ML1.** A cluster bound at the times of one mesh is a cluster bound at every time, with the
constant multiplied by `e^{Δ δ}`. -/
theorem cluster_of_mesh (D : OSData E) {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (K : E → ℝ)
    (hmesh : ∀ (x : E) (n : ℕ),
      |D.S x (D.shift ((n : ℝ) * δ) x) - (D.S x D.u0) ^ 2| ≤
        K x * Real.exp (-Δ * ((n : ℝ) * δ)))
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K x * Real.exp (Δ * δ) * Real.exp (-Δ * t) := by
  have hnle : ((⌊t / δ⌋₊ : ℕ) : ℝ) * δ ≤ t := by
    have h1 := Nat.floor_le (div_nonneg ht hδ.le)
    calc ((⌊t / δ⌋₊ : ℕ) : ℝ) * δ ≤ (t / δ) * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ = t := div_mul_cancel₀ t hδ.ne'
  have hnlt : t < (((⌊t / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    have h1 := Nat.lt_floor_add_one (t / δ)
    calc t = (t / δ) * δ := (div_mul_cancel₀ t hδ.ne').symm
      _ < (((⌊t / δ⌋₊ : ℕ) : ℝ) + 1) * δ := mul_lt_mul_of_pos_right h1 hδ
  have hs0 : (0 : ℝ) ≤ ((⌊t / δ⌋₊ : ℕ) : ℝ) * δ := by positivity
  have hK0 : 0 ≤ K x := by
    have h0 := hmesh x 0
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  obtain ⟨hnn, hanti⟩ := shift_form_nonneg_antitone D (perp D x) hs0 hnle
  have hm := hmesh x ⌊t / δ⌋₊
  rw [connected_eq D x hs0] at hm
  rw [connected_eq D x ht, abs_of_nonneg hnn]
  have hm' : D.S (perp D x) (D.shift (((⌊t / δ⌋₊ : ℕ) : ℝ) * δ) (perp D x)) ≤
      K x * Real.exp (-Δ * (((⌊t / δ⌋₊ : ℕ) : ℝ) * δ)) := le_trans (le_abs_self _) hm
  have hexp : Real.exp (-Δ * (((⌊t / δ⌋₊ : ℕ) : ℝ) * δ)) ≤
      Real.exp (Δ * δ) * Real.exp (-Δ * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : Δ * (t - ((⌊t / δ⌋₊ : ℕ) : ℝ) * δ) ≤ Δ * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hΔ.le
    nlinarith [h3]
  calc D.S (perp D x) (D.shift t (perp D x))
      ≤ D.S (perp D x) (D.shift (((⌊t / δ⌋₊ : ℕ) : ℝ) * δ) (perp D x)) := hanti
    _ ≤ K x * Real.exp (-Δ * (((⌊t / δ⌋₊ : ℕ) : ℝ) * δ)) := hm'
    _ ≤ K x * (Real.exp (Δ * δ) * Real.exp (-Δ * t)) := mul_le_mul_of_nonneg_left hexp hK0
    _ = K x * Real.exp (Δ * δ) * Real.exp (-Δ * t) := by ring

/-- **ML2.** A cluster bound at the times of one mesh gives the gap. -/
theorem osHasMassGap_of_mesh (D : OSData E) {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (K : E → ℝ)
    (hmesh : ∀ (x : E) (n : ℕ),
      |D.S x (D.shift ((n : ℝ) * δ) x) - (D.S x D.u0) ^ 2| ≤
        K x * Real.exp (-Δ * ((n : ℝ) * δ))) :
    Aperanton.W4Bridge.OSHasMassGap D Δ :=
  ⟨hΔ, os_semigroup_mass_gap D hΔ (fun x ↦ K x * Real.exp (Δ * δ))
      (fun x {_} ht ↦ cluster_of_mesh D hΔ hδ K hmesh x ht),
    fun ψ ↦ os_vacuum_unique D hΔ (fun x ↦ K x * Real.exp (Δ * δ))
      (fun x {_} ht ↦ cluster_of_mesh D hΔ hδ K hmesh x ht) ψ⟩

end Datum

/-! ## Part 2. A limit of families -/

section Families

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **ML3.** The gap of a limit of families from a bound at the times of one mesh, with a constant
that converges and an added error that tends to zero. -/
theorem offDiag_hasMassGap_of_mesh_limit (hS : OffDiagOSHyp S)
    {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk k n F) atTop (𝓝 (S n F)))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (K : (PChain →₀ ℝ) → ℝ)
    (hgapE : ∀ (x : PChain →₀ ℝ) (n : ℕ), ∃ κ e : ℕ → ℝ,
      Tendsto κ atTop (𝓝 (K x)) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
        |form (Sk k) x (shiftLin ((n : ℝ) * δ) x) -
            (form (Sk k) x (Finsupp.single vac 1)) ^ 2| ≤
          κ k * Real.exp (-Δ * ((n : ℝ) * δ)) + e k) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ := by
  refine osHasMassGap_of_mesh (osDataOfOffDiag hS) hΔ hδ K fun x n ↦ ?_
  obtain ⟨κ, e, hκ, he, hev⟩ := hgapE x n
  have h1 := form_tendsto hconv x (shiftLin ((n : ℝ) * δ) x)
  have h2 := form_tendsto hconv x (Finsupp.single vac 1)
  have hL := (h1.sub (h2.pow 2)).abs
  have hR := (hκ.mul_const (Real.exp (-Δ * ((n : ℝ) * δ)))).add he
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto hL hR hev

/-- **ML4, THE RELAXED FIELD.** At every time of the mesh `δ`, eventually in the member: the
connected function is at most the variance of the member times `e^{−Δ nδ}`, plus an error that
tends to zero. -/
def MeshContraction (Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (Δ δ : ℝ) : Prop :=
  ∀ (x : PChain →₀ ℝ) (n : ℕ), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
    |form (Sk k) x (shiftLin ((n : ℝ) * δ) x) - (form (Sk k) x (Finsupp.single vac 1)) ^ 2| ≤
      (form (Sk k) x x - (form (Sk k) x (Finsupp.single vac 1)) ^ 2) *
        Real.exp (-Δ * ((n : ℝ) * δ)) + e k

/-- The relaxed field passes to a subsequence. -/
theorem MeshContraction.comp {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {Δ δ : ℝ}
    (h : MeshContraction Sk Δ δ) {ν : ℕ → ℕ} (hν : StrictMono ν) :
    MeshContraction (fun k ↦ Sk (ν k)) Δ δ := by
  intro x n
  obtain ⟨e, he, hev⟩ := h x n
  exact ⟨fun k ↦ e (ν k), he.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev⟩

/-- **ML4.** The relaxed field along a sequence of families that converges gives the gap of the
limit. -/
theorem offDiag_hasMassGap_of_meshContraction (hS : OffDiagOSHyp S)
    {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk k n F) atTop (𝓝 (S n F)))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (h : MeshContraction Sk Δ δ) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ := by
  refine offDiag_hasMassGap_of_mesh_limit hS hconv hΔ hδ
    (fun x ↦ form S x x - (form S x (Finsupp.single vac 1)) ^ 2) fun x n ↦ ?_
  obtain ⟨e, he, hev⟩ := h x n
  have h2 := form_tendsto hconv x (Finsupp.single vac 1)
  have h3 := form_tendsto hconv x x
  exact ⟨fun k ↦ form (Sk k) x x - (form (Sk k) x (Finsupp.single vac 1)) ^ 2, e,
    h3.sub (h2.pow 2), he, hev⟩

/-- **ML6.** The contraction inequality with no error at every real time gives the relaxed field,
at every mesh. -/
theorem meshContraction_of_exact {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {Δ : ℝ}
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ k : ℕ in atTop,
      |form (Sk k) x (shiftLin t x) - (form (Sk k) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (Sk k) x x - (form (Sk k) x (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t))
    {δ : ℝ} (hδ : 0 ≤ δ) : MeshContraction Sk Δ δ := by
  intro x n
  have ht : (0 : ℝ) ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, (hgap x ht).mono fun k hk ↦ ?_⟩
  rw [add_zero]
  exact hk

end Families

/-! ## Part 3. The controls -/

/-- **K-B1.** The telegraph meets the relaxed field with no error at every mesh, and the theorem
returns its own rate. -/
theorem tele_hasMassGap_of_mesh (Δ : ℝ) (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) Δ := by
  refine offDiag_hasMassGap_of_meshContraction (tele_osHyp Δ hΔ.le)
    (Sk := fun _ ↦ teleS Δ hΔ.le) (fun n F ↦ tendsto_const_nhds) hΔ hδ ?_
  refine meshContraction_of_exact (fun x {t} ht ↦ Filter.Eventually.of_forall fun _ ↦ ?_) hδ.le
  have h := tele_contraction_eq Δ hΔ.le x ht
  have hv := tele_variance_eq Δ hΔ.le x
  have hnn : 0 ≤ form (teleS Δ hΔ.le) x x -
      (form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2 := by
    rw [hv]
    exact sq_nonneg _
  show |form (teleS Δ hΔ.le) x (shiftLin t x) -
      (form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2| ≤
    (form (teleS Δ hΔ.le) x x - (form (teleS Δ hΔ.le) x (Finsupp.single vac 1)) ^ 2) *
      Real.exp (-Δ * t)
  rw [h, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), mul_comm]

/-- **K-B2, THE FAIR SIGN.** It meets the hypothesis of ML2 at no rate, mesh and constant. -/
theorem coin_refuses_mesh {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (K : (PChain →₀ ℝ) → ℝ) :
    ¬ ∀ (x : PChain →₀ ℝ) (n : ℕ),
      |form modelS x (shiftLin ((n : ℝ) * δ) x) - (form modelS x (Finsupp.single vac 1)) ^ 2| ≤
        K x * Real.exp (-Δ * ((n : ℝ) * δ)) := fun h ↦
  coin_not_hasMassGap Δ (osHasMassGap_of_mesh (osDataOfOffDiag coin_osHyp) hΔ hδ K h)

/-- **K-B2, THE WAVE.** It meets the hypothesis of ML2 at no rate, mesh and constant. -/
theorem wave_refuses_mesh {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) (K : (PChain →₀ ℝ) → ℝ) :
    ¬ ∀ (x : PChain →₀ ℝ) (n : ℕ),
      |form (waveS 1) x (shiftLin ((n : ℝ) * δ) x) -
          (form (waveS 1) x (Finsupp.single vac 1)) ^ 2| ≤
        K x * Real.exp (-Δ * ((n : ℝ) * δ)) := fun h ↦
  wave_not_hasMassGap Δ (osHasMassGap_of_mesh (osDataOfOffDiag (wave_osHyp 1)) hΔ hδ K h)

/-! ## Part 4. A3 with the relaxed field -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The family of the self-normalised 24-face cube field of a carrier at the rung `m`. -/
def cubeFam {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (m : ℕ) :
    ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)

/-- **ML5: A3 WITH THE RELAXED FIELD.**  On `hoffB`, `hrot` and the relaxed field at a mesh
`δ > 0` and a rate `Δ > 0`: the conclusions of `carrier_cube_laws_gap_ball`, word for word.  None
of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_laws_gap_ball_mesh {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos) Δ δ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        OffDiagLimitLaws C₀ S ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F) = S n F) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hS, hψ⟩ :=
    carrier_cube_laws_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot
  have hreal : ∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
      (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0 := fun r F hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos) ν S hconv r F hF
  exact ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, hS,
    offDiag_hasMassGap_of_meshContraction hS
      (Sk := fun k ↦ cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos (ν k))
      (fun n F ↦ hconv n F) hΔ hδ (hgapV.comp hν), hψ⟩

/-- **ML6 FOR THE CUBE FIELD.** The field `hgap` of A3, word for word, gives the relaxed field at
every mesh: the relaxed field asks less. -/
theorem cube_meshContraction_of_hgap {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) {Δ : ℝ}
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos) Δ δ :=
  meshContraction_of_exact (Sk := cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
    (fun x {_} ht ↦ hgap x ht) hδ

end Lattice

end

end Aperanton.OffDiagGapMesh

#print axioms Aperanton.OffDiagGapMesh.cluster_of_mesh
#print axioms Aperanton.OffDiagGapMesh.osHasMassGap_of_mesh
#print axioms Aperanton.OffDiagGapMesh.offDiag_hasMassGap_of_mesh_limit
#print axioms Aperanton.OffDiagGapMesh.offDiag_hasMassGap_of_meshContraction
#print axioms Aperanton.OffDiagGapMesh.meshContraction_of_exact
#print axioms Aperanton.OffDiagGapMesh.tele_hasMassGap_of_mesh
#print axioms Aperanton.OffDiagGapMesh.coin_refuses_mesh
#print axioms Aperanton.OffDiagGapMesh.wave_refuses_mesh
#print axioms Aperanton.OffDiagGapMesh.carrier_cube_laws_gap_ball_mesh
#print axioms Aperanton.OffDiagGapMesh.cube_meshContraction_of_hgap
