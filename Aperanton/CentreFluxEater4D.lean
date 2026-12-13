/-
  Aperanton/CentreFluxEater4D.lean -- THE EATER ON THE KERNEL'S LATTICE: AN EATEN TWIST COSTS NOTHING
  PER UNIT OF COUPLING; A COMMUTATIVE GROUP EATS NO TWIST.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 34 (staked before this module, commit 67f547dade).  Seat iii-6f, 2026-11-17.

  A HOT-END STATEMENT (`β → ∞` on a fixed lattice).  It gives no cold box at any coupling.

  EA  (every group, every lattice).  `eaterField P q`: `P` on the links `(x, 0)` with `x 0 = 0`,
      `q ν` on the links `(x, ν)`, `ν ≠ 0`, with `x ν = 0`, and `1` elsewhere.
      EA1 `plaquetteHolonomy4D_eaterField`: if the `q ν` commute with each other, the holonomy of the
          eater field is `timeTwist 0 (fun ν ↦ P * q ν * P⁻¹ * (q ν)⁻¹)`.
      EA2 `Eaten`, `eaten_timeTwist_of_pair`, `eaten_timeTwist_one`.
      EA3 `eaten_of_eater`: the `Eater` of `TwistEaterGeneral` eats every twist with entries `1`, `e.z⁻¹`.
  EB  (every compact group).
      EB0 `tendsto_inv_mul_log_integral_exp`: the Laplace principle in its soft form (classical, W = 0).
      EB1 `tendsto_log_twPartition_of_eaten`.
      EB2 `tendsto_vortexFreeEnergy_of_eaten`: `β⁻¹ * log (Z / Zt) → 0` for an eaten twist.
  EC  (every commutative compact group).
      EC1 `not_eaten_timeTwist_of_comm` (from `timeTwist_ne_coboundary`).
      EC2 `tendsto_vortexFreeEnergy_of_comm`: `β⁻¹ * log (Z / Zt) → δ` with `δ > 0`.
  ED  (the kernel's SU(2)).
      ED1 `su2_eaten`: the eight twists `su2Twist a` are eaten on every lattice.
      ED2 `su2_vortexFreeEnergy_sublinear`.

  WHAT THIS IS NOT.  A rate: EB2 says `log (Z / Zt) = o(β)`; no power of `β` is proved.  A cold box, a
  small flux ratio, or anything at a fixed coupling.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.TwistEaterGeneral

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

open Filter Topology MeasureTheory

namespace Aperanton.CentreFluxEater4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-! ## EA. The eater field and its holonomy -/

section Algebra

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The eater field of a pair `(P, q)`: `P` on the links of time leaving the slice `0`, `q ν` on the
links of the direction `ν ≠ 0` leaving the plane `x ν = 0`, and `1` on every other link. -/
def eaterField (P : G) (q : Fin 4 → G) (e : Link4D N) : G :=
  if e.2 = 0 then (if e.1 0 = 0 then P else 1) else (if e.1 e.2 = 0 then q e.2 else 1)

lemma eaterField_time (P : G) (q : Fin 4 → G) (x : Site4D N) :
    eaterField P q ((x, 0) : Link4D N) = if x 0 = 0 then P else 1 := by
  simp [eaterField]

lemma eaterField_space (P : G) (q : Fin 4 → G) (x : Site4D N) {ν : Fin 4} (hν : ν ≠ 0) :
    eaterField P q ((x, ν) : Link4D N) = if x ν = 0 then q ν else 1 := by
  simp [eaterField, hν]

/-- **EA1.** If the `q ν` commute with each other, the plaquette holonomy of the eater field is the
temporal twist by the commutators `P * q ν * P⁻¹ * (q ν)⁻¹`. -/
theorem plaquetteHolonomy4D_eaterField (P : G) (q : Fin 4 → G)
    (hq : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → q a * q b = q b * q a) (p : Plaquette4D N) :
    plaquetteHolonomy4D (eaterField P q) p =
      timeTwist 0 (fun ν ↦ P * q ν * P⁻¹ * (q ν)⁻¹) p := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hab' : a ≠ b := ne_of_lt hab
  have hb0 : b ≠ 0 := fun h ↦ absurd (h ▸ hab) (Fin.not_lt_zero a)
  have hsb : shiftSite4D x a b = x b := by
    unfold shiftSite4D
    exact Function.update_of_ne hab'.symm _ _
  have hsa : shiftSite4D x b a = x a := by
    unfold shiftSite4D
    exact Function.update_of_ne hab' _ _
  rw [timeTwist_apply]
  show eaterField P q (x, a) * eaterField P q (shiftSite4D x a, b) *
      (eaterField P q (shiftSite4D x b, a))⁻¹ * (eaterField P q (x, b))⁻¹ = _
  by_cases ha : a = 0
  · subst ha
    rw [eaterField_time, eaterField_space P q _ hb0, eaterField_time, eaterField_space P q x hb0,
      hsb, hsa]
    by_cases h0 : x 0 = 0
    · by_cases hb : x b = 0
      · have hc : (0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x b = 0 := ⟨rfl, h0, hb⟩
        rw [ite_eq_left h0, ite_eq_left hb, ite_eq_left hc]
      · have hc : ¬ ((0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x b = 0) := fun h ↦ hb h.2.2
        rw [ite_eq_left h0, ite_eq_right hb, ite_eq_right hc]
        group
    · have hc : ¬ ((0 : Fin 4) = 0 ∧ x 0 = 0 ∧ x b = 0) := fun h ↦ h0 h.2.1
      rw [ite_eq_right h0, ite_eq_right hc]
      group
  · have hc : ¬ (a = 0 ∧ x 0 = 0 ∧ x b = 0) := fun h ↦ ha h.1
    rw [eaterField_space P q x ha, eaterField_space P q _ hb0, eaterField_space P q _ ha,
      eaterField_space P q x hb0, hsb, hsa, ite_eq_right hc]
    by_cases h0 : x a = 0
    · by_cases hb : x b = 0
      · rw [ite_eq_left h0, ite_eq_left hb, hq a b ha hb0]
        group
      · rw [ite_eq_left h0, ite_eq_right hb]
        group
    · rw [ite_eq_right h0]
      group

/-- **EA2.** A plaquette field is EATEN when some configuration cancels it on every plaquette. -/
def Eaten (ζ : Plaquette4D N → G) : Prop :=
  ∃ E : Link4D N → G, ∀ p, ζ p * plaquetteHolonomy4D E p = 1

/-- **EA2.** A pair `(P, q)` with commuting `q ν` whose commutators are the inverses of the entries of
`z` eats the temporal twist of `z`. -/
theorem eaten_timeTwist_of_pair (z : Fin 4 → G) (P : G) (q : Fin 4 → G)
    (hq : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → q a * q b = q b * q a)
    (hz : ∀ ν : Fin 4, ν ≠ 0 → P * q ν * P⁻¹ * (q ν)⁻¹ = (z ν)⁻¹) :
    Eaten (timeTwist 0 z : Plaquette4D N → G) := by
  refine ⟨eaterField P q, fun p ↦ ?_⟩
  rw [plaquetteHolonomy4D_eaterField P q hq p]
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hb0 : b ≠ 0 := fun h ↦ absurd (h ▸ hab) (Fin.not_lt_zero a)
  rw [timeTwist_apply, timeTwist_apply]
  by_cases h : a = 0 ∧ x 0 = 0 ∧ x b = 0
  · rw [ite_eq_left h, ite_eq_left h, hz b hb0, mul_inv_cancel]
  · rw [ite_eq_right h, ite_eq_right h, one_mul]

/-- **EA2.** The trivial twist is eaten in every group. -/
theorem eaten_timeTwist_one : Eaten (timeTwist 0 (1 : Fin 4 → G) : Plaquette4D N → G) :=
  eaten_timeTwist_of_pair 1 1 1 (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ by simp)

/-- The trivial plaquette field is eaten in every group. -/
theorem eaten_one : Eaten (1 : Plaquette4D N → G) :=
  ⟨fun _ ↦ 1, fun p ↦ by simp [plaquetteHolonomy4D]⟩

/-- **EA3.** The `Eater` of `TwistEaterGeneral` eats every temporal twist whose entries are `1` or
the inverse of its central element. -/
theorem eaten_of_eater {Q : TwistEaterGeneral.TraceHalf G} (e : TwistEaterGeneral.Eater G Q)
    (a : Fin 4 → Bool) :
    Eaten (timeTwist 0 (fun ν ↦ if a ν then e.z⁻¹ else 1) : Plaquette4D N → G) := by
  refine eaten_timeTwist_of_pair _ e.x (fun ν ↦ if a ν then e.y else 1) ?_ ?_
  · intro b c _ _
    by_cases hb : a b = true
    · by_cases hc : a c = true
      · rw [ite_eq_left hb, ite_eq_left hc]
      · rw [ite_eq_left hb, ite_eq_right hc, mul_one, one_mul]
    · rw [ite_eq_right hb, mul_one, one_mul]
  · intro ν _
    by_cases h : a ν = true
    · rw [ite_eq_left h, ite_eq_left h, inv_inv]
      exact e.comm_eq
    · rw [ite_eq_right h, ite_eq_right h]
      group

/-- In a commutative group the inverse of a plaquette holonomy is the holonomy of the inverse
field. -/
lemma inv_four_of_comm (hcomm : ∀ a b : G, a * b = b * a) (a b c d : G) :
    (a * b * c⁻¹ * d⁻¹)⁻¹ = a⁻¹ * b⁻¹ * (c⁻¹)⁻¹ * (d⁻¹)⁻¹ := by
  rw [inv_inv, inv_inv]
  apply inv_eq_of_mul_eq_one_right
  have h : a⁻¹ * b⁻¹ * c * d = d * c * b⁻¹ * a⁻¹ := by
    rw [hcomm (a⁻¹ * b⁻¹ * c) d, hcomm (a⁻¹ * b⁻¹) c, hcomm a⁻¹ b⁻¹]
    group
  rw [h]
  group

lemma inv_plaquetteHolonomy4D_of_comm (hcomm : ∀ a b : G, a * b = b * a) (E : Link4D N → G)
    (p : Plaquette4D N) :
    (plaquetteHolonomy4D E p)⁻¹ = plaquetteHolonomy4D (fun e ↦ (E e)⁻¹) p :=
  inv_four_of_comm hcomm _ _ _ _

/-- **EC1.** A commutative group eats no temporal twist with a nontrivial entry. -/
theorem not_eaten_timeTwist_of_comm [∀ μ, NeZero (N μ)] (hcomm : ∀ a b : G, a * b = b * a)
    {z : Fin 4 → G} {ν : Fin 4} (hν : (0 : Fin 4) < ν) (hzν : z ν ≠ 1) :
    ¬ Eaten (timeTwist 0 z : Plaquette4D N → G) := by
  rintro ⟨E, hE⟩
  have hcen : ∀ g : G, g ∈ Subgroup.center G := fun g ↦
    Subgroup.mem_center_iff.mpr fun h ↦ hcomm h g
  refine timeTwist_ne_coboundary (N := N) (fun μ ↦ hcen (z μ)) hν hzν (fun e ↦ (E e)⁻¹)
    (fun e ↦ hcen _) ?_
  funext p
  rw [← inv_plaquetteHolonomy4D_of_comm hcomm E p]
  exact eq_inv_of_mul_eq_one_left (hE p)

end Algebra

/-! ## EB0. The Laplace principle in its soft form -/

section Laplace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- **EB0 (classical, W = 0).** On a compact space with a probability measure that is positive on
nonempty open sets, for a continuous `F` with a maximum at `x₀`:
`β⁻¹ * log (∫ exp (β * F)) → F x₀` as `β → ∞`. -/
theorem tendsto_inv_mul_log_integral_exp (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {F : X → ℝ} (hF : Continuous F) (x₀ : X) (hmax : ∀ x, F x ≤ F x₀) :
    Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (∫ x, Real.exp (β * F x) ∂μ)) atTop (𝓝 (F x₀)) := by
  have hint : ∀ β : ℝ, Integrable (fun x ↦ Real.exp (β * F x)) μ := fun β ↦
    (Real.continuous_exp.comp (continuous_const.mul hF)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIpos : ∀ β : ℝ, 0 < ∫ x, Real.exp (β * F x) ∂μ := fun β ↦ integral_exp_pos (hint β)
  -- the upper side
  have hup : ∀ β : ℝ, 0 < β → β⁻¹ * Real.log (∫ x, Real.exp (β * F x) ∂μ) ≤ F x₀ := by
    intro β hβ
    have hI_le : ∫ x, Real.exp (β * F x) ∂μ ≤ Real.exp (β * F x₀) := by
      have h := integral_mono (hint β) (integrable_const (Real.exp (β * F x₀)))
        (fun x ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax x) hβ.le))
      simpa using h
    have hlog : Real.log (∫ x, Real.exp (β * F x) ∂μ) ≤ β * F x₀ := by
      have h := Real.log_le_log (hIpos β) hI_le
      rwa [Real.log_exp] at h
    calc β⁻¹ * Real.log (∫ x, Real.exp (β * F x) ∂μ) ≤ β⁻¹ * (β * F x₀) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
      _ = F x₀ := by field_simp
  -- the lower side
  have hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop,
      F x₀ - 2 * ε < β⁻¹ * Real.log (∫ x, Real.exp (β * F x) ∂μ) := by
    intro ε hε
    have hOopen : IsOpen {x : X | F x₀ - ε < F x} := isOpen_lt continuous_const hF
    have hx₀ : x₀ ∈ {x : X | F x₀ - ε < F x} := by
      show F x₀ - ε < F x₀
      linarith
    have hμO : 0 < μ {x : X | F x₀ - ε < F x} := hOopen.measure_pos μ ⟨x₀, hx₀⟩
    have hm : 0 < μ.real {x : X | F x₀ - ε < F x} :=
      ENNReal.toReal_pos hμO.ne' (measure_ne_top μ _)
    have hI : ∀ β : ℝ, 0 < β →
        Real.exp (β * (F x₀ - ε)) * μ.real {x : X | F x₀ - ε < F x} ≤
          ∫ x, Real.exp (β * F x) ∂μ := by
      intro β hβ
      have h1 : Real.exp (β * (F x₀ - ε)) * μ.real {x : X | F x₀ - ε < F x} ≤
          ∫ x in {x : X | F x₀ - ε < F x}, Real.exp (β * F x) ∂μ :=
        setIntegral_ge_of_const_le_real hOopen.measurableSet (measure_ne_top μ _)
          (fun x hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hβ.le))
          (hint β).integrableOn
      have h2 : ∫ x in {x : X | F x₀ - ε < F x}, Real.exp (β * F x) ∂μ ≤
          ∫ x, Real.exp (β * F x) ∂μ :=
        setIntegral_le_integral (hint β) (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)
      exact h1.trans h2
    have htend : Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (μ.real {x : X | F x₀ - ε < F x})) atTop
        (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
        (Real.log (μ.real {x : X | F x₀ - ε < F x}))
      simpa using h
    have hev : ∀ᶠ β : ℝ in atTop,
        -ε < β⁻¹ * Real.log (μ.real {x : X | F x₀ - ε < F x}) :=
      htend.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with β hβ1 hβ0
    have hpos : 0 < Real.exp (β * (F x₀ - ε)) * μ.real {x : X | F x₀ - ε < F x} :=
      mul_pos (Real.exp_pos _) hm
    have hlog : β * (F x₀ - ε) + Real.log (μ.real {x : X | F x₀ - ε < F x}) ≤
        Real.log (∫ x, Real.exp (β * F x) ∂μ) := by
      have h := Real.log_le_log hpos (hI β hβ0)
      rwa [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp] at h
    have hmul : β⁻¹ * (β * (F x₀ - ε) + Real.log (μ.real {x : X | F x₀ - ε < F x})) ≤
        β⁻¹ * Real.log (∫ x, Real.exp (β * F x) ∂μ) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ0.le)
    have hexp : β⁻¹ * (β * (F x₀ - ε) + Real.log (μ.real {x : X | F x₀ - ε < F x})) =
        (F x₀ - ε) + β⁻¹ * Real.log (μ.real {x : X | F x₀ - ε < F x}) := by
      field_simp
    linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : 0 < (F x₀ - a) / 2 := by linarith
    filter_upwards [hlow _ hε] with β hβ
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact lt_of_le_of_lt (hup β hβ) hb

end Laplace

/-! ## EB1, EB2, EC2. The free energy per unit of coupling -/

section Action

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The twisted action: the sum of the plaquette function over the twisted holonomies. -/
def twAction (s : G → ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)

lemma twAction_le {s : G → ℝ} (hmax : ∀ g, s g ≤ s 1) (ζ : Plaquette4D N → G)
    (U : Link4D N → G) : twAction s ζ U ≤ (Fintype.card (Plaquette4D N) : ℝ) * s 1 := by
  unfold twAction
  calc ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)
      ≤ ∑ _p : Plaquette4D N, s 1 := Finset.sum_le_sum fun p _ ↦ hmax _
    _ = (Fintype.card (Plaquette4D N) : ℝ) * s 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma twAction_eq_of_eats (s : G → ℝ) {ζ : Plaquette4D N → G} {E : Link4D N → G}
    (hE : ∀ p, ζ p * plaquetteHolonomy4D E p = 1) :
    twAction s ζ E = (Fintype.card (Plaquette4D N) : ℝ) * s 1 := by
  unfold twAction
  rw [Finset.sum_congr rfl fun p _ ↦ by rw [hE p], Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

end Action

section Soft

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [T2Space G] [SecondCountableTopology G] in
/-- The product Haar measure of the links is positive on nonempty open sets. -/
theorem isOpenPosMeasure_linkHaar4D : (linkHaar4D G N).IsOpenPosMeasure := by
  unfold linkHaar4D
  infer_instance

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_twAction {s : G → ℝ} (hs : Continuous s) (ζ : Plaquette4D N → G) :
    Continuous (twAction s ζ : (Link4D N → G) → ℝ) :=
  continuous_finsetSum _ fun p _ ↦
    hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

omit [T2Space G] in
/-- **EB1.** The twisted partition function of an eaten field has the free energy per unit of
coupling of the maximum of the action. -/
theorem tendsto_log_twPartition_of_eaten {s : G → ℝ} (hs : Continuous s)
    (hmax : ∀ g, s g ≤ s 1) {ζ : Plaquette4D N → G} (h : Eaten ζ) :
    Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (twPartition G s β N ζ)) atTop
      (𝓝 ((Fintype.card (Plaquette4D N) : ℝ) * s 1)) := by
  obtain ⟨E, hE⟩ := h
  have := isOpenPosMeasure_linkHaar4D G (N := N)
  have h := tendsto_inv_mul_log_integral_exp (linkHaar4D G N) (continuous_twAction G hs ζ) E
    (fun U ↦ by rw [twAction_eq_of_eats s hE]; exact twAction_le hmax ζ U)
  rw [twAction_eq_of_eats s hE] at h
  exact h

/-- The difference of the two free energies is the logarithm of the ratio. -/
lemma inv_mul_log_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ) (z : Fin 4 → G) :
    β⁻¹ * Real.log (twPartition G s β N (1 : Plaquette4D N → G)) -
        β⁻¹ * Real.log (twPartition G s β N (timeTwist 0 z)) =
      β⁻¹ * Real.log (wilsonPartition4D G s β N / Zt G s β N z) := by
  have hZt : 0 < Zt G s β N z := Zt_pos G hs β N z
  have hZ : 0 < wilsonPartition4D G s β N := by
    rw [← twPartition_one]
    exact twPartition_pos G hs β N _
  rw [Real.log_div hZ.ne' hZt.ne', twPartition_one]
  unfold Zt
  ring

/-- **EB2.** The free energy of an eaten twist per unit of coupling tends to zero:
`log (Z / Zt) = o(β)`. -/
theorem tendsto_vortexFreeEnergy_of_eaten {s : G → ℝ} (hs : Continuous s)
    (hmax : ∀ g, s g ≤ s 1) {z : Fin 4 → G}
    (h : Eaten (timeTwist 0 z : Plaquette4D N → G)) :
    Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (wilsonPartition4D G s β N / Zt G s β N z)) atTop
      (𝓝 0) := by
  have h0 := tendsto_log_twPartition_of_eaten G (N := N) hs hmax (eaten_one (G := G) (N := N))
  have h1 := tendsto_log_twPartition_of_eaten G (N := N) hs hmax h
  have hsub := h0.sub h1
  rw [sub_self] at hsub
  exact hsub.congr fun β ↦ inv_mul_log_sub G hs β z

/-- **EC2.** For a commutative compact group whose plaquette function has a strict maximum at the
identity, the free energy of a nontrivial temporal twist per unit of coupling tends to a positive
number. -/
theorem tendsto_vortexFreeEnergy_of_comm (hcomm : ∀ a b : G, a * b = b * a) {s : G → ℝ}
    (hs : Continuous s) (hstrict : ∀ g, g ≠ 1 → s g < s 1) {z : Fin 4 → G} {ν : Fin 4}
    (hν : (0 : Fin 4) < ν) (hzν : z ν ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (wilsonPartition4D G s β N / Zt G s β N z)) atTop
        (𝓝 δ) := by
  have hmax : ∀ g, s g ≤ s 1 := fun g ↦ by
    by_cases hg : g = 1
    · rw [hg]
    · exact (hstrict g hg).le
  obtain ⟨U₁, -, hU₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_twAction G hs (timeTwist 0 z : Plaquette4D N → G)).continuousOn
  have hU₁' : ∀ U : Link4D N → G,
      twAction s (timeTwist 0 z) U ≤ twAction s (timeTwist 0 z) U₁ :=
    fun U ↦ hU₁ (Set.mem_univ U)
  have hlt : twAction s (timeTwist 0 z) U₁ < (Fintype.card (Plaquette4D N) : ℝ) * s 1 := by
    by_contra hnot
    have hle := twAction_le hmax (timeTwist 0 z : Plaquette4D N → G) U₁
    have hall : ∀ p : Plaquette4D N, timeTwist 0 z p * plaquetteHolonomy4D U₁ p = 1 := by
      intro p
      by_contra hp
      have hsum : twAction s (timeTwist 0 z) U₁ < (Fintype.card (Plaquette4D N) : ℝ) * s 1 := by
        unfold twAction
        calc ∑ p' : Plaquette4D N, s (timeTwist 0 z p' * plaquetteHolonomy4D U₁ p')
            < ∑ _p' : Plaquette4D N, s 1 :=
              Finset.sum_lt_sum (fun p' _ ↦ hmax _) ⟨p, Finset.mem_univ p, hstrict _ hp⟩
          _ = (Fintype.card (Plaquette4D N) : ℝ) * s 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact hnot hsum
    exact not_eaten_timeTwist_of_comm hcomm hν hzν ⟨U₁, hall⟩
  have := isOpenPosMeasure_linkHaar4D G (N := N)
  have h1 := tendsto_inv_mul_log_integral_exp (linkHaar4D G N)
    (continuous_twAction G hs (timeTwist 0 z : Plaquette4D N → G)) U₁ hU₁'
  have h0 := tendsto_log_twPartition_of_eaten G (N := N) hs hmax (eaten_one (G := G) (N := N))
  refine ⟨(Fintype.card (Plaquette4D N) : ℝ) * s 1 - twAction s (timeTwist 0 z) U₁,
    by linarith, ?_⟩
  exact (h0.sub h1).congr fun β ↦ inv_mul_log_sub G hs β z

end Soft

/-! ## ED. The kernel's SU(2) -/

section SU2

/-- The element `P` of the eater of SU(2): `su2DiagI` of `LatticeGaugeModel4D` (the same name in
`ClayYangMillsDefs` is another declaration). -/
abbrev su2EaterP : SU2Group := Aperanton.LatticeGaugeModel4D.su2DiagI

lemma su2NegOne_inv : su2NegOne⁻¹ = su2NegOne :=
  inv_eq_of_mul_eq_one_left su2NegOne_mul_self

/-- The commutator of the kernel's pair is the element `-1`. -/
theorem su2_comm_eater : su2EaterP * su2Swap * su2EaterP⁻¹ * su2Swap⁻¹ = su2NegOne := by
  rw [su2NegOne_eq_su2DiagI_sq]
  exact su2_heisenberg_twist_eater_and_langlands_adjoint_duality.1.2.2

/-- The commuting family of the eater of the twist `a`: `su2Swap` at the directions with
`a b = 1`. -/
def su2EaterQ (a : SU2Twists) : Fin 4 → SU2Group :=
  @Fin.cases 3 (fun _ ↦ SU2Group) 1 (fun b ↦ if a b = 1 then su2Swap else 1)

lemma charPlaq_su2_le_one (g : SU2Group) :
    charPlaq SU2Group su2FundRep g ≤ charPlaq SU2Group su2FundRep 1 := by
  rw [charPlaq_one]
  have h := abs_charPlaq_le_dim SU2Group su2FundRep g
  have h2 := le_abs_self (charPlaq SU2Group su2FundRep g)
  have h3 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  linarith

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- **ED1.** Each of the eight temporal centre twists of SU(2) is eaten on every lattice. -/
theorem su2_eaten (a : SU2Twists) :
    Eaten (timeTwist 0 (su2Twist a) : Plaquette4D N → SU2Group) := by
  refine eaten_timeTwist_of_pair (su2Twist a) su2EaterP (su2EaterQ a) ?_ ?_
  · intro b c hb hc
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb
    obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr hc
    show (if a b' = 1 then su2Swap else 1) * (if a c' = 1 then su2Swap else 1) =
      (if a c' = 1 then su2Swap else 1) * (if a b' = 1 then su2Swap else 1)
    by_cases h1 : a b' = 1
    · by_cases h2 : a c' = 1
      · rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_left h1, ite_eq_right h2, mul_one, one_mul]
    · rw [ite_eq_right h1, mul_one, one_mul]
  · intro ν hν
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hν
    show su2EaterP * (if a b = 1 then su2Swap else 1) * su2EaterP⁻¹ *
        (if a b = 1 then su2Swap else 1)⁻¹ = (if a b = 1 then su2NegOne else 1)⁻¹
    by_cases h : a b = 1
    · rw [ite_eq_left h, ite_eq_left h, su2NegOne_inv]
      exact su2_comm_eater
    · rw [ite_eq_right h, ite_eq_right h]
      group

/-- **ED2.** For SU(2), on every lattice and for each of the eight temporal centre twists, the free
energy of the twist per unit of coupling tends to zero. -/
theorem su2_vortexFreeEnergy_sublinear (a : SU2Twists) :
    Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log
      (wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N /
        Zt SU2Group (charPlaq SU2Group su2FundRep) β N (su2Twist a))) atTop (𝓝 0) :=
  tendsto_vortexFreeEnergy_of_eaten SU2Group (continuous_charPlaq SU2Group su2FundRep)
    charPlaq_su2_le_one (su2_eaten a)

end SU2

end

end Aperanton.CentreFluxEater4D

#print axioms Aperanton.CentreFluxEater4D.plaquetteHolonomy4D_eaterField
#print axioms Aperanton.CentreFluxEater4D.eaten_of_eater
#print axioms Aperanton.CentreFluxEater4D.not_eaten_timeTwist_of_comm
#print axioms Aperanton.CentreFluxEater4D.tendsto_inv_mul_log_integral_exp
#print axioms Aperanton.CentreFluxEater4D.tendsto_vortexFreeEnergy_of_eaten
#print axioms Aperanton.CentreFluxEater4D.tendsto_vortexFreeEnergy_of_comm
#print axioms Aperanton.CentreFluxEater4D.su2_eaten
#print axioms Aperanton.CentreFluxEater4D.su2_vortexFreeEnergy_sublinear
