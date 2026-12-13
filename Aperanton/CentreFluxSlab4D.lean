/-
  Aperanton/CentreFluxSlab4D.lean -- THE FLUX UNDER THE DEFECT ON A SLAB, AND WITH THE KERNEL'S WALK
  AT ONE COUPLING.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 33 (staked on 2026-11-17 at 11:29 EST, commit 9f3833c648), nodes SL0 to SL5.

  ONE COUPLING; EVERY GROUP.  Every statement here holds for the foil `Q₈` with its two-dimensional
  representation as it does for `SU(2)`, and each is at one coupling.  The theorems of
  `Aperanton.CentreFluxSectorTrace4D` on a kernel box are stated on `boxHalf4D L` and `boxFull4D L`;
  the kernel's walk (`Aperanton.TraceRung.kernel_box_facts`) speaks of the time `N` over the slice
  `(4N)³`, which is not a kernel box.  Here they are on a slab `cons4 L Ms`, against
  `exactAxis0Defect`.

  SL0.  `fluxSum_nonneg_of_sign`.
  SL1.  `slabNeutralDefect`, `slabNeutralDefect_nonneg`.
  SL2.  `log_one_add_fluxSum_le_of_sectors` (the inequality from its two inputs, on any two
        lattices) and `log_one_add_fluxSum_le_exactAxis0Defect`.
  SL3.  `slabFluxBracket`, `exactAxis0Defect_eq_neutral_add_flux`.
  SL4.  `ratio_double_le`, `neutral_factor_le`, `exp_exactAxis0Defect`.
  SL5.  `log_one_add_fluxSum_halfTime_le`, `ratio_boxHalf_two_mul_le`,
        `ratio_boxHalf_two_mul_le_of_bar`.

  WHAT THIS IS NOT.  Nothing here is at a coupling where the box `N` is not already under its bar:
  a bound of the flux is moved from one box to the next at ONE coupling.  `(UNB)` is not proved.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxSectorTrace4D
import Aperanton.SwapDefectTraceRung4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CentreFluxSlab4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.TraceRung

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-! ## SL0 to SL3. The slab -/

/-- **SL0**: the sum of the flux ratios of a slab is not negative, at every time side. -/
theorem fluxSum_nonneg_of_sign {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    0 ≤ fluxSum G (charPlaq G R) β (cons4 L Ms) τ := by
  unfold fluxSum
  exact Finset.sum_nonneg fun ψ _ ↦
    div_nonneg (sector_nonneg_of_sign G R hβ L Ms hτc hρ hη hmul ψ)
      (sector_zero_pos G (continuous_charPlaq G R) β (cons4 L Ms) τ).le

/-- The neutral defect of a slab: the defect of the sector of the trivial character between the
times `L` and `2 L` over one slice. -/
def slabNeutralDefect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (τ : A → Fin 4 → G) : ℝ :=
  letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  2 * Real.log (sector G (charPlaq G R) β (cons4 L Ms) τ 0) -
    Real.log (sector G (charPlaq G R) β (cons4 (2 * L) Ms) τ 0)

/-- The bracket of the flux ratios of a slab. -/
def slabFluxBracket {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (τ : A → Fin 4 → G) : ℝ :=
  letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  2 * Real.log (1 + fluxSum G (charPlaq G R) β (cons4 L Ms) τ) -
    Real.log (1 + fluxSum G (charPlaq G R) β (cons4 (2 * L) Ms) τ)

/-- **SL1**: the neutral defect of a slab is not negative. -/
theorem slabNeutralDefect_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    0 ≤ slabNeutralDefect G R β L Ms τ := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have hs := continuous_charPlaq G R
  have hpos := sector_zero_pos G hs β (cons4 (2 * L) Ms) τ
  have hle := sector_double_le_sq G R hβ L (rfl : 2 * L = 2 * L) Ms hτc hρ hη hmul
    (0 : AddChar A ℂ)
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  unfold slabNeutralDefect
  linarith

/-- **SL2, from its two inputs**: on any two lattices, if every sector of the first is not
negative and every sector of the second is at most the square of the sector of the first, the
logarithm of one plus the sum of the flux ratios of the first is at most the defect. -/
lemma log_one_add_fluxSum_le_of_sectors {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)]
    [∀ μ, NeZero (N₂ μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (τ : A → Fin 4 → G)
    (hτ0 : τ 0 = 1) (hnn : ∀ ψ : AddChar A ℂ, 0 ≤ sector G s β N₁ τ ψ)
    (hdb : ∀ ψ : AddChar A ℂ, sector G s β N₂ τ ψ ≤ (sector G s β N₁ τ ψ) ^ 2) :
    Real.log (1 + fluxSum G s β N₁ τ) ≤
      2 * Real.log (wilsonPartition4D G s β N₁) - Real.log (wilsonPartition4D G s β N₂) := by
  have hZh := wilsonPartition4D_eq_sector_mul G hs β N₁ τ hτ0
  have hs0 := sector_zero_pos G hs β N₁ τ
  have hF := one_add_fluxSum_pos G hs β N₁ τ hτ0
  have hZf_pos := wilsonPartition4D_pos G hs β N₂
  have hZh_pos := wilsonPartition4D_pos G hs β N₁
  have hZf_le : wilsonPartition4D G s β N₂ ≤
      sector G s β N₁ τ 0 * wilsonPartition4D G s β N₁ := by
    rw [← sum_sector G s β N₂ τ hτ0, ← sum_sector G s β N₁ τ hτ0, Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ ↦ ?_
    have h3 := (abs_le.mp (abs_sector_le_sector_zero G hs β N₁ τ ψ)).2
    calc sector G s β N₂ τ ψ
        ≤ (sector G s β N₁ τ ψ) ^ 2 := hdb ψ
      _ = sector G s β N₁ τ ψ * sector G s β N₁ τ ψ := sq _
      _ ≤ sector G s β N₁ τ 0 * sector G s β N₁ τ ψ := mul_le_mul_of_nonneg_right h3 (hnn ψ)
  have hlogf : Real.log (wilsonPartition4D G s β N₂) ≤
      Real.log (sector G s β N₁ τ 0) + Real.log (wilsonPartition4D G s β N₁) := by
    rw [← Real.log_mul hs0.ne' hZh_pos.ne']
    exact Real.log_le_log hZf_pos hZf_le
  have hlogh : Real.log (wilsonPartition4D G s β N₁) =
      Real.log (sector G s β N₁ τ 0) + Real.log (1 + fluxSum G s β N₁ τ) := by
    conv_lhs => rw [hZh]
    exact Real.log_mul hs0.ne' hF.ne'
  linarith

/-- **SL2, THE FLUX UNDER THE DEFECT ON A SLAB.** -/
theorem log_one_add_fluxSum_le_exactAxis0Defect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    Real.log (1 + fluxSum G (charPlaq G R) β (cons4 L Ms) τ) ≤ exactAxis0Defect G R β L Ms := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have h := log_one_add_fluxSum_le_of_sectors G (N₁ := cons4 L Ms) (N₂ := cons4 (2 * L) Ms)
    (continuous_charPlaq G R) β τ hτ0
    (fun ψ ↦ sector_nonneg_of_sign G R hβ L Ms hτc hρ hη hmul ψ)
    (fun ψ ↦ sector_double_le_sq G R hβ L (rfl : 2 * L = 2 * L) Ms hτc hρ hη hmul ψ)
  unfold exactAxis0Defect
  exact h

/-- **SL3**: the axis-0 defect of a slab is its neutral defect plus the bracket of its flux
ratios. -/
theorem exactAxis0Defect_eq_neutral_add_flux {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (τ : A → Fin 4 → G)
    (hτ0 : τ 0 = 1) :
    exactAxis0Defect G R β L Ms =
      slabNeutralDefect G R β L Ms τ + slabFluxBracket G R β L Ms τ := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have hs := continuous_charPlaq G R
  unfold exactAxis0Defect slabNeutralDefect slabFluxBracket
  rw [wilsonPartition4D_eq_sector_mul G hs β (cons4 L Ms) τ hτ0,
    wilsonPartition4D_eq_sector_mul G hs β (cons4 (2 * L) Ms) τ hτ0]
  exact log_split_of_pos _ _ _ _ (sector_zero_pos G hs β _ τ) (sector_zero_pos G hs β _ τ)
    (one_add_fluxSum_pos G hs β _ τ hτ0) (one_add_fluxSum_pos G hs β _ τ hτ0)

/-! ## SL4. The doubling of a ratio -/

/-- **SL4, the doubling of a ratio**: the ratio of a sector at the doubled time is at most the
factor of the neutral sector times the square of the ratio. -/
theorem ratio_double_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L2 Ms) τ ψ / sector G (charPlaq G R) β (cons4 L2 Ms) τ 0 ≤
      (sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 /
          sector G (charPlaq G R) β (cons4 L2 Ms) τ 0 *
        (sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
          sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 := by
  have hs := continuous_charPlaq G R
  have h0L := sector_zero_pos G hs β (cons4 L Ms) τ
  have h02 := sector_zero_pos G hs β (cons4 L2 Ms) τ
  have hdb := sector_double_le_sq G R hβ L h2 Ms hτc hρ hη hmul ψ
  have heq : (sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 /
        sector G (charPlaq G R) β (cons4 L2 Ms) τ 0 *
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ /
        sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 =
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 2 /
        sector G (charPlaq G R) β (cons4 L2 Ms) τ 0 := by
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right hdb h02.le

/-- **SL4**: the factor of the neutral sector is at most the number of the twists times the
ratio of the partition functions. -/
theorem neutral_factor_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    (sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 /
        sector G (charPlaq G R) β (cons4 L2 Ms) τ 0 ≤
      (Fintype.card A : ℝ) * ((wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 /
        wilsonPartition4D G (charPlaq G R) β (cons4 L2 Ms)) := by
  have hs := continuous_charPlaq G R
  have h0L := sector_zero_pos G hs β (cons4 L Ms) τ
  have h02 := sector_zero_pos G hs β (cons4 L2 Ms) τ
  have hZ2 := wilsonPartition4D_pos G hs β (cons4 L2 Ms)
  have hle : sector G (charPlaq G R) β (cons4 L Ms) τ 0 ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) := by
    rw [← sum_sector G (charPlaq G R) β (cons4 L Ms) τ hτ0]
    exact Finset.single_le_sum
      (f := fun ψ : AddChar A ℂ ↦ sector G (charPlaq G R) β (cons4 L Ms) τ ψ)
      (fun ψ _ ↦ sector_nonneg_of_sign G R hβ L Ms hτc hρ hη hmul ψ) (Finset.mem_univ 0)
  have hsq : (sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2 ≤
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 := pow_le_pow_left₀ h0L.le hle 2
  have hcard := wilsonPartition4D_le_card_mul_sector_zero G hs β (cons4 L2 Ms) τ hτ0
  rw [div_le_iff₀ h02]
  have hZsq : 0 ≤ (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 := sq_nonneg _
  calc (sector G (charPlaq G R) β (cons4 L Ms) τ 0) ^ 2
      ≤ (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 := hsq
    _ = (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 /
          wilsonPartition4D G (charPlaq G R) β (cons4 L2 Ms) *
          wilsonPartition4D G (charPlaq G R) β (cons4 L2 Ms) := by
        field_simp
    _ ≤ (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 /
          wilsonPartition4D G (charPlaq G R) β (cons4 L2 Ms) *
          ((Fintype.card A : ℝ) * sector G (charPlaq G R) β (cons4 L2 Ms) τ 0) :=
        mul_le_mul_of_nonneg_left hcard (div_nonneg hZsq hZ2.le)
    _ = (Fintype.card A : ℝ) * ((wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 /
          wilsonPartition4D G (charPlaq G R) β (cons4 L2 Ms)) *
          sector G (charPlaq G R) β (cons4 L2 Ms) τ 0 := by ring

/-- The exponential of the axis-0 defect is the ratio of the partition functions. -/
theorem exp_exactAxis0Defect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L]
    {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    Real.exp (exactAxis0Defect G R β L Ms) =
      (wilsonPartition4D G (charPlaq G R) β (cons4 L Ms)) ^ 2 /
        wilsonPartition4D G (charPlaq G R) β (cons4 L2 Ms) := by
  subst h2
  have hs := continuous_charPlaq G R
  have h1 := wilsonPartition4D_pos G hs β (cons4 L Ms)
  have h2' := wilsonPartition4D_pos G hs β (cons4 (2 * L) Ms)
  unfold exactAxis0Defect
  rw [Real.exp_sub, Real.exp_log h2', two_mul, Real.exp_add, Real.exp_log h1, sq]

/-! ## SL5. With the kernel's walk, at one coupling -/

lemma boxHalf4D_two_mul_eq_cons4 (N : ℕ) : boxHalf4D (2 * N) = cons4 (2 * N) (slice4 N) := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · rfl
  · have h : boxHalf4D (2 * N) (Fin.succ a) = 2 * (2 * N) := by
      fin_cases a <;> rfl
    rw [h]
    show 2 * (2 * N) = 4 * N
    ring

/-- **SL5 (a)**: the logarithm of one plus the sum of the flux ratios at the time `N` over the
slice `(4N)³` is at most `q0_4d` of the defect of the box `N`. -/
theorem log_one_add_fluxSum_halfTime_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hq1 : SwapDefectChain.q1_3d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2) :
    Real.log (1 + fluxSum G (charPlaq G R) β (cons4 N (slice4 N)) τ) ≤
      SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
  (log_one_add_fluxSum_le_exactAxis0Defect G R hβ N (slice4 N) hτ0 hτc hρ hη hmul).trans
    ((kernel_box_facts G R hβ N).2.2 hq1)

open Classical in
/-- **SL5 (b)**: a flux ratio of the half box of side `2N` from the defect of the box `N`, at one
coupling. -/
theorem ratio_boxHalf_two_mul_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {N2 : ℕ} [NeZero N2] (hN2 : N2 = 2 * N)
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hq1 : SwapDefectChain.q1_3d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2)
    (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (boxHalf4D N2) τ ψ / sector G (charPlaq G R) β (boxHalf4D N2) τ 0 ≤
      (Fintype.card A : ℝ) *
          Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) *
        (Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) - 1) ^ 2 := by
  subst hN2
  have hs := continuous_charPlaq G R
  set q := SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) with hq
  rw [sector_congr_sides G (boxHalf4D_two_mul_eq_cons4 N) (charPlaq G R) β τ ψ,
    sector_congr_sides G (boxHalf4D_two_mul_eq_cons4 N) (charPlaq G R) β τ 0]
  have h4 := ratio_double_le G R hβ N (rfl : 2 * N = 2 * N) (slice4 N) hτc hρ hη hmul ψ
  have hAq : exactAxis0Defect G R β N (slice4 N) ≤ q := (kernel_box_facts G R hβ N).2.2 hq1
  have hfac : (sector G (charPlaq G R) β (cons4 N (slice4 N)) τ 0) ^ 2 /
      sector G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) τ 0 ≤
      (Fintype.card A : ℝ) * Real.exp q := by
    have h := neutral_factor_le G R hβ N (L2 := 2 * N) (slice4 N) hτ0 hτc hρ hη hmul
    rw [← exp_exactAxis0Defect G R β N (rfl : 2 * N = 2 * N) (slice4 N)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAq) (Nat.cast_nonneg _))
  have h0N := sector_zero_pos G hs β (cons4 N (slice4 N)) τ
  have hrN0 : 0 ≤ sector G (charPlaq G R) β (cons4 N (slice4 N)) τ ψ /
      sector G (charPlaq G R) β (cons4 N (slice4 N)) τ 0 :=
    div_nonneg (sector_nonneg_of_sign G R hβ N (slice4 N) hτc hρ hη hmul ψ) h0N.le
  have hF := log_one_add_fluxSum_halfTime_le G R hβ N hτ0 hτc hρ hη hmul hq1
  have hFpos := one_add_fluxSum_pos G hs β (cons4 N (slice4 N)) τ hτ0
  have hF2 : 1 + fluxSum G (charPlaq G R) β (cons4 N (slice4 N)) τ ≤ Real.exp q :=
    (Real.log_le_iff_le_exp hFpos).mp hF
  have hterm : sector G (charPlaq G R) β (cons4 N (slice4 N)) τ ψ /
      sector G (charPlaq G R) β (cons4 N (slice4 N)) τ 0 ≤
      fluxSum G (charPlaq G R) β (cons4 N (slice4 N)) τ := by
    unfold fluxSum
    exact Finset.single_le_sum
      (f := fun φ : AddChar A ℂ ↦ sector G (charPlaq G R) β (cons4 N (slice4 N)) τ φ /
        sector G (charPlaq G R) β (cons4 N (slice4 N)) τ 0)
      (fun φ _ ↦ div_nonneg (sector_nonneg_of_sign G R hβ N (slice4 N) hτc hρ hη hmul φ) h0N.le)
      (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩)
  have hrN : sector G (charPlaq G R) β (cons4 N (slice4 N)) τ ψ /
      sector G (charPlaq G R) β (cons4 N (slice4 N)) τ 0 ≤ Real.exp q - 1 := by linarith
  have hsq := pow_le_pow_left₀ hrN0 hrN 2
  have hfac0 : 0 ≤ (Fintype.card A : ℝ) * Real.exp q :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos q).le
  exact h4.trans (mul_le_mul hfac hsq (sq_nonneg _) hfac0)

open Classical in
/-- **SL5**: where the box `N` is under the bar `1/900`, every flux ratio of the half box of side
`2N` is at most `card A · exp (9/1000) · (exp (9/1000) - 1)²`, at the same coupling. -/
theorem ratio_boxHalf_two_mul_le_of_bar {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {N2 : ℕ} [NeZero N2] (hN2 : N2 = 2 * N)
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hbar : swapDefect4D G (charPlaq G R) β N ≤ 1 / 900)
    (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (boxHalf4D N2) τ ψ / sector G (charPlaq G R) β (boxHalf4D N2) τ 0 ≤
      (Fintype.card A : ℝ) * Real.exp (9 / 1000) * (Real.exp (9 / 1000) - 1) ^ 2 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_bar hA0 hbar
  have h := ratio_boxHalf_two_mul_le G R hβ N hN2 hτ0 hτc hρ hη hmul hq1 ψ hψ
  have hq_nn : 0 ≤ SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N) :=
    (kernel_box_facts G R hβ N).2.1.trans ((kernel_box_facts G R hβ N).2.2 hq1)
  have he : Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) ≤
      Real.exp (9 / 1000) := Real.exp_le_exp.mpr hq0
  have he1 : 1 ≤ Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) :=
    Real.one_le_exp hq_nn
  have hsq : (Real.exp (SwapDefectChain.q0_4d (swapDefect4D G (charPlaq G R) β N)) - 1) ^ 2 ≤
      (Real.exp (9 / 1000) - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hc : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left he hc) hsq (sq_nonneg _)
    (mul_nonneg hc (Real.exp_pos _).le))

end

end Aperanton.CentreFluxSlab4D

#print axioms Aperanton.CentreFluxSlab4D.fluxSum_nonneg_of_sign
#print axioms Aperanton.CentreFluxSlab4D.slabNeutralDefect_nonneg
#print axioms Aperanton.CentreFluxSlab4D.log_one_add_fluxSum_le_exactAxis0Defect
#print axioms Aperanton.CentreFluxSlab4D.exactAxis0Defect_eq_neutral_add_flux
#print axioms Aperanton.CentreFluxSlab4D.ratio_double_le
#print axioms Aperanton.CentreFluxSlab4D.neutral_factor_le
#print axioms Aperanton.CentreFluxSlab4D.log_one_add_fluxSum_halfTime_le
#print axioms Aperanton.CentreFluxSlab4D.ratio_boxHalf_two_mul_le
#print axioms Aperanton.CentreFluxSlab4D.ratio_boxHalf_two_mul_le_of_bar
