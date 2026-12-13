/-
  Aperanton/OneLinkSubEquipartition4D.lean -- AT ONE LINK OF THE WILSON MEASURE OF SU(2):
  `β · E[(squared force) / (N + η + A)] ≤ dim 𝔤 / (2 d)`, AT EVERY REAL COUPLING AND EVERY
  `η > 0`; FOR EVERY SIMPLE GROUP WHOSE TANGENT SPACE SQUARES TO SCALARS.

  The page: DOCS/III-OS-RESCALED-SCHEDULE-AND-FINE-FIBRE-4D-PREREGISTRATION.md, section 6
  (staked at b644db56c8, before any line of this file).  Lane PRELIM, a fork of seat iii-5e,
  2026-11-20.

  `A = stapleSumRange L e₀` is the sum of the plaquette function over the plaquettes of a link,
  `forceSq L e₀` the sum of the squared forces over the kernel's orthonormal basis of the Lie
  algebra, `stapleAbsMax L e₀` the maximum of `|A|` over the values of the link.

   SE1  `multiplier_force_identity_along`: the Schwinger–Dyson identity of the link at
        `F = force / (c + A)`, for a continuous `c` that does not change along the
        one-parameter subgroup, with `c + A > 0`.
   SE2  `multiplier_force_identity`: summed over the basis,
        `β E[S / D] = (k / d) E[A / D] + E[S / D²]`, `D = c + A`.
   SE3  `subEquipartition_of_identity`: for every compact group and free functions `S`, `A`,
        `Nn` with `|A| ≤ Nn`, `S ≤ c₀ (Nn² − A²)`, `2 c₀ ≤ κ`: from
        `β E[S / D] ≤ κ E[A / D] + E[S / D²]` (`D = Nn + η + A`), `β E[S / D] ≤ κ / 2`.
   SE4  `stapleAbsMax`: continuous, invariant under the moves of the link, at least `|A|`.
   SE5  `linkCurvAlong_eq_of_clifford`, `clifford_bound_along`, `forceSq_le_of_clifford`: when
        `X · X = −(c₀ ‖X‖²) · 1` on the tangent space, the second derivative of the staple sum
        is `−c₀ ‖X‖²` times it, and `forceSq ≤ c₀ (stapleAbsMax² − A²)`.
   SE6  `subEquipartition_of_clifford`: the closing inequality.
   SE7  `two_by_two_skew_traceless_sq`, `su2_tangent_sq`, `su2_subEquipartition`: SU(2) with its
        fundamental carrier is such a group, with `c₀ = 1/2`.

  SE1, SE2, SE4 hold for every simple group and SE3 for every compact group.  The hypothesis
  of SE5 and SE6 is the one statement that is not true of every group.

  WHAT IS NOT PROVED.  The value `lieDim = 3` for SU(2) (the bound is stated with `lieDim`);
  the statement for the circle (argued on the page, not here); the version in the fibre of a
  block step; (UNB); `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.KillingBasisForceIdentity4D
import Aperanton.CompactSimpleGaugeData4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Finset
open scoped Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.KillingBasisForceIdentity4D

namespace Aperanton.OneLinkSubEquipartition4D

noncomputable section

/-! ## Part 1. Real numbers -/

private lemma cancel_sq {x S D : ℝ} (hD : D ≠ 0) :
    (x * D - S) / D ^ 2 = x / D - S / D ^ 2 := by
  rw [sub_div, pow_two, mul_div_mul_right _ _ hD]

private lemma sum_quotient_rule {ι : Type*} (s : Finset ι) (cv f : ι → ℝ) (D β : ℝ) :
    ∑ a ∈ s, ((cv a * D - f a * f a) / D ^ 2 + f a / D * (β * f a)) =
      ((∑ a ∈ s, cv a) * D - ∑ a ∈ s, f a ^ 2) / D ^ 2 + β * ((∑ a ∈ s, f a ^ 2) / D) := by
  have h1 : ∀ a ∈ s, (cv a * D - f a * f a) / D ^ 2 + f a / D * (β * f a) =
      cv a * (D / D ^ 2) - f a ^ 2 * (1 / D ^ 2) + f a ^ 2 * (β / D) := fun a _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- The pointwise inequality of SE3. -/
private lemma pointwise_bound {n a x c₀ κ η : ℝ} (hη : 0 < η) (hκ : 2 * c₀ ≤ κ)
    (hc₀ : 0 ≤ c₀) (han : |a| ≤ n) (hx : x ≤ c₀ * (n ^ 2 - a ^ 2)) :
    κ * (a / (n + η + a)) + x / (n + η + a) ^ 2 ≤ κ / 2 := by
  have h1 := abs_le.mp han
  have hD : 0 < n + η + a := by linarith [h1.1]
  have hna : 0 ≤ n - a := by linarith [h1.2]
  have hx2 : x ≤ c₀ * (n - a) * (n + η + a) := by
    have h3 : 0 ≤ c₀ * (n - a) * η := mul_nonneg (mul_nonneg hc₀ hna) hη.le
    nlinarith [hx, h3]
  have e1 : x / (n + η + a) ^ 2 ≤ c₀ * (n - a) / (n + η + a) := by
    rw [div_le_div_iff₀ (pow_pos hD 2) hD]
    calc x * (n + η + a) ≤ c₀ * (n - a) * (n + η + a) * (n + η + a) :=
          mul_le_mul_of_nonneg_right hx2 hD.le
      _ = c₀ * (n - a) * (n + η + a) ^ 2 := by ring
  have e2 : κ * (a / (n + η + a)) + c₀ * (n - a) / (n + η + a) ≤ κ / 2 := by
    rw [← mul_div_assoc, ← add_div, div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 2)]
    have h4 : 0 ≤ (κ - 2 * c₀) * (n - a) := mul_nonneg (sub_nonneg.mpr hκ) hna
    have h5 : 0 ≤ κ * η := mul_nonneg (by linarith) hη.le
    nlinarith [h4, h5]
  linarith

/-! ## Part 2. SE3: the inequality from the identity, the functions free -/

/-- **SE3.**  For a compact group and continuous functions `S`, `A`, `Nn` of the configuration
with `|A| ≤ Nn` and `S ≤ c₀ (Nn² − A²)`, constants `0 ≤ c₀`, `2 c₀ ≤ κ`, `0 < η`: if
`β E[S / D] ≤ κ E[A / D] + E[S / D²]` with `D = Nn + η + A`, then `β E[S / D] ≤ κ / 2`. -/
theorem subEquipartition_of_identity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {S A Nn : (Link4D N → G) → ℝ}
    (hS : Continuous S) (hA : Continuous A) (hNn : Continuous Nn) {c₀ κ η : ℝ}
    (hη : 0 < η) (hκ : 2 * c₀ ≤ κ) (hc₀ : 0 ≤ c₀) (hAN : ∀ U, |A U| ≤ Nn U)
    (hSle : ∀ U, S U ≤ c₀ * (Nn U ^ 2 - A U ^ 2))
    (hid : β * ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U)) ≤
      κ * ymExpect4D G s β N (fun U ↦ A U / (Nn U + η + A U)) +
        ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U) ^ 2)) :
    β * ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U)) ≤ κ / 2 := by
  have hDpos : ∀ U, 0 < Nn U + η + A U := fun U ↦ by
    have h1 := abs_le.mp (hAN U)
    linarith [h1.1]
  have hDc : Continuous fun U : Link4D N → G ↦ Nn U + η + A U :=
    (hNn.add continuous_const).add hA
  have hcA : Continuous fun U : Link4D N → G ↦ A U / (Nn U + η + A U) :=
    hA.div hDc fun U ↦ (hDpos U).ne'
  have hcS2 : Continuous fun U : Link4D N → G ↦ S U / (Nn U + η + A U) ^ 2 :=
    hS.div (hDc.pow 2) fun U ↦ (pow_pos (hDpos U) 2).ne'
  have e1 : ymExpect4D G s β N
        (fun U ↦ κ * (A U / (Nn U + η + A U)) + S U / (Nn U + η + A U) ^ 2) =
      ymExpect4D G s β N (fun U ↦ κ * (A U / (Nn U + η + A U))) +
        ymExpect4D G s β N (fun U ↦ S U / (Nn U + η + A U) ^ 2) :=
    ymExpect4D_add G hs β N (continuous_const.mul hcA) hcS2
  have e2 : ymExpect4D G s β N (fun U ↦ κ * (A U / (Nn U + η + A U))) =
      κ * ymExpect4D G s β N (fun U ↦ A U / (Nn U + η + A U)) :=
    ymExpect4D_const_mul G s β N κ _
  have e3 : ymExpect4D G s β N
        (fun U ↦ κ * (A U / (Nn U + η + A U)) + S U / (Nn U + η + A U) ^ 2) ≤
      ymExpect4D G s β N (fun _ ↦ κ / 2) :=
    ymExpect4D_mono G hs β N ((continuous_const.mul hcA).add hcS2) continuous_const
      fun U ↦ pointwise_bound hη hκ hc₀ (hAN U) (hSle U)
  rw [ymExpect4D_const G hs β N (κ / 2), e1, e2] at e3
  linarith

/-! ## Part 3. SE4: the maximum of the staple sum over the link -/

/-- `linkMul` is continuous in the pair of the configuration and the group element. -/
theorem continuous_linkMul_joint {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] {N : Fin 4 → ℕ} (e₀ : Link4D N) :
    Continuous fun p : (Link4D N → G') × G' ↦ linkMul e₀ p.2 p.1 := by
  refine continuous_pi fun e ↦ ?_
  unfold linkMul
  split_ifs
  · exact continuous_snd.mul ((continuous_apply e).comp continuous_fst)
  · exact (continuous_apply e).comp continuous_fst

/-- **SE4.**  The maximum of `|staple sum|` over the values of the link `e₀`. -/
def stapleAbsMax {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) (U : Link4D N → carrierRange L) : ℝ :=
  sSup ((fun g : carrierRange L ↦ |stapleSumRange L e₀ (linkMul e₀ g U)|) '' Set.univ)

theorem continuous_absStaple_joint {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) :
    Continuous fun p : (Link4D N → carrierRange L) × carrierRange L ↦
      |stapleSumRange L e₀ (linkMul e₀ p.2 p.1)| :=
  continuous_abs.comp ((continuous_stapleSumRange L e₀).comp (continuous_linkMul_joint e₀))

theorem continuous_stapleAbsMax {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) :
    Continuous (stapleAbsMax L e₀) :=
  IsCompact.continuous_sSup
    (f := fun (U : Link4D N → carrierRange L) (g : carrierRange L) ↦
      |stapleSumRange L e₀ (linkMul e₀ g U)|)
    isCompact_univ (continuous_absStaple_joint L e₀)

theorem abs_stapleSumRange_linkMul_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (g : carrierRange L)
    (U : Link4D N → carrierRange L) :
    |stapleSumRange L e₀ (linkMul e₀ g U)| ≤ stapleAbsMax L e₀ U := by
  have hlm : Continuous fun g' : carrierRange L ↦ linkMul e₀ g' U := by
    refine continuous_pi fun e ↦ ?_
    unfold linkMul
    split_ifs
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  have hc : Continuous fun g' : carrierRange L ↦ |stapleSumRange L e₀ (linkMul e₀ g' U)| :=
    continuous_abs.comp ((continuous_stapleSumRange L e₀).comp hlm)
  have hbdd : BddAbove
      ((fun g' : carrierRange L ↦ |stapleSumRange L e₀ (linkMul e₀ g' U)|) '' Set.univ) :=
    (isCompact_univ.image hc).bddAbove
  have hmem : |stapleSumRange L e₀ (linkMul e₀ g U)| ∈
      (fun g' : carrierRange L ↦ |stapleSumRange L e₀ (linkMul e₀ g' U)|) '' Set.univ :=
    ⟨g, Set.mem_univ g, rfl⟩
  unfold stapleAbsMax
  exact le_csSup hbdd hmem

theorem abs_stapleSumRange_le_stapleAbsMax {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    |stapleSumRange L e₀ U| ≤ stapleAbsMax L e₀ U := by
  have h := abs_stapleSumRange_linkMul_le L e₀ 1 U
  rwa [linkMul_one_eq] at h

theorem stapleAbsMax_linkMul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (c : carrierRange L)
    (U : Link4D N → carrierRange L) :
    stapleAbsMax L e₀ (linkMul e₀ c U) = stapleAbsMax L e₀ U := by
  have hset :
      (fun g : carrierRange L ↦
        |stapleSumRange L e₀ (linkMul e₀ g (linkMul e₀ c U))|) '' Set.univ =
      (fun g : carrierRange L ↦ |stapleSumRange L e₀ (linkMul e₀ g U)|) '' Set.univ := by
    ext x
    constructor
    · rintro ⟨g, -, hg⟩
      refine ⟨g * c, Set.mem_univ _, ?_⟩
      rw [← hg]
      change |stapleSumRange L e₀ (linkMul e₀ (g * c) U)| =
        |stapleSumRange L e₀ (linkMul e₀ g (linkMul e₀ c U))|
      rw [LinkForceSchwingerDyson4D.linkMul_linkMul]
    · rintro ⟨g, -, hg⟩
      refine ⟨g * c⁻¹, Set.mem_univ _, ?_⟩
      rw [← hg]
      change |stapleSumRange L e₀ (linkMul e₀ (g * c⁻¹) (linkMul e₀ c U))| =
        |stapleSumRange L e₀ (linkMul e₀ g U)|
      rw [LinkForceSchwingerDyson4D.linkMul_linkMul, inv_mul_cancel_right]
  unfold stapleAbsMax
  rw [hset]

/-! ## Part 4. SE1 and SE2: the multiplier form of the force identity -/

/-- The sum of the squared forces at a link over the kernel's basis of the Lie algebra. -/
def forceSq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) (U : Link4D N → carrierRange L) : ℝ :=
  ∑ a, linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2

theorem continuous_forceSq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) :
    Continuous (forceSq L e₀) :=
  continuous_finsetSum _ fun a _ ↦
    (continuous_linkForceAlong L hN e₀ (canonicalLieBasis L a)).pow 2

/-- The staple sum along a one-parameter move of the link has the force as its derivative. -/
theorem hasDerivAt_stapleSumRange_flow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) (U : Link4D N → carrierRange L) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U))
      (linkForceAlong L X e₀ (linkMul e₀ (oneParam L X t) U)) t := by
  unfold stapleSumRange linkForceAlong
  refine HasDerivAt.fun_sum fun p hp ↦ ?_
  obtain ⟨V, -, -, hV⟩ := exists_plaq_form L hN e₀ hp
  obtain ⟨h1, h2, -, -⟩ := hV X U t
  rw [h2]
  exact h1

/-- The force along a one-parameter move of the link has the second derivative as its
derivative. -/
theorem hasDerivAt_linkForceAlong_flow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) (U : Link4D N → carrierRange L) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U))
      (linkCurvAlong L X e₀ (linkMul e₀ (oneParam L X t) U)) t := by
  unfold linkForceAlong linkCurvAlong
  refine HasDerivAt.fun_sum fun p hp ↦ ?_
  obtain ⟨V, -, -, hV⟩ := exists_plaq_form L hN e₀ hp
  obtain ⟨-, -, h3, h4⟩ := hV X U t
  rw [h4]
  exact h3

theorem abs_linkForceAlong_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) (U : Link4D N → carrierRange L) :
    |linkForceAlong L X e₀ U| ≤ ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum X.1 := by
  unfold linkForceAlong
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ linkStaplePlaquettes N e₀, |plaqD1 L X e₀ p U|
      ≤ ∑ _p ∈ linkStaplePlaquettes N e₀, entrySum X.1 :=
        Finset.sum_le_sum fun p hp ↦ abs_plaqD1_le L hN e₀ hp X _
    _ = ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum X.1 := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem abs_linkCurvAlong_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X : rangeTangent L) (U : Link4D N → carrierRange L) :
    |linkCurvAlong L X e₀ U| ≤
      ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum (X.1 * X.1) := by
  unfold linkCurvAlong
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ linkStaplePlaquettes N e₀, |plaqD2 L X e₀ p U|
      ≤ ∑ _p ∈ linkStaplePlaquettes N e₀, entrySum (X.1 * X.1) :=
        Finset.sum_le_sum fun p hp ↦ abs_plaqD2_le L hN e₀ hp X _
    _ = ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum (X.1 * X.1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **SE1. THE MULTIPLIER FORM OF THE FORCE IDENTITY ALONG ONE TANGENT VECTOR.**  For a
continuous `c` that does not change along the one-parameter subgroup of `X` at the link, with
`c + A > 0`: the Schwinger–Dyson identity at `F = force / (c + A)`. -/
theorem multiplier_force_identity_along {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ)
    (X : rangeTangent L) {c : (Link4D N → carrierRange L) → ℝ} (hc : Continuous c)
    (hinv : ∀ (t : ℝ) (U : Link4D N → carrierRange L),
      c (linkMul e₀ (oneParam L X t) U) = c U)
    (hpos : ∀ U, 0 < c U + stapleSumRange L e₀ U) :
    ymExpect4D (carrierRange L) (matrixPlaq L) β N (fun U ↦
      (linkCurvAlong L X e₀ U * (c U + stapleSumRange L e₀ U) -
          linkForceAlong L X e₀ U * linkForceAlong L X e₀ U) /
        (c U + stapleSumRange L e₀ U) ^ 2 +
      linkForceAlong L X e₀ U / (c U + stapleSumRange L e₀ U) *
        (β * linkForceAlong L X e₀ U)) = 0 := by
  have hs := continuous_matrixPlaq L
  have hFc := continuous_linkForceAlong L hN e₀ X
  have hCc := continuous_linkCurvAlong L hN e₀ X
  have hDc : Continuous fun U : Link4D N → carrierRange L ↦ c U + stapleSumRange L e₀ U :=
    hc.add (continuous_stapleSumRange L e₀)
  have hFq : Continuous fun U : Link4D N → carrierRange L ↦
      linkForceAlong L X e₀ U / (c U + stapleSumRange L e₀ U) :=
    hFc.div hDc fun U ↦ (hpos U).ne'
  have hdFq : Continuous fun U : Link4D N → carrierRange L ↦
      (linkCurvAlong L X e₀ U * (c U + stapleSumRange L e₀ U) -
          linkForceAlong L X e₀ U * linkForceAlong L X e₀ U) /
        (c U + stapleSumRange L e₀ U) ^ 2 :=
    ((hCc.mul hDc).sub (hFc.mul hFc)).div (hDc.pow 2) fun U ↦ (pow_pos (hpos U) 2).ne'
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hDc.continuousOn
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = c u₀ + stapleSumRange L e₀ u₀ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact hpos u₀
  have hmle : ∀ U : Link4D N → carrierRange L, m ≤ c U + stapleSumRange L e₀ U := fun U ↦ by
    rw [hmdef]
    exact hu₀ (Set.mem_univ U)
  have hcpt : IsCompact (Set.univ : Set (Link4D N → carrierRange L)) := isCompact_univ
  obtain ⟨Dmax, hDmax⟩ := hcpt.exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℝ, Kf = ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum X.1 :=
    ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ,
      Kc = ((linkStaplePlaquettes N e₀).card : ℝ) * entrySum (X.1 * X.1) := ⟨_, rfl⟩
  have hfb : ∀ U : Link4D N → carrierRange L, |linkForceAlong L X e₀ U| ≤ Kf := fun U ↦ by
    rw [hKf]
    exact abs_linkForceAlong_le L hN e₀ X U
  have hcb : ∀ U : Link4D N → carrierRange L, |linkCurvAlong L X e₀ U| ≤ Kc := fun U ↦ by
    rw [hKc]
    exact abs_linkCurvAlong_le L hN e₀ X U
  have hFd : ∀ (U : Link4D N → carrierRange L) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ∃ dFt : ℝ,
        HasDerivAt (fun τ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U) /
          (c (linkMul e₀ (oneParam L X τ) U) +
            stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U))) dFt t ∧
        |dFt| ≤ (Kc * Dmax + Kf * Kf) / m ^ 2 ∧
        (t = 0 → dFt = (linkCurvAlong L X e₀ U * (c U + stapleSumRange L e₀ U) -
          linkForceAlong L X e₀ U * linkForceAlong L X e₀ U) /
            (c U + stapleSumRange L e₀ U) ^ 2) := by
    intro U t _
    have hinvt : c (linkMul e₀ (oneParam L X t) U) = c U := hinv t U
    have hdpos : 0 < c U + stapleSumRange L e₀ (linkMul e₀ (oneParam L X t) U) := by
      rw [← hinvt]
      exact hpos _
    have hnum := hasDerivAt_linkForceAlong_flow L hN e₀ X U t
    have hden : HasDerivAt
        (fun τ : ℝ ↦ c U + stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U))
        (linkForceAlong L X e₀ (linkMul e₀ (oneParam L X t) U)) t :=
      (hasDerivAt_stapleSumRange_flow L hN e₀ X U t).const_add (c U)
    have hq : HasDerivAt
        (fun τ : ℝ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U) /
          (c U + stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U)))
        ((linkCurvAlong L X e₀ (linkMul e₀ (oneParam L X t) U) *
            (c U + stapleSumRange L e₀ (linkMul e₀ (oneParam L X t) U)) -
          linkForceAlong L X e₀ (linkMul e₀ (oneParam L X t) U) *
            linkForceAlong L X e₀ (linkMul e₀ (oneParam L X t) U)) /
          (c U + stapleSumRange L e₀ (linkMul e₀ (oneParam L X t) U)) ^ 2) t :=
      hnum.div hden hdpos.ne'
    obtain ⟨W, hW⟩ : ∃ W : Link4D N → carrierRange L, W = linkMul e₀ (oneParam L X t) U :=
      ⟨_, rfl⟩
    rw [← hW] at hq hdpos hinvt
    have hfun : (fun τ : ℝ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U) /
          (c (linkMul e₀ (oneParam L X τ) U) +
            stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U))) =
        fun τ : ℝ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U) /
          (c U + stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U)) := by
      funext τ
      rw [hinv τ U]
    refine ⟨(linkCurvAlong L X e₀ W * (c U + stapleSumRange L e₀ W) -
        linkForceAlong L X e₀ W * linkForceAlong L X e₀ W) /
          (c U + stapleSumRange L e₀ W) ^ 2, ?_, ?_, ?_⟩
    · rw [hfun]
      exact hq
    · have hd1 : m ≤ c U + stapleSumRange L e₀ W := by
        rw [← hinvt]
        exact hmle W
      have hd2 : |c U + stapleSumRange L e₀ W| ≤ Dmax := by
        rw [← hinvt, ← Real.norm_eq_abs]
        exact hDmax W (Set.mem_univ W)
      have hnumb : |linkCurvAlong L X e₀ W * (c U + stapleSumRange L e₀ W) -
          linkForceAlong L X e₀ W * linkForceAlong L X e₀ W| ≤ Kc * Dmax + Kf * Kf := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (hcb W) hd2 (abs_nonneg _) ((abs_nonneg _).trans (hcb W)))
          (mul_le_mul (hfb W) (hfb W) (abs_nonneg _) ((abs_nonneg _).trans (hfb W)))
      rw [le_div_iff₀ (pow_pos hm 2)]
      calc |(linkCurvAlong L X e₀ W * (c U + stapleSumRange L e₀ W) -
              linkForceAlong L X e₀ W * linkForceAlong L X e₀ W) /
                (c U + stapleSumRange L e₀ W) ^ 2| * m ^ 2
          ≤ |(linkCurvAlong L X e₀ W * (c U + stapleSumRange L e₀ W) -
              linkForceAlong L X e₀ W * linkForceAlong L X e₀ W) /
                (c U + stapleSumRange L e₀ W) ^ 2| * (c U + stapleSumRange L e₀ W) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hd1 2) (abs_nonneg _)
        _ = |linkCurvAlong L X e₀ W * (c U + stapleSumRange L e₀ W) -
              linkForceAlong L X e₀ W * linkForceAlong L X e₀ W| := by
            rw [abs_div, abs_of_pos (pow_pos hdpos 2),
              div_mul_cancel₀ _ (pow_pos hdpos 2).ne']
        _ ≤ Kc * Dmax + Kf * Kf := hnumb
    · intro h0
      rw [hW, h0, oneParam_zero, linkMul_one_eq]
  have hsd : ∀ (U : Link4D N → carrierRange L) (p : Plaquette4D N),
      p ∈ linkStaplePlaquettes N e₀ → ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ∃ dst : ℝ, HasDerivAt (fun τ ↦ matrixPlaq L
          (plaquetteHolonomy4D (linkMul e₀ (oneParam L X τ) U) p)) dst t ∧
        |dst| ≤ entrySum X.1 ∧ (t = 0 → dst = plaqD1 L X e₀ p U) := by
    intro U p hp t _
    obtain ⟨V, -, -, hV⟩ := exists_plaq_form L hN e₀ hp
    obtain ⟨h1, h2, -, -⟩ := hV X U t
    refine ⟨plaqD1 L X e₀ p (linkMul e₀ (oneParam L X t) U), ?_,
      abs_plaqD1_le L hN e₀ hp X _, ?_⟩
    · rw [h2]
      exact h1
    · intro h0
      rw [h0, oneParam_zero, linkMul_one_eq]
  exact ymExpect4D_linkMul_schwingerDyson_infinitesimal (carrierRange L) (N := N) hs β e₀
    (oneParam L X) (oneParam_zero L X) hFq hdFq
    (fun p U ↦ plaqD1 L X e₀ p U)
    (fun p hp ↦ continuous_plaqD1 L hN e₀ hp X)
    one_pos hFd hsd
    (fun t ↦ (continuous_wilsonBoltzmann4D (carrierRange L) hs β).mul
      ((hFq.comp (LinkForceSchwingerDyson4D.continuous_linkMul_config e₀ (oneParam L X t))).mul
        (Real.continuous_exp.comp
          (LinkForceSchwingerDyson4D.continuous_linkMulDeltaAction_config hs β e₀
            (oneParam L X t)))))

/-- **SE2. THE MULTIPLIER FORM OF THE FORCE IDENTITY, SUMMED OVER THE BASIS.**
`β E[S / D] = (k / d) E[A / D] + E[S / D²]` with `D = c + A`. -/
theorem multiplier_force_identity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ)
    {c : (Link4D N → carrierRange L) → ℝ} (hc : Continuous c)
    (hinv : ∀ (X : rangeTangent L) (t : ℝ) (U : Link4D N → carrierRange L),
      c (linkMul e₀ (oneParam L X t) U) = c U)
    (hpos : ∀ U, 0 < c U + stapleSumRange L e₀ U) :
    β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) =
      ((lieDim L : ℝ) / (L.repDim : ℝ)) * ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U)) +
        ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2) := by
  have hs := continuous_matrixPlaq L
  have hAc := continuous_stapleSumRange L e₀ (N := N)
  have hSc := continuous_forceSq L hN e₀
  have hDc : Continuous fun U : Link4D N → carrierRange L ↦ c U + stapleSumRange L e₀ U :=
    hc.add hAc
  have hcS : Continuous fun U : Link4D N → carrierRange L ↦
      forceSq L e₀ U / (c U + stapleSumRange L e₀ U) := hSc.div hDc fun U ↦ (hpos U).ne'
  have hcA : Continuous fun U : Link4D N → carrierRange L ↦
      stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U) :=
    hAc.div hDc fun U ↦ (hpos U).ne'
  have hcS2 : Continuous fun U : Link4D N → carrierRange L ↦
      forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2 :=
    hSc.div (hDc.pow 2) fun U ↦ (pow_pos (hpos U) 2).ne'
  have hterm : ∀ a, Continuous fun U : Link4D N → carrierRange L ↦
      (linkCurvAlong L (canonicalLieBasis L a) e₀ U * (c U + stapleSumRange L e₀ U) -
          linkForceAlong L (canonicalLieBasis L a) e₀ U *
            linkForceAlong L (canonicalLieBasis L a) e₀ U) /
        (c U + stapleSumRange L e₀ U) ^ 2 +
      linkForceAlong L (canonicalLieBasis L a) e₀ U / (c U + stapleSumRange L e₀ U) *
        (β * linkForceAlong L (canonicalLieBasis L a) e₀ U) := fun a ↦
    ((((continuous_linkCurvAlong L hN e₀ _).mul hDc).sub
      ((continuous_linkForceAlong L hN e₀ _).mul (continuous_linkForceAlong L hN e₀ _))).div
        (hDc.pow 2) fun U ↦ (pow_pos (hpos U) 2).ne').add
      (((continuous_linkForceAlong L hN e₀ _).div hDc fun U ↦ (hpos U).ne').mul
        (continuous_const.mul (continuous_linkForceAlong L hN e₀ _)))
  have hsum0 : ∑ a, ymExpect4D (carrierRange L) (matrixPlaq L) β N (fun U ↦
      (linkCurvAlong L (canonicalLieBasis L a) e₀ U * (c U + stapleSumRange L e₀ U) -
          linkForceAlong L (canonicalLieBasis L a) e₀ U *
            linkForceAlong L (canonicalLieBasis L a) e₀ U) /
        (c U + stapleSumRange L e₀ U) ^ 2 +
      linkForceAlong L (canonicalLieBasis L a) e₀ U / (c U + stapleSumRange L e₀ U) *
        (β * linkForceAlong L (canonicalLieBasis L a) e₀ U)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦
      multiplier_force_identity_along L hN e₀ β (canonicalLieBasis L a) hc (hinv _) hpos
  rw [← Peristrophe.ymExpect4D_sum hs β Finset.univ _ (fun a _ ↦ hterm a)] at hsum0
  have hpt : (fun U : Link4D N → carrierRange L ↦ ∑ a,
      ((linkCurvAlong L (canonicalLieBasis L a) e₀ U * (c U + stapleSumRange L e₀ U) -
          linkForceAlong L (canonicalLieBasis L a) e₀ U *
            linkForceAlong L (canonicalLieBasis L a) e₀ U) /
        (c U + stapleSumRange L e₀ U) ^ 2 +
      linkForceAlong L (canonicalLieBasis L a) e₀ U / (c U + stapleSumRange L e₀ U) *
        (β * linkForceAlong L (canonicalLieBasis L a) e₀ U))) =
      fun U ↦ (β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) +
          (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
            (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) +
        (-1) * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2) := by
    funext U
    rw [sum_quotient_rule, sum_linkCurvAlong L hN e₀ U, cancel_sq (hpos U).ne']
    unfold forceSq
    ring
  have hsum1 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (fun U ↦ (β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) +
          (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
            (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) +
        (-1) * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2)) = 0 := by
    rw [← hpt]
    exact hsum0
  have e1 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ (β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) +
          (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
            (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) +
        (-1) * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2)) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) +
            (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
              (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) +
        ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ (-1) * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2)) :=
    ymExpect4D_add (carrierRange L) hs β N
      ((continuous_const.mul hcS).add (continuous_const.mul hcA)) (continuous_const.mul hcS2)
  have e2 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) +
          (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
            (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) =
      ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U))) +
        ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
            (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) :=
    ymExpect4D_add (carrierRange L) hs β N (continuous_const.mul hcS)
      (continuous_const.mul hcA)
  have e3 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ β * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U))) =
      β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ forceSq L e₀ U / (c U + stapleSumRange L e₀ U)) :=
    ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N β _
  have e4 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ (-((lieDim L : ℝ) / (L.repDim : ℝ))) *
          (stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U))) =
      (-((lieDim L : ℝ) / (L.repDim : ℝ))) * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ stapleSumRange L e₀ U / (c U + stapleSumRange L e₀ U)) :=
    ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N _ _
  have e5 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ (-1) * (forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2)) =
      (-1) * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ forceSq L e₀ U / (c U + stapleSumRange L e₀ U) ^ 2) :=
    ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N (-1) _
  rw [e1, e2, e3, e4, e5] at hsum1
  linarith

/-! ## Part 5. SE5: the two consequences of the Clifford hypothesis -/

/-- **SE5a.**  When the tangent space squares to scalars, the second derivative of the staple
sum along `X` is `−(c₀ ‖X‖²)` times the staple sum. -/
theorem linkCurvAlong_eq_of_clifford {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {c₀ : ℝ}
    (hCl : ∀ X : rangeTangent L, X.1 * X.1 =
      -(c₀ * frobInner X.1 X.1) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (X : rangeTangent L) (U : Link4D N → carrierRange L) :
    linkCurvAlong L X e₀ U = -(c₀ * frobInner X.1 X.1) * stapleSumRange L e₀ U := by
  unfold linkCurvAlong stapleSumRange
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨V, -, hV0, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  rw [(hV X U).2, hCl X, trPair_smul, ← matrixPlaq_eq_trPair, hV0 U]

/-- **SE5b.**  Along one tangent vector: `c₀ ‖X‖² A² + force² ≤ c₀ ‖X‖² · stapleAbsMax²`. -/
theorem clifford_bound_along {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {c₀ : ℝ}
    (hCl : ∀ X : rangeTangent L, X.1 * X.1 =
      -(c₀ * frobInner X.1 X.1) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (X : rangeTangent L) (hw : 0 < c₀ * frobInner X.1 X.1)
    (U : Link4D N → carrierRange L) :
    c₀ * frobInner X.1 X.1 * stapleSumRange L e₀ U ^ 2 + linkForceAlong L X e₀ U ^ 2 ≤
      c₀ * frobInner X.1 X.1 * stapleAbsMax L e₀ U ^ 2 := by
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = c₀ * frobInner X.1 X.1 := ⟨_, rfl⟩
  rw [← hwdef] at hw ⊢
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ,
      φ = fun τ ↦ stapleSumRange L e₀ (linkMul e₀ (oneParam L X τ) U) := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun τ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L X τ) U) := ⟨_, rfl⟩
  have hφt : ∀ t : ℝ, φ t = stapleSumRange L e₀ (linkMul e₀ (oneParam L X t) U) := fun t ↦ by
    rw [hφdef]
  have hψt : ∀ t : ℝ, ψ t = linkForceAlong L X e₀ (linkMul e₀ (oneParam L X t) U) := fun t ↦ by
    rw [hψdef]
  have hφ : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦ by
    rw [hψt t, hφdef]
    exact hasDerivAt_stapleSumRange_flow L hN e₀ X U t
  have hψ : ∀ t : ℝ, HasDerivAt ψ (-(w * φ t)) t := fun t ↦ by
    have hcurv : linkCurvAlong L X e₀ (linkMul e₀ (oneParam L X t) U) = -(w * φ t) := by
      rw [linkCurvAlong_eq_of_clifford L hN e₀ hCl X, hφt t, hwdef]
      ring
    rw [← hcurv, hψdef]
    exact hasDerivAt_linkForceAlong_flow L hN e₀ X U t
  have hd : ∀ t : ℝ, HasDerivAt (fun τ ↦ w * (φ τ * φ τ) + ψ τ * ψ τ) 0 t := fun t ↦ by
    have h3 := (((hφ t).mul (hφ t)).const_mul w).add ((hψ t).mul (hψ t))
    convert h3 using 1
    ring
  have hE : ∀ t : ℝ, w * (φ t * φ t) + ψ t * ψ t = w * (φ 0 * φ 0) + ψ 0 * ψ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) t 0
  have hφ0 : φ 0 = stapleSumRange L e₀ U := by
    rw [hφt 0, oneParam_zero, linkMul_one_eq]
  have hψ0 : ψ 0 = linkForceAlong L X e₀ U := by
    rw [hψt 0, oneParam_zero, linkMul_one_eq]
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = stapleAbsMax L e₀ U := ⟨_, rfl⟩
  have hbd : ∀ t : ℝ, |φ t| ≤ M := fun t ↦ by
    rw [hφt t, hMdef]
    exact abs_stapleSumRange_linkMul_le L e₀ _ U
  rw [← hφ0, ← hψ0, ← hMdef]
  by_contra hcon
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = w * (φ 0 * φ 0) + ψ 0 * ψ 0 - w * (M * M) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have h := not_le.mp hcon
    rw [hδdef]
    nlinarith [h]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbd 0)
  obtain ⟨T, hT1, hTδ⟩ : ∃ T : ℝ, 1 ≤ T ∧ 4 * (M * M) < δ * T := by
    refine ⟨4 * (M * M) / δ + 1, ?_, ?_⟩
    · have h := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hM0 hM0)) hδ.le
      linarith
    · have h : δ * (4 * (M * M) / δ + 1) = 4 * (M * M) + δ := by
        rw [mul_add, mul_one, mul_comm δ (4 * (M * M) / δ), div_mul_cancel₀ _ hδ.ne']
      linarith
  have hTpos : 0 < T := by linarith
  obtain ⟨t₁, -, ht₁⟩ := exists_hasDerivAt_eq_slope φ ψ hTpos
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ t)
  have hslope : ψ t₁ * T = φ T - φ 0 := by
    rw [ht₁, sub_zero, div_mul_cancel₀ _ hTpos.ne']
  have h1 := abs_le.mp (hbd T)
  have h2 := abs_le.mp (hbd 0)
  have h3 := abs_le.mp (hbd t₁)
  have hφc2 : φ t₁ * φ t₁ ≤ M * M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h3.2) (show (0 : ℝ) ≤ M + φ t₁ by linarith [h3.1])]
  have hψc : δ ≤ ψ t₁ * ψ t₁ := by
    have h4 := mul_le_mul_of_nonneg_left hφc2 hw.le
    linarith [hE t₁, h4, hδdef]
  have hsq : (ψ t₁ * T) * (ψ t₁ * T) ≤ 4 * (M * M) := by
    rw [hslope]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * M - (φ T - φ 0) by linarith [h1.2, h2.1])
      (show (0 : ℝ) ≤ 2 * M + (φ T - φ 0) by linarith [h1.1, h2.2])]
  have ha : δ * (T * T) ≤ ψ t₁ * ψ t₁ * (T * T) :=
    mul_le_mul_of_nonneg_right hψc (mul_nonneg hTpos.le hTpos.le)
  have hb : δ * T * 1 ≤ δ * T * T :=
    mul_le_mul_of_nonneg_left hT1 (mul_nonneg hδ.le hTpos.le)
  nlinarith [ha, hb, hsq, hTδ]

/-- The force is linear in the tangent vector: at a combination of the basis. -/
theorem linkForceAlong_linComb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (x : Fin (lieDim L) → ℝ) (U : Link4D N → carrierRange L) :
    linkForceAlong L ⟨linComb (canonicalLieBasis L) x, linComb_mem _ x⟩ e₀ U =
      ∑ a, x a * linkForceAlong L (canonicalLieBasis L a) e₀ U := by
  have h : ∀ p ∈ linkStaplePlaquettes N e₀,
      plaqD1 L ⟨linComb (canonicalLieBasis L) x, linComb_mem _ x⟩ e₀ p U =
        ∑ a, x a * plaqD1 L (canonicalLieBasis L a) e₀ p U := by
    intro p hp
    obtain ⟨V, -, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
    rw [(hV _ U).1]
    change trPair L (linComb (canonicalLieBasis L) x) (V U) = _
    unfold linComb
    rw [trPair_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [trPair_smul, (hV _ U).1]
  unfold linkForceAlong
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

/-- **SE5c.**  When the tangent space squares to scalars with a positive constant, the squared
force is at most `c₀ (stapleAbsMax² − A²)`. -/
theorem forceSq_le_of_clifford {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hCl : ∀ X : rangeTangent L, X.1 * X.1 =
      -(c₀ * frobInner X.1 X.1) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (U : Link4D N → carrierRange L) :
    forceSq L e₀ U ≤ c₀ * (stapleAbsMax L e₀ U ^ 2 - stapleSumRange L e₀ U ^ 2) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (lieDim L) → ℝ,
      f = fun a ↦ linkForceAlong L (canonicalLieBasis L a) e₀ U := ⟨_, rfl⟩
  have hfa : ∀ a, f a = linkForceAlong L (canonicalLieBasis L a) e₀ U := fun a ↦ by rw [hf]
  have hS : forceSq L e₀ U = ∑ a, f a ^ 2 := by
    unfold forceSq
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hfa a]
  have hAM := abs_stapleSumRange_le_stapleAbsMax L e₀ U
  have hA2 : stapleSumRange L e₀ U ^ 2 ≤ stapleAbsMax L e₀ U ^ 2 := by
    rw [← sq_abs (stapleSumRange L e₀ U)]
    exact pow_le_pow_left₀ (abs_nonneg _) hAM 2
  by_cases hS0 : forceSq L e₀ U = 0
  · rw [hS0]
    exact mul_nonneg hc₀.le (sub_nonneg.mpr hA2)
  · have hSpos : 0 < forceSq L e₀ U := by
      refine lt_of_le_of_ne ?_ (Ne.symm hS0)
      rw [hS]
      exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    obtain ⟨X₀, hX₀⟩ : ∃ X₀ : rangeTangent L,
        X₀ = ⟨linComb (canonicalLieBasis L) f, linComb_mem _ f⟩ := ⟨_, rfl⟩
    have hnorm : frobInner X₀.1 X₀.1 = forceSq L e₀ U := by
      rw [hX₀, hS, frobInner_self_eq_frobNorm_sq]
      exact frobNorm_linComb_sq (isFrobOrthonormal_canonicalLieBasis L) f
    have hforce : linkForceAlong L X₀ e₀ U = forceSq L e₀ U := by
      rw [hX₀, linkForceAlong_linComb L hN e₀ f U, hS]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hfa a]
      ring
    have hb := clifford_bound_along L hN e₀ hCl X₀
      (by rw [hnorm]; exact mul_pos hc₀ hSpos) U
    rw [hnorm, hforce] at hb
    by_contra hcon
    have hlt := not_le.mp hcon
    have hp := mul_pos hSpos (sub_pos.mpr hlt)
    nlinarith [hb, hp]

/-! ## Part 6. SE6: the closing inequality -/

/-- **SE6. THE ONE-LINK SUB-EQUIPARTITION UNDER THE CLIFFORD HYPOTHESIS.**  For a simple group
whose tangent space squares to scalars with the constant `c₀ > 0`, with
`2 c₀ ≤ lieDim / repDim`: on a box with every side at least two, at every link, every real
`β` and every `η > 0`, `β · E[forceSq / (stapleAbsMax + η + A)] ≤ lieDim / repDim / 2`. -/
theorem subEquipartition_of_clifford {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η)
    (hCl : ∀ X : rangeTangent L, X.1 * X.1 =
      -(c₀ * frobInner X.1 X.1) • (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    (hκ : 2 * c₀ ≤ (lieDim L : ℝ) / (L.repDim : ℝ)) :
    β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ forceSq L e₀ U / (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U)) ≤
      (lieDim L : ℝ) / (L.repDim : ℝ) / 2 := by
  have hs := continuous_matrixPlaq L
  have hNc : Continuous fun U : Link4D N → carrierRange L ↦ stapleAbsMax L e₀ U + η :=
    (continuous_stapleAbsMax L e₀).add continuous_const
  have hpos : ∀ U : Link4D N → carrierRange L,
      0 < stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U := fun U ↦ by
    have h1 := abs_le.mp (abs_stapleSumRange_le_stapleAbsMax L e₀ U)
    linarith [h1.1]
  have hid : β * ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ forceSq L e₀ U / (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U)) =
      ((lieDim L : ℝ) / (L.repDim : ℝ)) * ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ stapleSumRange L e₀ U /
            (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U)) +
        ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ forceSq L e₀ U /
            (stapleAbsMax L e₀ U + η + stapleSumRange L e₀ U) ^ 2) :=
    multiplier_force_identity L hN e₀ β hNc
      (fun X t U ↦ by rw [stapleAbsMax_linkMul]) hpos
  exact subEquipartition_of_identity hs β (continuous_forceSq L hN e₀)
    (continuous_stapleSumRange L e₀) (continuous_stapleAbsMax L e₀) hη hκ hc₀.le
    (fun U ↦ abs_stapleSumRange_le_stapleAbsMax L e₀ U)
    (fun U ↦ forceSq_le_of_clifford L hN e₀ hc₀ hCl U) hid.le

/-! ## Part 7. SE7: SU(2) with its fundamental carrier -/

/-- A skew-Hermitian `2 × 2` complex matrix of trace `0` squares to a real multiple of the
identity: `Y · Y = −(‖Y‖² / 2) · 1`, with `‖Y‖²` its Frobenius form. -/
theorem two_by_two_skew_traceless_sq (Y : Matrix (Fin 2) (Fin 2) ℂ) (hskew : Yᴴ = -Y)
    (htr : Matrix.trace Y = 0) :
    Y * Y = -((1 / 2 : ℝ) * frobInner Y Y) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e : ∀ i j : Fin 2, (starRingEnd ℂ) (Y j i) = -Y i j := fun i j ↦ by
    have h := congrFun (congrFun hskew i) j
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    exact h
  have ht : Y 0 0 + Y 1 1 = 0 := by
    rw [Matrix.trace_fin_two] at htr
    exact htr
  have hd : Y 1 1 = -Y 0 0 := by linear_combination ht
  have hd_re : (Y 1 1).re = -(Y 0 0).re := by rw [hd, Complex.neg_re]
  have hd_im : (Y 1 1).im = -(Y 0 0).im := by rw [hd, Complex.neg_im]
  have hc_re : (Y 1 0).re = -(Y 0 1).re := by
    have h : ((starRingEnd ℂ) (Y 0 1)).re = (-Y 1 0).re := congrArg Complex.re (e 1 0)
    rw [Complex.conj_re, Complex.neg_re] at h
    linarith
  have hc_im : (Y 1 0).im = (Y 0 1).im := by
    have h : ((starRingEnd ℂ) (Y 0 1)).im = (-Y 1 0).im := congrArg Complex.im (e 1 0)
    rw [Complex.conj_im, Complex.neg_im] at h
    linarith
  have hF : frobInner Y Y = 2 * (Complex.normSq (Y 0 0) + Complex.normSq (Y 0 1)) := by
    rw [frobInner_apply_sum]
    simp only [Fin.sum_univ_two, Complex.normSq_apply]
    rw [hc_re, hc_im, hd_re, hd_im]
    ring
  have ha2 : Y 0 0 * Y 0 0 = -((Complex.normSq (Y 0 0) : ℝ) : ℂ) := by
    have h := Complex.mul_conj (Y 0 0)
    rw [e 0 0] at h
    linear_combination -h
  have hbc : Y 0 1 * Y 1 0 = -((Complex.normSq (Y 0 1) : ℝ) : ℂ) := by
    have h := Complex.mul_conj (Y 0 1)
    rw [e 1 0] at h
    linear_combination -h
  have hmul : ∀ i j : Fin 2, (Y * Y) i j = Y i 0 * Y 0 j + Y i 1 * Y 1 j := fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : (Y * Y) 0 0 =
      (-((1 / 2 : ℝ) * frobInner Y Y) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := by
    rw [hmul, Matrix.smul_apply, Matrix.one_apply_eq, ha2, hbc, hF, Complex.real_smul]
    push_cast
    ring
  have h01 : (Y * Y) 0 1 =
      (-((1 / 2 : ℝ) * frobInner Y Y) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 := by
    rw [hmul, Matrix.smul_apply, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      smul_zero]
    linear_combination Y 0 1 * ht
  have h10 : (Y * Y) 1 0 =
      (-((1 / 2 : ℝ) * frobInner Y Y) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 := by
    rw [hmul, Matrix.smul_apply, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      smul_zero]
    linear_combination Y 1 0 * ht
  have h11 : (Y * Y) 1 1 =
      (-((1 / 2 : ℝ) * frobInner Y Y) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 := by
    rw [hmul, Matrix.smul_apply, Matrix.one_apply_eq, hF, Complex.real_smul, hd]
    push_cast
    linear_combination ha2 + hbc
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · exact ⟨h00, h01⟩
  · exact ⟨h10, h11⟩

/-- **SE7a.**  The tangent space of the matrix range of SU(2) squares to scalars:
`X · X = −((1/2) ‖X‖²) · 1`. -/
theorem su2_tangent_sq (X : rangeTangent su2IsCompactConnectedSimpleLieGroup) :
    X.1 * X.1 = -((1 / 2 : ℝ) * frobInner X.1 X.1) •
      (1 : Matrix (Fin su2IsCompactConnectedSimpleLieGroup.repDim)
        (Fin su2IsCompactConnectedSimpleLieGroup.repDim) ℂ) :=
  two_by_two_skew_traceless_sq X.1 X.2.1
    (lieTangent_trace_eq_zero_general su2IsCompactConnectedSimpleLieGroup X.2)

/-- **SE7b. THE ONE-LINK SUB-EQUIPARTITION OF SU(2).**  On a box with every side at least two,
at every link, every real coupling `β` and every `η > 0`, in the Wilson measure of the
fundamental carrier of SU(2): `β · E[forceSq / (stapleAbsMax + η + A)] ≤ lieDim / 2 / 2`. -/
theorem su2_subEquipartition {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (e₀ : Link4D N) (β : ℝ) {η : ℝ} (hη : 0 < η) :
    β * ymExpect4D (carrierRange su2IsCompactConnectedSimpleLieGroup)
        (matrixPlaq su2IsCompactConnectedSimpleLieGroup) β N
        (fun U ↦ forceSq su2IsCompactConnectedSimpleLieGroup e₀ U /
          (stapleAbsMax su2IsCompactConnectedSimpleLieGroup e₀ U + η +
            stapleSumRange su2IsCompactConnectedSimpleLieGroup e₀ U)) ≤
      (lieDim su2IsCompactConnectedSimpleLieGroup : ℝ) /
        (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) / 2 := by
  have h3 : (3 : ℝ) ≤ (lieDim su2IsCompactConnectedSimpleLieGroup : ℝ) := by
    exact_mod_cast three_le_finrank_lieTangent su2IsCompactConnectedSimpleLieGroup
  have hd : ((su2IsCompactConnectedSimpleLieGroup.repDim : ℕ) : ℝ) = 2 := by
    change ((2 : ℕ) : ℝ) = 2
    norm_num
  refine subEquipartition_of_clifford su2IsCompactConnectedSimpleLieGroup hN e₀ β
    (by norm_num : (0 : ℝ) < 1 / 2) hη (fun X ↦ su2_tangent_sq X) ?_
  rw [hd]
  linarith

end

end Aperanton.OneLinkSubEquipartition4D
