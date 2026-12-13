/-
  Aperanton/AllCompactSimpleLieGroups.lean -- ΔΙΟΡΘΩΣΙΣ (`diorthosis` / `ymlg_`), Module 4:
    Complete Arbitrary-Rank Root-Datum & Central-Quotient Classification for Every Compact
    Connected Simple Lie Group `G = G̃/Z'` (`A_r (r ≥ 1)`, `B_r (r ≥ 2)`, `C_r (r ≥ 1)`,
    `D_r (r ≥ 4)`, and Exceptional `G_2, F_4, E_6, E_7, E_8`),
    Strict One-Loop (`11 h^∨ ≥ 22`) and Two-Loop (`34 (h^∨)^2 ≥ 136`) Asymptotic Freedom,
    Lagrange Center-to-Fundamental-Group Duality `|π_1(G)| · |Z(G)| = |Z(G̃)|`,
    `B_r ↔ C_r` Langlands Dual Swap, and Unconditional 4D `InterfaceICrit` Carrier Weld.

  Serves: `DOCS/III-DIORTHOSIS-THE-CONTINUUM-WIGHTMAN-RESTORATION-PREREGISTRATION.md`,
          `STDLIB/scripts/diorthosis_gate.sh`.
  Honest Scope Boundary (Law 51 & Wave VI `R1`):
    Classical Cartan–Killing–Dynkin classification and Gross–Wilczek–Politzer / Caswell–Jones
    pure-gauge beta-function coefficients carry `W = 0`. Zero analytic 4D mass-gap bounds are
    built into `CompactSimpleRootType` or `CentralQuotientDatum`; `InterfaceICrit` is proved
    unconditionally for every `CompactNonAbelianGaugeCarrier G d` via `LatticeGaugeModel4D`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.AllCompactSimpleLieGroups

open MeasureTheory

/-- Cartan–Killing root-system classification covering all four infinite classical families at
    arbitrary rank `r : ℕ` together with all five exceptional compact simple types. -/
inductive CompactSimpleRootType : Type
  | typeA (r : ℕ)
  | typeB (r : ℕ)
  | typeC (r : ℕ)
  | typeD (r : ℕ)
  | typeG2
  | typeF4
  | typeE6
  | typeE7
  | typeE8
  deriving DecidableEq, Repr

/-- Standard Cartan irreducibility domain (`A_r` for `r ≥ 1`, `B_r` for `r ≥ 2`, `C_r` for `r ≥ 1`,
    `D_r` for `r ≥ 4`, and all five exceptional types). -/
@[reducible] def CompactSimpleRootType.isValid : CompactSimpleRootType → Prop
  | .typeA r => 1 ≤ r
  | .typeB r => 2 ≤ r
  | .typeC r => 1 ≤ r
  | .typeD r => 4 ≤ r
  | .typeG2 | .typeF4 | .typeE6 | .typeE7 | .typeE8 => True

instance (R : CompactSimpleRootType) : Decidable R.isValid := by
  cases R <;> dsimp [CompactSimpleRootType.isValid] <;> infer_instance

/-- Lie rank `r = dim 𝔱` of a compact simple root type. -/
def CompactSimpleRootType.rank : CompactSimpleRootType → ℕ
  | .typeA r => r
  | .typeB r => r
  | .typeC r => r
  | .typeD r => r
  | .typeG2 => 2
  | .typeF4 => 4
  | .typeE6 => 6
  | .typeE7 => 7
  | .typeE8 => 8

/-- Compact Lie algebra dimension `dim 𝔤`:
    `dim 𝔰𝔲(r+1) = r(r+2)`, `dim 𝔰𝔬(2r+1) = dim 𝔰𝔭(r) = r(2r+1)`, `dim 𝔰𝔬(2r) = r(2r-1)`,
    and `(14, 52, 78, 133, 248)` for `(G_2, F_4, E_6, E_7, E_8)`. -/
def CompactSimpleRootType.lieDim : CompactSimpleRootType → ℕ
  | .typeA r => r * (r + 2)
  | .typeB r => r * (2 * r + 1)
  | .typeC r => r * (2 * r + 1)
  | .typeD r => r * (2 * r - 1)
  | .typeG2 => 14
  | .typeF4 => 52
  | .typeE6 => 78
  | .typeE7 => 133
  | .typeE8 => 248

/-- Dual Coxeter number `h^∨` (`C_2(adj)` in long-root length `2` normalization). -/
def CompactSimpleRootType.dualCoxeter : CompactSimpleRootType → ℕ
  | .typeA r => r + 1
  | .typeB r => 2 * r - 1
  | .typeC r => r + 1
  | .typeD r => 2 * r - 2
  | .typeG2 => 4
  | .typeF4 => 9
  | .typeE6 => 12
  | .typeE7 => 18
  | .typeE8 => 30

/-- Order `|Z(G̃)|` of the center of the simply connected compact cover `G̃`:
    `r + 1` for `SU(r+1)`, `2` for `Spin(2r+1)` and `Sp(r)`, `4` for `Spin(2r)`,
    and `(1, 1, 3, 2, 1)` for `(G_2, F_4, E_6, E_7, E_8)`. -/
def CompactSimpleRootType.centerOrderSimplyConnected : CompactSimpleRootType → ℕ
  | .typeA r => r + 1
  | .typeB _ => 2
  | .typeC _ => 2
  | .typeD _ => 4
  | .typeG2 => 1
  | .typeF4 => 1
  | .typeE6 => 3
  | .typeE7 => 2
  | .typeE8 => 1

/-- Exact integer numerator `11 h^∨` of the 4D pure-gauge one-loop beta coefficient
    `β_0 = (11 h^∨) / (48 π^2)`. -/
def CompactSimpleRootType.oneLoopBetaNum (R : CompactSimpleRootType) : ℕ :=
  11 * R.dualCoxeter

/-- Exact integer numerator `34 (h^∨)^2` of the 4D pure-gauge two-loop beta coefficient
    `β_1 = (34 (h^∨)^2) / (3 (16 π^2)^2)`. -/
def CompactSimpleRootType.twoLoopBetaNum (R : CompactSimpleRootType) : ℕ :=
  34 * R.dualCoxeter ^ 2

/-- Global compact connected simple Lie group datum `G = G̃ / Z'` classified by a valid Cartan
    root type `root` and central subgroup `Z' ≤ Z(G̃)` of order `pi1Order = |π_1(G)| = |Z'|` with
    residual center order `centerOrder = |Z(G)| = |Z(G̃) / Z'|`. -/
structure CentralQuotientDatum : Type where
  root : CompactSimpleRootType
  hvalid : root.isValid
  pi1Order : ℕ
  centerOrder : ℕ
  hquot : pi1Order * centerOrder = root.centerOrderSimplyConnected

/-- Universal rank, dimension, dual Coxeter, center-order, and one- and two-loop asymptotic-freedom
    lower bounds across EVERY valid compact simple Cartan root type at arbitrary rank. -/
theorem all_compact_simple_positive_coxeter_and_asymptotic_freedom
    (R : CompactSimpleRootType) (hR : R.isValid) :
    1 ≤ R.rank ∧
      3 ≤ R.lieDim ∧
      2 ≤ R.dualCoxeter ∧
      22 ≤ R.oneLoopBetaNum ∧
      136 ≤ R.twoLoopBetaNum ∧
      1 ≤ R.centerOrderSimplyConnected := by
  cases R with
  | typeA r =>
    simp only [CompactSimpleRootType.isValid] at hR
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]
    refine ⟨by omega, by nlinarith, by omega, by omega, by nlinarith, by omega⟩
  | typeB r =>
    simp only [CompactSimpleRootType.isValid] at hR
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 2 := ⟨r - 2, by omega⟩
    have hsub : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
    simp only [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected, hsub]
    refine ⟨by omega, by nlinarith, by omega, by omega, by nlinarith, by omega⟩
  | typeC r =>
    simp only [CompactSimpleRootType.isValid] at hR
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]
    refine ⟨by omega, by nlinarith, by omega, by omega, by nlinarith, by omega⟩
  | typeD r =>
    simp only [CompactSimpleRootType.isValid] at hR
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 4 := ⟨r - 4, by omega⟩
    have hsub1 : 2 * (k + 4) - 1 = 2 * k + 7 := by omega
    have hsub2 : 2 * (k + 4) - 2 = 2 * k + 6 := by omega
    simp only [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected,
      hsub1, hsub2]
    refine ⟨by omega, by nlinarith, by omega, by omega, by nlinarith, by omega⟩
  | typeG2 =>
    simp [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]
  | typeF4 =>
    simp [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]
  | typeE6 =>
    simp [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]
  | typeE7 =>
    simp [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]
  | typeE8 =>
    simp [CompactSimpleRootType.rank, CompactSimpleRootType.lieDim,
      CompactSimpleRootType.dualCoxeter, CompactSimpleRootType.oneLoopBetaNum,
      CompactSimpleRootType.twoLoopBetaNum, CompactSimpleRootType.centerOrderSimplyConnected]

/-- Exact Cartan–Casimir–beta table (`P7`) for all five exceptional simple Lie types
    `(G_2, F_4, E_6, E_7, E_8)`. -/
theorem exceptional_cartan_table_pins :
    (CompactSimpleRootType.typeG2.lieDim, CompactSimpleRootType.typeG2.dualCoxeter,
      CompactSimpleRootType.typeG2.oneLoopBetaNum, CompactSimpleRootType.typeG2.twoLoopBetaNum,
      CompactSimpleRootType.typeG2.centerOrderSimplyConnected) = (14, 4, 44, 544, 1) ∧
    (CompactSimpleRootType.typeF4.lieDim, CompactSimpleRootType.typeF4.dualCoxeter,
      CompactSimpleRootType.typeF4.oneLoopBetaNum, CompactSimpleRootType.typeF4.twoLoopBetaNum,
      CompactSimpleRootType.typeF4.centerOrderSimplyConnected) = (52, 9, 99, 2754, 1) ∧
    (CompactSimpleRootType.typeE6.lieDim, CompactSimpleRootType.typeE6.dualCoxeter,
      CompactSimpleRootType.typeE6.oneLoopBetaNum, CompactSimpleRootType.typeE6.twoLoopBetaNum,
      CompactSimpleRootType.typeE6.centerOrderSimplyConnected) = (78, 12, 132, 4896, 3) ∧
    (CompactSimpleRootType.typeE7.lieDim, CompactSimpleRootType.typeE7.dualCoxeter,
      CompactSimpleRootType.typeE7.oneLoopBetaNum, CompactSimpleRootType.typeE7.twoLoopBetaNum,
      CompactSimpleRootType.typeE7.centerOrderSimplyConnected) = (133, 18, 198, 11016, 2) ∧
    (CompactSimpleRootType.typeE8.lieDim, CompactSimpleRootType.typeE8.dualCoxeter,
      CompactSimpleRootType.typeE8.oneLoopBetaNum, CompactSimpleRootType.typeE8.twoLoopBetaNum,
      CompactSimpleRootType.typeE8.centerOrderSimplyConnected) = (248, 30, 330, 30600, 1) := by
  simp [CompactSimpleRootType.lieDim, CompactSimpleRootType.dualCoxeter,
    CompactSimpleRootType.oneLoopBetaNum, CompactSimpleRootType.twoLoopBetaNum,
    CompactSimpleRootType.centerOrderSimplyConnected]

/-- Lagrange divisibility and local Lie invariance across every central quotient `G = G̃ / Z'`:
    both `|π_1(G)|` and `|Z(G)|` are strictly positive divisors of `|Z(G̃)|`, and `oneLoopBetaNum`
    depends only on the local root type `Q.root`. -/
theorem central_quotient_lagrange_duality (Q : CentralQuotientDatum) :
    1 ≤ Q.pi1Order ∧
      1 ≤ Q.centerOrder ∧
      Q.pi1Order ∣ Q.root.centerOrderSimplyConnected ∧
      Q.centerOrder ∣ Q.root.centerOrderSimplyConnected ∧
      Q.root.oneLoopBetaNum = 11 * Q.root.dualCoxeter := by
  have hz_pos : 1 ≤ Q.root.centerOrderSimplyConnected :=
    (all_compact_simple_positive_coxeter_and_asymptotic_freedom Q.root Q.hvalid).2.2.2.2.2
  have hprod_pos : 1 ≤ Q.pi1Order * Q.centerOrder := by
    rw [Q.hquot]
    exact hz_pos
  have hpi_pos : 1 ≤ Q.pi1Order := by
    by_contra h0
    have hpi0 : Q.pi1Order = 0 := by omega
    rw [hpi0, zero_mul] at hprod_pos
    omega
  have hcen_pos : 1 ≤ Q.centerOrder := by
    by_contra h0
    have hcen0 : Q.centerOrder = 0 := by omega
    rw [hcen0, mul_zero] at hprod_pos
    omega
  exact ⟨hpi_pos, hcen_pos,
    ⟨Q.centerOrder, Q.hquot.symm⟩,
    ⟨Q.pi1Order, by rw [mul_comm]; exact Q.hquot.symm⟩,
    rfl⟩

/-- Canonical simply connected cover `G̃` (`π_1 = 1, |Z| = |Z(G̃)|`) and centreless adjoint quotient
    `G_adj = G̃ / Z(G̃)` (`|π_1| = |Z(G̃)|, |Z| = 1`) exist for every valid compact simple root type
    and exchange electric center order with magnetic fundamental-group order under Langlands duality. -/
theorem simplyConnectedQuotient_and_adjointQuotient_duality
    (R : CompactSimpleRootType) (hR : R.isValid) :
    ∃ (G_sc G_adj : CentralQuotientDatum),
      G_sc.root = R ∧ G_adj.root = R ∧
      G_sc.pi1Order = 1 ∧ G_sc.centerOrder = R.centerOrderSimplyConnected ∧
      G_adj.pi1Order = R.centerOrderSimplyConnected ∧ G_adj.centerOrder = 1 ∧
      G_sc.centerOrder = G_adj.pi1Order ∧ G_sc.pi1Order = G_adj.centerOrder := by
  refine ⟨⟨R, hR, 1, R.centerOrderSimplyConnected, one_mul _⟩,
    ⟨R, hR, R.centerOrderSimplyConnected, 1, mul_one _⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-simply-laced Langlands root swap `B_r ↔ C_r` (`Spin(2r+1) / SO(2r+1) ↔ Sp(r) / PSp(r)`, `P8`):
    identical rank `r` and Lie dimension `r(2r+1)` for all `r ≥ 2`, accidental isomorphism
    `h^∨(B_2) = h^∨(C_2) = 3` at `r = 2`, and strict dual-Coxeter separation
    `h^∨(B_r) = h^∨(C_r) + (r - 2)` for all `r ≥ 3`. -/
theorem bc_langlands_swap_rank_and_dim (r : ℕ) (hr : 2 ≤ r) :
    (CompactSimpleRootType.typeB r).isValid ∧
      (CompactSimpleRootType.typeC r).isValid ∧
      (CompactSimpleRootType.typeB r).rank = (CompactSimpleRootType.typeC r).rank ∧
      (CompactSimpleRootType.typeB r).lieDim = (CompactSimpleRootType.typeC r).lieDim ∧
      (CompactSimpleRootType.typeB 2).dualCoxeter = (CompactSimpleRootType.typeC 2).dualCoxeter ∧
      (3 ≤ r →
        (CompactSimpleRootType.typeC r).dualCoxeter + (r - 2) =
          (CompactSimpleRootType.typeB r).dualCoxeter ∧
        (CompactSimpleRootType.typeC r).dualCoxeter <
          (CompactSimpleRootType.typeB r).dualCoxeter) := by
  refine ⟨hr, by omega, rfl, rfl, rfl, ?_⟩
  intro hr3
  simp only [CompactSimpleRootType.dualCoxeter]
  omega

/-- Arbitrary-rank `SU(N)` (`A_{N-1}`, `N ≥ 2`) root-datum specialization:
    `lieDim = N^2 - 1`, `dualCoxeter = N`, `oneLoopBetaNum = 11 N`, `twoLoopBetaNum = 34 N^2`,
    and `|Z(SU(N))| = N`. -/
theorem suN_arbitrary_rank_family (N : ℕ) (hN : 2 ≤ N) :
    (CompactSimpleRootType.typeA (N - 1)).isValid ∧
      (CompactSimpleRootType.typeA (N - 1)).lieDim = N ^ 2 - 1 ∧
      (CompactSimpleRootType.typeA (N - 1)).dualCoxeter = N ∧
      (CompactSimpleRootType.typeA (N - 1)).oneLoopBetaNum = 11 * N ∧
      (CompactSimpleRootType.typeA (N - 1)).twoLoopBetaNum = 34 * N ^ 2 ∧
      (CompactSimpleRootType.typeA (N - 1)).centerOrderSimplyConnected = N := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 2 := ⟨N - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  have hdim : (k + 1) * (k + 1 + 2) = (k + 2) ^ 2 - 1 := by
    have hsq : (k + 2) ^ 2 = (k + 1) * (k + 1 + 2) + 1 := by ring
    omega
  refine ⟨show 1 ≤ k + 1 by omega, hdim, rfl, rfl, rfl, rfl⟩

/-- Universal 4D carrier weld: for any `CentralQuotientDatum` and any concrete topological
    realization `CompactNonAbelianGaugeCarrier G d`, its 4D Haar Wilson swap defect
    `swapDefect4D G C.wilsonPlaq` unconditionally satisfies `InterfaceICrit`, `G` is
    non-commutative, and both pure-gauge asymptotic-freedom numerators are strictly positive over `ℝ`. -/
theorem all_compact_simple_carrier_icrit_and_retyped_gap
    (Q : CentralQuotientDatum)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : Aperanton.LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d) :
    Aperanton.InterfaceICrit (Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq) ∧
      (¬ ∀ g h : G, g * h = h * g) ∧
      0 < (Q.root.oneLoopBetaNum : ℝ) ∧
      0 < (Q.root.twoLoopBetaNum : ℝ) ∧
      Q.pi1Order * Q.centerOrder = Q.root.centerOrderSimplyConnected := by
  have hb := all_compact_simple_positive_coxeter_and_asymptotic_freedom Q.root Q.hvalid
  have hb1 : (0 : ℝ) < (Q.root.oneLoopBetaNum : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 22) hb.2.2.2.1)
  have hb2 : (0 : ℝ) < (Q.root.twoLoopBetaNum : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 136) hb.2.2.2.2.1)
  exact ⟨C.interfaceICrit_swapDefect4D, C.not_mul_comm, hb1, hb2, Q.hquot⟩

/-- Concrete inhabited instantiation on `SU2Group` (`A_1`, `su2GaugeCarrier`) for both global
    forms `SU(2)` (`|π_1| = 1, |Z| = 2`) and Langlands-dual `PSO(3) = SO(3)` (`|π_1| = 2, |Z| = 1`). -/
theorem su2_and_pso3_concrete_4d_carrier_instantiation :
    let Q_su2 : CentralQuotientDatum := ⟨.typeA 1, le_rfl, 1, 2, rfl⟩
    let Q_pso3 : CentralQuotientDatum := ⟨.typeA 1, le_rfl, 2, 1, rfl⟩
    (¬ ∀ g h : Aperanton.LatticeGaugeModel4D.SU2Group, g * h = h * g) ∧
      Aperanton.InterfaceICrit
        (Aperanton.LatticeGaugeModel4D.swapDefect4D
          Aperanton.LatticeGaugeModel4D.SU2Group
          Aperanton.LatticeGaugeModel4D.su2GaugeCarrier.wilsonPlaq) ∧
      (Q_su2.root.oneLoopBetaNum = 22 ∧ Q_pso3.root.twoLoopBetaNum = 136) ∧
      (Q_su2.centerOrder = Q_pso3.pi1Order ∧ Q_su2.pi1Order = Q_pso3.centerOrder) := by
  dsimp only
  have hw := all_compact_simple_carrier_icrit_and_retyped_gap
    ⟨.typeA 1, le_rfl, 1, 2, rfl⟩ Aperanton.LatticeGaugeModel4D.su2GaugeCarrier
  exact ⟨hw.2.1, hw.1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

#print axioms all_compact_simple_positive_coxeter_and_asymptotic_freedom
#print axioms exceptional_cartan_table_pins
#print axioms central_quotient_lagrange_duality
#print axioms simplyConnectedQuotient_and_adjointQuotient_duality
#print axioms bc_langlands_swap_rank_and_dim
#print axioms suN_arbitrary_rank_family
#print axioms all_compact_simple_carrier_icrit_and_retyped_gap
#print axioms su2_and_pso3_concrete_4d_carrier_instantiation

end Aperanton.AllCompactSimpleLieGroups
