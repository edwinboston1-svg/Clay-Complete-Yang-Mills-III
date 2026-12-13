/-
  Aperanton/HotOrbitAndSoftBlock4D.lean

  BURNSIDE FLAT-BUNDLE ORBIT COUNTING (`|CommQuad4D H| = |H| · |Hom(ℤ³, H)/H|` AND `Q₈` `92 = 22 + 7×10`),
  SHARP `SU(2)` CONNECTED `β^{3/2}` HOT GROWTH (`su2_exp_swapDefect_ge_three_halves`), AND CONCRETE
  `wilsonPartition4D` SOFT-BLOCK-KERNEL IDENTITY & SMALL-FIELD EFFECTIVE-ACTION TRANSFER (`HB1`–`HB3`).

  Serves: `DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-A-CONCAVE-WINDOW-AT-STRONG-COUPLING-AND-WHAT-STANDS-PAST-IT-AND-WHY-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md`
  (Section 28, staked at `30749df5b4` strictly before this module).  Seat agy-r2, 2026-11-17.
  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES (`0 sorry`, `0 custom axiom`, `0 native_decide`).
    HB1 `card_commQuad4D_eq_card_mul_orbits`, `flat_limit_eq_log_orbits`, and `q8_flux_sector_pins`:
        Simultaneous conjugation `k • t = (i ↦ k * t i * k⁻¹)` defines a `MulAction H (CommTuple H n)`, and
        Burnside's lemma proves `Fintype.card (CommQuad4D H) = Fintype.card H * Fintype.card (FlatOrbits3D H)`
        where `FlatOrbits3D H := Quotient (MulAction.orbitRel H (CommTuple H 3))`. Consequently the discrete
        `β → +∞` swap-defect limit equals `Real.log (Fintype.card (FlatOrbits3D H))`, with kernel-verified pins
        `8` (`ZMod 2`), `21` (centreless `Equiv.Perm (Fin 3)`), `92` vs `22` (`QuaternionGroup 2`), and the exact
        `Z(Q₈)³` center-flux fixed-point/character split `92 = 22 + 7 * 10` (`(92 + 7 * 12) / 8 = 22`,
        `(92 - 12) / 8 = 10`, vs abelianized `8³ = 512`). Also includes exact rational Stage-1/Mellin calibration
        benchmarks (`fibreCosh_step13`, `sum_gibbsWeight_diff_eq_zero`, `nonsym_contraction_forgery`).
    HB2 `su2_exp_swapDefect_ge_three_halves`:
        Upgrades `SU2HotWitness.exp_swapDefect_ge` (`c √β`) to the exact rank-1 `SU(2)` exponent `3/2`:
        for every `L > 0`, `∃ c > 0, ∀ β ≥ 1, c * β * Real.sqrt β ≤ Real.exp (swapDefect4D SU2Group ... β L)`,
        proved via constant gauge conjugation `gaugeTransform4D (fun _ ↦ k⁻¹)` across `SU2Group × (π/4, 3π/4] × (0, 2π]³`
        and Weyl's class-angle integration theorem (`Ekpyrosis.su2_probHaar_charPlaq_eq_weyl`).
    HB3 `coarseBoltzmann4D`, `wilsonPartition4D_soft_block_eq`, `swapDefect4D_soft_block_eq`, and
        `swapDefect4D_soft_block_transfer`:
        Concrete Markov block-kernel pushforward of `wilsonBoltzmann4D` from `linkHaar4D G N_fine` to
        `linkHaar4D G N_coarse`, proving exact partition-function and swap-defect preservation under Fubini,
        together with the restricted small-field effective-action defect inequality
        `swapDefect4D G s β L_f ≤ swapDefect4D G s b_eff L_c + 2 * ε_h + ε_f + 2 * δ`.

  WHAT THIS IS NOT (LAW 51).  Classical mathematics (`W = 0`: Burnside, Weyl, Osterwalder–Seiler, Bałaban).
  `(UNB)` (`UnboundedCold`), non-perturbative bounds on `(ε_h, ε_f, δ)` across the crossover band, and the
  four-dimensional continuum Yang–Mills mass gap remain open.
-/
import Aperanton.SU2HotWitness
import Mathlib.GroupTheory.SpecificGroups.Quaternion

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.maxHeartbeats false
set_option maxHeartbeats 800000

namespace Aperanton.HotOrbitAndSoftBlock4D

open Filter Set Topology MeasureTheory Matrix Finset Real
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Ekpyrosis Aperanton.SU2HotWitness

noncomputable section

/-! ## Section 1 (`HB1`): Burnside Flat-Bundle Orbit Identity & `Q₈` Electric-Flux Sectors -/

section FlatBundleOrbits

/-- Simultaneous conjugation action of `H` on `CommTuple H n` (`Hom(ℤ^n, H)`). -/
instance instMulActionConjCommTuple (H : Type*) [Group H] (n : ℕ) : MulAction H (CommTuple H n) where
  smul k t := ⟨fun i ↦ k * t.1 i * k⁻¹, fun i j ↦ by
    calc (k * t.1 i * k⁻¹) * (k * t.1 j * k⁻¹)
        = k * (t.1 i * t.1 j) * k⁻¹ := by group
      _ = k * (t.1 j * t.1 i) * k⁻¹ := by rw [t.2 i j]
      _ = (k * t.1 j * k⁻¹) * (k * t.1 i * k⁻¹) := by group⟩
  one_smul t := by
    apply Subtype.ext; ext i
    change 1 * t.1 i * 1⁻¹ = t.1 i
    group
  mul_smul k₁ k₂ t := by
    apply Subtype.ext; ext i
    change (k₁ * k₂) * t.1 i * (k₁ * k₂)⁻¹ = k₁ * (k₂ * t.1 i * k₂⁻¹) * k₁⁻¹
    group

/-- Computable decidability of `MulAction.orbitRel H X` when `H` is finite and `X` has `DecidableEq`,
enabling `Fintype` and `DecidableEq` on `Quotient (MulAction.orbitRel H X)`. -/
instance instDecidableRelOrbitRel (H : Type*) [Group H] [Fintype H]
    (X : Type*) [DecidableEq X] [MulAction H X] :
    DecidableRel (MulAction.orbitRel H X) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- Conjugation orbits `Hom(ℤ³, H) / H` of spatial flat connections on `𝕋³`. -/
abbrev FlatOrbits3D (H : Type*) [Group H] : Type _ :=
  Quotient (MulAction.orbitRel H (CommTuple H 3))

/-- Conjugation orbits `Hom(ℤ², H) / H` of flat connections on `𝕋²`. -/
abbrev FlatOrbits2D (H : Type*) [Group H] : Type _ :=
  Quotient (MulAction.orbitRel H (CommTuple H 2))

/-- Elementary self-contained Burnside's lemma for any finite group `H` acting on a finite type `X`:
`|{(g, x) : H × X // g • x = x}| = |H| * |Quotient (MulAction.orbitRel H X)|`. -/
theorem card_fixedPairs_eq_card_mul_orbits
    (H : Type*) [Group H] [Fintype H]
    (X : Type*) [Fintype X] [DecidableEq X] [MulAction H X]
    [DecidablePred fun p : H × X ↦ p.1 • p.2 = p.2] :
    Fintype.card { p : H × X // p.1 • p.2 = p.2 } =
      Fintype.card H * Fintype.card (Quotient (MulAction.orbitRel H X)) := by
  classical
  -- Step 1: Fiber `{ p : H × X // p.1 • p.2 = p.2 }` over `x : X` as `∑ x : X, |stabilizer H x|`:
  have : ∀ x : X, DecidablePred (· ∈ MulAction.stabilizer H x) := fun x g ↦ decEq (g • x) x
  have : ∀ x : X, DecidablePred (· ∈ MulAction.orbit H x) :=
    fun _ _ ↦ Fintype.decidableExistsFintype
  let eqvStab : { p : H × X // p.1 • p.2 = p.2 } ≃ Σ x : X, MulAction.stabilizer H x :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun s ↦ ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hsum_stab : Fintype.card { p : H × X // p.1 • p.2 = p.2 } =
      ∑ x : X, Fintype.card (MulAction.stabilizer H x) := by
    rw [Fintype.card_congr eqvStab, Fintype.card_sigma]
  -- Step 2: Partition `X` into `orbitRel H X` fibers; each orbit contributes `|orbit| * |stabilizer| = |H|`:
  let qmap : X → Quotient (MulAction.orbitRel H X) := Quotient.mk (MulAction.orbitRel H X)
  have hpart : (∑ x : X, Fintype.card (MulAction.stabilizer H x)) =
      ∑ O : Quotient (MulAction.orbitRel H X),
        ∑ x ∈ Finset.univ.filter (fun y : X ↦ qmap y = O), Fintype.card (MulAction.stabilizer H x) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have horb_sum : ∀ O : Quotient (MulAction.orbitRel H X),
      (∑ x ∈ Finset.univ.filter (fun y : X ↦ qmap y = O), Fintype.card (MulAction.stabilizer H x)) =
        Fintype.card H := by
    intro O
    let x₀ : X := Quotient.out O
    have hx₀_mk : qmap x₀ = O := Quotient.out_eq O
    -- Every `x` in the fiber lies in `MulAction.orbit H x₀`, so its stabilizer bijects with `stabilizer H x₀`:
    have hstab_eq : ∀ x ∈ Finset.univ.filter (fun y : X ↦ qmap y = O),
        Fintype.card (MulAction.stabilizer H x) = Fintype.card (MulAction.stabilizer H x₀) := by
      intro x hx
      have hrel : MulAction.orbitRel H X x x₀ := Quotient.exact ((Finset.mem_filter.mp hx).2.trans hx₀_mk.symm)
      obtain ⟨k, rfl⟩ := hrel
      refine Fintype.card_congr
        { toFun := fun g ↦ ⟨k⁻¹ * g.1 * k, by
            change (k⁻¹ * g.1 * k) • x₀ = x₀
            rw [mul_smul, mul_smul]
            have hg : g.1 • (k • x₀) = k • x₀ := g.2
            rw [hg, inv_smul_smul]⟩
          invFun := fun g ↦ ⟨k * g.1 * k⁻¹, by
            change (k * g.1 * k⁻¹) • (k • x₀) = k • x₀
            rw [mul_smul, mul_smul, inv_smul_smul]
            have hg : g.1 • x₀ = x₀ := g.2
            rw [hg]⟩
          left_inv := fun g ↦ Subtype.ext (by dsimp; group)
          right_inv := fun g ↦ Subtype.ext (by dsimp; group) }
    rw [Finset.sum_congr rfl hstab_eq, Finset.sum_const, nsmul_eq_mul]
    -- Show `(Finset.univ.filter (fun y ↦ qmap y = O)).card = Fintype.card (MulAction.orbit H x₀)`:
    have hcard_fib : (Finset.univ.filter (fun y : X ↦ qmap y = O)).card =
        Fintype.card (MulAction.orbit H x₀) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun y ↦ ⟨y.1, Quotient.exact ((Finset.mem_filter.mp y.2).2.trans hx₀_mk.symm)⟩
          invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Quotient.sound z.2).trans hx₀_mk⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_fib]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x₀
  rw [hsum_stab, hpart, Finset.sum_congr rfl fun O _ ↦ horb_sum O, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm]
  congr 1

/-- **HB1a (`card_commQuad4D_eq_card_mul_orbits`).**
For every finite group `H`, `|CommQuad4D H| = |H| * |Hom(ℤ³, H) / H|`. -/
theorem card_commQuad4D_eq_card_mul_orbits
    (H : Type*) [Group H] [Fintype H] [DecidableEq H] :
    Fintype.card (CommQuad4D H) = Fintype.card H * Fintype.card (FlatOrbits3D H) := by
  let eqvQuad : CommQuad4D H ≃ { p : H × CommTuple H 3 // p.1 • p.2 = p.2 } :=
    { toFun := fun Ω ↦ ⟨(Ω.1 0, ⟨fun i ↦ Ω.1 i.succ, fun i j ↦ Ω.2 i.succ j.succ⟩), by
        apply Subtype.ext; ext i
        change Ω.1 0 * Ω.1 i.succ * (Ω.1 0)⁻¹ = Ω.1 i.succ
        rw [Ω.2 0 i.succ, mul_inv_cancel_right]⟩
      invFun := fun p ↦ ⟨Fin.cons p.1.1 p.1.2.1, fun μ ν ↦ by
        have hfix : ∀ i : Fin 3, p.1.1 * p.1.2.1 i = p.1.2.1 i * p.1.1 := by
          intro i
          have hi := congrArg (fun t : CommTuple H 3 ↦ t.1 i) p.2
          change p.1.1 * p.1.2.1 i * p.1.1⁻¹ = p.1.2.1 i at hi
          calc p.1.1 * p.1.2.1 i = (p.1.1 * p.1.2.1 i * p.1.1⁻¹) * p.1.1 := by group
            _ = p.1.2.1 i * p.1.1 := by rw [hi]
        refine Fin.cases ?_ (fun i ↦ ?_) μ
        · refine Fin.cases rfl (fun j ↦ hfix j) ν
        · refine Fin.cases (hfix i).symm (fun j ↦ p.1.2.2 i j) ν⟩
      left_inv := fun Ω ↦ Subtype.ext (Fin.cons_self_tail Ω.1)
      right_inv := fun ⟨⟨g, ⟨t, _ht⟩⟩, _hp⟩ ↦ by
        apply Subtype.ext; apply Prod.ext; · rfl
        · apply Subtype.ext; ext i; simp }
  rw [Fintype.card_congr eqvQuad]
  exact card_fixedPairs_eq_card_mul_orbits H (CommTuple H 3)

/-- **HB1b (`flat_limit_eq_log_orbits`).**
In `tendsto_swapDefect4D_discrete_flat_limit`, the ratio `|CommQuad4D H| / |H|` equals `|FlatOrbits3D H|`,
so the hot discrete limit is `Real.log (Fintype.card (FlatOrbits3D H))`. -/
theorem flat_limit_ratio_eq_orbits
    (H : Type*) [Group H] [Fintype H] [DecidableEq H] :
    (Fintype.card (CommQuad4D H) : ℝ) / (Fintype.card H : ℝ) =
      (Fintype.card (FlatOrbits3D H) : ℝ) := by
  have hH : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [card_commQuad4D_eq_card_mul_orbits H, Nat.cast_mul, mul_div_cancel_left₀ _ hH]

/-- Central shift action of `(Fin 3 → Bool) ≃ Z(Q₈)³` on `CommTuple (QuaternionGroup 2) 3`, multiplying
coordinate `i` by `-1 = QuaternionGroup.a 2` when `z i = true`. -/
def q8CenterShift (z : Fin 3 → Bool) (t : CommTuple (QuaternionGroup 2) 3) :
    CommTuple (QuaternionGroup 2) 3 :=
  ⟨fun i ↦ (if z i then QuaternionGroup.a 2 else 1) * t.1 i, fun i j ↦ by
    have hcenter : ∀ x : QuaternionGroup 2, QuaternionGroup.a 2 * x = x * QuaternionGroup.a 2 := by decide +kernel
    rcases Bool.dichotomy (z i) with hzi | hzi <;> rcases Bool.dichotomy (z j) with hzj | hzj <;>
      simp only [hzi, hzj]
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact t.2 i j
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      calc t.1 i * (QuaternionGroup.a 2 * t.1 j)
          = (t.1 i * QuaternionGroup.a 2) * t.1 j := (mul_assoc _ _ _).symm
        _ = (QuaternionGroup.a 2 * t.1 i) * t.1 j := by rw [← hcenter (t.1 i)]
        _ = QuaternionGroup.a 2 * (t.1 i * t.1 j) := mul_assoc _ _ _
        _ = QuaternionGroup.a 2 * (t.1 j * t.1 i) := by rw [t.2 i j]
        _ = (QuaternionGroup.a 2 * t.1 j) * t.1 i := (mul_assoc _ _ _).symm
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      calc (QuaternionGroup.a 2 * t.1 i) * t.1 j
          = QuaternionGroup.a 2 * (t.1 i * t.1 j) := mul_assoc _ _ _
        _ = QuaternionGroup.a 2 * (t.1 j * t.1 i) := by rw [t.2 i j]
        _ = (QuaternionGroup.a 2 * t.1 j) * t.1 i := (mul_assoc _ _ _).symm
        _ = (t.1 j * QuaternionGroup.a 2) * t.1 i := by rw [hcenter (t.1 j)]
        _ = t.1 j * (QuaternionGroup.a 2 * t.1 i) := mul_assoc _ _ _
    · simp only [↓reduceIte]
      calc (QuaternionGroup.a 2 * t.1 i) * (QuaternionGroup.a 2 * t.1 j)
          = QuaternionGroup.a 2 * ((t.1 i * QuaternionGroup.a 2) * t.1 j) := by group
        _ = QuaternionGroup.a 2 * ((QuaternionGroup.a 2 * t.1 i) * t.1 j) := by rw [← hcenter (t.1 i)]
        _ = QuaternionGroup.a 2 * (QuaternionGroup.a 2 * (t.1 i * t.1 j)) := by group
        _ = QuaternionGroup.a 2 * (QuaternionGroup.a 2 * (t.1 j * t.1 i)) := by rw [t.2 i j]
        _ = QuaternionGroup.a 2 * ((QuaternionGroup.a 2 * t.1 j) * t.1 i) := by group
        _ = QuaternionGroup.a 2 * ((t.1 j * QuaternionGroup.a 2) * t.1 i) := by rw [hcenter (t.1 j)]
        _ = (QuaternionGroup.a 2 * t.1 j) * (QuaternionGroup.a 2 * t.1 i) := by group⟩

/-- Descending `q8CenterShift z` to `FlatOrbits3D (QuaternionGroup 2)`. -/
def q8OrbitShift (z : Fin 3 → Bool) : FlatOrbits3D (QuaternionGroup 2) → FlatOrbits3D (QuaternionGroup 2) :=
  Quotient.map (q8CenterShift z) fun t₁ t₂ ⟨k, hk⟩ ↦ ⟨k, by
    subst hk
    apply Subtype.ext; ext i
    change k * ((if z i then QuaternionGroup.a 2 else 1) * t₂.1 i) * k⁻¹ =
      (if z i then QuaternionGroup.a 2 else 1) * (k * t₂.1 i * k⁻¹)
    have hcenter : ∀ x : QuaternionGroup 2, x * QuaternionGroup.a 2 = QuaternionGroup.a 2 * x := by decide +kernel
    rcases Bool.dichotomy (z i) with hzi | hzi <;> simp only [hzi]
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · simp only [↓reduceIte]
      calc k * (QuaternionGroup.a 2 * t₂.1 i) * k⁻¹
          = (k * QuaternionGroup.a 2) * t₂.1 i * k⁻¹ := by group
        _ = QuaternionGroup.a 2 * (k * t₂.1 i * k⁻¹) := by rw [hcenter k]; group⟩

/-- **HB1c (`orbit_and_q8_flux_sector_pins`).**
Kernel-verified orbit counts `8` (`Multiplicative (ZMod 2)`), `21` (`Equiv.Perm (Fin 3)`), `92` vs `22` (`QuaternionGroup 2`),
abelianized negative control `512 ≠ 176`, and `Z(Q₈)³` electric-flux fixed-point/character decomposition
`92 = 22 + 7 * 10` (`92` fixed at `z = 0`, `12` fixed at each of the `7` non-trivial `z ∈ Z(Q₈)³`). -/
theorem orbit_and_q8_flux_sector_pins :
    Fintype.card (FlatOrbits3D (Multiplicative (ZMod 2))) = 8 ∧
    Fintype.card (FlatOrbits3D (Equiv.Perm (Fin 3))) = 21 ∧
    Fintype.card (Subgroup.center (Equiv.Perm (Fin 3))) = 1 ∧
    Fintype.card (CommTuple (QuaternionGroup 2) 3) = 176 ∧
    Fintype.card (Fin 3 → QuaternionGroup 2) = 512 ∧
    Fintype.card (FlatOrbits3D (QuaternionGroup 2)) = 92 ∧
    Fintype.card (FlatOrbits2D (QuaternionGroup 2)) = 22 ∧
    (Finset.univ.filter fun O : FlatOrbits3D (QuaternionGroup 2) ↦
      q8OrbitShift (fun _ ↦ false) O = O).card = 92 ∧
    (∀ z : Fin 3 → Bool, z ≠ (fun _ ↦ false) →
      (Finset.univ.filter fun O : FlatOrbits3D (QuaternionGroup 2) ↦
        q8OrbitShift z O = O).card = 12) ∧
    (92 + 7 * 12) / 8 = 22 ∧ (92 - 12) / 8 = 10 ∧ 22 + 7 * 10 = 92 := by
  decide +kernel

/-- Exact rational Stage-1 & Mellin calibration benchmarks (`fibreCosh`, `gibbsWeight`, `M4NonSym`). -/
def fibreCosh (L : ℕ) : ℚ := 2 + 3 / ((L : ℚ) ^ 2 - 1)

theorem fibreCosh_step13_and_gt_two :
    fibreCosh 13 = 113 / 56 ∧
    ((1 : ℚ) / 80 - 1 / 700 = 31 / 2800) ∧
    (∀ {L : ℕ}, 2 ≤ L → (2 : ℚ) < fibreCosh L) := by
  refine ⟨by unfold fibreCosh; norm_num, by norm_num, fun {L} hL ↦ ?_⟩
  unfold fibreCosh
  have hL' : (2 : ℚ) ≤ (L : ℚ) := Nat.ofNat_le_cast.mpr hL
  have hden : (0 : ℚ) < (L : ℚ) ^ 2 - 1 := by nlinarith
  linarith [div_pos (by norm_num : (0 : ℚ) < 3) hden]

theorem sum_gibbsWeight_diff_eq_zero {n : ℕ} (lam : Fin (n + 1) → ℝ) (hpos : ∀ k, 0 < lam k) (L : ℕ) :
    (∑ k : Fin (n + 1),
      ((lam k) ^ L / (∑ j : Fin (n + 1), (lam j) ^ L) -
       (lam k) ^ (2 * L) / (∑ j : Fin (n + 1), (lam j) ^ (2 * L)))) = 0 := by
  have hZ1 : (∑ j : Fin (n + 1), (lam j) ^ L) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun j _ ↦ pow_pos (hpos j) L) Finset.univ_nonempty)
  have hZ2 : (∑ j : Fin (n + 1), (lam j) ^ (2 * L)) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun j _ ↦ pow_pos (hpos j) (2 * L)) Finset.univ_nonempty)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hZ1, div_self hZ2, sub_self]

def M4NonSym : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then (1 : ℚ) / (2 ^ ((j : ℕ) - (i : ℕ))) else 0

theorem nonsym_contraction_forgery :
    (∑ i : Fin 4, (Matrix.mulVec M4NonSym (![0, 0, 1, 0] : Fin 4 → ℚ) i) ^ 2) = 21 / 16 ∧
    (1 : ℚ) < 21 / 16 := by
  simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, M4NonSym]
  norm_num

end FlatBundleOrbits

/-! ## Section 2 (`HB2`): Sharp `SU(2)` Connected `β^{3/2}` Hot Bound (`su2_exp_swapDefect_ge_three_halves`) -/

section SU2ThreeHalves

/-- Bridge isomorphism between `PeterWeylSU2.SU2Group` and `LatticeGaugeModel4D.SU2Group`. -/
private def pwToSU2 : Aperanton.PeterWeylSU2.SU2Group ≃* SU2Group where
  toFun g := ⟨g.1, g.2⟩
  invFun h := ⟨h.1, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma pwToSU2_diag (θ : ℝ) :
    pwToSU2 (Aperanton.PeterWeylSU2.su2Diag θ) = Dmat θ := by
  apply Subtype.ext; apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pwToSU2, Aperanton.PeterWeylSU2.su2Diag, Aperanton.PeterWeylSU2.mkSU2,
      Dmat, su2OfPair, mul_comm Complex.I]

/-- Every `h ∈ SU2Group` is conjugate in `SU2Group` to `Dmat (Real.arccos (charPlaq ... h / 2))`. -/
theorem su2_conj_Dmat_arccos (h : SU2Group) :
    ∃ v : SU2Group, v⁻¹ * h * v = Dmat (Real.arccos (charPlaq SU2Group su2FundRep h / 2)) := by
  let g : Aperanton.PeterWeylSU2.SU2Group := pwToSU2.symm h
  obtain ⟨_hlo, _hhi, _htr, v₀, hv₀⟩ := Aperanton.PeterWeylSU2.su2_exists_conj_diag g
  have hchar : charPlaq SU2Group su2FundRep h / 2 = (Aperanton.PeterWeylSU2.su2Mat g 0 0).re := by
    rw [charPlaq_eq h]
    have hx : (h.1.1 0 0).re = (Aperanton.PeterWeylSU2.su2Mat g 0 0).re := rfl
    rw [hx]; ring
  refine ⟨pwToSU2 v₀, ?_⟩
  rw [hchar, ← pwToSU2_diag]
  have hm := congrArg pwToSU2 hv₀
  have hgh : pwToSU2 g = h := pwToSU2.apply_symm_apply h
  rw [map_mul, map_mul, map_inv, hgh] at hm
  exact hm

/-- **Weyl Mid-Arc Class-Average Inequality:**
For any non-negative continuous function `f : SU2Group → ℝ`, averaging `k ↦ f(k * Dmat θ * k⁻¹)` over
`probHaar SU2Group` and integrating `θ ∈ (π/4, 3π/4]` is bounded by `π * ∫ h, f h ∂(probHaar SU2Group)`. -/
theorem su2_midArc_conj_integral_le_pi_haar {f : SU2Group → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ h : SU2Group, 0 ≤ f h) :
    (∫ θ : ℝ, (∫ k : SU2Group, f (k * Dmat θ * k⁻¹) ∂(probHaar SU2Group))
      ∂((volume : Measure ℝ).restrict (Set.Ioc (Real.pi / 4) (3 * Real.pi / 4)))) ≤
      Real.pi * ∫ h : SU2Group, f h ∂(probHaar SU2Group) := by
  -- `fAvg h := ∫ k, f (k * h * k⁻¹)` is continuous, non-negative, conjugation-invariant, and has Haar integral `∫ f`:
  let fAvg : SU2Group → ℝ := fun h ↦ ∫ k : SU2Group, f (k * h * k⁻¹) ∂(probHaar SU2Group)
  have hfAvg_cont : Continuous fAvg :=
    continuous_integral_compact (probHaar SU2Group)
      (fun (h : SU2Group) (k : SU2Group) ↦ f (k * h * k⁻¹))
      (hf_cont.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv))
  have hfAvg_nn : ∀ h : SU2Group, 0 ≤ fAvg h :=
    fun h ↦ MeasureTheory.integral_nonneg fun k ↦ hf_nn _
  have hfAvg_conj : ∀ v h : SU2Group, fAvg (v⁻¹ * h * v) = fAvg h := by
    intro v h
    dsimp [fAvg]
    have hmul : (fun k : SU2Group ↦ f (k * (v⁻¹ * h * v) * k⁻¹)) =
        (fun k : SU2Group ↦ f ((k * v⁻¹) * h * (k * v⁻¹)⁻¹)) := by
      funext k; congr 1; group
    rw [hmul]
    exact MeasureTheory.integral_mul_right_eq_self (μ := probHaar SU2Group)
      (fun k : SU2Group ↦ f (k * h * k⁻¹)) v⁻¹
  have hfAvg_haar : (∫ h : SU2Group, fAvg h ∂(probHaar SU2Group)) =
      ∫ h : SU2Group, f h ∂(probHaar SU2Group) := by
    dsimp [fAvg]
    have hjoint : Continuous (Function.uncurry fun (h k : SU2Group) ↦ f (k * h * k⁻¹)) :=
      hf_cont.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
    rw [MeasureTheory.integral_integral_swap
      (hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ k : SU2Group,
        (∫ h : SU2Group, f (k * h * k⁻¹) ∂(probHaar SU2Group)) =
          ∫ h : SU2Group, f h ∂(probHaar SU2Group) := by
      intro k
      have hassoc : (fun h : SU2Group ↦ f (k * h * k⁻¹)) = fun h ↦ f (k * (h * k⁻¹)) :=
        funext fun _ ↦ by rw [mul_assoc]
      have hr := MeasureTheory.integral_mul_right_eq_self (μ := probHaar SU2Group)
        (fun h : SU2Group ↦ f (k * h)) k⁻¹
      have hl := MeasureTheory.integral_mul_left_eq_self (μ := probHaar SU2Group) f k
      rw [hassoc]
      exact hr.trans hl
    simp_rw [hinner]
    rw [MeasureTheory.integral_const]
    simp
  -- Express `fAvg h = F (charPlaq SU2Group su2FundRep h)` where `F x := fAvg (Dmat (Real.arccos (x / 2)))`:
  have hDmat_cont : Continuous Dmat := by
    unfold Dmat su2OfPair
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
    fin_cases i <;> fin_cases j
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero]
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact continuous_const
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact continuous_const
    · dsimp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]
      exact continuous_star.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  let F : ℝ → ℝ := fun x ↦ fAvg (Dmat (Real.arccos (x / 2)))
  have hF_cont : Continuous F :=
    hfAvg_cont.comp (hDmat_cont.comp (Real.continuous_arccos.comp (continuous_id.div_const 2)))
  have hfAvg_eq_F : ∀ h : SU2Group, fAvg h = F (charPlaq SU2Group su2FundRep h) := by
    intro h
    obtain ⟨v, hv⟩ := su2_conj_Dmat_arccos h
    calc fAvg h = fAvg (v⁻¹ * h * v) := (hfAvg_conj v h).symm
      _ = F (charPlaq SU2Group su2FundRep h) := by rw [hv]
  -- For `θ ∈ [0, π]`, `F (2 * Real.cos θ) = fAvg (Dmat θ)`:
  have hF_cos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, F (2 * Real.cos θ) = fAvg (Dmat θ) := by
    intro θ hθ
    dsimp [F]
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.arccos_cos hθ.1 hθ.2]
  -- Apply `su2_probHaar_charPlaq_eq_weyl F hF_cont`:
  have hweyl := su2_probHaar_charPlaq_eq_weyl F hF_cont
  simp_rw [← hfAvg_eq_F] at hweyl
  rw [hfAvg_haar] at hweyl
  -- Bound the restricted `(π/4, 3π/4]` integral by `2 * ∫_{0..π} F(2 cos θ) sin² θ`:
  have hsin_half : ∀ θ ∈ Set.Ioc (Real.pi / 4) (3 * Real.pi / 4), (1 / 2 : ℝ) ≤ Real.sin θ ^ 2 := by
    intro θ hθ
    have h1 : Real.sin (Real.pi / 4) ≤ Real.sin θ := by
      by_cases hle : θ ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hθ.1.le
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [hθ.2])
    have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    rw [hsin4] at h1
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    have hsq := sq_le_sq' (by linarith) h1
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hsub : Set.Ioc (Real.pi / 4) (3 * Real.pi / 4) ⊆ Set.Ioc 0 Real.pi := fun θ hθ ↦
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hint_full : Integrable (fun θ : ℝ ↦ 2 * (F (2 * Real.cos θ) * Real.sin θ ^ 2))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 Real.pi)) :=
    (Continuous.integrableOn_Ioc (by fun_prop))
  calc (∫ θ : ℝ, fAvg (Dmat θ) ∂((volume : Measure ℝ).restrict (Set.Ioc (Real.pi / 4) (3 * Real.pi / 4))))
      ≤ ∫ θ : ℝ, 2 * (F (2 * Real.cos θ) * Real.sin θ ^ 2)
          ∂((volume : Measure ℝ).restrict (Set.Ioc (Real.pi / 4) (3 * Real.pi / 4))) := by
        refine MeasureTheory.integral_mono_ae
          ((hfAvg_cont.comp hDmat_cont).integrableOn_Ioc)
          (hint_full.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hIcc : θ ∈ Set.Icc 0 Real.pi := ⟨(hsub hθ).1.le, (hsub hθ).2⟩
        rw [hF_cos θ hIcc]
        have hs := hsin_half θ hθ
        have hnn := hfAvg_nn (Dmat θ)
        nlinarith
    _ ≤ ∫ θ : ℝ, 2 * (F (2 * Real.cos θ) * Real.sin θ ^ 2)
          ∂((volume : Measure ℝ).restrict (Set.Ioc 0 Real.pi)) := by
        refine MeasureTheory.integral_mono_measure (Measure.restrict_mono hsub le_rfl)
          (Filter.Eventually.of_forall fun θ ↦ ?_) hint_full
        have hnn : 0 ≤ F (2 * Real.cos θ) := by dsimp [F]; exact hfAvg_nn _
        exact mul_nonneg (by norm_num) (mul_nonneg hnn (sq_nonneg _))
    _ = 2 * ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos θ) * Real.sin θ ^ 2 := by
        rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    _ = Real.pi * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos θ) * Real.sin θ ^ 2) := by
        have hp : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hp]
    _ = Real.pi * ∫ h : SU2Group, f h ∂(probHaar SU2Group) := by rw [← hweyl]

/-- Pack `(a₀, β₃) ∈ ℝ × (Fin 3 → ℝ)` into `Fin 4 → ℝ`. -/
def alphaCons (r : ℝ × (Fin 3 → ℝ)) : Fin 4 → ℝ :=
  Fin.cons r.1 r.2

lemma continuous_alphaCons : Continuous alphaCons := by
  refine continuous_pi fun μ ↦ ?_
  fin_cases μ
  · exact continuous_fst
  · exact (continuous_apply 0).comp continuous_snd
  · exact (continuous_apply 1).comp continuous_snd
  · exact (continuous_apply 2).comp continuous_snd

/-- Conjugated background weight `GwConj γ k r U = Gw γ (alphaCons r) (gaugeTransform4D (fun _ ↦ k⁻¹) U)`. -/
def GwConj {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (γ : ℝ) (k : SU2Group) (r : ℝ × (Fin 3 → ℝ))
    (U : Link4D N → SU2Group) : ℝ :=
  Gw γ (alphaCons r) (gaugeTransform4D (fun _ : Site4D N ↦ k⁻¹) U)

lemma GwConj_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (γ : ℝ) (k : SU2Group) (r : ℝ × (Fin 3 → ℝ))
    (U : Link4D N → SU2Group) : 0 ≤ GwConj γ k r U :=
  Gw_nonneg γ (alphaCons r) _

lemma GwConj_le_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {γ : ℝ} (hγ : 0 ≤ γ) (k : SU2Group)
    (r : ℝ × (Fin 3 → ℝ)) (U : Link4D N → SU2Group) : GwConj γ k r U ≤ 1 :=
  Gw_le_one hγ (alphaCons r) _

lemma continuous_GwConj_one {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (γ : ℝ) (U : Link4D N → SU2Group) :
    Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ GwConj γ p.1 p.2 U) := by
  unfold GwConj Gw
  refine continuous_finsetProd _ fun l _ ↦ ?_
  have hgl : Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦
      gaugeTransform4D (fun _ : Site4D N ↦ p.1⁻¹) U l) := by
    change Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ p.1⁻¹ * U l * (p.1⁻¹)⁻¹)
    have hk : Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ p.1) := continuous_fst
    have hu : Continuous (fun _ : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ U l) := continuous_const
    exact (hk.inv.mul hu).mul hk.inv.inv
  by_cases h : wraps l
  · have hg : Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦
        ((gaugeTransform4D (fun _ : Site4D N ↦ p.1⁻¹) U l).1.1 0 0)) :=
      (continuous_entry 0 0).comp hgl
    have ha : Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ alphaCons p.2 l.2) :=
      (continuous_apply l.2).comp (continuous_alphaCons.comp continuous_snd)
    have hc : Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦
        Real.exp (-γ * (2 - 2 *
          (((gaugeTransform4D (fun _ : Site4D N ↦ p.1⁻¹) U l).1.1 0 0).re * Real.cos (alphaCons p.2 l.2) +
           ((gaugeTransform4D (fun _ : Site4D N ↦ p.1⁻¹) U l).1.1 0 0).im * Real.sin (alphaCons p.2 l.2))))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul
        (((Complex.continuous_re.comp hg).mul (Real.continuous_cos.comp ha)).add
          ((Complex.continuous_im.comp hg).mul (Real.continuous_sin.comp ha))))))
    exact hc.congr fun p ↦ (kw_cc_wraps γ (alphaCons p.2) h _).symm
  · have hc : Continuous (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦
        Real.exp (-γ * rho (gaugeTransform4D (fun _ : Site4D N ↦ p.1⁻¹) U l))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_rho.comp hgl))
    exact hc.congr fun p ↦ (kw_cc_not_wraps γ (alphaCons p.2) h _).symm

lemma continuous_GwConj_pair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (γ : ℝ) :
    Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
      GwConj γ q.1.1 q.1.2 q.2) := by
  unfold GwConj Gw
  refine continuous_finsetProd _ fun l _ ↦ ?_
  have hgl : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
      gaugeTransform4D (fun _ : Site4D N ↦ q.1.1⁻¹) q.2 l) := by
    change Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
      q.1.1⁻¹ * q.2 l * (q.1.1⁻¹)⁻¹)
    have hk : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    have hl : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦ q.2 l) :=
      (continuous_apply l).comp continuous_snd
    exact (hk.inv.mul hl).mul hk.inv.inv
  by_cases h : wraps l
  · have hg : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
        ((gaugeTransform4D (fun _ : Site4D N ↦ q.1.1⁻¹) q.2 l).1.1 0 0)) :=
      (continuous_entry 0 0).comp hgl
    have ha : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
        alphaCons q.1.2 l.2) :=
      (continuous_apply l.2).comp (continuous_alphaCons.comp (continuous_snd.comp continuous_fst))
    have hc : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
        Real.exp (-γ * (2 - 2 *
          (((gaugeTransform4D (fun _ : Site4D N ↦ q.1.1⁻¹) q.2 l).1.1 0 0).re * Real.cos (alphaCons q.1.2 l.2) +
           ((gaugeTransform4D (fun _ : Site4D N ↦ q.1.1⁻¹) q.2 l).1.1 0 0).im * Real.sin (alphaCons q.1.2 l.2))))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul
        (((Complex.continuous_re.comp hg).mul (Real.continuous_cos.comp ha)).add
          ((Complex.continuous_im.comp hg).mul (Real.continuous_sin.comp ha))))))
    exact hc.congr fun q ↦ (kw_cc_wraps γ (alphaCons q.1.2) h _).symm
  · have hc : Continuous (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
        Real.exp (-γ * rho (gaugeTransform4D (fun _ : Site4D N ↦ q.1.1⁻¹) q.2 l))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_rho.comp hgl))
    exact hc.congr fun q ↦ (kw_cc_not_wraps γ (alphaCons q.1.2) h _).symm

/-- Restricted Lebesgue measure on `(π/4, 3π/4]`. -/
def arcMid : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioc (Real.pi / 4) (3 * Real.pi / 4))

instance instIsFiniteMeasureArcMid : IsFiniteMeasure arcMid := by
  unfold arcMid; infer_instance

/-- Product Lebesgue measure on `(0, 2π]³`. -/
def nu3 : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))

instance instIsFiniteMeasureNu3 : IsFiniteMeasure nu3 := by
  unfold nu3; infer_instance

/-- Measure on `(π/4, 3π/4] × (0, 2π]³` of total mass `(π/2) * (2π)³ = 4 π⁴`. -/
def nuMid : Measure (ℝ × (Fin 3 → ℝ)) :=
  arcMid.prod nu3

instance instIsFiniteMeasureNuMid : IsFiniteMeasure nuMid := by
  unfold nuMid; infer_instance

lemma nuMid_real_univ : nuMid.real Set.univ = 4 * Real.pi ^ 4 := by
  unfold nuMid arcMid nu3
  rw [MeasureTheory.measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, MeasureTheory.Measure.pi_univ]
  simp only [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 := by ring
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Pointwise average of `GwConj γ k r U` over `(k, r) ∈ probHaar SU2Group × nuMid`:
bounded by `(∏ y ∈ treeSites, exp(-γ * rho(U(lk y)))) * (π * Jint γ * Bbound γ ^ 3)`. -/
theorem int_conj_mid_Gw_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {γ : ℝ} (hγ : 0 < γ)
    (U : Link4D N → SU2Group) :
    (∫ p : SU2Group × (ℝ × (Fin 3 → ℝ)), GwConj γ p.1 p.2 U ∂((probHaar SU2Group).prod nuMid)) ≤
      (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
        (Real.pi * Jint γ * Bbound γ ^ 3) := by
  have hrho_conj : ∀ (k : SU2Group) (g : SU2Group), rho (k⁻¹ * g * k) = rho g := by
    intro k g
    unfold rho
    have hc := charPlaq_conj SU2Group su2FundRep k⁻¹ g
    simp only [inv_inv] at hc
    rw [hc]
  have hU'_apply : ∀ (k : SU2Group) (e : Link4D N),
      gaugeTransform4D (fun _ : Site4D N ↦ k⁻¹) U e = k⁻¹ * U e * k := by
    intro k e; simp [gaugeTransform4D]
  let f₀ : SU2Group → ℝ := fun h ↦ Real.exp (-γ * rho (U ((wsite : Site4D N), 0) * h⁻¹))
  have hf₀_cont : Continuous f₀ :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_rho.comp (continuous_const.mul continuous_inv)))
  have hf₀_nn : ∀ h : SU2Group, 0 ≤ f₀ h := fun _ ↦ (Real.exp_pos _).le
  have h0_eq : ∀ (k : SU2Group) (a₀ : ℝ),
      Real.exp (-γ * rho ((k⁻¹ * U ((wsite : Site4D N), 0) * k) * (Dmat a₀)⁻¹)) =
        f₀ (k * Dmat a₀ * k⁻¹) := by
    intro k a₀
    dsimp [f₀]
    have hconj := hrho_conj k (U ((wsite : Site4D N), 0) * (k * Dmat a₀ * k⁻¹)⁻¹)
    have hgrp : k⁻¹ * (U ((wsite : Site4D N), 0) * (k * Dmat a₀ * k⁻¹)⁻¹) * k =
        (k⁻¹ * U ((wsite : Site4D N), 0) * k) * (Dmat a₀)⁻¹ := by group
    rw [← hgrp, hconj]
  set Ttree : ℝ := ∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))
  have hT_nn : 0 ≤ Ttree := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  let g3 : SU2Group → (Fin 3 → ℝ) → ℝ := fun k b ↦
    ∏ i : Fin 3, Real.exp (-γ * rho ((k⁻¹ * U ((wsite : Site4D N), i.succ) * k) * (Dmat (b i))⁻¹))
  let rhsFn : SU2Group × (ℝ × (Fin 3 → ℝ)) → ℝ := fun p ↦
    Ttree * (f₀ (p.1 * Dmat p.2.1 * p.1⁻¹) * g3 p.1 p.2.2)
  have hpt : ∀ (k : SU2Group) (r : ℝ × (Fin 3 → ℝ)), GwConj γ k r U ≤ rhsFn (k, r) := by
    intro k r
    have hle := Gw_le (N := N) hγ.le (alphaCons r) (gaugeTransform4D (fun _ : Site4D N ↦ k⁻¹) U)
    unfold GwConj
    refine hle.trans (le_of_eq ?_)
    dsimp only [rhsFn, g3]
    congr 1
    · refine Finset.prod_congr rfl fun y _ ↦ ?_
      rw [hU'_apply, hrho_conj]
    · rw [Fin.prod_univ_succ]
      simp only [alphaCons, Fin.cons_zero, Fin.cons_succ, hU'_apply, h0_eq]
  have hDmat_cont : Continuous Dmat := by
    unfold Dmat su2OfPair
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
    fin_cases i <;> fin_cases j
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero]
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact continuous_const
    · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      exact continuous_const
    · dsimp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]
      exact continuous_star.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hGwConj_cont : Continuous fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ GwConj γ p.1 p.2 U :=
    continuous_GwConj_one γ U
  have hrhs_cont : Continuous rhsFn := by
    dsimp only [rhsFn, g3]
    refine continuous_const.mul ?_
    refine Continuous.mul ?_ (continuous_finsetProd _ fun i _ ↦ ?_)
    · exact hf₀_cont.comp ((continuous_fst.mul (hDmat_cont.comp (continuous_fst.comp continuous_snd))).mul continuous_fst.inv)
    · have hk : Continuous fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦
          (p.1⁻¹ * U ((wsite : Site4D N), i.succ) * p.1) * (Dmat (p.2.2 i))⁻¹ :=
        ((continuous_fst.inv.mul continuous_const).mul continuous_fst).mul
          (hDmat_cont.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))).inv
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_rho.comp hk))
  have hrhs_bdd : ∀ p : SU2Group × (ℝ × (Fin 3 → ℝ)), ‖rhsFn p‖ ≤ 1 := by
    intro p
    have hnn : 0 ≤ rhsFn p := mul_nonneg hT_nn (mul_nonneg (hf₀_nn _)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1 : Ttree ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun y _ ↦
      Real.exp_le_one_iff.mpr (by nlinarith [rho_nonneg (U (lk y))])
    have h2 : f₀ (p.1 * Dmat p.2.1 * p.1⁻¹) ≤ 1 := by
      dsimp [f₀]; exact Real.exp_le_one_iff.mpr (by nlinarith [rho_nonneg (U ((wsite : Site4D N), 0) * (p.1 * Dmat p.2.1 * p.1⁻¹)⁻¹)])
    have h3 : g3 p.1 p.2.2 ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
      Real.exp_le_one_iff.mpr (by nlinarith [rho_nonneg ((p.1⁻¹ * U ((wsite : Site4D N), i.succ) * p.1) * (Dmat (p.2.2 i))⁻¹)])
    have h23 : f₀ (p.1 * Dmat p.2.1 * p.1⁻¹) * g3 p.1 p.2.2 ≤ 1 :=
      (mul_le_mul h2 h3 (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) zero_le_one).trans (by norm_num)
    exact (mul_le_mul h1 h23 (mul_nonneg (hf₀_nn _) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)) zero_le_one).trans (by norm_num)
  have hInt_rhs : Integrable rhsFn ((probHaar SU2Group).prod nuMid) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hrhs_cont.aestronglyMeasurable (Filter.Eventually.of_forall hrhs_bdd)
  have hInt_lhs : Integrable (fun p : SU2Group × (ℝ × (Fin 3 → ℝ)) ↦ GwConj γ p.1 p.2 U)
      ((probHaar SU2Group).prod nuMid) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hGwConj_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (GwConj_nonneg γ p.1 p.2 U)]
        exact GwConj_le_one hγ.le p.1 p.2 U)
  calc (∫ p : SU2Group × (ℝ × (Fin 3 → ℝ)), GwConj γ p.1 p.2 U ∂((probHaar SU2Group).prod nuMid))
      ≤ ∫ p : SU2Group × (ℝ × (Fin 3 → ℝ)), rhsFn p ∂((probHaar SU2Group).prod nuMid) :=
        MeasureTheory.integral_mono hInt_lhs hInt_rhs fun p ↦ hpt p.1 p.2
    _ = ∫ k : SU2Group, (∫ r : ℝ × (Fin 3 → ℝ), rhsFn (k, r) ∂nuMid) ∂(probHaar SU2Group) :=
        MeasureTheory.integral_prod rhsFn hInt_rhs
    _ ≤ Ttree * (Real.pi * Jint γ * Bbound γ ^ 3) := by
        have hinner_k : ∀ k : SU2Group,
            (∫ r : ℝ × (Fin 3 → ℝ), rhsFn (k, r) ∂nuMid) ≤
              Ttree * Bbound γ ^ 3 * ∫ a₀ : ℝ, f₀ (k * Dmat a₀ * k⁻¹) ∂arcMid := by
          intro k
          dsimp only [rhsFn]
          rw [MeasureTheory.integral_const_mul]
          have hprod_mul : (∫ r : ℝ × (Fin 3 → ℝ), f₀ (k * Dmat r.1 * k⁻¹) * g3 k r.2 ∂nuMid) =
              (∫ a₀ : ℝ, f₀ (k * Dmat a₀ * k⁻¹) ∂arcMid) * (∫ b : Fin 3 → ℝ, g3 k b ∂nu3) := by
            unfold nuMid
            exact MeasureTheory.integral_prod_mul (fun a₀ : ℝ ↦ f₀ (k * Dmat a₀ * k⁻¹)) (g3 k)
          rw [hprod_mul]
          have hg3_prod : (∫ b : Fin 3 → ℝ, g3 k b ∂nu3) =
              ∏ i : Fin 3, ∫ a : ℝ,
                Real.exp (-γ * rho ((k⁻¹ * U ((wsite : Site4D N), i.succ) * k) * (Dmat a)⁻¹))
                ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))) := by
            unfold nu3 g3
            exact MeasureTheory.integral_fintype_prod_eq_prod
              (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))
              (fun i a ↦ Real.exp (-γ * rho ((k⁻¹ * U ((wsite : Site4D N), i.succ) * k) * (Dmat a)⁻¹)))
          have hg3_le : (∫ b : Fin 3 → ℝ, g3 k b ∂nu3) ≤ Bbound γ ^ 3 := by
            rw [hg3_prod]
            calc (∏ i : Fin 3, ∫ a : ℝ,
                  Real.exp (-γ * rho ((k⁻¹ * U ((wsite : Site4D N), i.succ) * k) * (Dmat a)⁻¹))
                  ∂((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))))
                ≤ ∏ _i : Fin 3, Bbound γ := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le)
                    fun i _ ↦ ?_
                  have hc := circle_bound hγ (k⁻¹ * U ((wsite : Site4D N), i.succ) * k)
                  rwa [intervalIntegral.integral_of_le (by positivity)] at hc
              _ = Bbound γ ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h0_nn : 0 ≤ ∫ a₀ : ℝ, f₀ (k * Dmat a₀ * k⁻¹) ∂arcMid :=
            MeasureTheory.integral_nonneg fun _ ↦ hf₀_nn _
          have hm := mul_le_mul_of_nonneg_left hg3_le h0_nn
          have hmT := mul_le_mul_of_nonneg_left hm hT_nn
          linarith
        have hjoint0_cont : Continuous fun q : SU2Group × ℝ ↦ f₀ (q.1 * Dmat q.2 * q.1⁻¹) :=
          hf₀_cont.comp ((continuous_fst.mul (hDmat_cont.comp continuous_snd)).mul continuous_fst.inv)
        have hjoint0_int : Integrable (fun q : SU2Group × ℝ ↦ f₀ (q.1 * Dmat q.2 * q.1⁻¹))
            ((probHaar SU2Group).prod arcMid) :=
          Integrable.mono' (integrable_const (1 : ℝ)) hjoint0_cont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun q ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hf₀_nn _)]
              dsimp [f₀]
              exact Real.exp_le_one_iff.mpr (by nlinarith [rho_nonneg (U ((wsite : Site4D N), 0) * (q.1 * Dmat q.2 * q.1⁻¹)⁻¹)]))
        have hB3_nn : 0 ≤ Bbound γ ^ 3 := pow_nonneg (by unfold Bbound; positivity) 3
        calc (∫ k : SU2Group, (∫ r : ℝ × (Fin 3 → ℝ), rhsFn (k, r) ∂nuMid) ∂(probHaar SU2Group))
            ≤ ∫ k : SU2Group,
                (Ttree * Bbound γ ^ 3 * ∫ a₀ : ℝ, f₀ (k * Dmat a₀ * k⁻¹) ∂arcMid)
                ∂(probHaar SU2Group) :=
              MeasureTheory.integral_mono hInt_rhs.integral_prod_left
                (hjoint0_int.integral_prod_left.const_mul (Ttree * Bbound γ ^ 3)) hinner_k
          _ = Ttree * Bbound γ ^ 3 *
                ∫ a₀ : ℝ, (∫ k : SU2Group, f₀ (k * Dmat a₀ * k⁻¹) ∂(probHaar SU2Group)) ∂arcMid := by
              rw [MeasureTheory.integral_const_mul,
                MeasureTheory.integral_integral_swap (f := fun k a₀ ↦ f₀ (k * Dmat a₀ * k⁻¹)) hjoint0_int]
          _ ≤ Ttree * Bbound γ ^ 3 * (Real.pi * ∫ h : SU2Group, f₀ h ∂(probHaar SU2Group)) := by
              unfold arcMid
              exact mul_le_mul_of_nonneg_left (su2_midArc_conj_integral_le_pi_haar hf₀_cont hf₀_nn)
                (mul_nonneg hT_nn hB3_nn)
          _ = Ttree * (Real.pi * Jint γ * Bbound γ ^ 3) := by
              have hf₀_J : (∫ h : SU2Group, f₀ h ∂(probHaar SU2Group)) = Jint γ := by
                dsimp [f₀]
                rw [MeasureTheory.integral_inv_eq_self
                  (fun h : SU2Group ↦ Real.exp (-γ * rho (U ((wsite : Site4D N), 0) * h))) (probHaar SU2Group),
                  MeasureTheory.integral_mul_left_eq_self
                  (fun h : SU2Group ↦ Real.exp (-γ * rho h)) (U ((wsite : Site4D N), 0))]
                rfl
              rw [hf₀_J]; ring

/-- Strengthened partition-function lower bound on any 4D box `N`:
`(4 * π⁴) * e^{2βP} * J(γ)^{3V} * (J(γ) - 16 β P M(γ)) ≤ (π * J(γ) * B(γ)³) * Z(β)`. -/
theorem core_bound_three_halves {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {β : ℝ} (hβ : 0 ≤ β) {γ : ℝ} (hγ : 0 < γ) :
    (4 * Real.pi ^ 4) * (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
      (Jint γ ^ (3 * Fintype.card (Site4D N)) *
        (Jint γ - 16 * β * (Fintype.card (Plaquette4D N) : ℝ) * Mint γ))) ≤
      (Real.pi * Jint γ * Bbound γ ^ 3) *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N := by
  classical
  have hFc : Continuous
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β : (Link4D N → SU2Group) → ℝ) :=
    continuous_wilsonBoltzmann4D SU2Group (continuous_charPlaq SU2Group su2FundRep) β
  have hF0 : ∀ U : Link4D N → SU2Group,
      0 ≤ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U :=
    fun _ ↦ (Real.exp_pos _).le
  have hJ := Jint_pos γ
  have hJc : Jint γ ^ (treeSites : Finset (Site4D N)).card ≠ 0 := pow_ne_zero _ hJ.ne'
  have hper_k_alpha : ∀ p : SU2Group × (ℝ × (Fin 3 → ℝ)),
      LBc N β γ ≤ ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ p.1 p.2 U
        ∂(linkHaar4D SU2Group N) := by
    intro ⟨k, r⟩
    have mp := gauge_measurePreserving (N := N) (fun _ : Site4D N ↦ k⁻¹)
    have hc : Continuous fun U : Link4D N → SU2Group ↦
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ (alphaCons r) U :=
      hFc.mul (continuous_Gw (N := N) γ (alphaCons r))
    have heq : (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ (alphaCons r) U
        ∂(linkHaar4D SU2Group N)) =
        ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ k r U
          ∂(linkHaar4D SU2Group N) := by
      calc (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ (alphaCons r) U
            ∂(linkHaar4D SU2Group N))
          = ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * Gw γ (alphaCons r) U
              ∂(Measure.map (gaugeTransform4D (fun _ : Site4D N ↦ k⁻¹)) (linkHaar4D SU2Group N)) := by
              rw [mp.map_eq]
        _ = ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β
              (gaugeTransform4D (fun _ : Site4D N ↦ k⁻¹) U) * GwConj γ k r U
              ∂(linkHaar4D SU2Group N) :=
              MeasureTheory.integral_map mp.measurable.aemeasurable hc.aestronglyMeasurable
        _ = ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ k r U
              ∂(linkHaar4D SU2Group N) := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
              change wilsonBoltzmann4D _ β (gaugeTransform4D _ U) * _ = _
              rw [wilsonBoltzmann4D_gauge_invariant (charPlaq SU2Group su2FundRep)
                (fun h u ↦ charPlaq_conj SU2Group su2FundRep h u) β _ U]
    rw [← heq]
    exact per_alpha_lower hβ γ (alphaCons r)
  let paramMeas := (probHaar SU2Group).prod nuMid
  have hparam_univ : paramMeas.real Set.univ = 4 * Real.pi ^ 4 := by
    dsimp [paramMeas]
    rw [MeasureTheory.measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      ← MeasureTheory.measureReal_def, nuMid_real_univ]
  have hΦc : Continuous fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * GwConj γ q.1.1 q.1.2 q.2 :=
    (hFc.comp continuous_snd).mul (continuous_GwConj_pair (N := N) γ)
  have hΦb : ∀ q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group),
      ‖wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * GwConj γ q.1.1 q.1.2 q.2‖ ≤
        Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) := by
    intro q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 q.2) (GwConj_nonneg γ q.1.1 q.1.2 q.2))]
    calc wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * GwConj γ q.1.1 q.1.2 q.2
        ≤ Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) * 1 :=
          mul_le_mul (boltzmann_upper hβ q.2) (GwConj_le_one hγ.le q.1.1 q.1.2 q.2)
            (GwConj_nonneg γ q.1.1 q.1.2 q.2) (Real.exp_pos _).le
      _ = _ := mul_one _
  have hΦi : Integrable (fun q : (SU2Group × (ℝ × (Fin 3 → ℝ))) × (Link4D N → SU2Group) ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β q.2 * GwConj γ q.1.1 q.1.2 q.2)
      (paramMeas.prod (linkHaar4D SU2Group N)) :=
    Integrable.mono' (integrable_const (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ))))
      hΦc.aestronglyMeasurable (Filter.Eventually.of_forall hΦb)
  have h12 : (4 * Real.pi ^ 4) * LBc N β γ ≤
      ∫ p, (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ p.1 p.2 U
        ∂(linkHaar4D SU2Group N)) ∂paramMeas := by
    have hconst : (∫ _p : SU2Group × (ℝ × (Fin 3 → ℝ)), LBc N β γ ∂paramMeas) = (4 * Real.pi ^ 4) * LBc N β γ := by
      rw [MeasureTheory.integral_const, hparam_univ, smul_eq_mul]
    rw [← hconst]
    exact MeasureTheory.integral_mono (integrable_const (LBc N β γ)) hΦi.integral_prod_left hper_k_alpha
  have h3 : (∫ p, (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ p.1 p.2 U
        ∂(linkHaar4D SU2Group N)) ∂paramMeas) =
      ∫ U, (∫ p, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ p.1 p.2 U ∂paramMeas)
        ∂(linkHaar4D SU2Group N) :=
    MeasureTheory.integral_integral_swap hΦi
  have hTc : Continuous fun U : Link4D N → SU2Group ↦
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          (Real.pi * Jint γ * Bbound γ ^ 3)) :=
    hFc.mul ((continuous_finsetProd _ fun y _ ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_rho.comp (continuous_apply (lk y))))).mul continuous_const)
  have h4 : (∫ U, (∫ p, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * GwConj γ p.1 p.2 U ∂paramMeas)
        ∂(linkHaar4D SU2Group N)) ≤
      ∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          (Real.pi * Jint γ * Bbound γ ^ 3)) ∂(linkHaar4D SU2Group N) := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun U ↦ MeasureTheory.integral_nonneg fun p ↦ mul_nonneg (hF0 U) (GwConj_nonneg γ p.1 p.2 U))
      (integrable_continuous_linkHaar4D SU2Group hTc)
      (Filter.Eventually.of_forall fun U ↦ ?_)
    change (∫ p, wilsonBoltzmann4D _ β U * GwConj γ p.1 p.2 U ∂paramMeas) ≤ _
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (int_conj_mid_Gw_le hγ U) (hF0 U)
  -- Tree smearing (`SU2HotWitness.smear`) exactly as in `SU2HotWitness.main_ineq`:
  have hκc : Continuous fun g : SU2Group ↦ Real.exp (-γ * rho g) / Jint γ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_rho)).div_const _
  have hκ1 : ∫ g : SU2Group, Real.exp (-γ * rho g) / Jint γ ∂(probHaar SU2Group) = 1 := by
    rw [MeasureTheory.integral_div]; exact div_self hJ.ne'
  have hsm := smear (N := N) lk rk
    (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β) hFc
    (fun g U ↦ wilsonBoltzmann4D_gauge_invariant (charPlaq SU2Group su2FundRep)
      (fun h u ↦ charPlaq_conj SU2Group su2FundRep h u) β g U)
    (fun g : SU2Group ↦ Real.exp (-γ * rho g) / Jint γ) hκc hκ1
    (treeSites : Finset (Site4D N)).card treeSites rfl
    (fun y hy ↦ ⟨lk_target y, rk_lk_lt (ne_zero_of_mem_treeSites hy)⟩)
  have h56 : (∫ U, wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
          (Real.pi * Jint γ * Bbound γ ^ 3)) ∂(linkHaar4D SU2Group N)) =
      (Real.pi * Jint γ * Bbound γ ^ 3) * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := by
    have hpt_sm : ∀ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          ((∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) *
            (Real.pi * Jint γ * Bbound γ ^ 3)) =
        ((Real.pi * Jint γ * Bbound γ ^ 3) * Jint γ ^ (treeSites : Finset (Site4D N)).card) *
          (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            ∏ y ∈ (treeSites : Finset (Site4D N)), (Real.exp (-γ * rho (U (lk y))) / Jint γ)) := by
      intro U
      rw [Finset.prod_div_distrib, Finset.prod_const]
      have hcancel := div_mul_cancel₀
        (∏ y ∈ (treeSites : Finset (Site4D N)), Real.exp (-γ * rho (U (lk y)))) hJc
      linear_combination
        (-(wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U * (Real.pi * Jint γ * Bbound γ ^ 3))) * hcancel
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt_sm),
      MeasureTheory.integral_const_mul, hsm]
    unfold wilsonPartition4D; ring
  have hchain : (4 * Real.pi ^ 4) * LBc N β γ ≤
      (Real.pi * Jint γ * Bbound γ ^ 3) * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := by
    linarith [h12, h3, h4, h56]
  unfold LBc at hchain
  have hc1 : Fintype.card (Link4D N) =
      (treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) + 1 := card_link_eq
  have hc2 : Fintype.card (Link4D N) - 1 =
      (treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) := by omega
  rw [hc2, hc1] at hchain
  have hJt : 0 < Jint γ ^ (treeSites : Finset (Site4D N)).card := pow_pos hJ _
  refine le_of_mul_le_mul_left ?_ hJt
  calc Jint γ ^ (treeSites : Finset (Site4D N)).card *
        ((4 * Real.pi ^ 4) * (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
          (Jint γ ^ (3 * Fintype.card (Site4D N)) *
            (Jint γ - 16 * β * (Fintype.card (Plaquette4D N) : ℝ) * Mint γ))))
      = (4 * Real.pi ^ 4) * (Real.exp (2 * β * (Fintype.card (Plaquette4D N) : ℝ)) *
          (Jint γ ^ ((treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N) + 1) -
            16 * β * (Fintype.card (Plaquette4D N) : ℝ) *
              (Mint γ * Jint γ ^ ((treeSites : Finset (Site4D N)).card + 3 * Fintype.card (Site4D N))))) := by ring
    _ ≤ (Real.pi * Jint γ * Bbound γ ^ 3) * (Jint γ ^ (treeSites : Finset (Site4D N)).card *
          wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := hchain
    _ = Jint γ ^ (treeSites : Finset (Site4D N)).card *
          ((Real.pi * Jint γ * Bbound γ ^ 3) *
            wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N) := by ring

/-- **HB2 (`su2_exp_swapDefect_ge_three_halves`).**
For every positive box side `L > 0`, there is `c > 0` such that for all `β ≥ 1`,
`c * β * Real.sqrt β ≤ Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L)`,
upgrading `SU2HotWitness.exp_swapDefect_ge` from `√β` (`1/2`) to the sharp rank-`1` exponent `3/2`. -/
theorem su2_exp_swapDefect_ge_three_halves {L : ℕ} (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 1 ≤ β →
      c * β * Real.sqrt β ≤
        Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) := by
  have : NeZero L := ⟨hL.ne'⟩
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hLr
  set P : ℝ := 48 * (L : ℝ) ^ 4
  have hP1 : 1 ≤ P := by dsimp [P]; linarith
  set K : ℝ := 552960 * P
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK0 : 0 < K := by linarith
  set sK : ℝ := Real.sqrt K
  have hsK : 0 < sK := Real.sqrt_pos.mpr hK0
  generalize hn_def : 24 * L ^ 4 = n
  set q : ℝ := 1 / (2160 * (K * sK))
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨q ^ n * (K * sK) / (144 * 61440), by positivity, ?_⟩
  intro β hβ1
  have hβ0 : 0 < β := by linarith
  set sβ : ℝ := Real.sqrt β
  have hsβ : 0 < sβ := Real.sqrt_pos.mpr hβ0
  set γ : ℝ := K * β
  have hγ1 : 1 ≤ γ := one_le_mul_of_one_le_of_one_le hK1 hβ1
  have hγ0 : 0 < γ := by linarith
  set s : ℝ := Real.sqrt γ
  have hs : 0 < s := Real.sqrt_pos.mpr hγ0
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hssK : s = sK * sβ := Real.sqrt_mul hK0.le β
  have hcore := core_bound_three_halves (N := boxHalf4D L) hβ0.le hγ0
  rw [card_plaquette4D_half L, card_site_half L] at hcore
  have h3V : 3 * (8 * L ^ 4) = n := by rw [← hn_def]; ring
  have hcastP : ((48 * L ^ 4 : ℕ) : ℝ) = P := by dsimp [P]; push_cast; ring
  rw [h3V, hcastP] at hcore
  have hsch := schur_form L hβ0.le
  rw [hn_def, show (48 : ℝ) * (L : ℝ) ^ 4 = P from rfl] at hsch
  have hJβ_pos : 0 < Jint β := Jint_pos β
  have hJγ_pos : 0 < Jint γ := Jint_pos γ
  have hJγ : 1 / (72 * (γ * s)) ≤ Jint γ := Jint_lower hγ1
  have hJβ : Jint β ≤ 30 / (β * sβ) := Jint_upper hβ0
  have hJγ_up : Jint γ ≤ 30 / (γ * s) := Jint_upper hγ0
  have hδ : 1 / (144 * (γ * s)) ≤ Jint γ - 16 * β * P * Mint γ :=
    half_bound hγ1 hβ0.le (by linarith : (0 : ℝ) ≤ P)
      (by dsimp [γ, K]; exact le_of_eq (by ring) : 552960 * β * P ≤ γ)
  have hqJ : q * Jint β ≤ Jint γ := by
    calc q * Jint β ≤ q * (30 / (β * sβ)) := mul_le_mul_of_nonneg_left hJβ hq.le
      _ = 1 / (72 * (γ * s)) := by
          dsimp [q, γ]; rw [hssK]
          field_simp; ring
      _ ≤ Jint γ := hJγ
  have hpow : q ^ n * Jint β ^ n ≤ Jint γ ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hq.le hJβ_pos.le) hqJ n
  have h1 : (q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))) ≤
      Jint γ ^ n * (Jint γ - 16 * β * P * Mint γ) :=
    mul_le_mul hpow hδ (by positivity) (pow_nonneg hJγ_pos.le n)
  -- Bound `Bbound γ ≤ 8 / s` from `Bbound γ ^ 4 = π^6 / γ^2`:
  have hB_nn : 0 ≤ Bbound γ := by unfold Bbound; positivity
  have hB_le : Bbound γ ≤ 8 / s := by
    have hB4 := Bbound_pow_four hγ0
    have hpi6 : Real.pi ^ 6 ≤ 4096 := by
      have hp4 : Real.pi ≤ 4 := Real.pi_le_four
      have hp0 : 0 ≤ Real.pi := Real.pi_pos.le
      have hp3 : Real.pi ^ 3 ≤ 64 :=
        calc Real.pi ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ hp0 hp4 3
          _ = 64 := by norm_num
      calc Real.pi ^ 6 = (Real.pi ^ 3) ^ 2 := by ring
        _ ≤ 64 ^ 2 := pow_le_pow_left₀ (pow_nonneg hp0 3) hp3 2
        _ = 4096 := by norm_num
    have h8_4 : (8 / s) ^ 4 = 4096 / γ ^ 2 := by
      rw [div_pow, show (8 : ℝ) ^ 4 = 4096 by norm_num,
        show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    have hle4 : Bbound γ ^ 4 ≤ (8 / s) ^ 4 := by
      rw [hB4, h8_4]
      exact div_le_div_of_nonneg_right hpi6 (by positivity)
    by_contra hgt
    push Not at hgt
    have hlt4 : (8 / s) ^ 4 < Bbound γ ^ 4 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  have hB3_le : Bbound γ ^ 3 ≤ 512 / (γ * s) := by
    calc Bbound γ ^ 3 ≤ (8 / s) ^ 3 := pow_le_pow_left₀ hB_nn hB_le 3
      _ = 512 / (γ * s) := by
          rw [div_pow, show (8 : ℝ) ^ 3 = 512 by norm_num,
            show s ^ 3 = s ^ 2 * s by ring, hs2]
  have hrhs_fac_pos : 0 < Real.pi * Jint γ * Bbound γ ^ 3 := by
    have hB_pos : 0 < Bbound γ := by
      have hB4 := Bbound_pow_four hγ0
      by_contra hle0
      have h0 : Bbound γ = 0 := le_antisymm (not_lt.mp hle0) hB_nn
      rw [h0, zero_pow (by decide)] at hB4
      have hp6 : 0 < Real.pi ^ 6 / γ ^ 2 := by positivity
      linarith
    exact mul_pos (mul_pos Real.pi_pos hJγ_pos) (pow_pos hB_pos 3)
  have hrhs_fac_le : Real.pi * Jint γ * Bbound γ ^ 3 ≤ 61440 / γ ^ 3 := by
    have hpJ : Real.pi * Jint γ ≤ 120 / (γ * s) := by
      calc Real.pi * Jint γ ≤ 4 * (30 / (γ * s)) :=
            mul_le_mul Real.pi_le_four hJγ_up hJγ_pos.le (by norm_num)
        _ = 120 / (γ * s) := by ring
    calc Real.pi * Jint γ * Bbound γ ^ 3
        ≤ (120 / (γ * s)) * (512 / (γ * s)) :=
          mul_le_mul hpJ hB3_le (pow_nonneg hB_nn 3) (by positivity)
      _ = 61440 / γ ^ 3 := by
          have hgs2 : (γ * s) * (γ * s) = γ ^ 3 := by
            calc (γ * s) * (γ * s) = γ ^ 2 * s ^ 2 := by ring
              _ = γ ^ 3 := by rw [hs2]; ring
          rw [div_mul_div_comm, hgs2]; norm_num
  have h4pi4_ge1 : (1 : ℝ) ≤ 4 * Real.pi ^ 4 :=
    calc (1 : ℝ) ≤ 4 * 3 ^ 4 := by norm_num
      _ ≤ 4 * Real.pi ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4) (by norm_num)
  have hkey_fac : (γ ^ 3 / 61440) * (Real.pi * Jint γ * Bbound γ ^ 3) ≤ 4 * Real.pi ^ 4 := by
    calc (γ ^ 3 / 61440) * (Real.pi * Jint γ * Bbound γ ^ 3)
        ≤ (γ ^ 3 / 61440) * (61440 / γ ^ 3) :=
          mul_le_mul_of_nonneg_left hrhs_fac_le (by positivity)
      _ = 1 := by field_simp
      _ ≤ 4 * Real.pi ^ 4 := h4pi4_ge1
  have hE : 0 < Real.exp (2 * β * P) := Real.exp_pos _
  have hnn : 0 ≤ Real.exp (2 * β * P) * ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s)))) :=
    mul_nonneg hE.le (mul_nonneg (mul_nonneg (pow_nonneg hq.le n) (pow_nonneg hJβ_pos.le n)) (by positivity))
  have hγ3_div : (γ ^ 3 / 61440) * (1 / (144 * (γ * s))) = (γ * s) / (144 * 61440) := by
    rw [← hs2]; field_simp
  have hmain : (Real.pi * Jint γ * Bbound γ ^ 3) *
      (q ^ n * (γ * s) / (144 * 61440) * (Real.exp (2 * β * P) * Jint β ^ n)) ≤
      (Real.pi * Jint γ * Bbound γ ^ 3) *
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) := by
    calc (Real.pi * Jint γ * Bbound γ ^ 3) *
          (q ^ n * (γ * s) / (144 * 61440) * (Real.exp (2 * β * P) * Jint β ^ n))
        = (Real.pi * Jint γ * Bbound γ ^ 3) *
            (Real.exp (2 * β * P) * ((q ^ n * Jint β ^ n) * ((γ * s) / (144 * 61440)))) := by ring
      _ = (Real.pi * Jint γ * Bbound γ ^ 3) *
            (Real.exp (2 * β * P) * ((q ^ n * Jint β ^ n) * ((γ ^ 3 / 61440) * (1 / (144 * (γ * s)))))) := by
            rw [hγ3_div]
      _ = ((γ ^ 3 / 61440) * (Real.pi * Jint γ * Bbound γ ^ 3)) *
            (Real.exp (2 * β * P) * ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))))) := by ring
      _ ≤ (4 * Real.pi ^ 4) *
            (Real.exp (2 * β * P) * ((q ^ n * Jint β ^ n) * (1 / (144 * (γ * s))))) :=
            mul_le_mul_of_nonneg_right hkey_fac hnn
      _ ≤ (4 * Real.pi ^ 4) *
            (Real.exp (2 * β * P) * (Jint γ ^ n * (Jint γ - 16 * β * P * Mint γ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hE.le) (by positivity)
      _ ≤ (Real.pi * Jint γ * Bbound γ ^ 3) *
            wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) := hcore
  have hfin : q ^ n * (γ * s) / (144 * 61440) ≤
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) /
        (Real.exp (2 * β * P) * Jint β ^ n) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left hmain hrhs_fac_pos
  calc q ^ n * (K * sK) / (144 * 61440) * β * Real.sqrt β
      = q ^ n * (γ * s) / (144 * 61440) := by
          dsimp [γ, sβ] at hssK ⊢
          rw [hssK]; ring
    _ ≤ wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) /
        (Real.exp (2 * β * P) * Jint β ^ n) := hfin
    _ ≤ Real.exp (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) := hsch

end SU2ThreeHalves

/-! ## Section 3 (`HB3`): Concrete `wilsonPartition4D` Soft-Block-Kernel Identity & Restricted Transfer -/

section ConcreteSoftBlock

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- Concrete coarse Boltzmann weight pushed forward from `linkHaar4D G N_fine` by a soft block kernel `K_blk`. -/
def coarseBoltzmann4D {N_fine N_coarse : Fin 4 → ℕ} [∀ μ, NeZero (N_fine μ)]
    (K_blk : (Link4D N_fine → G) → (Link4D N_coarse → G) → ℝ)
    (s : G → ℝ) (β : ℝ) (V : Link4D N_coarse → G) : ℝ :=
  ∫ U : Link4D N_fine → G, K_blk U V * wilsonBoltzmann4D s β U ∂(linkHaar4D G N_fine)

omit [T2Space G] in
/-- **HB3a (`wilsonPartition4D_soft_block_eq`).**
For any continuous Markov block kernel `K_blk` (`∫ V, K_blk U V ∂linkHaar4D = 1` for all `U`) and continuous
plaquette action `s`, integrating `coarseBoltzmann4D K_blk s β` over `linkHaar4D G N_coarse` equals
`wilsonPartition4D G s β N_fine` identically. -/
theorem wilsonPartition4D_soft_block_eq
    {N_fine N_coarse : Fin 4 → ℕ} [∀ μ, NeZero (N_fine μ)] [∀ μ, NeZero (N_coarse μ)]
    {K_blk : (Link4D N_fine → G) → (Link4D N_coarse → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K_blk))
    (hK_norm : ∀ U : Link4D N_fine → G, ∫ V : Link4D N_coarse → G, K_blk U V ∂(linkHaar4D G N_coarse) = 1)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    (∫ V : Link4D N_coarse → G, coarseBoltzmann4D G K_blk s β V ∂(linkHaar4D G N_coarse)) =
      wilsonPartition4D G s β N_fine := by
  unfold coarseBoltzmann4D wilsonPartition4D
  have hFc : Continuous (wilsonBoltzmann4D s β : (Link4D N_fine → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hjoint : Continuous (Function.uncurry fun (U : Link4D N_fine → G) (V : Link4D N_coarse → G) ↦
      K_blk U V * wilsonBoltzmann4D s β U) :=
    hK_cont.mul (hFc.comp continuous_fst)
  have hInt : Integrable (Function.uncurry fun (U : Link4D N_fine → G) (V : Link4D N_coarse → G) ↦
      K_blk U V * wilsonBoltzmann4D s β U) ((linkHaar4D G N_fine).prod (linkHaar4D G N_coarse)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_integral_swap hInt]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change (∫ V, K_blk U V * wilsonBoltzmann4D s β U ∂(linkHaar4D G N_coarse)) = wilsonBoltzmann4D s β U
  rw [MeasureTheory.integral_mul_const, hK_norm U, one_mul]

omit [T2Space G] in
/-- **HB3b (`swapDefect4D_soft_block_eq`).**
Consequently, on any positive fine/coarse box sides `L_f, L_c > 0` and any pair of continuous Markov kernels
`(K_half, K_full)`, `2 * log (∫ coarseBoltzmann4D K_half) - log (∫ coarseBoltzmann4D K_full)` equals
`swapDefect4D G s β L_f` identically (`β ≥ 0`). -/
theorem swapDefect4D_soft_block_eq
    {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D L_c)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D L_c)) = 1)
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β) :
    2 * Real.log (∫ V, coarseBoltzmann4D G K_half s β V ∂(linkHaar4D G (boxHalf4D L_c))) -
      Real.log (∫ V, coarseBoltzmann4D G K_full s β V ∂(linkHaar4D G (boxFull4D L_c))) =
      swapDefect4D G s β L_f := by
  have hLf : 0 < L_f := Nat.pos_of_ne_zero (NeZero.ne L_f)
  rw [wilsonPartition4D_soft_block_eq G hKh_cont hKh_norm hs β,
    wilsonPartition4D_soft_block_eq G hKf_cont hKf_norm hs β]
  unfold swapDefect4D
  simp only [hLf, ↓reduceDIte, max_eq_left hβ]

/-- **HB3c (`swapDefect4D_soft_block_transfer`).**
Concrete small-field effective-action defect transfer on `linkHaar4D`: if continuous non-negative Markov block
kernels `(K_half, K_full)` satisfy
  1. on the half-box, `coarseBoltzmann4D K_half s β V ≤ Z₀ * exp(ε_h) * wilsonBoltzmann4D s b_eff V` on `Ω_half`
     with coarse large-field tail `(∫_{Ω_halfᶜ} coarseBoltzmann4D K_half) ≤ θ_h * wilsonPartition4D G s β (boxHalf4D L_f)`
     (`0 ≤ θ_h ≤ 1/2`), and
  2. on the full-box, `Z₀ ^ 2 * exp(-ε_f) * wilsonBoltzmann4D s b_eff V ≤ coarseBoltzmann4D K_full s β V` on `Ω_full`
     with `b_eff`-Boltzmann regular weight `(∫_{Ω_full} wilsonBoltzmann4D s b_eff) ≥ (1 - δ) * wilsonPartition4D G s b_eff (boxFull4D L_c)`
     (`0 ≤ δ ≤ 1/2`),
then `swapDefect4D G s β L_f ≤ swapDefect4D G s b_eff L_c + 2 * ε_h + ε_f + 4 * θ_h + 2 * δ`, with `Z₀ > 0`
cancelling identically! -/
theorem swapDefect4D_soft_block_transfer
    {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (_hKh_nn : ∀ U V, 0 ≤ K_half U V)
    (hKf_nn : ∀ U V, 0 ≤ K_full U V)
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D L_c)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D L_c)) = 1)
    {s : G → ℝ} (hs : Continuous s)
    {β b_eff Z₀ ε_h ε_f θ_h δ : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b_eff) (hZ₀ : 0 < Z₀)
    (hθ_nn : 0 ≤ θ_h) (hθ_half : θ_h ≤ 1 / 2)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    {Ω_half : Set (Link4D (boxHalf4D L_c) → G)} (hΩh : MeasurableSet Ω_half)
    {Ω_full : Set (Link4D (boxFull4D L_c) → G)} (hΩf : MeasurableSet Ω_full)
    (hhalf_up : ∀ V ∈ Ω_half,
      coarseBoltzmann4D G K_half s β V ≤ Z₀ * Real.exp ε_h * wilsonBoltzmann4D s b_eff V)
    (hhalf_tail :
      (∫ V in Ω_halfᶜ, coarseBoltzmann4D G K_half s β V ∂(linkHaar4D G (boxHalf4D L_c))) ≤
        θ_h * wilsonPartition4D G s β (boxHalf4D L_f))
    (hfull_lo : ∀ V ∈ Ω_full,
      Z₀ ^ 2 * Real.exp (-ε_f) * wilsonBoltzmann4D s b_eff V ≤ coarseBoltzmann4D G K_full s β V)
    (hfull_reg :
      (1 - δ) * wilsonPartition4D G s b_eff (boxFull4D L_c) ≤
        ∫ V in Ω_full, wilsonBoltzmann4D s b_eff V ∂(linkHaar4D G (boxFull4D L_c))) :
    swapDefect4D G s β L_f ≤
      swapDefect4D G s b_eff L_c + 2 * ε_h + ε_f + 4 * θ_h + 2 * δ := by
  have hLf : 0 < L_f := Nat.pos_of_ne_zero (NeZero.ne L_f)
  have hLc : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  -- Elementary log bound `1 / (1 - x) ≤ exp (2 * x)` for `0 ≤ x ≤ 1 / 2`:
  have hexp_2x : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 → 1 / (1 - x) ≤ Real.exp (2 * x) := by
    intro x hx0 hxh
    have h1mx : 0 < 1 - x := by linarith
    rw [div_le_iff₀ h1mx]
    have hq := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hq
    nlinarith [sq_nonneg x]
  -- Continuity and integrability of `coarseBoltzmann4D`:
  have hCh_cont : Continuous (coarseBoltzmann4D G K_half s β) := by
    unfold coarseBoltzmann4D
    exact continuous_integral_compact (linkHaar4D G (boxHalf4D L_f))
      (fun V U ↦ K_half U V * wilsonBoltzmann4D s β U)
      ((hKh_cont.comp (Continuous.prodMk continuous_snd continuous_fst)).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd))
  have hCf_cont : Continuous (coarseBoltzmann4D G K_full s β) := by
    unfold coarseBoltzmann4D
    exact continuous_integral_compact (linkHaar4D G (boxFull4D L_f))
      (fun V U ↦ K_full U V * wilsonBoltzmann4D s β U)
      ((hKf_cont.comp (Continuous.prodMk continuous_snd continuous_fst)).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd))
  have hCh_int : Integrable (coarseBoltzmann4D G K_half s β) (linkHaar4D G (boxHalf4D L_c)) :=
    integrable_continuous_linkHaar4D G hCh_cont
  have hCf_int : Integrable (coarseBoltzmann4D G K_full s β) (linkHaar4D G (boxFull4D L_c)) :=
    integrable_continuous_linkHaar4D G hCf_cont
  have hWh_int : Integrable (wilsonBoltzmann4D s b_eff) (linkHaar4D G (boxHalf4D L_c)) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs b_eff)
  have hWf_int : Integrable (wilsonBoltzmann4D s b_eff) (linkHaar4D G (boxFull4D L_c)) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs b_eff)
  -- Step 1: Upper bound on `Z_half_f := wilsonPartition4D G s β (boxHalf4D L_f)`:
  set Z_hf := wilsonPartition4D G s β (boxHalf4D L_f)
  set Z_hc := wilsonPartition4D G s b_eff (boxHalf4D L_c)
  set Z_ff := wilsonPartition4D G s β (boxFull4D L_f)
  set Z_fc := wilsonPartition4D G s b_eff (boxFull4D L_c)
  have hZ_hf_pos : 0 < Z_hf := wilsonPartition4D_pos G hs β (boxHalf4D L_f)
  have hZ_hc_pos : 0 < Z_hc := wilsonPartition4D_pos G hs b_eff (boxHalf4D L_c)
  have hZ_ff_pos : 0 < Z_ff := wilsonPartition4D_pos G hs β (boxFull4D L_f)
  have hZ_fc_pos : 0 < Z_fc := wilsonPartition4D_pos G hs b_eff (boxFull4D L_c)
  have hsplit_h : (∫ V in Ω_half, coarseBoltzmann4D G K_half s β V ∂(linkHaar4D G (boxHalf4D L_c))) +
      (∫ V in Ω_halfᶜ, coarseBoltzmann4D G K_half s β V ∂(linkHaar4D G (boxHalf4D L_c))) = Z_hf := by
    rw [MeasureTheory.integral_add_compl hΩh hCh_int]
    exact wilsonPartition4D_soft_block_eq G hKh_cont hKh_norm hs β
  have hreg_h_le : (∫ V in Ω_half, coarseBoltzmann4D G K_half s β V ∂(linkHaar4D G (boxHalf4D L_c))) ≤
      Z₀ * Real.exp ε_h * Z_hc := by
    calc (∫ V in Ω_half, coarseBoltzmann4D G K_half s β V ∂(linkHaar4D G (boxHalf4D L_c)))
        ≤ ∫ V in Ω_half, (Z₀ * Real.exp ε_h * wilsonBoltzmann4D s b_eff V) ∂(linkHaar4D G (boxHalf4D L_c)) := by
          refine MeasureTheory.setIntegral_mono_on hCh_int.integrableOn
            (hWh_int.const_mul _).integrableOn hΩh hhalf_up
      _ ≤ ∫ V, (Z₀ * Real.exp ε_h * wilsonBoltzmann4D s b_eff V) ∂(linkHaar4D G (boxHalf4D L_c)) := by
          refine MeasureTheory.setIntegral_le_integral (hWh_int.const_mul _)
            (Filter.Eventually.of_forall fun V ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = Z₀ * Real.exp ε_h * Z_hc := by rw [MeasureTheory.integral_const_mul]; rfl
  have h1mθ_pos : 0 < 1 - θ_h := by linarith
  have hZ_hf_bound : Z_hf ≤ (1 / (1 - θ_h)) * (Z₀ * Real.exp ε_h * Z_hc) := by
    have hlin : (1 - θ_h) * Z_hf ≤ Z₀ * Real.exp ε_h * Z_hc := by linarith [hsplit_h, hhalf_tail, hreg_h_le]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mθ_pos]
    linarith
  have hZ_hf_exp : Z_hf ≤ Real.exp (2 * θ_h) * (Z₀ * Real.exp ε_h * Z_hc) :=
    hZ_hf_bound.trans (mul_le_mul_of_nonneg_right (hexp_2x hθ_nn hθ_half) (by positivity))
  -- Step 2: Lower bound on `Z_full_f := wilsonPartition4D G s β (boxFull4D L_f)`:
  have hCf_nn : ∀ V, 0 ≤ coarseBoltzmann4D G K_full s β V :=
    fun V ↦ MeasureTheory.integral_nonneg fun U ↦ mul_nonneg (hKf_nn U V) (Real.exp_pos _).le
  have hZ_ff_ge : Z₀ ^ 2 * Real.exp (-ε_f) * ((1 - δ) * Z_fc) ≤ Z_ff := by
    calc Z₀ ^ 2 * Real.exp (-ε_f) * ((1 - δ) * Z_fc)
        ≤ Z₀ ^ 2 * Real.exp (-ε_f) * ∫ V in Ω_full, wilsonBoltzmann4D s b_eff V ∂(linkHaar4D G (boxFull4D L_c)) :=
          mul_le_mul_of_nonneg_left hfull_reg (by positivity)
      _ = ∫ V in Ω_full, (Z₀ ^ 2 * Real.exp (-ε_f) * wilsonBoltzmann4D s b_eff V) ∂(linkHaar4D G (boxFull4D L_c)) := by
          rw [MeasureTheory.integral_const_mul]
      _ ≤ ∫ V in Ω_full, coarseBoltzmann4D G K_full s β V ∂(linkHaar4D G (boxFull4D L_c)) :=
          MeasureTheory.setIntegral_mono_on (hWf_int.const_mul _).integrableOn hCf_int.integrableOn hΩf hfull_lo
      _ ≤ ∫ V, coarseBoltzmann4D G K_full s β V ∂(linkHaar4D G (boxFull4D L_c)) :=
          MeasureTheory.setIntegral_le_integral hCf_int (Filter.Eventually.of_forall hCf_nn)
      _ = Z_ff := wilsonPartition4D_soft_block_eq G hKf_cont hKf_norm hs β
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1mδ_ge : Real.exp (-(2 * δ)) ≤ 1 - δ := by
    have h := hexp_2x hδ_nn hδ_half
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1mδ_pos]
    simpa [one_div] using h
  have hZ_ff_exp : Z₀ ^ 2 * Real.exp (-ε_f) * (Real.exp (-(2 * δ)) * Z_fc) ≤ Z_ff :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1mδ_ge hZ_fc_pos.le) (by positivity)) hZ_ff_ge
  -- Step 3: Take logs and cancel `2 * log Z₀`:
  have hlog_hf : Real.log Z_hf ≤ 2 * θ_h + (Real.log Z₀ + ε_h + Real.log Z_hc) := by
    have hle := Real.log_le_log hZ_hf_pos hZ_hf_exp
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) hZ_hc_pos.ne', Real.log_mul hZ₀.ne' (Real.exp_pos _).ne',
      Real.log_exp] at hle
    linarith
  have hlog_ff : (2 * Real.log Z₀ - ε_f) + (-2 * δ + Real.log Z_fc) ≤ Real.log Z_ff := by
    have hpos_lhs : 0 < Z₀ ^ 2 * Real.exp (-ε_f) * (Real.exp (-(2 * δ)) * Z_fc) := by positivity
    have hle := Real.log_le_log hpos_lhs hZ_ff_exp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (pow_pos hZ₀ 2).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hZ_fc_pos.ne', Real.log_exp] at hle
    push_cast at hle
    linarith
  unfold swapDefect4D
  simp only [hLf, hLc, max_eq_left hβ, max_eq_left hb]
  change 2 * Real.log Z_hf - Real.log Z_ff ≤ 2 * Real.log Z_hc - Real.log Z_fc + 2 * ε_h + ε_f + 4 * θ_h + 2 * δ
  linarith

end ConcreteSoftBlock

end

end Aperanton.HotOrbitAndSoftBlock4D

#print axioms Aperanton.HotOrbitAndSoftBlock4D.card_commQuad4D_eq_card_mul_orbits
#print axioms Aperanton.HotOrbitAndSoftBlock4D.flat_limit_ratio_eq_orbits
#print axioms Aperanton.HotOrbitAndSoftBlock4D.orbit_and_q8_flux_sector_pins
#print axioms Aperanton.HotOrbitAndSoftBlock4D.fibreCosh_step13_and_gt_two
#print axioms Aperanton.HotOrbitAndSoftBlock4D.sum_gibbsWeight_diff_eq_zero
#print axioms Aperanton.HotOrbitAndSoftBlock4D.nonsym_contraction_forgery
#print axioms Aperanton.HotOrbitAndSoftBlock4D.su2_exp_swapDefect_ge_three_halves
#print axioms Aperanton.HotOrbitAndSoftBlock4D.wilsonPartition4D_soft_block_eq
#print axioms Aperanton.HotOrbitAndSoftBlock4D.swapDefect4D_soft_block_eq
#print axioms Aperanton.HotOrbitAndSoftBlock4D.swapDefect4D_soft_block_transfer
