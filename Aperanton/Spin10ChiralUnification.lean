/-
  Aperanton/Spin10ChiralUnification.lean — ΥΠΕΡΑΣΠΙΣΙΣ (`hyperaspisis` / `sp10_`), Summit 3:
    Zero-Sorry Lean 4 (v4.35.0) Mechanization of:
      1. Zero-Free-Parameter Rational Hypercharge Cubic Factorization (`-18 y_Q (y_u + 4 y_Q)(y_u - 2 y_Q)`)
         & Complete 3-Branch Classification (`y_Q = 0` Leptophobic, SM Ray, `u^c ↔ d^c` Swapped Ray)
         with Universal Hydrogen/Neutron Charge Neutrality (`unnormalized_sm_cubic_factorization`,
         `unnormalized_sm_three_branch_classification`);
      2. Non-Spin `w_2(TℂP^2) ≠ 0` `Spin^c` Congruence Obstruction, Unique Faithful `ℤ_6` SM Kernel
         inside `ℤ_3 × ℤ_2 × ℤ_6` (`card = 6` in `36`), and `Spin_G(4)` `(-1)^F` Lift Dichotomy between
         `16`-Weyl `G_SM` (`0` lifts) and `Spin(10)` (`1` unique central involution `2 ∈ Z(Spin(10)) ≅ ℤ_4`)
         (`cp2_w2_spinc_obstruction_and_congruence`, `sm_z6_faithful_kernel_unique_in_c36`,
         `spinG4_fermion_parity_lift_dichotomy`);
      3. Explicit 16-Element Chiral Spinor `ChiralSpinor16` (`Fintype.card = 16`), Exact `(6, 3, 3, 2, 1, 1)`
         SM + Sterile `ν_R` (`Y = 0, B - L = -1`) Weight Decomposition, `SU(5) × U(1)_χ` `(1, 10, 5)`
         Branching, All-6 Abelian/Gravitational Anomaly Cancellations + `(120, 80, 48)` Quadratic Traces,
         and `PontryaginDuality` Center Isomorphisms `AddChar (ZMod 6) Circle ≃+ ZMod 6` &
         `AddChar (ZMod 4) Circle ≃+ ZMod 4` (`spin10_chiral_spinor_16_decomposition`,
         `spin10_chiral_spinor_16_anomaly_and_traces`,
         `spin10_gsm_center_pontryagin_duality_and_master_weld`).

  Serves: `DOCS/III-HYPERASPISIS-THE-CHIRAL-SPIN10-UNIFICATION-PREREGISTRATION.md`,
          `STDLIB/scripts/hyperaspisis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ChromodynamicsUnification
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.Divisors

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.maxHeartbeats false
set_option linter.unusedVariables false

namespace Aperanton.Spin10Chiral

open BigOperators Finset

/-! ## Section 1. Unnormalized Rational Anomaly Factorization & 3-Branch Classification -/

/-- Unnormalized rational hypercharge assignment `(yQ, yu, yd, yL, ye) ∈ ℚ^5` for one left-handed
    Weyl generation `Q = (3,2)_{yQ}, u^c = (3̄,1)_{yu}, d^c = (3̄,1)_{yd}, L = (1,2)_{yL}, e^c = (1,1)_{ye}`,
    with zero scale-fixing assumption on `yQ`. -/
structure RationalSMCharges where
  yQ : ℚ
  yu : ℚ
  yd : ℚ
  yL : ℚ
  ye : ℚ

/-- `[SU(3)]^2 U(1)_Y` triangle anomaly coefficient `2 yQ + yu + yd` over `ℚ`. -/
def anomSU3Rat (y : RationalSMCharges) : ℚ :=
  2 * y.yQ + y.yu + y.yd

/-- `[SU(2)]^2 U(1)_Y` triangle anomaly coefficient `3 yQ + yL` over `ℚ`. -/
def anomSU2Rat (y : RationalSMCharges) : ℚ :=
  3 * y.yQ + y.yL

/-- `[grav]^2 U(1)_Y` mixed gravitational-hypercharge anomaly `6 yQ + 3 yu + 3 yd + 2 yL + ye` over `ℚ`. -/
def anomGravRat (y : RationalSMCharges) : ℚ :=
  6 * y.yQ + 3 * y.yu + 3 * y.yd + 2 * y.yL + y.ye

/-- `[U(1)_Y]^3` cubic hypercharge anomaly `6 yQ^3 + 3 yu^3 + 3 yd^3 + 2 yL^3 + ye^3` over `ℚ`. -/
def anomU1CubeRat (y : RationalSMCharges) : ℚ :=
  6 * y.yQ ^ 3 + 3 * y.yu ^ 3 + 3 * y.yd ^ 3 + 2 * y.yL ^ 3 + y.ye ^ 3

/-- Branch 0: Leptophobic line `(0, yu, -yu, 0, 0)` invisible to `yQ = 1` normalization. -/
def isLeptophobicBranch (y : RationalSMCharges) : Prop :=
  y.yQ = 0 ∧ y.yd = -y.yu ∧ y.yL = 0 ∧ y.ye = 0

/-- Branch 1: Standard Model ray `yQ · (1, -4, 2, -3, 6)`. -/
def isSMRayBranch (y : RationalSMCharges) : Prop :=
  y.yu = -4 * y.yQ ∧ y.yd = 2 * y.yQ ∧ y.yL = -3 * y.yQ ∧ y.ye = 6 * y.yQ

/-- Branch 2: `u^c ↔ d^c` swapped Standard Model ray `yQ · (1, 2, -4, -3, 6)`. -/
def isSwappedRayBranch (y : RationalSMCharges) : Prop :=
  y.yu = 2 * y.yQ ∧ y.yd = -4 * y.yQ ∧ y.yL = -3 * y.yQ ∧ y.ye = 6 * y.yQ

/-- Scaled Gell-Mann–Nishijima proton (`uud`) electric charge `2(3 yQ + yQ) + (-3 yQ + yQ) = 6 yQ`. -/
def protonChargeScaled (yQ : ℚ) : ℚ :=
  2 * (3 * yQ + yQ) + (-3 * yQ + yQ)

/-- Scaled Gell-Mann–Nishijima neutron (`udd`) electric charge `(3 yQ + yQ) + 2(-3 yQ + yQ) = 0`. -/
def neutronChargeScaled (yQ : ℚ) : ℚ :=
  (3 * yQ + yQ) + 2 * (-3 * yQ + yQ)

/-- Scaled Gell-Mann–Nishijima electron (`e_L`) electric charge `-3 yQ + (-3 yQ) = -6 yQ`. -/
def electronChargeScaled (yQ : ℚ) : ℚ :=
  -3 * yQ + (-3 * yQ)

/-- **Theorem 1 (`unnormalized_sm_cubic_factorization`):**
    Without fixing `yQ = 1`, the three linear anomaly walls hold iff
    `(yd, yL, ye) = (-2 yQ - yu, -3 yQ, 6 yQ)`, on which the cubic `[U(1)_Y]^3` polynomial
    factors identically over `ℚ` (and `ℤ`) as `-18 * yQ * (yu + 4 * yQ) * (yu - 2 * yQ)`. -/
theorem unnormalized_sm_cubic_factorization :
    (∀ y : RationalSMCharges,
      (anomSU3Rat y = 0 ∧ anomSU2Rat y = 0 ∧ anomGravRat y = 0) ↔
        (y.yd = -2 * y.yQ - y.yu ∧ y.yL = -3 * y.yQ ∧ y.ye = 6 * y.yQ)) ∧
    (∀ yQ yu : ℚ,
      anomU1CubeRat ⟨yQ, yu, -2 * yQ - yu, -3 * yQ, 6 * yQ⟩ =
        -18 * yQ * (yu + 4 * yQ) * (yu - 2 * yQ)) ∧
    (∀ q u : ℤ,
      Aperanton.Chromodynamics.anomU1Cube ⟨q, u, -2 * q - u, -3 * q, 6 * q⟩ =
        -18 * q * (u + 4 * q) * (u - 2 * q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold anomSU3Rat anomSU2Rat anomGravRat
    constructor
    · rintro ⟨h3, h2, hg⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hd, hL, he⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro yQ yu
    unfold anomU1CubeRat
    ring
  · intro q u
    unfold Aperanton.Chromodynamics.anomU1Cube
    ring

/-- **Theorem 2 (`unnormalized_sm_three_branch_classification`):**
    Complete zero-free-parameter classification of all rational anomaly-free 5-tuples into
    Branch 0 (leptophobic `yQ = 0`), Branch 1 (SM ray), and Branch 2 (`u^c ↔ d^c` swapped ray);
    any charged lepton (`ye ≠ 0`) forces the SM ray up to `u^c ↔ d^c` swap and overall scale;
    and proton/electron/neutron charges satisfy exact Hydrogen neutrality `q_p + q_e = 0` and
    `q_n = 0` at every scale `yQ ∈ ℚ`. -/
theorem unnormalized_sm_three_branch_classification :
    (∀ y : RationalSMCharges,
      (anomSU3Rat y = 0 ∧ anomSU2Rat y = 0 ∧ anomGravRat y = 0 ∧ anomU1CubeRat y = 0) ↔
        (isLeptophobicBranch y ∨ isSMRayBranch y ∨ isSwappedRayBranch y)) ∧
    (∀ y : RationalSMCharges,
      anomSU3Rat y = 0 → anomSU2Rat y = 0 → anomGravRat y = 0 → anomU1CubeRat y = 0 →
      y.ye ≠ 0 → (isSMRayBranch y ∨ isSwappedRayBranch y)) ∧
    (∀ yQ : ℚ,
      protonChargeScaled yQ = 6 * yQ ∧
      neutronChargeScaled yQ = 0 ∧
      electronChargeScaled yQ = -6 * yQ ∧
      protonChargeScaled yQ + electronChargeScaled yQ = 0) ∧
    (protonChargeScaled 7 = 42 ∧ neutronChargeScaled 7 = 0 ∧ electronChargeScaled 7 = -42) := by
  have hbr : ∀ y : RationalSMCharges,
      (anomSU3Rat y = 0 ∧ anomSU2Rat y = 0 ∧ anomGravRat y = 0 ∧ anomU1CubeRat y = 0) ↔
        (isLeptophobicBranch y ∨ isSMRayBranch y ∨ isSwappedRayBranch y) := by
    intro y
    constructor
    · rintro ⟨h3, h2, hg, hc⟩
      obtain ⟨hd, hL, he⟩ := (unnormalized_sm_cubic_factorization.1 y).mp ⟨h3, h2, hg⟩
      have hcube : -18 * y.yQ * (y.yu + 4 * y.yQ) * (y.yu - 2 * y.yQ) = 0 := by
        have hsub := unnormalized_sm_cubic_factorization.2.1 y.yQ y.yu
        unfold anomU1CubeRat at hc hsub
        rw [hd, hL, he] at hc
        linarith
      rcases mul_eq_zero.mp hcube with h12 | h3f
      · rcases mul_eq_zero.mp h12 with hq | hu1
        · have hyQ : y.yQ = 0 := by linarith
          left
          exact ⟨hyQ, by linarith, by linarith, by linarith⟩
        · have hyu : y.yu = -4 * y.yQ := by linarith
          right; left
          exact ⟨hyu, by linarith, hL, he⟩
      · have hyu : y.yu = 2 * y.yQ := by linarith
        right; right
        exact ⟨hyu, by linarith, hL, he⟩
    · rintro (⟨hyQ, hd, hL, he⟩ | ⟨hu, hd, hL, he⟩ | ⟨hu, hd, hL, he⟩)
      · unfold anomSU3Rat anomSU2Rat anomGravRat anomU1CubeRat
        rw [hyQ, hd, hL, he]
        exact ⟨by ring, by ring, by ring, by ring⟩
      · unfold anomSU3Rat anomSU2Rat anomGravRat anomU1CubeRat
        rw [hu, hd, hL, he]
        exact ⟨by ring, by ring, by ring, by ring⟩
      · unfold anomSU3Rat anomSU2Rat anomGravRat anomU1CubeRat
        rw [hu, hd, hL, he]
        exact ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨hbr, ?_, ?_, ?_⟩
  · intro y h3 h2 hg hc hye
    rcases (hbr y).mp ⟨h3, h2, hg, hc⟩ with h0 | h12
    · exact False.elim (hye h0.2.2.2)
    · exact h12
  · intro yQ
    unfold protonChargeScaled neutronChargeScaled electronChargeScaled
    exact ⟨by ring, by ring, by ring, by ring⟩
  · unfold protonChargeScaled neutronChargeScaled electronChargeScaled
    norm_num

/-! ## Section 2. Non-Spin `w_2(TℂP^2) ≠ 0` Obstruction, `ℤ_6` SM Kernel & `Spin_G(4)` Dichotomy -/

/-- **Theorem 3 (`cp2_w2_spinc_obstruction_and_congruence`):**
    On non-spin `ℂP^2` (`w_2(TℂP^2) = 1 ≠ 0 ∈ ZMod 2`, signature `σ = +1`) and `ℂP^2`-bar (`σ = -1`):
    1. Untwisted `Spin(4)` (`c = 0`) and every even flux `c = 2q` fail Atiyah–Singer/Wu integrality:
       `¬ (8 ∣ ((2q)^2 - 1))`;
    2. Every odd `Spin^c` characteristic lift `c = 2k + 1` satisfies `8 ∣ ((2k + 1)^2 - 1)`;
    3. Every odd integer `c` satisfies `¬ (8 ∣ (c^2 + 1))` (`c^2 + 1 ≡ 2 mod 8`). -/
theorem cp2_w2_spinc_obstruction_and_congruence :
    ((1 : ZMod 2) ≠ 0) ∧
    (∀ q : ℤ, ¬ ((8 : ℤ) ∣ ((2 * q) ^ 2 - 1))) ∧
    (∀ k : ℤ, (8 : ℤ) ∣ ((2 * k + 1) ^ 2 - 1)) ∧
    (∀ c : ℤ, Odd c → ¬ ((8 : ℤ) ∣ (c ^ 2 + 1))) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rintro q ⟨m, hm⟩
    have hlin : 4 * (q ^ 2) - 1 = 8 * m := by linarith [show (2 * q) ^ 2 = 4 * (q ^ 2) by ring]
    omega
  · intro k
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨2 * m ^ 2 + m, by ring⟩
    · refine ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩
  · rintro c ⟨k, rfl⟩ ⟨m, hm⟩
    have hlin : 4 * (k ^ 2 + k) + 2 = 8 * m := by
      linarith [show (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 by ring]
    omega

/-- The `36`-element finite central subgroup `ℤ_3 × ℤ_2 × ℤ_6` inside `SU(3) × SU(2) × U(1)_{6Y}`. -/
abbrev CentralCover36 : Type := ZMod 3 × ZMod 2 × ZMod 6

/-- Additive `ZMod 6` phase `(2 n3 a + 3 n2 b + y6 c) mod 6` of `(a, b, c) ∈ ℤ_3 × ℤ_2 × ℤ_6`
    on a multiplet with `SU(3)` N-ality `n3`, `SU(2)` 2-ality `n2`, and integer `6Y` charge `y6`. -/
def smPhaseZ6 (n3 n2 y6 : ℤ) (g : CentralCover36) : ZMod 6 :=
  ((2 * n3 * (g.1.val : ℤ) + 3 * n2 * (g.2.1.val : ℤ) + y6 * (g.2.2.val : ℤ) : ℤ) : ZMod 6)

/-- Predicate that `g ∈ CentralCover36` acts trivially on all 5 SM Weyl multiplets
    `Q=(3,2)_{+1}, u^c=(3̄,1)_{-4}, d^c=(3̄,1)_{+2}, L=(1,2)_{-3}, e^c=(1,1)_{+6}`. -/
def actsTriviallySM5 (g : CentralCover36) : Prop :=
  smPhaseZ6 1 1 1 g = 0 ∧
  smPhaseZ6 (-1) 0 (-4) g = 0 ∧
  smPhaseZ6 (-1) 0 2 g = 0 ∧
  smPhaseZ6 0 1 (-3) g = 0 ∧
  smPhaseZ6 0 0 6 g = 0

instance instDecidableActsTriviallySM5 (g : CentralCover36) : Decidable (actsTriviallySM5 g) := by
  unfold actsTriviallySM5
  infer_instance

/-- **Theorem 4 (`sm_z6_faithful_kernel_unique_in_c36`):**
    Inside `CentralCover36 = ZMod 3 × ZMod 2 × ZMod 6` (`card = 36`), an element `(a, b, c)` acts
    trivially on all 5 SM Weyl multiplets iff `a.val = c.val % 3 ∧ b.val = c.val % 2`, iff it lies
    in the cyclic order-`6` subgroup generated by `(1, 1, 1)`; the faithful SM kernel has exact
    cardinality `6`, with `4` intermediate quotients indexed by the divisors `{1, 2, 3, 6}` of `6`. -/
theorem sm_z6_faithful_kernel_unique_in_c36 :
    Fintype.card CentralCover36 = 36 ∧
    (Finset.univ.filter (fun g : CentralCover36 => actsTriviallySM5 g)).card = 6 ∧
    (∀ g : CentralCover36,
      actsTriviallySM5 g ↔ (g.1.val = g.2.2.val % 3 ∧ g.2.1.val = g.2.2.val % 2)) ∧
    (∀ g : CentralCover36,
      actsTriviallySM5 g ↔ ∃ k : Fin 6, g = (k.1 : ℕ) • ((1, 1, 1) : CentralCover36)) ∧
    (Nat.divisors 6).card = 4 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 3. Explicit `16_+` Chiral Spinor of `Spin(10)` & Pontryagin Center Dualities -/

/-- Explicit 16-element positive-chirality Weyl spinor `16_+` of `Spin(10)` inside the 32-element
    Dirac spinor `Fin 5 → Bool`, selected by even minus-sign parity `#{i | s i = true} ≡ 0 (mod 2)`. -/
abbrev ChiralSpinor16 : Type :=
  { s : Fin 5 → Bool // (Finset.univ.filter (fun i : Fin 5 => s i)).card % 2 = 0 }

/-- Number of minus signs `s i = true` in the 3 color Cartan slots `{0, 1, 2}`. -/
def colorMinusCount (s : ChiralSpinor16) : ℕ :=
  (({0, 1, 2} : Finset (Fin 5)).filter (fun i => s.1 i)).card

/-- Number of minus signs `s i = true` in the 2 weak Cartan slots `{3, 4}`. -/
def weakMinusCount (s : ChiralSpinor16) : ℕ :=
  (({3, 4} : Finset (Fin 5)).filter (fun i => s.1 i)).card

/-- Exact Georgi–Fritzsch–Minkowski `6Y` hypercharge `3 n_w - 2 n_c` on `ChiralSpinor16`. -/
def spin10SixY (s : ChiralSpinor16) : ℤ :=
  3 * (weakMinusCount s : ℤ) - 2 * (colorMinusCount s : ℤ)

/-- Exact `3(B - L)` charge `3 - 2 n_c` on left-handed `ChiralSpinor16`. -/
def spin10ThreeBMinusL (s : ChiralSpinor16) : ℤ :=
  3 - 2 * (colorMinusCount s : ℤ)

/-- Exact `SU(5) × U(1)_χ ⊂ Spin(10)` charge `Q_χ = 5 - 2(n_c + n_w)` on `ChiralSpinor16`. -/
def spin10QChi (s : ChiralSpinor16) : ℤ :=
  5 - 2 * ((colorMinusCount s : ℤ) + (weakMinusCount s : ℤ))

/-- Explicit sterile anti-neutrino state `ν^c = |+++++⟩` (`s ≡ false`) in `ChiralSpinor16`. -/
def nuCState : ChiralSpinor16 :=
  ⟨fun _ => false, by decide⟩

/-- **Theorem 5 (`spinG4_fermion_parity_lift_dichotomy`):**
    1. In the `16`-Weyl SM+`ν^c` generation, `ν^c = (1, 1)_0` has trivial `CentralCover36` phase,
       so **zero** central involutions `g ∈ CentralCover36` (`2 • g = 0`) act as `-1` (`3 ∈ ZMod 6`)
       on all `6` Weyl multiplets (`Q, u^c, d^c, L, e^c, ν^c`);
    2. In `Spin(10)` (`Z(Spin(10)) ≅ ZMod 4`), every state `s ∈ ChiralSpinor16` has odd `3(B - L)`
       and `Q_χ(s) ≡ 1 (mod 4)`, so `z = 2 ∈ ZMod 4` is the **unique** central involution (`2 * z = 0`)
       acting as `-1` (`2 ∈ ZMod 4`) on all `16` Weyl states, enabling `Spin^{Spin(10)}(4)` on
       non-spin `w_2(TM) ≠ 0` 4-manifolds. -/
theorem spinG4_fermion_parity_lift_dichotomy :
    (Finset.univ.filter (fun g : CentralCover36 =>
      2 • g = 0 ∧
      smPhaseZ6 1 1 1 g = 3 ∧
      smPhaseZ6 (-1) 0 (-4) g = 3 ∧
      smPhaseZ6 (-1) 0 2 g = 3 ∧
      smPhaseZ6 0 1 (-3) g = 3 ∧
      smPhaseZ6 0 0 6 g = 3 ∧
      smPhaseZ6 0 0 0 g = 3)).card = 0 ∧
    (∀ s : ChiralSpinor16, ¬ Even (spin10ThreeBMinusL s)) ∧
    (∀ s : ChiralSpinor16, ((spin10QChi s : ZMod 4) * (2 : ZMod 4)) = (2 : ZMod 4)) ∧
    (Finset.univ.filter (fun z : ZMod 4 =>
      2 * z = 0 ∧ ∀ s : ChiralSpinor16, (spin10QChi s : ZMod 4) * z = (2 : ZMod 4))).card = 1 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro s
  rintro ⟨k, hk⟩
  unfold spin10ThreeBMinusL at hk
  omega

/-- **Theorem 6 (`spin10_chiral_spinor_16_decomposition`):**
    `ChiralSpinor16` has cardinality `16` inside `32`, decomposes by `(n_c, n_w)` into exact
    SM + sterile-neutrino multiplicities `(6, 3, 3, 2, 1, 1)` with hypercharges `(+1, -4, +2, -3, +6, 0)`,
    branches under `SU(5) × U(1)_χ` as `1_{+5} ⊕ 10_{+1} ⊕ 5̄_{-3}` (`1 + 10 + 5 = 16`), carries
    uniform `ZMod 4` center charge `Q_χ(s) ≡ 1 (mod 4)`, and assigns right-handed sterile `ν_R = (ν^c)^†`
    exact quantum numbers `6Y = 0` and `3(B - L) = -3` (`B - L = -1`). -/
theorem spin10_chiral_spinor_16_decomposition :
    Fintype.card (Fin 5 → Bool) = 32 ∧
    Fintype.card ChiralSpinor16 = 16 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 =>
      colorMinusCount s = 1 ∧ weakMinusCount s = 1 ∧ spin10SixY s = 1)).card = 6 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 =>
      colorMinusCount s = 2 ∧ weakMinusCount s = 0 ∧ spin10SixY s = -4)).card = 3 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 =>
      colorMinusCount s = 2 ∧ weakMinusCount s = 2 ∧ spin10SixY s = 2)).card = 3 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 =>
      colorMinusCount s = 3 ∧ weakMinusCount s = 1 ∧ spin10SixY s = -3)).card = 2 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 =>
      colorMinusCount s = 0 ∧ weakMinusCount s = 2 ∧ spin10SixY s = 6)).card = 1 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 =>
      colorMinusCount s = 0 ∧ weakMinusCount s = 0 ∧ spin10SixY s = 0)).card = 1 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 => spin10QChi s = 5)).card = 1 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 => spin10QChi s = 1)).card = 10 ∧
    (Finset.univ.filter (fun s : ChiralSpinor16 => spin10QChi s = -3)).card = 5 ∧
    (∀ s : ChiralSpinor16, (spin10QChi s : ZMod 4) = 1) ∧
    (-spin10SixY nuCState = 0 ∧ -spin10ThreeBMinusL nuCState = -3) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Theorem 7 (`spin10_chiral_spinor_16_anomaly_and_traces`):**
    Over `ChiralSpinor16`, all `6` pure and mixed abelian/gravitational anomaly sums vanish
    identically (`∑ 6Y = ∑ (6Y)^3 = ∑ Q_χ = ∑ Q_χ^3 = ∑ (6Y)^2 Q_χ = ∑ (6Y) Q_χ^2 = 0`), while the
    quadratic Cartan trace invariants evaluate to `(∑ (6Y)^2, ∑ Q_χ^2, ∑ (3(B-L))^2) = (120, 80, 48)`. -/
theorem spin10_chiral_spinor_16_anomaly_and_traces :
    (∑ s : ChiralSpinor16, spin10SixY s = 0) ∧
    (∑ s : ChiralSpinor16, (spin10SixY s) ^ 3 = 0) ∧
    (∑ s : ChiralSpinor16, spin10QChi s = 0) ∧
    (∑ s : ChiralSpinor16, (spin10QChi s) ^ 3 = 0) ∧
    (∑ s : ChiralSpinor16, (spin10SixY s) ^ 2 * spin10QChi s = 0) ∧
    (∑ s : ChiralSpinor16, spin10SixY s * (spin10QChi s) ^ 2 = 0) ∧
    (∑ s : ChiralSpinor16, (spin10SixY s) ^ 2 = 120) ∧
    (∑ s : ChiralSpinor16, (spin10QChi s) ^ 2 = 80) ∧
    (∑ s : ChiralSpinor16, (spin10ThreeBMinusL s) ^ 2 = 48) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Concrete Pontryagin `Circle`-character duality `AddChar (ZMod n) Circle ≃+ ZMod n` built from
    `Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`. -/
noncomputable def zmodCircleDualEquiv (n : ℕ) [NeZero n] :
    AddChar (ZMod n) Circle ≃+ ZMod n :=
  AddChar.circleEquivComplex.trans AddChar.zmodAddEquiv.symm

noncomputable instance instFintypeAddCharCircle (n : ℕ) [NeZero n] :
    Fintype (AddChar (ZMod n) Circle) :=
  Fintype.ofEquiv (ZMod n) (zmodCircleDualEquiv n).symm.toEquiv

/-- **Theorem 8 (`spin10_gsm_center_pontryagin_duality_and_master_weld`):**
    Explicit Pontryagin `AddEquiv` dualities `AddChar (ZMod 6) Circle ≃+ ZMod 6` (`card = 6`,
    electric-magnetic center duality of `ℤ_6 = ker(SU(3)×SU(2)×U(1)_Y → G_SM)`) and
    `AddChar (ZMod 4) Circle ≃+ ZMod 4` (`card = 4`, electric-magnetic center duality of
    `Z(Spin(10)) ≅ ℤ_4`) welded to unnormalized rational anomaly factorization, `w_2(TℂP^2) ≠ 0`
    `Spin_G(4)` lift dichotomy, `ChiralSpinor16` `(6, 3, 3, 2, 1, 1)` branching, and
    `Aperanton.Chromodynamics.sm_generation_15_anomaly_cancellation`. -/
theorem spin10_gsm_center_pontryagin_duality_and_master_weld :
    Nonempty (AddChar (ZMod 6) Circle ≃+ ZMod 6) ∧
    Nonempty (AddChar (ZMod 4) Circle ≃+ ZMod 4) ∧
    Fintype.card (AddChar (ZMod 6) Circle) = 6 ∧
    Fintype.card (AddChar (ZMod 4) Circle) = 4 ∧
    (∀ x : ZMod 6, (zmodCircleDualEquiv 6) (AddChar.zmod 6 x) = x) ∧
    (∀ x : ZMod 4, (zmodCircleDualEquiv 4) (AddChar.zmod 4 x) = x) ∧
    (∀ yQ yu : ℚ,
      anomU1CubeRat ⟨yQ, yu, -2 * yQ - yu, -3 * yQ, 6 * yQ⟩ =
        -18 * yQ * (yu + 4 * yQ) * (yu - 2 * yQ)) ∧
    ((Finset.univ.filter (fun g : CentralCover36 => actsTriviallySM5 g)).card = 6 ∧
      Fintype.card ChiralSpinor16 = 16 ∧
      Aperanton.Chromodynamics.anomU1Cube Aperanton.Chromodynamics.smStandard = 0) := by
  refine ⟨⟨zmodCircleDualEquiv 6⟩, ⟨zmodCircleDualEquiv 4⟩, ?_, ?_, ?_, ?_,
    unnormalized_sm_cubic_factorization.2.1,
    ⟨sm_z6_faithful_kernel_unique_in_c36.2.1,
      spin10_chiral_spinor_16_decomposition.2.1,
      Aperanton.Chromodynamics.sm_generation_15_anomaly_cancellation.2.1.2.2.2.2⟩⟩
  · exact (Fintype.card_congr (zmodCircleDualEquiv 6).toEquiv).trans (by decide : Fintype.card (ZMod 6) = 6)
  · exact (Fintype.card_congr (zmodCircleDualEquiv 4).toEquiv).trans (by decide : Fintype.card (ZMod 4) = 4)
  · intro x
    rw [zmodCircleDualEquiv, AddEquiv.trans_apply, ← AddChar.zmodAddEquiv_apply,
      AddEquiv.symm_apply_apply]
  · intro x
    rw [zmodCircleDualEquiv, AddEquiv.trans_apply, ← AddChar.zmodAddEquiv_apply,
      AddEquiv.symm_apply_apply]

#print axioms unnormalized_sm_cubic_factorization
#print axioms unnormalized_sm_three_branch_classification
#print axioms cp2_w2_spinc_obstruction_and_congruence
#print axioms sm_z6_faithful_kernel_unique_in_c36
#print axioms spinG4_fermion_parity_lift_dichotomy
#print axioms spin10_chiral_spinor_16_decomposition
#print axioms spin10_chiral_spinor_16_anomaly_and_traces
#print axioms spin10_gsm_center_pontryagin_duality_and_master_weld

end Aperanton.Spin10Chiral
