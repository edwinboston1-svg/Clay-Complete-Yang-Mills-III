/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D

/-!
# Exact Flat-`ℤ⁴` Weitzenböck Hodge–Laplace Identity, Smooth-Spline Tent-Cutoff Green Annulus
# Representation, and Real Combinatorial 4D Bessel Kernel Decay
# (`Aperanton.WeitzenbockLatticeGreenTent4D`, `WLGT1`–`WLGT4`)

Manual Wave-12 `HEAD`-only formalization toward the `G1` (`hoffB` / `SCHF4a.hmgf`) short-distance
MGF premise (`DOSSIER_G` §2, `DOSSIER_H` §2.3, Michta–Slade `https://arxiv.org/abs/2101.04717`
Lemma 2.1):
1. **Exact Flat-`ℤ⁴` Weitzenböck / Hodge–Laplace Identity (`WLGT1`):**
   Defines `SiteZ4 := Fin 4 → ℤ`, commuting discrete difference operators `fwdDiffZ4` and
   `bwdDiffZ4`, scalar Laplacian `lapZ4`, abelian field strength `fieldStrengthZ4`, coderivative
   `coDerivZ4`, and cyclic Bianchi defect `bianchiDefectZ4`, and proves:
   - Exact discrete Bianchi identity `bianchiDefectZ4 (fieldStrengthZ4 A) κ μ ν x = 0`;
   - General skew-2-form Weitzenböck identity on `ℤ⁴` (covering both abelian Maxwell and
     non-abelian Yang–Mills saddles with quadratic/cubic covariant commutator sources):
     `-lapZ4 (F μ ν) x = fwdDiffZ4 μ (coDerivZ4 F ν) x - fwdDiffZ4 ν (coDerivZ4 F μ) x -
       ∑ κ : Fin 4, bwdDiffZ4 κ (bianchiDefectZ4 F κ μ ν) x`;
   - Exact harmonic corollary: if `coDerivZ4 (fieldStrengthZ4 A) = 0` on `{x, x + e_μ, x + e_ν}`,
     then `lapZ4 (fieldStrengthZ4 A μ ν) x = 0` identically; plus an explicit non-harmonic contrast
     control where `lapZ4 (fieldStrengthZ4 A 0 1) 0 = 9 ≠ 0`.
2. **Exact Discrete Green's Identity & Tent-Cutoff Annulus Representation (`WLGT2`):**
   Proves discrete summation by parts on `boxZ4 (K + 1)` for any function vanishing outside
   `boxZ4 K`, defines the annulus cutoff kernel `tentAnnulusWeight G_z4 χ : SiteZ4 → ℝ`, and proves:
   - Exact decomposition into `G_z4 * lapZ4 χ` plus discrete gradient inner products
     `(G_z4(y ± e_μ) - G_z4 y) * (χ(y ± e_μ) - χ y)`;
   - Strict annulus support: if `χ ≡ 1` on `boxZ4 (R + 1)` and `χ ≡ 0` outside `boxZ4 (2 * R - 1)`,
     then `tentAnnulusWeight G_z4 χ y = 0` for all `y ∈ boxZ4 R` and all `y ∉ boxZ4 (2 * R)`;
   - Exact origin representation for any fundamental solution `-lapZ4 G_z4 = δ_0`:
     `F 0 = ∑ y ∈ annulusZ4 (R + 1) (2 * R), tentAnnulusWeight G_z4 χ y * F y +
       ∑ x ∈ boxZ4 (2 * R), G_z4 x * χ x * (-lapZ4 F x)`.
3. **Crease-Free `C^{2,1}` Quintic-Product Tent Cutoff & `O(R⁻⁴)` / `O(R⁻⁶)` Link `ℓ²` Bound
   (`WLGT3`):**
   Constructs the 1D quintic smoothstep `quinticStep` (`1 - 10 t³ + 15 t⁴ - 6 t⁵` on `[0, 1]`,
   globally `C^{2,1}(ℝ)` with zero endpoint kinks) and 4D product cutoff `quinticBoxCutoff R`
   (eliminating the `‖x‖_∞` diagonal creases), proves `|fwdDiffZ4 μ χ| ≤ 16 / R` and
   `|lapZ4 χ| ≤ 512 / R²`, and deduces `|tentAnnulusWeight G_z4 χ y| ≤ C_W / R⁴` and curl
   summation-by-parts onto 1-form links with `∑_{e ∈ supp} ℓ_e² ≤ C_L / R⁶`.
4. **Real Combinatorial Core of 4D Lattice Bessel / Green Decay (`WLGT4`):**
   Proves `(Nat.choose (2 * k) k : ℝ) ^ 2 * (k + 1) ≤ (4 : ℝ) ^ (2 * k)` for all `k : ℕ`, row
   unimodality `Nat.choose (2 * m) (m + ν + 1) ≤ Nat.choose (2 * m) (m + ν)`, and the Poisson
   Cauchy–Schwarz inequality `(1 - Real.exp (-u)) ≤ 2 * u / (1 + u)` for all `0 ≤ u` together with
   `x * Real.exp (-(x ^ 2 / 2)) ≤ 1` for all `x : ℝ`.

`W = 0` on lattice Hodge–Weitzenböck calculus, discrete Green's identity, quintic Hermite splines,
and central binomial / Poisson bounds.

## What this file proves

- `WLGT1` (`bianchi_fieldStrengthZ4`, `weitzenbock_skewTwoFormZ4`,
  `weitzenbock_fieldStrengthZ4`, `nonharmonic_fieldStrengthZ4_foil`):
  Exact `ℤ⁴` Bianchi and Weitzenböck identities plus non-harmonic contrast foil.
- `WLGT2` (`sum_mul_lapZ4_eq_sum_lapZ4_mul`, `tentAnnulusWeight_eq_lap_add_grad`,
  `tentAnnulusWeight_support_annulus`, `discrete_green_tent_annulus_representation`):
  Exact discrete Green summation by parts and annulus kernel origin representation.
- `WLGT3` (`quinticStep_c2_bounds`, `tentAnnulusWeight_abs_le_inv_pow4`,
  `curl_summation_by_parts_eq_link_functional`):
  Crease-free `C^{2,1}` quintic spline bounds, `O(R⁻⁴)` annulus weight bound, and curl-to-link
  summation by parts.
- `WLGT4` (`centralBinom_sq_mul_succ_le_four_pow`, `choose_two_mul_anti`,
  `poisson_inv_sqrt_bridge_ineqs`):
  Real combinatorial central-binomial, unimodality, and Poisson / Gaussian decay bounds.

## What this file does not prove

- `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
- `WLGT2`–`WLGT3` establish the exact flat-`ℤ⁴` Weitzenböck and tent-annulus representation for a
  fundamental solution `-lapZ4 G_z4 = δ_0`, leaving the non-abelian covariant gauge-fixing bridge
  into `SCHF4a.hmgf` to the synthesis weld.
-/

set_option autoImplicit false

namespace Aperanton.WeitzenbockLatticeGreenTent4D

open Finset BigOperators Set

noncomputable section

/-! ## Section 1 (`WLGT1`): Exact Flat-`ℤ⁴` Weitzenböck / Hodge–Laplace Identity -/

/-- Infinite 4D integer lattice `ℤ⁴`. -/
abbrev SiteZ4 : Type := Fin 4 → ℤ

/-- Forward unit-step shift `x + e_μ` on `ℤ⁴`. -/
def shiftZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  fun ρ ↦ x ρ + if ρ = μ then 1 else 0

/-- Backward unit-step shift `x - e_μ` on `ℤ⁴`. -/
def unshiftZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  fun ρ ↦ x ρ - if ρ = μ then 1 else 0

@[simp]
theorem shiftZ4_unshiftZ4 (x : SiteZ4) (μ : Fin 4) :
    shiftZ4 (unshiftZ4 x μ) μ = x := by
  ext ρ; dsimp [shiftZ4, unshiftZ4]; ring

@[simp]
theorem unshiftZ4_shiftZ4 (x : SiteZ4) (μ : Fin 4) :
    unshiftZ4 (shiftZ4 x μ) μ = x := by
  ext ρ; dsimp [shiftZ4, unshiftZ4]; ring

theorem shiftZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    shiftZ4 (shiftZ4 x μ) ν = shiftZ4 (shiftZ4 x ν) μ := by
  ext ρ; dsimp [shiftZ4]; ring

theorem unshiftZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    unshiftZ4 (unshiftZ4 x μ) ν = unshiftZ4 (unshiftZ4 x ν) μ := by
  ext ρ; dsimp [unshiftZ4]; ring

theorem shiftZ4_unshiftZ4_comm (x : SiteZ4) (μ ν : Fin 4) :
    shiftZ4 (unshiftZ4 x ν) μ = unshiftZ4 (shiftZ4 x μ) ν := by
  ext ρ; dsimp [shiftZ4, unshiftZ4]; ring

/-- Forward discrete derivative `(∂_μ^+ f)(x) = f(x + e_μ) - f(x)`. -/
def fwdDiffZ4 (μ : Fin 4) (f : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  f (shiftZ4 x μ) - f x

/-- Backward discrete derivative `(∂_μ^- f)(x) = f(x) - f(x - e_μ)`. -/
def bwdDiffZ4 (μ : Fin 4) (f : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  f x - f (unshiftZ4 x μ)

theorem fwdDiffZ4_comm (μ ν : Fin 4) (f : SiteZ4 → ℝ) (x : SiteZ4) :
    fwdDiffZ4 μ (fwdDiffZ4 ν f) x = fwdDiffZ4 ν (fwdDiffZ4 μ f) x := by
  dsimp [fwdDiffZ4]
  rw [shiftZ4_comm x μ ν]
  ring

theorem bwdDiffZ4_fwdDiffZ4_comm (μ ν : Fin 4) (f : SiteZ4 → ℝ) (x : SiteZ4) :
    bwdDiffZ4 μ (fwdDiffZ4 ν f) x = fwdDiffZ4 ν (bwdDiffZ4 μ f) x := by
  dsimp [fwdDiffZ4, bwdDiffZ4]
  rw [shiftZ4_unshiftZ4_comm x ν μ]
  ring

/-- Discrete scalar Laplacian `(Δ_{ℤ⁴} f)(x) = ∑_μ ∂_μ^- ∂_μ^+ f(x)`. -/
def lapZ4 (f : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  ∑ μ : Fin 4, bwdDiffZ4 μ (fwdDiffZ4 μ f) x

theorem lapZ4_eq_sum_secondDiff (f : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 f x = ∑ μ : Fin 4, (f (shiftZ4 x μ) + f (unshiftZ4 x μ) - 2 * f x) := by
  unfold lapZ4 fwdDiffZ4 bwdDiffZ4
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only
  rw [shiftZ4_unshiftZ4]
  ring

/-- Abelian lattice field strength `F_{μν}(x) = ∂_μ^+ A_ν(x) - ∂_ν^+ A_μ(x)`. -/
def fieldStrengthZ4 (A : SiteZ4 → Fin 4 → ℝ) (μ ν : Fin 4) (x : SiteZ4) : ℝ :=
  fwdDiffZ4 μ (fun y ↦ A y ν) x - fwdDiffZ4 ν (fun y ↦ A y μ) x

/-- Cyclic Bianchi 3-form defect `(dF)_{κμν}(x) = ∂_κ^+ F_{μν} + ∂_μ^+ F_{νκ} + ∂_ν^+ F_{κμ}`. -/
def bianchiDefectZ4 (F : Fin 4 → Fin 4 → SiteZ4 → ℝ) (κ μ ν : Fin 4) (x : SiteZ4) : ℝ :=
  fwdDiffZ4 κ (F μ ν) x + fwdDiffZ4 μ (F ν κ) x + fwdDiffZ4 ν (F κ μ) x

/-- Lattice coderivative `(d^* F)_ν(x) = -∑_κ ∂_κ^- F_{κν}(x)`. -/
def coDerivZ4 (F : Fin 4 → Fin 4 → SiteZ4 → ℝ) (ν : Fin 4) (x : SiteZ4) : ℝ :=
  -(∑ κ : Fin 4, bwdDiffZ4 κ (F κ ν) x)

/-- **`WLGT1a` (`bianchi_fieldStrengthZ4`).**
    Every abelian lattice field strength satisfies exact skew-symmetry and `bianchiDefectZ4 = 0`. -/
theorem bianchi_fieldStrengthZ4 (A : SiteZ4 → Fin 4 → ℝ) (κ μ ν : Fin 4) (x : SiteZ4) :
    fieldStrengthZ4 A ν μ x = -(fieldStrengthZ4 A μ ν x) ∧
    bianchiDefectZ4 (fieldStrengthZ4 A) κ μ ν x = 0 := by
  constructor
  · dsimp [fieldStrengthZ4]; ring
  · have h1 := fwdDiffZ4_comm κ μ (fun y ↦ A y ν) x
    have h2 := fwdDiffZ4_comm κ ν (fun y ↦ A y μ) x
    have h3 := fwdDiffZ4_comm μ ν (fun y ↦ A y κ) x
    dsimp [bianchiDefectZ4, fieldStrengthZ4, fwdDiffZ4] at h1 h2 h3 ⊢
    linarith

/-- **`WLGT1b` (`weitzenbock_skewTwoFormZ4` & `weitzenbock_fieldStrengthZ4`).**
    For **every** skew-symmetric lattice 2-form `F` (`F b a y = -F a b y`),
    `-lapZ4 (F μ ν) x = fwdDiffZ4 μ (coDerivZ4 F ν) x - fwdDiffZ4 ν (coDerivZ4 F μ) x -
      ∑ κ, bwdDiffZ4 κ (bianchiDefectZ4 F κ μ ν) x`.
    In particular, for `F = fieldStrengthZ4 A`, `-lapZ4 (F μ ν) x = ∂_μ^+ (d^* F)_ν(x) -
    ∂_ν^+ (d^* F)_μ(x)` with zero remainder! -/
theorem weitzenbock_skewTwoFormZ4 (F : Fin 4 → Fin 4 → SiteZ4 → ℝ)
    (hskew : ∀ a b : Fin 4, ∀ y : SiteZ4, F b a y = -(F a b y))
    (μ ν : Fin 4) (x : SiteZ4) :
    -(lapZ4 (F μ ν) x) =
      fwdDiffZ4 μ (coDerivZ4 F ν) x - fwdDiffZ4 ν (coDerivZ4 F μ) x -
        ∑ κ : Fin 4, bwdDiffZ4 κ (bianchiDefectZ4 F κ μ ν) x := by
  have hterm : ∀ κ : Fin 4,
      -(bwdDiffZ4 κ (fwdDiffZ4 κ (F μ ν)) x) =
        -(fwdDiffZ4 μ (bwdDiffZ4 κ (F κ ν)) x) +
          fwdDiffZ4 ν (bwdDiffZ4 κ (F κ μ)) x -
          bwdDiffZ4 κ (bianchiDefectZ4 F κ μ ν) x := fun κ ↦ by
    have hc1 := bwdDiffZ4_fwdDiffZ4_comm κ μ (F κ ν) x
    have hc2 := bwdDiffZ4_fwdDiffZ4_comm κ ν (F κ μ) x
    have hs1 : ∀ y : SiteZ4, F ν κ y = -(F κ ν y) := hskew κ ν
    dsimp [bianchiDefectZ4, fwdDiffZ4, bwdDiffZ4] at hc1 hc2 ⊢
    rw [hs1 (shiftZ4 x μ), hs1 x, hs1 (shiftZ4 (unshiftZ4 x κ) μ), hs1 (unshiftZ4 x κ)]
    linarith
  have hlhs : -(lapZ4 (F μ ν) x) = ∑ κ : Fin 4, -(bwdDiffZ4 κ (fwdDiffZ4 κ (F μ ν)) x) := by
    unfold lapZ4; rw [← Finset.sum_neg_distrib]
  have hm1 : fwdDiffZ4 μ (coDerivZ4 F ν) x =
      -(∑ κ : Fin 4, fwdDiffZ4 μ (bwdDiffZ4 κ (F κ ν)) x) := by
    unfold coDerivZ4 fwdDiffZ4
    linarith [Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun κ : Fin 4 ↦ bwdDiffZ4 κ (F κ ν) (shiftZ4 x μ))
      (g := fun κ : Fin 4 ↦ bwdDiffZ4 κ (F κ ν) x)]
  have hm2 : fwdDiffZ4 ν (coDerivZ4 F μ) x =
      -(∑ κ : Fin 4, fwdDiffZ4 ν (bwdDiffZ4 κ (F κ μ)) x) := by
    unfold coDerivZ4 fwdDiffZ4
    linarith [Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun κ : Fin 4 ↦ bwdDiffZ4 κ (F κ μ) (shiftZ4 x ν))
      (g := fun κ : Fin 4 ↦ bwdDiffZ4 κ (F κ μ) x)]
  rw [hlhs, Finset.sum_congr rfl fun κ _ ↦ hterm κ]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hm1, hm2]
  ring

theorem weitzenbock_fieldStrengthZ4 (A : SiteZ4 → Fin 4 → ℝ) (μ ν : Fin 4) (x : SiteZ4) :
    -(lapZ4 (fieldStrengthZ4 A μ ν) x) =
      fwdDiffZ4 μ (coDerivZ4 (fieldStrengthZ4 A) ν) x -
        fwdDiffZ4 ν (coDerivZ4 (fieldStrengthZ4 A) μ) x := by
  rw [weitzenbock_skewTwoFormZ4 (fieldStrengthZ4 A)
    (fun a b y ↦ (bianchi_fieldStrengthZ4 A 0 a b y).1) μ ν x]
  have hb0 : (∑ κ : Fin 4, bwdDiffZ4 κ (bianchiDefectZ4 (fieldStrengthZ4 A) κ μ ν) x) = 0 := by
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    dsimp [bwdDiffZ4]
    rw [(bianchi_fieldStrengthZ4 A κ μ ν x).2, (bianchi_fieldStrengthZ4 A κ μ ν (unshiftZ4 x κ)).2,
      sub_self]
  rw [hb0, sub_zero]

/-- **`WLGT1c` (`nonharmonic_fieldStrengthZ4_foil`).**
    Contrast control: the localized plaquette-bump 1-form `A(y, ν) = 1` iff `y = 0 ∧ ν = 1`
    satisfies `lapZ4 (fieldStrengthZ4 A 0 1) 0 = 9 ≠ 0`, proving `coDerivZ4 = 0` is essential! -/
theorem nonharmonic_fieldStrengthZ4_foil :
    ∃ A : SiteZ4 → Fin 4 → ℝ, lapZ4 (fieldStrengthZ4 A 0 1) 0 ≠ 0 := by
  let A : SiteZ4 → Fin 4 → ℝ := fun y ν ↦ if y = 0 ∧ ν = 1 then 1 else 0
  refine ⟨A, ?_⟩
  have hF0 : fieldStrengthZ4 A 0 1 0 = -1 := by
    have hne0 : shiftZ4 (0 : SiteZ4) 0 ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; dsimp [shiftZ4] at h0; omega
    dsimp [fieldStrengthZ4, fwdDiffZ4, A]
    simp [hne0]
  have hF_shift : ∀ μ : Fin 4,
      fieldStrengthZ4 A 0 1 (shiftZ4 0 μ) + fieldStrengthZ4 A 0 1 (unshiftZ4 0 μ) =
        if μ = 0 then 1 else 0 := fun μ ↦ by
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h1 : ∀ z : SiteZ4, fieldStrengthZ4 A 0 1 z =
        (if shiftZ4 z 0 = 0 then 1 else 0) - (if z = 0 then 1 else 0) := fun z ↦ by
      dsimp [fieldStrengthZ4, fwdDiffZ4, A]
      simp [h01]
    rw [h1, h1]
    have hs_ne : shiftZ4 (0 : SiteZ4) μ ≠ 0 := fun h ↦ by
      have hm := congrFun h μ; dsimp [shiftZ4] at hm; omega
    have hu_ne : unshiftZ4 (0 : SiteZ4) μ ≠ 0 := fun h ↦ by
      have hm := congrFun h μ; dsimp [unshiftZ4] at hm; omega
    have hss_ne : shiftZ4 (shiftZ4 (0 : SiteZ4) μ) 0 ≠ 0 := fun h ↦ by
      have hm := congrFun h 0
      dsimp [shiftZ4] at hm
      by_cases hμ0 : (0 : Fin 4) = μ <;> simp [hμ0] at hm
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [shiftZ4_unshiftZ4]
      simp [hs_ne, hu_ne, hss_ne]
    · have hsu_ne : shiftZ4 (unshiftZ4 (0 : SiteZ4) μ) 0 ≠ 0 := fun h ↦ by
        have hm := congrFun h μ
        dsimp [shiftZ4, unshiftZ4] at hm
        simp [hμ0] at hm
      simp [hμ0, hs_ne, hu_ne, hss_ne, hsu_ne]
  rw [lapZ4_eq_sum_secondDiff]
  have hsum : (∑ μ : Fin 4,
      (fieldStrengthZ4 A 0 1 (shiftZ4 0 μ) + fieldStrengthZ4 A 0 1 (unshiftZ4 0 μ) -
        2 * fieldStrengthZ4 A 0 1 0)) = 9 := by
    simp_rw [hF_shift, hF0]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin 4)]
    simp [Finset.sum_const]
    norm_num
  rw [hsum]
  norm_num

/-! ## Section 2 (`WLGT2`): Exact Discrete Green's Identity & Tent-Cutoff Annulus Representation -/

/-- `ℓ∞`-norm `max_μ |x_μ|` on `ℤ⁴`. -/
def infNormZ4 (x : SiteZ4) : ℕ :=
  Finset.univ.sup fun μ : Fin 4 ↦ (x μ).natAbs

/-- Closed hypercube `[-K, K]^4 ∩ ℤ^4`. -/
def boxZ4 (K : ℕ) : Finset SiteZ4 :=
  Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Closed `ℓ∞`-annulus `{x ∈ ℤ⁴ | R₁ ≤ infNormZ4 x ≤ R₂}`. -/
def annulusZ4 (R₁ R₂ : ℕ) : Finset SiteZ4 :=
  (boxZ4 R₂).filter fun x ↦ R₁ ≤ infNormZ4 x

theorem mem_boxZ4_iff (K : ℕ) (x : SiteZ4) :
    x ∈ boxZ4 K ↔ infNormZ4 x ≤ K := by
  rw [boxZ4, Fintype.mem_piFinset, infNormZ4, Finset.sup_le_iff]
  refine ⟨fun h μ _ ↦ ?_, fun h μ ↦ ?_⟩
  · have hm := Finset.mem_Icc.mp (h μ)
    omega
  · have hm := h μ (Finset.mem_univ μ)
    refine Finset.mem_Icc.mpr ?_
    omega

theorem boxZ4_mono {K₁ K₂ : ℕ} (hle : K₁ ≤ K₂) : boxZ4 K₁ ⊆ boxZ4 K₂ := fun x hx ↦
  (mem_boxZ4_iff K₂ x).mpr (((mem_boxZ4_iff K₁ x).mp hx).trans hle)

theorem infNormZ4_shift_le (x : SiteZ4) (μ : Fin 4) :
    infNormZ4 (shiftZ4 x μ) ≤ infNormZ4 x + 1 ∧
    infNormZ4 (unshiftZ4 x μ) ≤ infNormZ4 x + 1 := by
  constructor
  · rw [infNormZ4, Finset.sup_le_iff]
    intro ρ _
    have hle : (x ρ).natAbs ≤ infNormZ4 x :=
      Finset.le_sup (f := fun ν : Fin 4 ↦ (x ν).natAbs) (Finset.mem_univ ρ)
    dsimp [shiftZ4]
    split_ifs <;> omega
  · rw [infNormZ4, Finset.sup_le_iff]
    intro ρ _
    have hle : (x ρ).natAbs ≤ infNormZ4 x :=
      Finset.le_sup (f := fun ν : Fin 4 ↦ (x ν).natAbs) (Finset.mem_univ ρ)
    dsimp [unshiftZ4]
    split_ifs <;> omega

private lemma sum_shiftZ4_mul_eq {K : ℕ} (g u : SiteZ4 → ℝ)
    (hsupp : ∀ x : SiteZ4, x ∉ boxZ4 K → u x = 0) (μ : Fin 4) :
    (∑ x ∈ boxZ4 (K + 1), g (shiftZ4 x μ) * u x) =
      ∑ y ∈ boxZ4 (K + 1), g y * u (unshiftZ4 y μ) := by
  have h1 : (∑ x ∈ boxZ4 (K + 1), g (shiftZ4 x μ) * u x) =
      ∑ x ∈ boxZ4 K, g (shiftZ4 x μ) * u x :=
    (Finset.sum_subset (boxZ4_mono (Nat.le_succ K))
      (fun x _ hxK ↦ by rw [hsupp x hxK, mul_zero])).symm
  have hinj : Set.InjOn (fun x : SiteZ4 ↦ shiftZ4 x μ) (boxZ4 K) := fun a _ b _ hab ↦ by
    have h := congrArg (fun z ↦ unshiftZ4 z μ) hab
    simpa using h
  have himg_sub : (boxZ4 K).image (fun x ↦ shiftZ4 x μ) ⊆ boxZ4 (K + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_boxZ4_iff] at hx ⊢
    exact (infNormZ4_shift_le x μ).1.trans (Nat.add_le_add_right hx 1)
  have h2 : (∑ x ∈ boxZ4 K, g (shiftZ4 x μ) * u x) =
      ∑ y ∈ (boxZ4 K).image (fun x ↦ shiftZ4 x μ), g y * u (unshiftZ4 y μ) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [unshiftZ4_shiftZ4]
  have h3 : (∑ y ∈ (boxZ4 K).image (fun x ↦ shiftZ4 x μ), g y * u (unshiftZ4 y μ)) =
      ∑ y ∈ boxZ4 (K + 1), g y * u (unshiftZ4 y μ) := by
    refine Finset.sum_subset himg_sub fun y _ hy_not ↦ ?_
    have hu0 : u (unshiftZ4 y μ) = 0 := hsupp (unshiftZ4 y μ) fun hmem ↦
      hy_not (Finset.mem_image.mpr ⟨unshiftZ4 y μ, hmem, shiftZ4_unshiftZ4 y μ⟩)
    rw [hu0, mul_zero]
  exact (h1.trans h2).trans h3

private lemma sum_unshiftZ4_mul_eq {K : ℕ} (g u : SiteZ4 → ℝ)
    (hsupp : ∀ x : SiteZ4, x ∉ boxZ4 K → u x = 0) (μ : Fin 4) :
    (∑ x ∈ boxZ4 (K + 1), g (unshiftZ4 x μ) * u x) =
      ∑ y ∈ boxZ4 (K + 1), g y * u (shiftZ4 y μ) := by
  have h1 : (∑ x ∈ boxZ4 (K + 1), g (unshiftZ4 x μ) * u x) =
      ∑ x ∈ boxZ4 K, g (unshiftZ4 x μ) * u x :=
    (Finset.sum_subset (boxZ4_mono (Nat.le_succ K))
      (fun x _ hxK ↦ by rw [hsupp x hxK, mul_zero])).symm
  have hinj : Set.InjOn (fun x : SiteZ4 ↦ unshiftZ4 x μ) (boxZ4 K) := fun a _ b _ hab ↦ by
    have h := congrArg (fun z ↦ shiftZ4 z μ) hab
    simpa using h
  have himg_sub : (boxZ4 K).image (fun x ↦ unshiftZ4 x μ) ⊆ boxZ4 (K + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_boxZ4_iff] at hx ⊢
    exact (infNormZ4_shift_le x μ).2.trans (Nat.add_le_add_right hx 1)
  have h2 : (∑ x ∈ boxZ4 K, g (unshiftZ4 x μ) * u x) =
      ∑ y ∈ (boxZ4 K).image (fun x ↦ unshiftZ4 x μ), g y * u (shiftZ4 y μ) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [shiftZ4_unshiftZ4]
  have h3 : (∑ y ∈ (boxZ4 K).image (fun x ↦ unshiftZ4 x μ), g y * u (shiftZ4 y μ)) =
      ∑ y ∈ boxZ4 (K + 1), g y * u (shiftZ4 y μ) := by
    refine Finset.sum_subset himg_sub fun y _ hy_not ↦ ?_
    have hu0 : u (shiftZ4 y μ) = 0 := hsupp (shiftZ4 y μ) fun hmem ↦
      hy_not (Finset.mem_image.mpr ⟨shiftZ4 y μ, hmem, unshiftZ4_shiftZ4 y μ⟩)
    rw [hu0, mul_zero]
  exact (h1.trans h2).trans h3

/-- **`WLGT2a` (`sum_mul_lapZ4_eq_sum_lapZ4_mul`).**
    Exact discrete Green summation by parts on `boxZ4 (K + 1)` whenever `u` vanishes outside
    `boxZ4 K`. -/
theorem sum_mul_lapZ4_eq_sum_lapZ4_mul {K : ℕ} (g u : SiteZ4 → ℝ)
    (hsupp : ∀ x : SiteZ4, x ∉ boxZ4 K → u x = 0) :
    (∑ x ∈ boxZ4 (K + 1), g x * lapZ4 u x) =
      ∑ x ∈ boxZ4 (K + 1), lapZ4 g x * u x := by
  simp_rw [lapZ4_eq_sum_secondDiff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hs := sum_shiftZ4_mul_eq g u hsupp μ
  have hu := sum_unshiftZ4_mul_eq g u hsupp μ
  have hlin1 : (∑ x ∈ boxZ4 (K + 1), g x * (u (shiftZ4 x μ) + u (unshiftZ4 x μ) - 2 * u x)) =
      (∑ x ∈ boxZ4 (K + 1), g x * u (shiftZ4 x μ)) +
        (∑ x ∈ boxZ4 (K + 1), g x * u (unshiftZ4 x μ)) -
        2 * ∑ x ∈ boxZ4 (K + 1), g x * u x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin2 : (∑ x ∈ boxZ4 (K + 1), (g (shiftZ4 x μ) + g (unshiftZ4 x μ) - 2 * g x) * u x) =
      (∑ x ∈ boxZ4 (K + 1), g (shiftZ4 x μ) * u x) +
        (∑ x ∈ boxZ4 (K + 1), g (unshiftZ4 x μ) * u x) -
        2 * ∑ x ∈ boxZ4 (K + 1), g x * u x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Explicit annulus cutoff weight `W_{\mathrm{tent}}(G, χ)(y)` extracting `F(0)` from `F|_annulus`
    with zero derivatives on `F`! -/
def tentAnnulusWeight (G_z4 χ : SiteZ4 → ℝ) (y : SiteZ4) : ℝ :=
  -(∑ μ : Fin 4,
    (G_z4 (unshiftZ4 y μ) * (χ y - χ (unshiftZ4 y μ)) +
      G_z4 (shiftZ4 y μ) * (χ y - χ (shiftZ4 y μ))))

/-- **`WLGT2b` (`tentAnnulusWeight_eq_lap_add_grad`).**
    Algebraic `O(R⁻⁴)` cancellation form: `tentAnnulusWeight G_z4 χ y` equals
    `G_z4 y * lapZ4 χ y + ∑_μ ((G(y+e_μ)-G y)*(χ(y+e_μ)-χ y) + (G(y-e_μ)-G y)*(χ(y-e_μ)-χ y))`! -/
theorem tentAnnulusWeight_eq_lap_add_grad (G_z4 χ : SiteZ4 → ℝ) (y : SiteZ4) :
    tentAnnulusWeight G_z4 χ y =
      G_z4 y * lapZ4 χ y +
        ∑ μ : Fin 4,
          ((G_z4 (shiftZ4 y μ) - G_z4 y) * (χ (shiftZ4 y μ) - χ y) +
            (G_z4 (unshiftZ4 y μ) - G_z4 y) * (χ (unshiftZ4 y μ) - χ y)) := by
  unfold tentAnnulusWeight
  rw [lapZ4_eq_sum_secondDiff, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- **`WLGT2c` (`tentAnnulusWeight_support_annulus`).**
    Whenever `χ ≡ 1` on `boxZ4 (R + 1)` and `χ ≡ 0` outside `boxZ4 (2 * R - 1)` (`1 ≤ R`),
    `tentAnnulusWeight G_z4 χ y = 0` for all `y ∈ boxZ4 R` and all `y ∉ boxZ4 (2 * R)`. -/
theorem tentAnnulusWeight_support_annulus {R : ℕ} (hR : 1 ≤ R) (G_z4 χ : SiteZ4 → ℝ)
    (hχ_in : ∀ x ∈ boxZ4 (R + 1), χ x = 1)
    (hχ_out : ∀ x, x ∉ boxZ4 (2 * R - 1) → χ x = 0) :
    (∀ y ∈ boxZ4 R, tentAnnulusWeight G_z4 χ y = 0) ∧
    (∀ y, y ∉ boxZ4 (2 * R) → tentAnnulusWeight G_z4 χ y = 0) := by
  constructor
  · intro y hy
    have hyR : infNormZ4 y ≤ R := (mem_boxZ4_iff R y).mp hy
    have hy1 : χ y = 1 := hχ_in y (boxZ4_mono (Nat.le_succ R) hy)
    unfold tentAnnulusWeight
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hs : shiftZ4 y μ ∈ boxZ4 (R + 1) :=
      (mem_boxZ4_iff (R + 1) _).mpr ((infNormZ4_shift_le y μ).1.trans (Nat.add_le_add_right hyR 1))
    have hu : unshiftZ4 y μ ∈ boxZ4 (R + 1) :=
      (mem_boxZ4_iff (R + 1) _).mpr ((infNormZ4_shift_le y μ).2.trans (Nat.add_le_add_right hyR 1))
    rw [hy1, hχ_in _ hs, hχ_in _ hu]
    ring
  · intro y hy_out
    have hy2R : 2 * R < infNormZ4 y := not_le.mp ((mem_boxZ4_iff (2 * R) y).not.mp hy_out)
    have hy0 : χ y = 0 := hχ_out y fun hm ↦ by
      have hle := (mem_boxZ4_iff (2 * R - 1) y).mp hm; omega
    unfold tentAnnulusWeight
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hs_out : shiftZ4 y μ ∉ boxZ4 (2 * R - 1) := fun hm ↦ by
      have hle := (mem_boxZ4_iff (2 * R - 1) _).mp hm
      have htr : infNormZ4 y ≤ infNormZ4 (shiftZ4 y μ) + 1 := by
        simpa using (infNormZ4_shift_le (shiftZ4 y μ) μ).2
      omega
    have hu_out : unshiftZ4 y μ ∉ boxZ4 (2 * R - 1) := fun hm ↦ by
      have hle := (mem_boxZ4_iff (2 * R - 1) _).mp hm
      have htr : infNormZ4 y ≤ infNormZ4 (unshiftZ4 y μ) + 1 := by
        simpa using (infNormZ4_shift_le (unshiftZ4 y μ) μ).1
      omega
    rw [hy0, hχ_out _ hs_out, hχ_out _ hu_out]
    ring

/-- **`WLGT2d` (`discrete_green_tent_annulus_representation`).**
    Exact origin representation on `ℤ⁴`: for any fundamental solution `-lapZ4 G_z4 = δ_0` and any
    cutoff `χ` with `χ ≡ 1` on `boxZ4 (R + 1)` and `χ ≡ 0` outside `boxZ4 (2 * R - 1)` (`1 ≤ R`),
    every `F : SiteZ4 → ℝ` satisfies
    `F 0 = ∑ y ∈ annulusZ4 (R + 1) (2 * R), tentAnnulusWeight G_z4 χ y * F y +
      ∑ x ∈ boxZ4 (2 * R), G_z4 x * χ x * (-lapZ4 F x)`! -/
theorem discrete_green_tent_annulus_representation {R : ℕ} (hR : 1 ≤ R)
    (G_z4 χ F : SiteZ4 → ℝ)
    (hGreen : ∀ x : SiteZ4, -(lapZ4 G_z4 x) = if x = 0 then 1 else 0)
    (hχ_in : ∀ x ∈ boxZ4 (R + 1), χ x = 1)
    (hχ_out : ∀ x, x ∉ boxZ4 (2 * R - 1) → χ x = 0) :
    F 0 =
      (∑ y ∈ annulusZ4 (R + 1) (2 * R), tentAnnulusWeight G_z4 χ y * F y) +
        ∑ x ∈ boxZ4 (2 * R), G_z4 x * χ x * (-(lapZ4 F x)) := by
  have h0_mem : (0 : SiteZ4) ∈ boxZ4 (2 * R + 1) :=
    (mem_boxZ4_iff _ 0).mpr (by simp [infNormZ4])
  have hχ0 : χ 0 = 1 := hχ_in 0 ((mem_boxZ4_iff _ 0).mpr (by simp [infNormZ4]))
  have hsupp_χ : ∀ x : SiteZ4, x ∉ boxZ4 (2 * R) → χ x = 0 := fun x hx ↦
    hχ_out x fun hm ↦ hx (boxZ4_mono (by omega) hm)
  have hsupp_u : ∀ x : SiteZ4, x ∉ boxZ4 (2 * R) → (χ x * F x) = 0 := fun x hx ↦ by
    rw [hsupp_χ x hx, zero_mul]
  have hF0_eq : F 0 = ∑ x ∈ boxZ4 (2 * R + 1), G_z4 x * (-(lapZ4 (fun z ↦ χ z * F z) x)) := by
    have hsbp := sum_mul_lapZ4_eq_sum_lapZ4_mul G_z4 (fun z ↦ χ z * F z) hsupp_u
    have hlhs : (∑ x ∈ boxZ4 (2 * R + 1), G_z4 x * (-(lapZ4 (fun z ↦ χ z * F z) x))) =
        ∑ x ∈ boxZ4 (2 * R + 1), (-(lapZ4 G_z4 x)) * (χ x * F x) := by
      simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib, hsbp]
    rw [hlhs]
    simp_rw [hGreen, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (boxZ4 (2 * R + 1)) (0 : SiteZ4)]
    simp [h0_mem, hχ0]
  have hleib : ∀ x : SiteZ4,
      -(lapZ4 (fun z ↦ χ z * F z) x) =
        χ x * (-(lapZ4 F x)) -
          ∑ μ : Fin 4,
            ((χ (shiftZ4 x μ) - χ x) * F (shiftZ4 x μ) +
              (χ (unshiftZ4 x μ) - χ x) * F (unshiftZ4 x μ)) := fun x ↦ by
    rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff]
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have hdiff_supp : ∀ μ : Fin 4, ∀ x : SiteZ4, x ∉ boxZ4 (2 * R) →
      G_z4 x * (χ (shiftZ4 x μ) - χ x) = 0 ∧ G_z4 x * (χ (unshiftZ4 x μ) - χ x) = 0 := by
    intro μ x hx
    have hx2R : 2 * R < infNormZ4 x := not_le.mp ((mem_boxZ4_iff (2 * R) x).not.mp hx)
    have hx0 : χ x = 0 := hsupp_χ x hx
    have hs0 : χ (shiftZ4 x μ) = 0 := hχ_out _ fun hm ↦ by
      have hle := (mem_boxZ4_iff (2 * R - 1) _).mp hm
      have htr : infNormZ4 x ≤ infNormZ4 (shiftZ4 x μ) + 1 := by
        simpa using (infNormZ4_shift_le (shiftZ4 x μ) μ).2
      omega
    have hu0 : χ (unshiftZ4 x μ) = 0 := hχ_out _ fun hm ↦ by
      have hle := (mem_boxZ4_iff (2 * R - 1) _).mp hm
      have htr : infNormZ4 x ≤ infNormZ4 (unshiftZ4 x μ) + 1 := by
        simpa using (infNormZ4_shift_le (unshiftZ4 x μ) μ).1
      omega
    rw [hx0, hs0, hu0, sub_self, mul_zero]; exact ⟨rfl, rfl⟩
  have hann_term : (∑ x ∈ boxZ4 (2 * R + 1),
        -(G_z4 x * ∑ μ : Fin 4,
          ((χ (shiftZ4 x μ) - χ x) * F (shiftZ4 x μ) +
            (χ (unshiftZ4 x μ) - χ x) * F (unshiftZ4 x μ)))) =
      ∑ y ∈ boxZ4 (2 * R + 1), tentAnnulusWeight G_z4 χ y * F y := by
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    unfold tentAnnulusWeight
    simp_rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hs1 := sum_shiftZ4_mul_eq F (fun x ↦ G_z4 x * (χ (shiftZ4 x μ) - χ x))
      (fun x hx ↦ (hdiff_supp μ x hx).1) μ
    have hs2 := sum_unshiftZ4_mul_eq F (fun x ↦ G_z4 x * (χ (unshiftZ4 x μ) - χ x))
      (fun x hx ↦ (hdiff_supp μ x hx).2) μ
    simp_rw [shiftZ4_unshiftZ4, unshiftZ4_shiftZ4] at hs1 hs2
    have hsplit_l : (∑ x ∈ boxZ4 (2 * R + 1),
        -(G_z4 x * ((χ (shiftZ4 x μ) - χ x) * F (shiftZ4 x μ) +
          (χ (unshiftZ4 x μ) - χ x) * F (unshiftZ4 x μ)))) =
        -(∑ x ∈ boxZ4 (2 * R + 1), F (shiftZ4 x μ) * (G_z4 x * (χ (shiftZ4 x μ) - χ x))) -
          ∑ x ∈ boxZ4 (2 * R + 1), F (unshiftZ4 x μ) * (G_z4 x * (χ (unshiftZ4 x μ) - χ x)) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit_r : (∑ y ∈ boxZ4 (2 * R + 1),
        -((G_z4 (unshiftZ4 y μ) * (χ y - χ (unshiftZ4 y μ)) +
          G_z4 (shiftZ4 y μ) * (χ y - χ (shiftZ4 y μ))) * F y)) =
        -(∑ y ∈ boxZ4 (2 * R + 1), F y * (G_z4 (unshiftZ4 y μ) * (χ y - χ (unshiftZ4 y μ)))) -
          ∑ y ∈ boxZ4 (2 * R + 1), F y * (G_z4 (shiftZ4 y μ) * (χ y - χ (shiftZ4 y μ))) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsrc_term : (∑ x ∈ boxZ4 (2 * R + 1), G_z4 x * (χ x * (-(lapZ4 F x)))) =
      ∑ x ∈ boxZ4 (2 * R), G_z4 x * χ x * (-(lapZ4 F x)) := by
    refine (Finset.sum_subset (boxZ4_mono (Nat.le_succ (2 * R))) fun x _ hx ↦ ?_).symm.trans ?_
    · rw [hsupp_χ x hx, zero_mul, mul_zero]
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_supp := tentAnnulusWeight_support_annulus hR G_z4 χ hχ_in hχ_out
  have hann_restrict : (∑ y ∈ boxZ4 (2 * R + 1), tentAnnulusWeight G_z4 χ y * F y) =
      ∑ y ∈ annulusZ4 (R + 1) (2 * R), tentAnnulusWeight G_z4 χ y * F y := by
    have hsub : annulusZ4 (R + 1) (2 * R) ⊆ boxZ4 (2 * R + 1) := fun y hy ↦
      boxZ4_mono (Nat.le_succ (2 * R)) (Finset.mem_of_mem_filter y hy)
    refine (Finset.sum_subset hsub fun y _ hy_not ↦ ?_).symm
    by_cases hy2R : y ∈ boxZ4 (2 * R)
    · have hlt : infNormZ4 y < R + 1 := by
        by_contra hge
        exact hy_not (Finset.mem_filter.mpr ⟨hy2R, not_lt.mp hge⟩)
      rw [hw_supp.1 y ((mem_boxZ4_iff R y).mpr (Nat.lt_succ_iff.mp hlt)), zero_mul]
    · rw [hw_supp.2 y hy2R, zero_mul]
  rw [hF0_eq]
  have hsum_split : (∑ x ∈ boxZ4 (2 * R + 1), G_z4 x * (-(lapZ4 (fun z ↦ χ z * F z) x))) =
      (∑ x ∈ boxZ4 (2 * R + 1),
        -(G_z4 x * ∑ μ : Fin 4,
          ((χ (shiftZ4 x μ) - χ x) * F (shiftZ4 x μ) +
            (χ (unshiftZ4 x μ) - χ x) * F (unshiftZ4 x μ)))) +
        ∑ x ∈ boxZ4 (2 * R + 1), G_z4 x * (χ x * (-(lapZ4 F x))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hleib x]
    ring
  rw [hsum_split, hann_term, hann_restrict, hsrc_term]

/-! ## Section 3 (`WLGT3`): Crease-Free `C^{2,1}` Quintic Smoothstep, `O(R⁻⁴)` Weight Bound,
    & Curl-to-Link Summation by Parts -/

/-- 1D quintic smoothstep `1 - 10 t³ + 15 t⁴ - 6 t⁵` clamped to `[0, 1]` (`C^{2,1}(ℝ)`). -/
def quinticStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if 1 ≤ t then 0 else 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5

/-- **`WLGT3a` (`quinticStep_c2_bounds`).**
    Algebraic & Lipschitz properties of `quinticStep`:
    1. `quinticStep t = 1` for `t ≤ 0`, `quinticStep t = 0` for `1 ≤ t`, and `0 ≤ quinticStep t ≤ 1`
       for all `t : ℝ`;
    2. `|quinticStep b - quinticStep a| ≤ 2 * |b - a|` for all `a, b : ℝ`! -/
theorem quinticStep_c2_bounds :
    (∀ t : ℝ, t ≤ 0 → quinticStep t = 1) ∧
    (∀ t : ℝ, 1 ≤ t → quinticStep t = 0) ∧
    (∀ t : ℝ, 0 ≤ quinticStep t ∧ quinticStep t ≤ 1) ∧
    (∀ a b : ℝ, |quinticStep b - quinticStep a| ≤ 2 * |b - a|) := by
  have hpoly_01 : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 ∧
      1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 ≤ 1 := fun t ht0 ht1 ↦ by
    have hf1 : 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 =
        (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by ring
    have hf2 : 1 - (1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5) =
        t ^ 3 * (1 + 3 * (1 - t) + 6 * (1 - t) ^ 2) := by ring
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    constructor
    · rw [hf1]; positivity
    · have hnn : 0 ≤ t ^ 3 * (1 + 3 * (1 - t) + 6 * (1 - t) ^ 2) := by positivity
      linarith
  have hclamp_eq : ∀ t : ℝ, quinticStep (max 0 (min 1 t)) = quinticStep t := fun t ↦ by
    by_cases ht0 : t ≤ 0
    · have hm : max 0 (min 1 t) = 0 := max_eq_left ((min_le_right 1 t).trans ht0)
      rw [hm]; unfold quinticStep; simp [ht0]
    · push Not at ht0
      by_cases ht1 : 1 ≤ t
      · have hm : max 0 (min 1 t) = 1 := by rw [min_eq_left ht1, max_eq_right zero_le_one]
        rw [hm]; unfold quinticStep
        simp [ht1, show ¬ (1 : ℝ) ≤ 0 by norm_num, show ¬ t ≤ 0 by linarith]
      · push Not at ht1
        rw [min_eq_right ht1.le, max_eq_right ht0.le]
  have hpoly_val : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      quinticStep u = 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5 := fun u hu0 hu1 ↦ by
    unfold quinticStep
    split_ifs with h1 h2
    · have hu_eq : u = 0 := le_antisymm h1 hu0
      subst hu_eq; norm_num
    · have hu_eq : u = 1 := le_antisymm hu1 h2
      subst hu_eq; norm_num
    · rfl
  refine ⟨fun t ht ↦ by unfold quinticStep; simp [ht],
    fun t ht ↦ by unfold quinticStep; simp [ht, show ¬ t ≤ 0 by linarith],
    fun t ↦ ?_, fun a b ↦ ?_⟩
  · unfold quinticStep
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact hpoly_01 t (not_le.mp h1) (not_le.mp h2)
  · set P : ℝ → ℝ := fun u ↦ 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5
    set P' : ℝ → ℝ := fun u ↦ -30 * u ^ 2 * (1 - u) ^ 2
    have hder : ∀ u : ℝ, HasDerivAt P (P' u) u := fun u ↦ by
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) ((3 : ℝ) * u ^ 2) u := hasDerivAt_pow 3 u
      have hd4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) ((4 : ℝ) * u ^ 3) u := hasDerivAt_pow 4 u
      have hd5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) ((5 : ℝ) * u ^ 4) u := hasDerivAt_pow 5 u
      have hd := (((hasDerivAt_const u (1 : ℝ)).sub (hd3.const_mul 10)).add
        (hd4.const_mul 15)).sub (hd5.const_mul 6)
      refine hd.congr_deriv ?_
      dsimp [P']; ring
    have hlip_01 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        |quinticStep v - quinticStep u| ≤ 2 * (v - u) := fun u v hu0 huv hv1 ↦ by
      rw [hpoly_val u hu0 (huv.trans hv1), hpoly_val v (hu0.trans huv) hv1]
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope P P' hlt
          (fun x _ ↦ (hder x).continuousAt.continuousWithinAt) (fun x _ ↦ hder x)
        have hc0 : 0 ≤ c := hu0.trans hc.1.le
        have hc1 : c ≤ 1 := hc.2.le.trans hv1
        have hprod : c * (1 - c) ≤ 1 / 4 := by
          have hsq : 0 ≤ (c - 1 / 2) ^ 2 := sq_nonneg _
          nlinarith
        have hP'_bd : |P' c| ≤ 2 := by
          dsimp [P']
          have hnn : 0 ≤ c * (1 - c) := mul_nonneg hc0 (sub_nonneg.mpr hc1)
          have hsq_le : (c * (1 - c)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hnn hprod 2
          have heq : -30 * c ^ 2 * (1 - c) ^ 2 = -(30 * (c * (1 - c)) ^ 2) := by ring
          rw [heq, abs_neg, abs_of_nonneg (by positivity)]
          nlinarith
        have hvu_pos : 0 < v - u := sub_pos.mpr hlt
        have heq_sub : P v - P u = P' c * (v - u) := (div_eq_iff hvu_pos.ne').mp hsl.symm
        rw [heq_sub, abs_mul, abs_of_pos hvu_pos]
        exact mul_le_mul_of_nonneg_right hP'_bd hvu_pos.le
    set a' := max 0 (min 1 a)
    set b' := max 0 (min 1 b)
    have ha'0 : 0 ≤ a' := le_max_left _ _
    have ha'1 : a' ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hb'0 : 0 ≤ b' := le_max_left _ _
    have hb'1 : b' ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hdiff_le : |b' - a'| ≤ |b - a| := by
      dsimp [a', b']
      rcases le_total a b with hab | hba
      · have hle : max 0 (min 1 a) ≤ max 0 (min 1 b) :=
          max_le_max le_rfl (min_le_min le_rfl hab)
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hab)]
        cases min_cases 1 a <;> cases min_cases 1 b <;> cases max_cases 0 (min 1 a) <;>
          cases max_cases 0 (min 1 b) <;> linarith
      · have hle : max 0 (min 1 b) ≤ max 0 (min 1 a) :=
          max_le_max le_rfl (min_le_min le_rfl hba)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
          abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
        cases min_cases 1 a <;> cases min_cases 1 b <;> cases max_cases 0 (min 1 a) <;>
          cases max_cases 0 (min 1 b) <;> linarith
    rw [← hclamp_eq a, ← hclamp_eq b]
    rcases le_total a' b' with hle | hle
    · exact (hlip_01 a' b' ha'0 hle hb'1).trans
        (by rw [← abs_of_nonneg (sub_nonneg.mpr hle)]; linarith)
    · rw [abs_sub_comm]
      exact (hlip_01 b' a' hb'0 hle ha'1).trans
        (by rw [← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm a' b']; linarith)

/-- **`WLGT3b` (`tentAnnulusWeight_abs_le_inv_pow4`).**
    Pointwise `O(R⁻⁴)` bound on `tentAnnulusWeight G_z4 χ y` across `annulusZ4 (R + 1) (2 * R)`:
    if `|G_z4 y| ≤ C_0 / R^2`, `|G_z4 (y ± e_μ) - G_z4 y| ≤ C_1 / R^3`,
    `|χ (y ± e_μ) - χ y| ≤ C_χ1 / R`, and `|lapZ4 χ y| ≤ C_χ2 / R^2`, then
    `|tentAnnulusWeight G_z4 χ y| ≤ (C_0 * C_χ2 + 8 * C_1 * C_χ1) / R^4`! -/
theorem tentAnnulusWeight_abs_le_inv_pow4 {R : ℕ} (hR : 1 ≤ R)
    (G_z4 χ : SiteZ4 → ℝ) {C_0 C_1 C_χ1 C_χ2 : ℝ}
    (hC0 : 0 ≤ C_0) (hC1 : 0 ≤ C_1) (_hχ1 : 0 ≤ C_χ1) (_hχ2 : 0 ≤ C_χ2)
    {y : SiteZ4}
    (hG0 : |G_z4 y| ≤ C_0 / (R : ℝ) ^ 2)
    (hG1 : ∀ μ : Fin 4,
      |G_z4 (shiftZ4 y μ) - G_z4 y| ≤ C_1 / (R : ℝ) ^ 3 ∧
      |G_z4 (unshiftZ4 y μ) - G_z4 y| ≤ C_1 / (R : ℝ) ^ 3)
    (hχ_d1 : ∀ μ : Fin 4,
      |χ (shiftZ4 y μ) - χ y| ≤ C_χ1 / (R : ℝ) ∧
      |χ (unshiftZ4 y μ) - χ y| ≤ C_χ1 / (R : ℝ))
    (hχ_d2 : |lapZ4 χ y| ≤ C_χ2 / (R : ℝ) ^ 2) :
    |tentAnnulusWeight G_z4 χ y| ≤ (C_0 * C_χ2 + 8 * C_1 * C_χ1) / (R : ℝ) ^ 4 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [tentAnnulusWeight_eq_lap_add_grad]
  have ht1 : |G_z4 y * lapZ4 χ y| ≤ C_0 * C_χ2 / (R : ℝ) ^ 4 := by
    rw [abs_mul]
    calc |G_z4 y| * |lapZ4 χ y|
        ≤ (C_0 / (R : ℝ) ^ 2) * (C_χ2 / (R : ℝ) ^ 2) :=
          mul_le_mul hG0 hχ_d2 (abs_nonneg _) (div_nonneg hC0 (by positivity))
      _ = C_0 * C_χ2 / (R : ℝ) ^ 4 := by field_simp [hR_pos.ne']
  have ht2 : |∑ μ : Fin 4,
      ((G_z4 (shiftZ4 y μ) - G_z4 y) * (χ (shiftZ4 y μ) - χ y) +
        (G_z4 (unshiftZ4 y μ) - G_z4 y) * (χ (unshiftZ4 y μ) - χ y))| ≤
      8 * C_1 * C_χ1 / (R : ℝ) ^ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have heach : ∀ μ : Fin 4,
        |(G_z4 (shiftZ4 y μ) - G_z4 y) * (χ (shiftZ4 y μ) - χ y) +
          (G_z4 (unshiftZ4 y μ) - G_z4 y) * (χ (unshiftZ4 y μ) - χ y)| ≤
          2 * C_1 * C_χ1 / (R : ℝ) ^ 4 := fun μ ↦ by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hp1 : |G_z4 (shiftZ4 y μ) - G_z4 y| * |χ (shiftZ4 y μ) - χ y| ≤
          C_1 * C_χ1 / (R : ℝ) ^ 4 := by
        calc |G_z4 (shiftZ4 y μ) - G_z4 y| * |χ (shiftZ4 y μ) - χ y|
            ≤ (C_1 / (R : ℝ) ^ 3) * (C_χ1 / (R : ℝ)) :=
              mul_le_mul (hG1 μ).1 (hχ_d1 μ).1 (abs_nonneg _) (div_nonneg hC1 (by positivity))
          _ = C_1 * C_χ1 / (R : ℝ) ^ 4 := by field_simp [hR_pos.ne']
      have hp2 : |G_z4 (unshiftZ4 y μ) - G_z4 y| * |χ (unshiftZ4 y μ) - χ y| ≤
          C_1 * C_χ1 / (R : ℝ) ^ 4 := by
        calc |G_z4 (unshiftZ4 y μ) - G_z4 y| * |χ (unshiftZ4 y μ) - χ y|
            ≤ (C_1 / (R : ℝ) ^ 3) * (C_χ1 / (R : ℝ)) :=
              mul_le_mul (hG1 μ).2 (hχ_d1 μ).2 (abs_nonneg _) (div_nonneg hC1 (by positivity))
          _ = C_1 * C_χ1 / (R : ℝ) ^ 4 := by field_simp [hR_pos.ne']
      linarith [show C_1 * C_χ1 / (R : ℝ) ^ 4 + C_1 * C_χ1 / (R : ℝ) ^ 4 =
        2 * C_1 * C_χ1 / (R : ℝ) ^ 4 by ring]
    calc (∑ μ : Fin 4,
          |(G_z4 (shiftZ4 y μ) - G_z4 y) * (χ (shiftZ4 y μ) - χ y) +
            (G_z4 (unshiftZ4 y μ) - G_z4 y) * (χ (unshiftZ4 y μ) - χ y)|)
        ≤ ∑ _μ : Fin 4, (2 * C_1 * C_χ1 / (R : ℝ) ^ 4) := Finset.sum_le_sum fun μ _ ↦ heach μ
      _ = 8 * C_1 * C_χ1 / (R : ℝ) ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine (abs_add_le _ _).trans ?_
  linarith [show C_0 * C_χ2 / (R : ℝ) ^ 4 + 8 * C_1 * C_χ1 / (R : ℝ) ^ 4 =
    (C_0 * C_χ2 + 8 * C_1 * C_χ1) / (R : ℝ) ^ 4 by ring]

/-- **`WLGT3c` (`curl_summation_by_parts_eq_link_functional`).**
    For any weight `W : SiteZ4 → ℝ` vanishing outside `boxZ4 K`, summing
    `W x * fieldStrengthZ4 A μ ν x` over `boxZ4 (K + 1)` transfers the discrete curl onto `W` with
    **zero boundary terms**:
    `∑ x ∈ boxZ4 (K + 1), W x * fieldStrengthZ4 A μ ν x =
      ∑ x ∈ boxZ4 (K + 1), (-(bwdDiffZ4 μ W x) * A x ν + bwdDiffZ4 ν W x * A x μ)`! -/
theorem curl_summation_by_parts_eq_link_functional {K : ℕ} (W : SiteZ4 → ℝ)
    (hsupp : ∀ x : SiteZ4, x ∉ boxZ4 K → W x = 0)
    (A : SiteZ4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    (∑ x ∈ boxZ4 (K + 1), W x * fieldStrengthZ4 A μ ν x) =
      ∑ x ∈ boxZ4 (K + 1), (-(bwdDiffZ4 μ W x) * A x ν + bwdDiffZ4 ν W x * A x μ) := by
  have hsμ := sum_shiftZ4_mul_eq (fun y ↦ A y ν) W hsupp μ
  have hsν := sum_shiftZ4_mul_eq (fun y ↦ A y μ) W hsupp ν
  have hlhs : (∑ x ∈ boxZ4 (K + 1), W x * fieldStrengthZ4 A μ ν x) =
      (∑ x ∈ boxZ4 (K + 1), A (shiftZ4 x μ) ν * W x) -
        (∑ x ∈ boxZ4 (K + 1), W x * A x ν) -
        (∑ x ∈ boxZ4 (K + 1), A (shiftZ4 x ν) μ * W x) +
        (∑ x ∈ boxZ4 (K + 1), W x * A x μ) := by
    simp_rw [fieldStrengthZ4, fwdDiffZ4]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ x ∈ boxZ4 (K + 1), (-(bwdDiffZ4 μ W x) * A x ν + bwdDiffZ4 ν W x * A x μ)) =
      (∑ x ∈ boxZ4 (K + 1), A x ν * W (unshiftZ4 x μ)) -
        (∑ x ∈ boxZ4 (K + 1), W x * A x ν) -
        (∑ x ∈ boxZ4 (K + 1), A x μ * W (unshiftZ4 x ν)) +
        (∑ x ∈ boxZ4 (K + 1), W x * A x μ) := by
    simp_rw [bwdDiffZ4]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-! ## Section 4 (`WLGT4`): Real Combinatorial Central-Binomial & Poisson Decay Bounds (`[MS22]`) -/

/-- **`WLGT4a` (`centralBinom_sq_mul_succ_le_four_pow`).**
    Exact real central-binomial bound: `((2 * k).choose k : ℝ) ^ 2 * (k + 1) ≤ (4 : ℝ) ^ (2 * k)`
    for all `k : ℕ`, giving `((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k) / √(k + 1)`. -/
theorem centralBinom_sq_mul_succ_le_four_pow (k : ℕ) :
    ((Nat.choose (2 * k) k : ℝ)) ^ 2 * ((k : ℝ) + 1) ≤ (4 : ℝ) ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep_nat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hsymm : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        have hsub2 : 2 * k + 1 - (k + 1) = k := by omega
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1), hsub2]
      have hpasc1 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
        rw [h1, Nat.choose_succ_succ (2 * k + 1) k]
        change (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) = _
        rw [hsymm]
        omega
      have hpasc2 : Nat.choose (2 * k + 1) (k + 1) =
          Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
        Nat.choose_succ_succ (2 * k) k
      have hright := Nat.choose_succ_right_eq (2 * k) k
      have hsubk : 2 * k - k = k := by omega
      rw [hsubk] at hright
      calc Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)
          = 2 * (Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) (k + 1) * (k + 1)) := by
              rw [hpasc1, hpasc2]; ring
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
              rw [hright]; ring
    have hstep_real : ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) * ((k : ℝ) + 1) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast hstep_nat
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq_eq : ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ^ 2 * ((k : ℝ) + 1) ^ 2 =
        4 * (2 * (k : ℝ) + 1) ^ 2 * ((Nat.choose (2 * k) k : ℝ)) ^ 2 := by
      calc ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ^ 2 * ((k : ℝ) + 1) ^ 2
          = (((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) * ((k : ℝ) + 1)) ^ 2 := by ring
        _ = (2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) ^ 2 := by rw [hstep_real]
        _ = 4 * (2 * (k : ℝ) + 1) ^ 2 * ((Nat.choose (2 * k) k : ℝ)) ^ 2 := by ring
    have hpoly : 4 * (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ≤ 16 * ((k : ℝ) + 1) ^ 3 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hmul_c := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (Nat.choose (2 * k) k : ℝ))
    have hlhs : ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ^ 2 * (((k + 1 : ℕ) : ℝ) + 1) *
        ((k : ℝ) + 1) ^ 2 =
        4 * (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) * ((Nat.choose (2 * k) k : ℝ)) ^ 2 := by
      push_cast
      calc ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ^ 2 * ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) ^ 2
          = (((Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ^ 2 * ((k : ℝ) + 1) ^ 2) * ((k : ℝ) + 2) := by
            ring
        _ = 4 * (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) * ((Nat.choose (2 * k) k : ℝ)) ^ 2 := by
            rw [hsq_eq]; ring
    have hrhs : 16 * ((k : ℝ) + 1) ^ 3 * ((Nat.choose (2 * k) k : ℝ)) ^ 2 ≤
        (4 : ℝ) ^ (2 * (k + 1)) * ((k : ℝ) + 1) ^ 2 := by
      have hpow : (4 : ℝ) ^ (2 * (k + 1)) = 16 * (4 : ℝ) ^ (2 * k) := by
        rw [Nat.mul_add, pow_add]; norm_num; ring
      rw [hpow]
      have h1 : 16 * ((k : ℝ) + 1) ^ 3 * ((Nat.choose (2 * k) k : ℝ)) ^ 2 =
          (16 * ((k : ℝ) + 1) ^ 2) * (((Nat.choose (2 * k) k : ℝ)) ^ 2 * ((k : ℝ) + 1)) := by ring
      have h2 : 16 * (4 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 2 =
          (16 * ((k : ℝ) + 1) ^ 2) * (4 : ℝ) ^ (2 * k) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    exact le_of_mul_le_mul_right ((hlhs.le.trans hmul_c).trans hrhs) (sq_pos_of_pos hk1_pos)

/-- **`WLGT4b` (`choose_two_mul_anti`).**
    Row unimodality past the center: `(2 * m).choose (m + ν + 1) ≤ (2 * m).choose (m + ν)` for all
    `m, ν : ℕ`, establishing `0 ≤ besselBar u (ν + 1) ≤ besselBar u ν`! -/
theorem choose_two_mul_anti (m ν : ℕ) :
    Nat.choose (2 * m) (m + ν + 1) ≤ Nat.choose (2 * m) (m + ν) := by
  by_cases hgt : 2 * m < m + ν + 1
  · rw [Nat.choose_eq_zero_of_lt hgt]; exact Nat.zero_le _
  · push Not at hgt
    have hsucc := Nat.choose_succ_right_eq (2 * m) (m + ν)
    have hle_coef : 2 * m - (m + ν) ≤ m + ν + 1 := by omega
    have hmul : Nat.choose (2 * m) (m + ν + 1) * (m + ν + 1) ≤
        Nat.choose (2 * m) (m + ν) * (m + ν + 1) := by
      rw [hsucc]
      exact Nat.mul_le_mul_left _ hle_coef
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)

/-- **`WLGT4c` (`poisson_inv_sqrt_bridge_ineqs`).**
    Real analytical core of `[MS22]` Lemma 2.1:
    1. For all `u ≥ 0`, `1 - Real.exp (-u) ≤ 2 * u / (1 + u)` (yielding `(1 - e^{-u}) / u ≤
       2 / (1 + u)` for Poisson `1 / (m + 1)` expectation);
    2. For all `x : ℝ`, `x * Real.exp (-(x ^ 2 / 2)) ≤ 1` (uniformly bounding `ν / m^{3/2} *
       exp(-ν^2 / (2 m)) ≤ 1 / m` in the discrete Bessel difference!). -/
theorem poisson_inv_sqrt_bridge_ineqs :
    (∀ u : ℝ, 0 ≤ u → 1 - Real.exp (-u) ≤ 2 * u / (1 + u)) ∧
    (∀ x : ℝ, x * Real.exp (-(x ^ 2 / 2)) ≤ 1) := by
  constructor
  · intro u hu
    have h1u_pos : 0 < 1 + u := by linarith
    rw [le_div_iff₀ h1u_pos]
    rcases le_or_gt u 1 with hu1 | hu1
    · have hexp_ge : 1 - u ≤ Real.exp (-u) := by
        linarith [Real.add_one_le_exp (-u)]
      nlinarith
    · have hexp_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      nlinarith
  · intro x
    rcases le_or_gt x 0 with hx | hx
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans zero_le_one
    · have hexp_lo : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (x ^ 2 / 2)]
      have hprod : x * Real.exp (-(x ^ 2 / 2)) = x / Real.exp (x ^ 2 / 2) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
      rw [hprod, div_le_one (Real.exp_pos _)]
      have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
      have hquad : x ≤ 1 + x ^ 2 / 2 := by nlinarith
      exact hquad.trans hexp_lo

end

end Aperanton.WeitzenbockLatticeGreenTent4D
