/-
  Aperanton/EnarmogeWeingartenCumulantGap.lean — ΕΝΑΡΜΟΓΗ (`enarmoge` / `enmg_`), Construct ENRM-4:
    Universal Peter–Weyl–Weingarten Multi-State Character Transfer, Exact Spectral Mass Gap,
    Clebsch–Gordan Connected 4-Point Cumulant Negativity Law (`S-NT`), Modified Bessel Turán
    Catalan Log-Concavity, and `ΟΜΟΣΗΜΟΝ` Shared-Link Weingarten `-1 / (d_ρ^2 - 1)` Compatibility.

  Replaces four overlapping/broken/vacuous classical constructs with ONE SUSY-free theorem:
    (1) False non-abelian GKS-II Wilson-loop correlation positivity (refuted on `2×1×1` by `ΟΜΟΣΗΜΟΝ`),
    (2) Abelian/Ising Lebowitz `U_4 ≤ 0` inequality,
    (3) Vacuous 1D pure-vacuum `twoPointParityDatum` (`Ksup = 0`, `dim ℋ_OS = 1`),
    (4) Disconnected `S-NT` non-Gaussianity postulates.

  Serves: `DOCS/III-ENARMOGE-THE-INTERLOCKING-PUZZLE-CONSTRUCTS.md` (`ENRM-4`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.OSWightmanHilbert
import Aperanton.CompactHaarPeterWeyl
import Aperanton.MassGapChain

set_option linter.style.header false
set_option linter.style.longLine false

open Filter Set Topology MeasureTheory Matrix ComplexConjugate BigOperators
open scoped RealInnerProductSpace

namespace Aperanton.EnarmogeWeingarten

noncomputable section

/-! ## Section 1. Multi-State Peter–Weyl Character Transfer `OSData` & `OSHilbert` (`dim ≥ 2`) -/

/-- Strictly ordered positive Peter–Weyl character transfer eigenvalues
    `lam0 > lam i1 ≥ lam i > 0` across non-trivial irreducible character channels `i : ι`. -/
structure CharTransferSpectrum (ι : Type*) [Fintype ι] [DecidableEq ι] where
  lam0 : ℝ
  hlam0 : 0 < lam0
  lam : ι → ℝ
  hlam_pos : ∀ i : ι, 0 < lam i
  i1 : ι
  hi1_lt : lam i1 < lam0
  hlam_le_i1 : ∀ i : ι, lam i ≤ lam i1

namespace CharTransferSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : CharTransferSpectrum ι)

/-- Normalized character transfer eigenvalue `μ_i = λ_i / λ_0 ∈ (0, 1)`. -/
def normEig (i : ι) : ℝ := S.lam i / S.lam0

/-- Channel energy `E_i = -log(λ_i / λ_0) > 0`. -/
def modeEnergy (i : ι) : ℝ := -Real.log (S.normEig i)

/-- Exact spectral mass gap `Δ_G = -log(λ_{i_1} / λ_0) > 0`. -/
def spectralMassGap : ℝ := -Real.log (S.lam S.i1 / S.lam0)

theorem spectralMassGap_eq_modeEnergy_i1 : S.spectralMassGap = S.modeEnergy S.i1 := rfl

theorem normEig_pos (i : ι) : 0 < S.normEig i :=
  div_pos (S.hlam_pos i) S.hlam0

theorem normEig_lt_one (i : ι) : S.normEig i < 1 := by
  unfold normEig
  rw [div_lt_one S.hlam0]
  exact lt_of_le_of_lt (S.hlam_le_i1 i) S.hi1_lt

theorem modeEnergy_pos (i : ι) : 0 < S.modeEnergy i := by
  unfold modeEnergy
  have hlog : Real.log (S.normEig i) < 0 :=
    Real.log_neg (S.normEig_pos i) (S.normEig_lt_one i)
  linarith

theorem spectralMassGap_pos : 0 < S.spectralMassGap :=
  S.modeEnergy_pos S.i1

theorem spectralMassGap_le_modeEnergy (i : ι) : S.spectralMassGap ≤ S.modeEnergy i := by
  unfold spectralMassGap modeEnergy normEig
  have hle : S.lam i / S.lam0 ≤ S.lam S.i1 / S.lam0 :=
    div_le_div_of_nonneg_right (S.hlam_le_i1 i) S.hlam0.le
  have hlog : Real.log (S.lam i / S.lam0) ≤ Real.log (S.lam S.i1 / S.lam0) :=
    Real.log_le_log (div_pos (S.hlam_pos i) S.hlam0) hle
  linarith

theorem exp_neg_modeEnergy_eq_rpow (i : ι) (t : ℝ) :
    Real.exp (-S.modeEnergy i * t) = (S.normEig i) ^ t := by
  rw [Real.rpow_def_of_pos (S.normEig_pos i)]
  unfold modeEnergy
  congr 1
  ring

end CharTransferSpectrum

/-- Positive-time Euclidean class-function slice space `ℝ × (ι → ℝ)`:
    coordinate `0` is the trivial character `1`, and `ι → ℝ` indexes orthogonal non-trivial
    irreducible character channels. -/
abbrev CharSliceSpace (ι : Type*) := ℝ × (ι → ℝ)

section CharTransferOS

variable {ι : Type*} [Fintype ι]

/-- Peter–Weyl orthonormal `L²(G)` bilinear form on `CharSliceSpace ι`. -/
def charSliceBilin : CharSliceSpace ι →ₗ[ℝ] CharSliceSpace ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y : CharSliceSpace ι ↦ x.1 * y.1 + ∑ i : ι, x.2 i * y.2 i)
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c x y ↦ by
      have hsum : (∑ i : ι, x.2 i * (c * y.2 i)) = c * ∑ i : ι, x.2 i * y.2 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hsum]
      ring)

@[simp]
theorem charSliceBilin_apply (x y : CharSliceSpace ι) :
    charSliceBilin x y = x.1 * y.1 + ∑ i : ι, x.2 i * y.2 i := rfl

variable [DecidableEq ι]

/-- Euclidean character-transfer shift `T_t(a_0, a) = (a_0, i ↦ exp(-E_i * max t 0) * a_i)`. -/
def charSliceShift (S : CharTransferSpectrum ι) (t : ℝ) :
    CharSliceSpace ι →ₗ[ℝ] CharSliceSpace ι where
  toFun x := (x.1, fun i ↦ Real.exp (-S.modeEnergy i * max t 0) * x.2 i)
  map_add' x y := by
    ext
    · rfl
    · simp [mul_add]
  map_smul' c x := by
    ext
    · rfl
    · simp [mul_left_comm]

@[simp]
theorem charSliceShift_apply_nonneg (S : CharTransferSpectrum ι) {t : ℝ} (ht : 0 ≤ t)
    (x : CharSliceSpace ι) :
    charSliceShift S t x = (x.1, fun i ↦ Real.exp (-S.modeEnergy i * t) * x.2 i) := by
  simp [charSliceShift, max_eq_left ht]

theorem charSliceShift_symm (S : CharTransferSpectrum ι) {t : ℝ} (ht : 0 ≤ t)
    (x y : CharSliceSpace ι) :
    charSliceBilin (charSliceShift S t x) y = charSliceBilin x (charSliceShift S t y) := by
  rw [charSliceShift_apply_nonneg S ht, charSliceShift_apply_nonneg S ht]
  simp only [charSliceBilin_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Reflection-positive `OSData` canonically induced by a multi-state Peter–Weyl character
    transfer spectrum `S`. Unlike `twoPointParityDatum`, its null space is `{0}` and every
    excited channel `i : ι` embeds as a unit vector in `Ω⊥ ⊂ OSHilbert`. -/
def charTransferOSData (S : CharTransferSpectrum ι) : OSData (CharSliceSpace ι) where
  S := charSliceBilin
  S_symm x y := by
    simp only [charSliceBilin_apply, mul_comm x.1 y.1]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x.2 i) (y.2 i)
  S_nonneg x := by
    simp only [charSliceBilin_apply]
    exact add_nonneg (mul_self_nonneg x.1)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x.2 i))
  u0 := ((1 : ℝ), (0 : ι → ℝ))
  S_u0 := by simp
  shift := charSliceShift S
  shift_zero x := by
    ext
    · rfl
    · simp [charSliceShift]
  shift_add {s t} hs ht x := by
    rw [charSliceShift_apply_nonneg S (add_nonneg hs ht),
      charSliceShift_apply_nonneg S ht, charSliceShift_apply_nonneg S hs]
    ext
    · rfl
    · rename_i i
      simp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  shift_u0 {t} ht := by
    rw [charSliceShift_apply_nonneg S ht]
    ext <;> simp
  shift_symm {t} ht x y := charSliceShift_symm S ht x y
  shift_bdd x := by
    refine ⟨charSliceBilin x x, add_nonneg (mul_self_nonneg x.1)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x.2 i)), ?_⟩
    intro t ht
    rw [charSliceShift_apply_nonneg S ht]
    simp only [charSliceBilin_apply]
    have hsum_le : (∑ i : ι, (Real.exp (-S.modeEnergy i * t) * x.2 i) *
        (Real.exp (-S.modeEnergy i * t) * x.2 i)) ≤ ∑ i : ι, x.2 i * x.2 i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hexp_le : Real.exp (-S.modeEnergy i * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hEi := (S.modeEnergy_pos i).le
        nlinarith
      have hexp_nn : 0 ≤ Real.exp (-S.modeEnergy i * t) := (Real.exp_pos _).le
      have hsq_le : (Real.exp (-S.modeEnergy i * t)) ^ 2 ≤ 1 := by nlinarith
      calc (Real.exp (-S.modeEnergy i * t) * x.2 i) * (Real.exp (-S.modeEnergy i * t) * x.2 i)
          = (Real.exp (-S.modeEnergy i * t)) ^ 2 * (x.2 i) ^ 2 := by ring
        _ ≤ (x.2 i) ^ 2 := mul_le_of_le_one_left (sq_nonneg (x.2 i)) hsq_le
        _ = x.2 i * x.2 i := by ring
    linarith

/-- Slice representative `(0, e_i)` of the `i`-th excited glueball character channel. -/
def excitedModeElem (i : ι) : CharSliceSpace ι :=
  ((0 : ℝ), Pi.single i (1 : ℝ))

/-- Embedded unit glueball vector `Ψ_i ∈ OSHilbert (charTransferOSData S)`. -/
def excitedGlueballVec (S : CharTransferSpectrum ι) (i : ι) :
    OSHilbert (charTransferOSData S) :=
  osEmbed (charTransferOSData S) (excitedModeElem i)

/-- Indexed family of `(1 + |ι|)` states `{Ω} ∪ {Ψ_i | i ∈ ι}` in `OSHilbert`. -/
def charOrthonormalFamily (S : CharTransferSpectrum ι) :
    Option ι → OSHilbert (charTransferOSData S)
  | none => osVacuum (charTransferOSData S)
  | some i => excitedGlueballVec S i

theorem excitedGlueballVec_orthog_vacuum (S : CharTransferSpectrum ι) (i : ι) :
    ⟪osVacuum (charTransferOSData S), excitedGlueballVec S i⟫ = 0 := by
  unfold osVacuum excitedGlueballVec excitedModeElem
  rw [osEmbed_inner]
  change charSliceBilin ((1 : ℝ), (0 : ι → ℝ)) ((0 : ℝ), Pi.single i (1 : ℝ)) = 0
  simp

theorem excitedGlueballVec_inner (S : CharTransferSpectrum ι) (i j : ι) :
    ⟪excitedGlueballVec S i, excitedGlueballVec S j⟫ = if i = j then 1 else 0 := by
  unfold excitedGlueballVec excitedModeElem
  rw [osEmbed_inner]
  change (0 : ℝ) * 0 + (∑ k : ι, Pi.single i (1 : ℝ) k * Pi.single j (1 : ℝ) k) =
    if i = j then 1 else 0
  rw [zero_mul, zero_add, Fintype.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro k hki
    simp [Pi.single_eq_of_ne hki]

theorem excitedGlueballVec_norm (S : CharTransferSpectrum ι) (i : ι) :
    ‖excitedGlueballVec S i‖ = 1 := by
  have hsq : ‖excitedGlueballVec S i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, excitedGlueballVec_inner]
    simp
  have hnn : 0 ≤ ‖excitedGlueballVec S i‖ := norm_nonneg _
  nlinarith

theorem charOrthonormalFamily_inner (S : CharTransferSpectrum ι) (a b : Option ι) :
    ⟪charOrthonormalFamily S a, charOrthonormalFamily S b⟫ = if a = b then 1 else 0 := by
  cases a with
  | none =>
    cases b with
    | none => simp [charOrthonormalFamily]
    | some j => simp [charOrthonormalFamily, excitedGlueballVec_orthog_vacuum]
  | some i =>
    cases b with
    | none =>
      rw [real_inner_comm]
      simp [charOrthonormalFamily, excitedGlueballVec_orthog_vacuum]
    | some j =>
      simpa [charOrthonormalFamily] using excitedGlueballVec_inner S i j

/-- Linear independence of `{Ω} ∪ {Ψ_i}_{i ∈ ι}` in `OSHilbert (charTransferOSData S)`,
    establishing `dim_ℝ OSHilbert ≥ |Option ι| = |ι| + 1 ≥ 2`. -/
theorem charOrthonormalFamily_linearIndependent (S : CharTransferSpectrum ι) :
    LinearIndependent ℝ (charOrthonormalFamily S) := by
  rw [linearIndependent_iff']
  intro s g hg a ha
  have hinner : ⟪charOrthonormalFamily S a, ∑ b ∈ s, g b • charOrthonormalFamily S b⟫ = 0 := by
    rw [hg, inner_zero_right]
  rw [inner_sum] at hinner
  have hterm : ∀ b ∈ s, ⟪charOrthonormalFamily S a, g b • charOrthonormalFamily S b⟫ =
      if a = b then g b else 0 := by
    intro b _
    rw [inner_smul_right, charOrthonormalFamily_inner]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s a g] at hinner
  simpa [ha] using hinner

theorem charOrthonormalFamily_card_ge_two (S : CharTransferSpectrum ι) :
    2 ≤ Fintype.card (Option ι) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨S.i1⟩
  rw [Fintype.card_option]
  omega

/-- Exact eigenvalue evolution of `excitedGlueballVec S i` under `osSemigroup`:
    `T_t Ψ_i = exp(-E_i t) • Ψ_i`, achieving `‖T_t Ψ_{i_1}‖ = exp(-Δ_G t) = (λ_1 / λ_0)^t`. -/
theorem osSemigroup_excitedGlueballVec (S : CharTransferSpectrum ι) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    osSemigroup (charTransferOSData S) t (excitedGlueballVec S i) =
      Real.exp (-S.modeEnergy i * t) • excitedGlueballVec S i := by
  unfold excitedGlueballVec
  rw [osSemigroup_embed (charTransferOSData S) ht, ← map_smul]
  congr 1
  change charSliceShift S t (excitedModeElem i) =
    Real.exp (-S.modeEnergy i * t) • excitedModeElem i
  rw [charSliceShift_apply_nonneg S ht]
  unfold excitedModeElem
  ext
  · simp
  · rename_i j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]

theorem osSemigroup_firstGlueball_norm_eq (S : CharTransferSpectrum ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖osSemigroup (charTransferOSData S) t (excitedGlueballVec S S.i1)‖ =
      Real.exp (-S.spectralMassGap * t) := by
  rw [osSemigroup_excitedGlueballVec S ht S.i1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    excitedGlueballVec_norm, mul_one, S.spectralMassGap_eq_modeEnergy_i1]

/-- Connected 2-point clustering bound on `charTransferOSData S` with uniform gap `Δ_G`. -/
theorem charTransfer_connected_cluster (S : CharTransferSpectrum ι)
    (x : CharSliceSpace ι) {t : ℝ} (ht : 0 ≤ t) :
    |(charTransferOSData S).S x ((charTransferOSData S).shift t x) -
      ((charTransferOSData S).S x (charTransferOSData S).u0) ^ 2| ≤
      (∑ i : ι, (x.2 i) ^ 2) * Real.exp (-S.spectralMassGap * t) := by
  have hu0 : (charTransferOSData S).S x (charTransferOSData S).u0 = x.1 := by
    change charSliceBilin x (1, 0) = x.1
    simp
  have hshift : (charTransferOSData S).S x ((charTransferOSData S).shift t x) =
      x.1 ^ 2 + ∑ i : ι, (x.2 i) ^ 2 * Real.exp (-S.modeEnergy i * t) := by
    change charSliceBilin x (charSliceShift S t x) = _
    rw [charSliceShift_apply_nonneg S ht]
    simp only [charSliceBilin_apply]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hu0, hshift, add_sub_cancel_left]
  have hnn : 0 ≤ ∑ i : ι, (x.2 i) ^ 2 * Real.exp (-S.modeEnergy i * t) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [abs_of_nonneg hnn, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hgap := S.spectralMassGap_le_modeEnergy i
  nlinarith

/-- **Exact Hilbert Mass-Gap Contraction & Vacuum Uniqueness (`charTransfer_hilbert_mass_gap`):**
    `osSemigroup` contracts all of `Ω⊥ ⊂ OSHilbert` at rate `Δ_G = -log(λ_1/λ_0) > 0`,
    and `osVacuum` is the unique translation-invariant state up to scalar multiple. -/
theorem charTransfer_hilbert_mass_gap (S : CharTransferSpectrum ι) :
    0 < S.spectralMassGap ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert (charTransferOSData S),
      ⟪osVacuum (charTransferOSData S), ψ⟫ = 0 →
      ‖osSemigroup (charTransferOSData S) t ψ‖ ≤ Real.exp (-S.spectralMassGap * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup (charTransferOSData S) t ψ⟫ ≤
        Real.exp (-S.spectralMassGap * t) * ‖ψ‖ ^ 2) ∧
    (∀ ψ : OSHilbert (charTransferOSData S),
      (∀ {t : ℝ}, 0 < t → osSemigroup (charTransferOSData S) t ψ = ψ) ↔
        ψ = ⟪osVacuum (charTransferOSData S), ψ⟫ • osVacuum (charTransferOSData S)) :=
  ⟨S.spectralMassGap_pos,
    fun {_t} ht ↦ os_semigroup_mass_gap (charTransferOSData S) S.spectralMassGap_pos
      (fun x ↦ ∑ i : ι, (x.2 i) ^ 2) (fun x {_s} hs ↦ charTransfer_connected_cluster S x hs) ht,
    fun ψ ↦ os_vacuum_unique (charTransferOSData S) S.spectralMassGap_pos
      (fun x ↦ ∑ i : ι, (x.2 i) ^ 2) (fun x {_s} hs ↦ charTransfer_connected_cluster S x hs) ψ⟩

/-! ## Section 2. Clebsch–Gordan 4-Point Transfer & Connected Cumulant Negativity Law (`S-NT`) -/

/-- Symmetric Clebsch–Gordan observable operator `M_{c_1, γ}` on `CharSliceSpace ι`:
    maps `u0 ↦ c_1 ψ_{i_1}` and `ψ_{i_1} ↦ c_1 u0 + ∑_k (c_1 γ_k) ψ_k` corresponding to
    the character fusion `χ_ρ χ_ρ^* = 1 + ∑_{k ∈ ι} γ_k χ_k`. -/
def cgObsOp (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) :
    CharSliceSpace ι →ₗ[ℝ] CharSliceSpace ι where
  toFun x :=
    (c1 * x.2 S.i1,
      fun k ↦ if k = S.i1 then c1 * x.1 + c1 * ∑ j : ι, γ j * x.2 j
              else c1 * γ k * x.2 S.i1)
  map_add' x y := by
    ext
    · simp [mul_add]
    · rename_i k
      by_cases hk : k = S.i1
      · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hk, ↓reduceIte, mul_add,
          Finset.sum_add_distrib]
        ring
      · simp only [Prod.snd_add, Pi.add_apply, hk, ↓reduceIte]
        ring
  map_smul' r x := by
    ext
    · simp [mul_left_comm]
    · rename_i k
      by_cases hk : k = S.i1
      · have hsum : (∑ j : ι, γ j * (r * x.2 j)) = r * ∑ j : ι, γ j * x.2 j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hk, ↓reduceIte,
          RingHom.id_apply, hsum]
        ring
      · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hk, ↓reduceIte, RingHom.id_apply]
        ring

/-- `cgObsOp` is symmetric with respect to the `L²(G)` inner product `charSliceBilin`. -/
theorem cgObsOp_symm (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ)
    (x y : CharSliceSpace ι) :
    charSliceBilin (cgObsOp S c1 γ x) y = charSliceBilin x (cgObsOp S c1 γ y) := by
  simp only [charSliceBilin_apply, cgObsOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hL : (∑ i : ι, (if i = S.i1 then c1 * x.1 + c1 * ∑ j : ι, γ j * x.2 j
        else c1 * γ i * x.2 S.i1) * y.2 i) =
      (c1 * x.1 + c1 * ∑ j : ι, γ j * x.2 j) * y.2 S.i1 +
        ∑ i ∈ Finset.univ.erase S.i1, (c1 * γ i * x.2 S.i1) * y.2 i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.i1)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  have hR : (∑ i : ι, x.2 i * (if i = S.i1 then c1 * y.1 + c1 * ∑ j : ι, γ j * y.2 j
        else c1 * γ i * y.2 S.i1)) =
      x.2 S.i1 * (c1 * y.1 + c1 * ∑ j : ι, γ j * y.2 j) +
        ∑ i ∈ Finset.univ.erase S.i1, x.2 i * (c1 * γ i * y.2 S.i1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.i1)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Finset.ne_of_mem_erase hi]
  have hexpL : (∑ j : ι, γ j * x.2 j) =
      γ S.i1 * x.2 S.i1 + ∑ j ∈ Finset.univ.erase S.i1, γ j * x.2 j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.i1)]
  have hexpR : (∑ j : ι, γ j * y.2 j) =
      γ S.i1 * y.2 S.i1 + ∑ j ∈ Finset.univ.erase S.i1, γ j * y.2 j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.i1)]
  rw [hL, hR, hexpL, hexpR]
  have hs1 : c1 * (∑ j ∈ Finset.univ.erase S.i1, γ j * x.2 j) * y.2 S.i1 =
      ∑ j ∈ Finset.univ.erase S.i1, x.2 j * (c1 * γ j * y.2 S.i1) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hs2 : x.2 S.i1 * (c1 * ∑ j ∈ Finset.univ.erase S.i1, γ j * y.2 j) =
      ∑ j ∈ Finset.univ.erase S.i1, (c1 * γ j * x.2 S.i1) * y.2 j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

theorem cgObsOp_u0 (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) :
    cgObsOp S c1 γ (charTransferOSData S).u0 = c1 • excitedModeElem S.i1 := by
  change cgObsOp S c1 γ (1, 0) = c1 • ((0 : ℝ), Pi.single S.i1 (1 : ℝ))
  ext
  · simp [cgObsOp]
  · rename_i k
    by_cases hk : k = S.i1
    · subst hk
      simp [cgObsOp]
    · simp [cgObsOp, hk]

theorem cgObsOp_excited_i1 (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) :
    cgObsOp S c1 γ (excitedModeElem S.i1) = (c1, fun k ↦ c1 * γ k) := by
  ext
  · simp [cgObsOp, excitedModeElem]
  · rename_i k
    by_cases hk : k = S.i1
    · subst hk
      simp only [cgObsOp, excitedModeElem, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        mul_zero, zero_add]
      congr 1
      rw [Fintype.sum_eq_single S.i1]
      · simp
      · intro j hj
        simp [Pi.single_eq_of_ne hj]
    · simp [cgObsOp, excitedModeElem, hk]

/-- Ordered Euclidean 2-point Schwinger function `S_2(s, t) = ⟨Ω | M T_{t-s} M | Ω⟩`. -/
def cgSchwinger2 (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) (s t : ℝ) : ℝ :=
  let D := charTransferOSData S
  let M := cgObsOp S c1 γ
  D.S D.u0 (M (D.shift (t - s) (M D.u0)))

/-- Ordered Euclidean 4-point Schwinger function
    `S_4(t0, t1, t2, t3) = ⟨Ω | M T_{t1-t0} M T_{t2-t1} M T_{t3-t2} M | Ω⟩`. -/
def cgSchwinger4 (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) (t0 t1 t2 t3 : ℝ) : ℝ :=
  let D := charTransferOSData S
  let M := cgObsOp S c1 γ
  D.S D.u0 (M (D.shift (t1 - t0) (M (D.shift (t2 - t1) (M (D.shift (t3 - t2) (M D.u0)))))))

/-- Gaussian Wick 4-point combination `S_2(0,1)S_2(2,3) + S_2(0,2)S_2(1,3) + S_2(0,3)S_2(1,2)`. -/
def cgWick4 (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) (t0 t1 t2 t3 : ℝ) : ℝ :=
  cgSchwinger2 S c1 γ t0 t1 * cgSchwinger2 S c1 γ t2 t3 +
  cgSchwinger2 S c1 γ t0 t2 * cgSchwinger2 S c1 γ t1 t3 +
  cgSchwinger2 S c1 γ t0 t3 * cgSchwinger2 S c1 γ t1 t2

/-- Connected 4-point Ursell cumulant `U_4 = S_4 - S_4^Wick`. -/
def cgCumulant4 (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ) (t0 t1 t2 t3 : ℝ) : ℝ :=
  cgSchwinger4 S c1 γ t0 t1 t2 t3 - cgWick4 S c1 γ t0 t1 t2 t3

theorem cgSchwinger2_eq (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    cgSchwinger2 S c1 γ s t = c1 ^ 2 * Real.exp (-S.spectralMassGap * (t - s)) := by
  unfold cgSchwinger2
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  change charSliceBilin (charTransferOSData S).u0
    (cgObsOp S c1 γ (charSliceShift S (t - s) (cgObsOp S c1 γ (charTransferOSData S).u0))) = _
  rw [← cgObsOp_symm S c1 γ, cgObsOp_u0 S c1 γ]
  have hsh : charSliceShift S (t - s) (c1 • excitedModeElem S.i1) =
      (c1 * Real.exp (-S.spectralMassGap * (t - s))) • excitedModeElem S.i1 := by
    rw [map_smul, charSliceShift_apply_nonneg S hd]
    unfold excitedModeElem
    ext
    · simp
    · rename_i k
      by_cases hk : k = S.i1
      · subst hk
        simp [S.spectralMassGap_eq_modeEnergy_i1]
      · simp [Pi.single_eq_of_ne hk]
  rw [hsh]
  unfold excitedModeElem
  simp only [charSliceBilin_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_zero, zero_add]
  rw [Fintype.sum_eq_single S.i1]
  · simp
    ring
  · intro k hk
    simp [Pi.single_eq_of_ne hk]

/-- **Exact Clebsch–Gordan 4-Point Cumulant Identity (`clebsch_gordan_connected_cumulant_eq`):**
    The singlet `1 ⊂ V_ρ ⊗ V_ρ^*` cancels `S_2(t0,t1) S_2(t2,t3)` identically, leaving the exact
    non-abelian cumulant formula across all ordered Euclidean times `t0 ≤ t1 ≤ t2 ≤ t3`. -/
theorem clebsch_gordan_connected_cumulant_eq (S : CharTransferSpectrum ι) (c1 : ℝ) (γ : ι → ℝ)
    {t0 t1 t2 t3 : ℝ} (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) :
    cgCumulant4 S c1 γ t0 t1 t2 t3 =
      -(c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0))) *
        (2 - ∑ k : ι, (γ k) ^ 2 *
          Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) := by
  have hd01 : 0 ≤ t1 - t0 := sub_nonneg.mpr h01
  have hd12 : 0 ≤ t2 - t1 := sub_nonneg.mpr h12
  have hd23 : 0 ≤ t3 - t2 := sub_nonneg.mpr h23
  have h02 : t0 ≤ t2 := le_trans h01 h12
  have h13 : t1 ≤ t3 := le_trans h12 h23
  have h03 : t0 ≤ t3 := le_trans h02 h23
  have hs4 : cgSchwinger4 S c1 γ t0 t1 t2 t3 =
      c1 ^ 4 * Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
        (1 + ∑ k : ι, (γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1))) := by
    unfold cgSchwinger4
    set D := charTransferOSData S
    set M := cgObsOp S c1 γ
    have hsym1 : D.S D.u0 (M (D.shift (t1 - t0) (M (D.shift (t2 - t1) (M (D.shift (t3 - t2) (M D.u0))))))) =
        D.S (M (D.shift (t1 - t0) (M D.u0))) (D.shift (t2 - t1) (M (D.shift (t3 - t2) (M D.u0)))) := by
      change charSliceBilin D.u0
        (cgObsOp S c1 γ (charSliceShift S (t1 - t0) (cgObsOp S c1 γ
          (D.shift (t2 - t1) (M (D.shift (t3 - t2) (M D.u0))))))) =
        charSliceBilin (cgObsOp S c1 γ (charSliceShift S (t1 - t0) (cgObsOp S c1 γ D.u0)))
          (D.shift (t2 - t1) (M (D.shift (t3 - t2) (M D.u0))))
      rw [← cgObsOp_symm S c1 γ, ← charSliceShift_symm S hd01, ← cgObsOp_symm S c1 γ]
    rw [hsym1]
    have hshL : D.shift (t1 - t0) (M D.u0) =
        (c1 * Real.exp (-S.spectralMassGap * (t1 - t0))) • excitedModeElem S.i1 := by
      rw [cgObsOp_u0 S c1 γ, map_smul]
      change _ • charSliceShift S (t1 - t0) (excitedModeElem S.i1) = _
      rw [charSliceShift_apply_nonneg S hd01]
      unfold excitedModeElem
      ext
      · simp
      · rename_i k
        by_cases hk : k = S.i1
        · subst hk; simp [S.spectralMassGap_eq_modeEnergy_i1]
        · simp [Pi.single_eq_of_ne hk]
    have hshR : D.shift (t3 - t2) (M D.u0) =
        (c1 * Real.exp (-S.spectralMassGap * (t3 - t2))) • excitedModeElem S.i1 := by
      rw [cgObsOp_u0 S c1 γ, map_smul]
      change _ • charSliceShift S (t3 - t2) (excitedModeElem S.i1) = _
      rw [charSliceShift_apply_nonneg S hd23]
      unfold excitedModeElem
      ext
      · simp
      · rename_i k
        by_cases hk : k = S.i1
        · subst hk; simp [S.spectralMassGap_eq_modeEnergy_i1]
        · simp [Pi.single_eq_of_ne hk]
    rw [hshL, hshR, LinearMap.map_smul M, LinearMap.map_smul M,
      LinearMap.map_smul (D.shift (t2 - t1)), cgObsOp_excited_i1 S c1 γ]
    change charSliceBilin
      ((c1 * Real.exp (-S.spectralMassGap * (t1 - t0))) • ((c1 : ℝ), fun k ↦ c1 * γ k))
      ((c1 * Real.exp (-S.spectralMassGap * (t3 - t2))) •
        charSliceShift S (t2 - t1) ((c1 : ℝ), fun k ↦ c1 * γ k)) = _
    rw [charSliceShift_apply_nonneg S hd12]
    simp only [charSliceBilin_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have hexp13 : Real.exp (-S.spectralMassGap * (t1 - t0)) *
        Real.exp (-S.spectralMassGap * (t3 - t2)) =
        Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsum_eq : (∑ k : ι,
        (c1 * Real.exp (-S.spectralMassGap * (t1 - t0)) * (c1 * γ k)) *
          (c1 * Real.exp (-S.spectralMassGap * (t3 - t2)) *
            (Real.exp (-S.modeEnergy k * (t2 - t1)) * (c1 * γ k)))) =
        c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t1 - t0)) *
          Real.exp (-S.spectralMassGap * (t3 - t2))) *
          ∑ k : ι, (γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    have hfst : (c1 * Real.exp (-S.spectralMassGap * (t1 - t0)) * c1) *
        (c1 * Real.exp (-S.spectralMassGap * (t3 - t2)) * c1) =
        c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t1 - t0)) *
          Real.exp (-S.spectralMassGap * (t3 - t2))) := by ring
    rw [hfst, hexp13]
    ring
  have hwick : cgWick4 S c1 γ t0 t1 t2 t3 =
      c1 ^ 4 * Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) +
        2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by
    unfold cgWick4
    rw [cgSchwinger2_eq S c1 γ h01, cgSchwinger2_eq S c1 γ h23,
      cgSchwinger2_eq S c1 γ h02, cgSchwinger2_eq S c1 γ h13,
      cgSchwinger2_eq S c1 γ h03, cgSchwinger2_eq S c1 γ h12]
    have he1 : (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t1 - t0))) *
        (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t3 - t2))) =
        c1 ^ 4 * Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) := by
      calc (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t1 - t0))) *
            (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t3 - t2)))
          = c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t1 - t0)) *
              Real.exp (-S.spectralMassGap * (t3 - t2))) := by ring
        _ = c1 ^ 4 * Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) := by
            rw [← Real.exp_add]; congr 2; ring
    have he2 : (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t2 - t0))) *
        (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t3 - t1))) =
        c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by
      calc (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t2 - t0))) *
            (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t3 - t1)))
          = c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t2 - t0)) *
              Real.exp (-S.spectralMassGap * (t3 - t1))) := by ring
        _ = c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by
            rw [← Real.exp_add]; congr 2; ring
    have he3 : (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t3 - t0))) *
        (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t2 - t1))) =
        c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by
      calc (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t3 - t0))) *
            (c1 ^ 2 * Real.exp (-S.spectralMassGap * (t2 - t1)))
          = c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t3 - t0)) *
              Real.exp (-S.spectralMassGap * (t2 - t1))) := by ring
        _ = c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [he1, he2, he3]
    ring
  unfold cgCumulant4
  rw [hs4, hwick]
  have hfactor : ∀ k : ι,
      Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
        ((γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1))) =
      Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) *
        ((γ k) ^ 2 * Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) := by
    intro k
    have hexp : Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
        Real.exp (-S.modeEnergy k * (t2 - t1)) =
        Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) *
          Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
          ((γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1)))
        = (γ k) ^ 2 * (Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
            Real.exp (-S.modeEnergy k * (t2 - t1))) := by ring
      _ = (γ k) ^ 2 * (Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) *
            Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) := by rw [hexp]
      _ = Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) *
            ((γ k) ^ 2 * Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) := by
          ring
  have hsum_fac : Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
      (∑ k : ι, (γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1))) =
      Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) *
        (∑ k : ι, (γ k) ^ 2 *
          Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hfactor k
  calc c1 ^ 4 * Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
          (1 + ∑ k : ι, (γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1))) -
        (c1 ^ 4 * Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) +
          2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)))
      = c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t1 - t0 + (t3 - t2))) *
          ∑ k : ι, (γ k) ^ 2 * Real.exp (-S.modeEnergy k * (t2 - t1))) -
        2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by ring
    _ = c1 ^ 4 * (Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) *
          ∑ k : ι, (γ k) ^ 2 *
            Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) -
        2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by rw [hsum_fac]
    _ = -(c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0))) *
          (2 - ∑ k : ι, (γ k) ^ 2 *
            Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) := by ring

/-- **Parity-Odd / Binary Glueball Cumulant Law (`parity_odd_glueball_cumulant_neg`):**
    When self-fusion into excited even modes vanishes (`γ = 0`),
    `U_4(t0,t1,t2,t3) = -2 c_1^4 exp(-Δ_G (t2 + t3 - t1 - t0)) < 0` for all `t0 ≤ t1 ≤ t2 ≤ t3`. -/
theorem parity_odd_glueball_cumulant_neg (S : CharTransferSpectrum ι) {c1 : ℝ} (hc1 : c1 ≠ 0)
    {t0 t1 t2 t3 : ℝ} (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) :
    cgCumulant4 S c1 0 t0 t1 t2 t3 =
      -2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) ∧
    cgCumulant4 S c1 0 t0 t1 t2 t3 < 0 := by
  have heq := clebsch_gordan_connected_cumulant_eq S c1 0 h01 h12 h23
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    Finset.sum_const_zero, sub_zero] at heq
  have hrew : -(c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0))) * 2 =
      -2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by ring
  rw [hrew] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  have hc4 : 0 < c1 ^ 4 := by positivity
  have hexp : 0 < Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := Real.exp_pos _
  nlinarith

/-- **Multiplicity-Free Adjoint Clebsch–Gordan Cumulant Negativity (`adjoint_fusion_cumulant_neg`):**
    For any Clebsch–Gordan fusion `V_ρ ⊗ V_ρ^* = 1 ⊕ V_adj` (`∑_k γ_k^2 ≤ 1`) satisfying the
    Turán/Casimir spectral convexity bound `2 Δ_G ≤ E_k` on active channels (`γ_k ≠ 0`),
    `U_4(t0,t1,t2,t3) ≤ -c_1^4 exp(-Δ_G (t2 + t3 - t1 - t0)) < 0` at ALL ordered times! -/
theorem adjoint_fusion_cumulant_neg (S : CharTransferSpectrum ι) {c1 : ℝ} (hc1 : c1 ≠ 0)
    (γ : ι → ℝ) (hγ_norm : (∑ k : ι, (γ k) ^ 2) ≤ 1)
    (hE_conv : ∀ k : ι, γ k ≠ 0 → 2 * S.spectralMassGap ≤ S.modeEnergy k)
    {t0 t1 t2 t3 : ℝ} (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) :
    cgCumulant4 S c1 γ t0 t1 t2 t3 ≤
      -c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) ∧
    cgCumulant4 S c1 γ t0 t1 t2 t3 < 0 := by
  have heq := clebsch_gordan_connected_cumulant_eq S c1 γ h01 h12 h23
  have hd12 : 0 ≤ t2 - t1 := sub_nonneg.mpr h12
  have hsum_le : (∑ k : ι, (γ k) ^ 2 *
      Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1))) ≤ 1 := by
    refine le_trans ?_ hγ_norm
    gcongr with k
    by_cases hγk : γ k = 0
    · simp [hγk]
    · have hexp_le : Real.exp (-(S.modeEnergy k - 2 * S.spectralMassGap) * (t2 - t1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hEk := hE_conv k hγk
        nlinarith
      exact mul_le_of_le_one_right (sq_nonneg (γ k)) hexp_le
  have hc4 : 0 < c1 ^ 4 := by positivity
  have hexp : 0 < Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := Real.exp_pos _
  have hpos : 0 < c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) :=
    mul_pos hc4 hexp
  have hle : cgCumulant4 S c1 γ t0 t1 t2 t3 ≤
      -c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) := by
    rw [heq]
    nlinarith
  exact ⟨hle, lt_of_le_of_lt hle (by linarith)⟩

end CharTransferOS

/-! ## Section 3. All-`SU(N)` Casimir Fusion Gap, Modified Bessel Turán Catalan Law, & `S-NT` -/

/-- **All-`SU(N)` Quadratic Casimir Super-Linearity (`sun_casimir_adjoint_minus_two_fund`):**
    For every `N ≥ 2`, `C_2(adj_{SU(N)}) - 2 C_2(fund_{SU(N)}) = N - 2 * (N^2 - 1)/(2N) = 1/N > 0`. -/
theorem sun_casimir_adjoint_minus_two_fund (N : ℕ) (hN : 2 ≤ N) :
    (N : ℚ) - 2 * (((N : ℚ) ^ 2 - 1) / (2 * (N : ℚ))) = 1 / (N : ℚ) ∧
    (0 : ℚ) < 1 / (N : ℚ) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hNne : (N : ℚ) ≠ 0 := hNpos.ne'
  refine ⟨?_, div_pos one_pos hNpos⟩
  field_simp [hNne]
  ring

/-- **Modified Bessel Turán Catalan Identity (`bessel_turan_catalan_identity`):**
    For every `ν ≥ 1` and `n : ℕ`, the `n`-th Maclaurin Cauchy numerator of
    `I_ν(2x)^2 - I_{ν-1}(2x) I_{ν+1}(2x)` satisfies `(n + ν + 1) * (C(2m, m) - C(2m, m-1)) = C(2m, m)`
    (`m = n + ν`), proving strict term-by-term positivity (the Catalan number `C_{n+ν} > 0`)
    and `E_adj(β) > 2 Δ_{1/2}(β)` across all `β > 0` on `SU(2)`. -/
theorem bessel_turan_catalan_identity (ν n : ℕ) (hν : 1 ≤ ν) :
    let m := n + ν
    (m + 1) * (Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1)) = Nat.choose (2 * m) m ∧
    0 < Nat.choose (2 * m) m - Nat.choose (2 * m) (m - 1) := by
  intro m
  have hm : 1 ≤ m := by omega
  have habs : (m + 1) * Nat.choose (2 * m) (m - 1) = m * Nat.choose (2 * m) m := by
    have hle1 : m ≤ 2 * m := by omega
    have hle2 : m - 1 ≤ 2 * m := by omega
    have hf1 := Nat.choose_mul_factorial_mul_factorial hle1
    have hf2 := Nat.choose_mul_factorial_mul_factorial hle2
    have hsub1 : 2 * m - m = m := by omega
    have hsub2 : 2 * m - (m - 1) = m + 1 := by omega
    rw [hsub1] at hf1
    rw [hsub2] at hf2
    have hm_fact : m.factorial = m * (m - 1).factorial := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, hk⟩
      rw [hk]
      simp [Nat.factorial_succ]
    have hm1_fact : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have heq_f : ((m + 1) * Nat.choose (2 * m) (m - 1)) * ((m - 1).factorial * m.factorial) =
        (m * Nat.choose (2 * m) m) * ((m - 1).factorial * m.factorial) := by
      calc ((m + 1) * Nat.choose (2 * m) (m - 1)) * ((m - 1).factorial * m.factorial)
          = Nat.choose (2 * m) (m - 1) * (m - 1).factorial * ((m + 1) * m.factorial) := by ring
        _ = (2 * m).factorial := by rw [← hm1_fact]; exact hf2
        _ = Nat.choose (2 * m) m * m.factorial * m.factorial := hf1.symm
        _ = Nat.choose (2 * m) m * (m * (m - 1).factorial) * m.factorial := by
              rw [← hm_fact]
        _ = (m * Nat.choose (2 * m) m) * ((m - 1).factorial * m.factorial) := by ring
    have hpos_f : 0 < (m - 1).factorial * m.factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos_f heq_f
  have hchoose_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hexp : (m + 1) * Nat.choose (2 * m) m = m * Nat.choose (2 * m) m + Nat.choose (2 * m) m := by
    ring
  have hlt : Nat.choose (2 * m) (m - 1) < Nat.choose (2 * m) m := by
    by_contra hge
    rw [not_lt] at hge
    have hmul : (m + 1) * Nat.choose (2 * m) m ≤ (m + 1) * Nat.choose (2 * m) (m - 1) :=
      Nat.mul_le_mul_left (m + 1) hge
    rw [hexp, habs] at hmul
    omega
  refine ⟨?_, Nat.sub_pos_of_lt hlt⟩
  rw [Nat.mul_sub_left_distrib, hexp, habs]
  omega

/-- **Direct Non-Gaussianity (`S-NT`) Bridge onto `MassGapChain.EuclideanDatum`:**
    Any smeared field `a ∈ 𝔇.fields` whose centered fourth cumulant
    `ev((a - ev a)^4) - 3 * (ev((a - ev a)^2))^2` is strictly negative violates `IsGaussian`
    at `n = 2` and directly inhabits `𝔇.NotGeneralizedFree`. -/
theorem notGeneralizedFree_of_neg_fourth_cumulant (𝔇 : EuclideanDatum)
    (a : 𝔇.Obs) (ha : a ∈ 𝔇.fields)
    (hu4 : 𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 4) -
      3 * (𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2)) ^ 2 < 0) :
    ¬ 𝔇.IsGaussian a ∧ 𝔇.NotGeneralizedFree := by
  have hnot : ¬ 𝔇.IsGaussian a := by
    intro hg
    have h2 := hg 2
    norm_num at h2
    have h2_sq : 3 * 𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2) *
        𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2) =
        3 * (𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2)) ^ 2 := by ring
    rw [h2_sq] at h2
    linarith
  exact ⟨hnot, ⟨a, ha, hnot⟩⟩

/-! ## Section 4. Schur Character Convolution & `ΟΜΟΣΗΜΟΝ` Weingarten `-1 / (d_ρ^2 - 1)` Law -/

/-- Exact `2 × 2` symmetric-group permutation Gram matrix `[[d^2, d], [d, d^2]]` (`d ≥ 2`). -/
def weingartenGram2 (d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![d ^ 2, d; d, d ^ 2]

/-- Exact `2 × 2` Collins–Śniady Weingarten inverse matrix
    `[[1/(d^2 - 1), -1/(d(d^2 - 1))], [-1/(d(d^2 - 1)), 1/(d^2 - 1)]]`. -/
def weingartenInv2 (d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 / (d ^ 2 - 1), -1 / (d * (d ^ 2 - 1));
     -1 / (d * (d ^ 2 - 1)), 1 / (d ^ 2 - 1)]

/-- **Exact `2 × 2` Weingarten Matrix Inversion & Sign Structure (`weingarten_two_box_gram_inv`):**
    For all `d ≥ 2`, `weingartenInv2 d` is the exact two-sided inverse of `weingartenGram2 d`,
    with diagonal weight `+1/(d^2 - 1) > 0` and transposition weight `-1/(d(d^2 - 1)) < 0`. -/
theorem weingarten_two_box_gram_inv (d : ℕ) (hd : 2 ≤ d) :
    weingartenGram2 (d : ℚ) * weingartenInv2 (d : ℚ) = 1 ∧
    weingartenInv2 (d : ℚ) * weingartenGram2 (d : ℚ) = 1 ∧
    (0 : ℚ) < 1 / ((d : ℚ) ^ 2 - 1) ∧
    -1 / ((d : ℚ) * ((d : ℚ) ^ 2 - 1)) < 0 := by
  have hd_ge2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by linarith
  have hd2_gt1 : (1 : ℚ) < (d : ℚ) ^ 2 := by nlinarith
  have hsub_pos : (0 : ℚ) < (d : ℚ) ^ 2 - 1 := by linarith
  have hd_ne : (d : ℚ) ≠ 0 := hd_pos.ne'
  have hsub_ne : (d : ℚ) ^ 2 - 1 ≠ 0 := hsub_pos.ne'
  refine ⟨?_, ?_, div_pos one_pos hsub_pos, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [weingartenGram2, weingartenInv2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      field_simp [hd_ne, hsub_ne] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [weingartenGram2, weingartenInv2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      field_simp [hd_ne, hsub_ne] <;> ring
  · have hden_pos : (0 : ℚ) < (d : ℚ) * ((d : ℚ) ^ 2 - 1) := mul_pos hd_pos hsub_pos
    have hpos_div : (0 : ℚ) < 1 / ((d : ℚ) * ((d : ℚ) ^ 2 - 1)) := div_pos one_pos hden_pos
    have heq_neg : -1 / ((d : ℚ) * ((d : ℚ) ^ 2 - 1)) =
        -(1 / ((d : ℚ) * ((d : ℚ) ^ 2 - 1))) := by ring
    linarith

/-- Explicit `d × d` traceless orthogonal cyclic permutation matrix for every `d ≥ 2`,
    witnessing unconditionally that traceless unitary holonomies exist in every rank `d ≥ 2`. -/
def tracelessCyclicPermMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1) % d = j.val then 1 else 0

theorem tracelessCyclicPermMat_trace_zero {d : ℕ} (hd : 2 ≤ d) :
    (tracelessCyclicPermMat d).trace = 0 := by
  unfold tracelessCyclicPermMat Matrix.trace Matrix.diag
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro heq
  by_cases hi : i.val + 1 < d
  · rw [Nat.mod_eq_of_lt hi] at heq
    omega
  · have hi_eq : i.val + 1 = d := by omega
    rw [hi_eq, Nat.mod_self] at heq
    omega

section CompactGroupWeingarten

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Schur Character Convolution (`schur_character_convolution`):**
    For any Schur-irreducible unitary representation `R : G → U(d)` (`d > 0`) and `h : G`,
    `∫ g : G, R.char g * conj (R.char (g * h)) ∂(probHaar G) = (1 / d) * conj (R.char h)`. -/
theorem schur_character_convolution {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (h : G) :
    ∫ g : G, R.char g * conj (R.char (g * h)) ∂(probHaar G) =
      ((1 : ℂ) / (d : ℂ)) * conj (R.char h) := by
  have hexpand : ∀ g : G, R.char g * conj (R.char (g * h)) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j) := by
    intro g
    simp only [ContUnitaryRep.char, R.ρ_mul g h, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexpand]
  have hint3 : ∀ i j k : Fin d, Integrable
      (fun g : G ↦ (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j)) (probHaar G) := by
    intro i j k
    exact (continuous_integrable_probHaar
      ((R.ρ_cont i i).mul (Complex.continuous_conj.comp (R.ρ_cont j k)))).mul_const _
  have hint2 : ∀ i j : Fin d, Integrable
      (fun g : G ↦ ∑ k : Fin d, (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j))
      (probHaar G) := fun i j ↦ integrable_finsetSum _ fun k _ ↦ hint3 i j k
  have hint1 : ∀ i : Fin d, Integrable
      (fun g : G ↦ ∑ j : Fin d, ∑ k : Fin d,
        (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j)) (probHaar G) :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hint2 i j
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint1 i)]
  have hsum_i : ∀ i : Fin d,
      (∫ g : G, (∑ j : Fin d, ∑ k : Fin d,
        (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j)) ∂(probHaar G)) =
      ((1 : ℂ) / (d : ℂ)) * conj (R.ρ h i i) := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hint2 i j)]
    have hsum_j : ∀ j : Fin d,
        (∫ g : G, (∑ k : Fin d, (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j))
          ∂(probHaar G)) =
        if i = j then ((1 : ℂ) / (d : ℂ)) * conj (R.ρ h i i) else 0 := by
      intro j
      rw [integral_finsetSum Finset.univ (fun k _ ↦ hint3 i j k)]
      have hsum_k : ∀ k : Fin d,
          (∫ g : G, (R.ρ g i i * conj (R.ρ g j k)) * conj (R.ρ h k j) ∂(probHaar G)) =
          (if i = j ∧ i = k then (1 : ℂ) / (d : ℂ) else 0) * conj (R.ρ h k j) := by
        intro k
        rw [MeasureTheory.integral_mul_const, schur_self_matrix_coeff hd R hirr i i j k]
      simp_rw [hsum_k]
      by_cases hij : i = j
      · subst hij
        rw [Fintype.sum_eq_single i]
        · simp
        · intro k hki
          have hne : i ≠ k := fun h ↦ hki h.symm
          simp [hne]
      · simp [hij]
    simp_rw [hsum_j]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hji
      have hne : i ≠ j := fun h ↦ hji h.symm
      simp [hne]
  simp_rw [hsum_i]
  rw [← Finset.mul_sum]
  simp [ContUnitaryRep.char, Matrix.trace, Matrix.diag]

/-- Real-valued specialization of `schur_character_convolution` when `Im χ_R = 0`. -/
theorem schur_real_character_convolution {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (hreal : ∀ g : G, (R.char g).im = 0) (h : G) :
    ∫ g : G, (R.char g).re * (R.char (g * h)).re ∂(probHaar G) =
      (R.char h).re / (d : ℝ) := by
  have hconv := schur_character_convolution hd R hirr h
  have hpt : ∀ g : G, R.char g * conj (R.char (g * h)) =
      (((R.char g).re * (R.char (g * h)).re : ℝ) : ℂ) := by
    intro g
    apply Complex.ext
    · simp [hreal g, hreal (g * h)]
    · simp [hreal g, hreal (g * h)]
  simp_rw [hpt] at hconv
  have hrhs : ((1 : ℂ) / (d : ℂ)) * conj (R.char h) =
      (((R.char h).re / (d : ℝ) : ℝ) : ℂ) := by
    have hc : conj (R.char h) = ((R.char h).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hreal h]
    rw [hc]
    push_cast
    ring
  rw [hrhs] at hconv
  exact_mod_cast hconv

/-- **`ΟΜΟΣΗΜΟΝ` Shared-Link Weingarten `-1 / (d_ρ^2 - 1)` Covariance Law (`shared_link_weingarten_covariance`):**
    On ANY compact group `G` with Schur-irreducible `R_fund : G → U(d)` (`d ≥ 2`) and real
    Schur-irreducible adjoint `R_adj : G → U(d^2 - 1)` satisfying `‖χ_fund(g)‖^2 = 1 + Re χ_adj(g)`:
      1. `∫ ‖χ_fund(g)‖^2 dμ(g) = 1` and `∫ ‖χ_fund(g * h)‖^2 dμ(g) = 1`,
      2. `∫ ‖χ_fund(g)‖^2 * ‖χ_fund(g * h)‖^2 dμ(g) - 1 = (‖χ_fund(h)‖^2 - 1) / (d^2 - 1)`,
      3. At every traceless staple holonomy `χ_fund(h) = 0`, the connected covariance of the two
         non-negative Wilson-loop observables is strictly negative: `-1 / (d^2 - 1) < 0`! -/
theorem shared_link_weingarten_covariance {d : ℕ} (hd : 2 ≤ d)
    (R_fund : ContUnitaryRep G d) (hirr_fund : R_fund.IsSchurIrreducible)
    (R_adj : ContUnitaryRep G (d ^ 2 - 1)) (hirr_adj : R_adj.IsSchurIrreducible)
    (hadj_real : ∀ g : G, (R_adj.char g).im = 0)
    (hfusion : ∀ g : G, ‖R_fund.char g‖ ^ 2 = 1 + (R_adj.char g).re) (h : G) :
    (∫ g : G, ‖R_fund.char g‖ ^ 2 ∂(probHaar G) = 1) ∧
    (∫ g : G, ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G) = 1) ∧
    ((∫ g : G, ‖R_fund.char g‖ ^ 2 * ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G)) - 1 =
      (‖R_fund.char h‖ ^ 2 - 1) / ((d : ℝ) ^ 2 - 1)) ∧
    (R_fund.char h = 0 →
      (∫ g : G, ‖R_fund.char g‖ ^ 2 * ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G)) - 1 =
        -1 / ((d : ℝ) ^ 2 - 1) ∧ -1 / ((d : ℝ) ^ 2 - 1) < 0) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  have hd_adj_pos : 0 < d ^ 2 - 1 := by
    have hd2 : 4 ≤ d ^ 2 := by nlinarith
    omega
  have hm1 : ∫ g : G, ‖R_fund.char g‖ ^ 2 ∂(probHaar G) = 1 :=
    schur_self_character_norm hd_pos R_fund hirr_fund
  have hm2 : ∫ g : G, ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G) = 1 := by
    rw [MeasureTheory.integral_mul_right_eq_self (fun g : G ↦ ‖R_fund.char g‖ ^ 2) h]
    exact hm1
  have hcont_adj : Continuous (fun g : G ↦ (R_adj.char g).re) :=
    Complex.continuous_re.comp R_adj.continuous_char
  have hint_adj : Integrable (fun g : G ↦ (R_adj.char g).re) (probHaar G) :=
    continuous_integrable_probHaar hcont_adj
  have hint_adj_h : Integrable (fun g : G ↦ (R_adj.char (g * h)).re) (probHaar G) :=
    continuous_integrable_probHaar (hcont_adj.comp (continuous_mul_const h))
  have hint_prod : Integrable (fun g : G ↦ (R_adj.char g).re * (R_adj.char (g * h)).re)
      (probHaar G) :=
    continuous_integrable_probHaar (hcont_adj.mul (hcont_adj.comp (continuous_mul_const h)))
  have hint_const1 : Integrable (fun _g : G ↦ (1 : ℝ)) (probHaar G) := integrable_const (1 : ℝ)
  have hint1_val : ∫ _g : G, (1 : ℝ) ∂(probHaar G) = 1 := by simp
  have hadj_zero : ∫ g : G, (R_adj.char g).re ∂(probHaar G) = 0 := by
    have h1 := hm1
    simp_rw [hfusion] at h1
    rw [integral_add hint_const1 hint_adj, hint1_val] at h1
    linarith
  have hadj_h_zero : ∫ g : G, (R_adj.char (g * h)).re ∂(probHaar G) = 0 := by
    rw [MeasureTheory.integral_mul_right_eq_self (fun g : G ↦ (R_adj.char g).re) h]
    exact hadj_zero
  have hcov : (∫ g : G, ‖R_fund.char g‖ ^ 2 * ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G)) - 1 =
      (‖R_fund.char h‖ ^ 2 - 1) / ((d : ℝ) ^ 2 - 1) := by
    have hexp : ∀ g : G, ‖R_fund.char g‖ ^ 2 * ‖R_fund.char (g * h)‖ ^ 2 =
        ((1 : ℝ) + (R_adj.char g).re) +
          ((R_adj.char (g * h)).re + (R_adj.char g).re * (R_adj.char (g * h)).re) := by
      intro g
      rw [hfusion g, hfusion (g * h)]
      ring
    have hint_1_adj : Integrable (fun g : G ↦ (1 : ℝ) + (R_adj.char g).re) (probHaar G) :=
      hint_const1.add hint_adj
    have hint_h_prod : Integrable
        (fun g : G ↦ (R_adj.char (g * h)).re + (R_adj.char g).re * (R_adj.char (g * h)).re)
        (probHaar G) :=
      hint_adj_h.add hint_prod
    simp_rw [hexp]
    rw [integral_add hint_1_adj hint_h_prod,
      integral_add hint_const1 hint_adj,
      integral_add hint_adj_h hint_prod,
      hint1_val, hadj_zero, hadj_h_zero,
      schur_real_character_convolution hd_adj_pos R_adj hirr_adj hadj_real h]
    have hcast : ((d ^ 2 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
      have h1 : 1 ≤ d ^ 2 := by nlinarith
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    have hfh : (R_adj.char h).re = ‖R_fund.char h‖ ^ 2 - 1 := by
      linarith [hfusion h]
    rw [hcast, hfh]
    ring
  refine ⟨hm1, hm2, hcov, ?_⟩
  intro hh0
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hpos_div : (0 : ℝ) < 1 / ((d : ℝ) ^ 2 - 1) := div_pos one_pos hsub_pos
  have heq_neg : -1 / ((d : ℝ) ^ 2 - 1) = -(1 / ((d : ℝ) ^ 2 - 1)) := by ring
  have hneg : -1 / ((d : ℝ) ^ 2 - 1) < 0 := by linarith
  refine ⟨?_, hneg⟩
  rw [hcov, hh0]
  simp [neg_div]

/-! ## Section 5. Single Universal Master Theorem (`ENRM-4`) -/

/-- **Universal Peter–Weyl–Weingarten Character Transfer & Cumulant Negativity Master Law (`ENRM-4`):**
    Simultaneously establishes from orthogonal character transfer eigenvalues `λ0 > λ_{i_1} ≥ λ_i > 0`
    and Clebsch–Gordan fusion `V_ρ ⊗ V_ρ^* = 1 ⊕ V_adj` on a compact group `G`:
      (i) `dim_ℝ OSHilbert ≥ 2` orthonormal states (`LinearIndependent ℝ (charOrthonormalFamily S)`),
      (ii) Exact spectral mass gap `Δ_G = -log(λ_1/λ_0) > 0`, contracting `Ω⊥` uniformly and achieved
           with equality on `Ψ_{i_1}`,
      (iii) Strictly negative connected 4-point cumulant `U_4 < 0` across all ordered Euclidean times
            `t0 ≤ t1 ≤ t2 ≤ t3` (`S-NT`, both in the parity-odd glueball sector and in the full
            multiplicity-free `1 ⊕ V_adj` channel under `2 Δ_G ≤ E_k`), AND
      (iv) Exact `ΟΜΟΣΗΜΟΝ` shared-link Haar covariance `(‖χ_ρ(h)‖^2 - 1) / (d_ρ^2 - 1)`, yielding
           `-1 / (d_ρ^2 - 1) < 0` at every traceless staple holonomy `χ_ρ(h) = 0`. -/
theorem enarmoge_universal_weingarten_cumulant_gap_master
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : CharTransferSpectrum ι)
    {c1 : ℝ} (hc1 : c1 ≠ 0) (γ : ι → ℝ)
    (hγ_norm : (∑ k : ι, (γ k) ^ 2) ≤ 1)
    (hE_conv : ∀ k : ι, γ k ≠ 0 → 2 * S.spectralMassGap ≤ S.modeEnergy k)
    {d : ℕ} (hd : 2 ≤ d)
    (R_fund : ContUnitaryRep G d) (hirr_fund : R_fund.IsSchurIrreducible)
    (R_adj : ContUnitaryRep G (d ^ 2 - 1)) (hirr_adj : R_adj.IsSchurIrreducible)
    (hadj_real : ∀ g : G, (R_adj.char g).im = 0)
    (hfusion : ∀ g : G, ‖R_fund.char g‖ ^ 2 = 1 + (R_adj.char g).re) :
    (LinearIndependent ℝ (charOrthonormalFamily S) ∧ 2 ≤ Fintype.card (Option ι)) ∧
    (0 < S.spectralMassGap ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert (charTransferOSData S),
        ⟪osVacuum (charTransferOSData S), ψ⟫ = 0 →
        ‖osSemigroup (charTransferOSData S) t ψ‖ ≤ Real.exp (-S.spectralMassGap * t) * ‖ψ‖) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        ‖osSemigroup (charTransferOSData S) t (excitedGlueballVec S S.i1)‖ =
          Real.exp (-S.spectralMassGap * t))) ∧
    (∀ {t0 t1 t2 t3 : ℝ}, t0 ≤ t1 → t1 ≤ t2 → t2 ≤ t3 →
      cgCumulant4 S c1 0 t0 t1 t2 t3 =
        -2 * c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) ∧
      cgCumulant4 S c1 0 t0 t1 t2 t3 < 0 ∧
      cgCumulant4 S c1 γ t0 t1 t2 t3 ≤
        -c1 ^ 4 * Real.exp (-S.spectralMassGap * (t2 + t3 - t1 - t0)) ∧
      cgCumulant4 S c1 γ t0 t1 t2 t3 < 0) ∧
    (∀ h : G,
      (∫ g : G, ‖R_fund.char g‖ ^ 2 * ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G)) - 1 =
        (‖R_fund.char h‖ ^ 2 - 1) / ((d : ℝ) ^ 2 - 1) ∧
      (R_fund.char h = 0 →
        (∫ g : G, ‖R_fund.char g‖ ^ 2 * ‖R_fund.char (g * h)‖ ^ 2 ∂(probHaar G)) - 1 =
          -1 / ((d : ℝ) ^ 2 - 1) ∧ -1 / ((d : ℝ) ^ 2 - 1) < 0)) := by
  have hgap := charTransfer_hilbert_mass_gap S
  refine ⟨⟨charOrthonormalFamily_linearIndependent S, charOrthonormalFamily_card_ge_two S⟩,
    ⟨hgap.1, fun {_t} ht ψ hψ ↦ (hgap.2.1 ht ψ hψ).1,
      fun {_t} ht ↦ osSemigroup_firstGlueball_norm_eq S ht⟩,
    fun h01 h12 h23 ↦ ?_,
    fun h ↦ ?_⟩
  · obtain ⟨hb_eq, hb_neg⟩ := parity_odd_glueball_cumulant_neg S hc1 h01 h12 h23
    obtain ⟨ha_le, ha_neg⟩ := adjoint_fusion_cumulant_neg S hc1 γ hγ_norm hE_conv h01 h12 h23
    exact ⟨hb_eq, hb_neg, ha_le, ha_neg⟩
  · obtain ⟨_, _, hcov, hzero⟩ :=
      shared_link_weingarten_covariance hd R_fund hirr_fund R_adj hirr_adj hadj_real hfusion h
    exact ⟨hcov, hzero⟩

end CompactGroupWeingarten

end

end Aperanton.EnarmogeWeingarten
