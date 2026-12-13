/-
  Aperanton/OffDiagCoinControl4D.lean -- THE KNOWN ANSWERS OF THE DATUM OF SECTION 29, AND A CONTROL
  FOR THE EUCLIDEAN ROWS: A FAMILY WITH NO TIME EVOLUTION HOLDS THEM ALL.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 34
  (staked before this module, commit 17b51d0512); predictions C1 to C4.

  C1.  `integral_timeOrderedOSPair`: the reflected product of two chains integrates to the product of
       the integrals of their functions.
  C2.  Weight families `S_n F = W_n ∫ F` with `W_{m+n} = u_m u_n + v_m v_n`: `weight_osHyp` (the four
       properties of section 29), `weight_form` (the form is `L_u ⊗ L_u + L_v ⊗ L_v`),
       `weight_semigroup_eq_self` (the transfer semigroup is the identity on the whole Hilbert space).
  C3.  The field 1 (`trivS` of `ClaySpecTrivialCore4D`): `triv_osHyp`, `triv_no_excited_offDiag`.
       The negative answer: its Hilbert space is the line of the vacuum.
  C4.  One fair sign (`modelS` of `ClaySpecEuclideanModel4D`): `coin_osHyp`, `coin_limitLaws`,
       `coin_euclideanFields` (A1 of 32.2 on it: the lane's theorem by a second road),
       `coin_excited`, `coin_semigroup_eq_self`, `coin_not_purePhase`, `coin_no_gap`,
       `ursellCumulant4_modelS`, `coin_ursell4_ne_zero`, and `coin_control`, which holds them
       together.

  WHAT THIS SAYS.  Every conclusion that sections 29 to 32 return for a limit of the lattice, and the
  field `hUrsell4_ne_zero`, hold for a family with no time evolution.  None of them is evidence of a
  particle or of an interaction.

  WHAT THIS IS NOT.  `modelS` is not shown to be a limit of the lattice.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagCompactnessBall4D
import Aperanton.ClaySpecTrivialCore4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D

noncomputable section

/-! ## The integrals of a reflected and of a translated function -/

/-- The integral of the time reflection of a test function is its integral. -/
lemma integral_reflFn (f : SchwartzMap Spacetime4 ℂ) :
    ∫ v : Spacetime4, reflFn f v = ∫ v : Spacetime4, f v :=
  integral_timeRefl (fun v ↦ f v)

/-- The integral of a time translate of a test function is its integral. -/
lemma integral_shiftFn (t : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    ∫ v : Spacetime4, shiftFn t f v = ∫ v : Spacetime4, f v :=
  integral_sub_right_eq_self (μ := (volume : Measure Spacetime4)) (fun v : Spacetime4 ↦ f v)
    (timeVec t)

/-- The integral of a real function is real. -/
lemma integral_im_eq_zero {f : SchwartzMap Spacetime4 ℂ} (hf : ∀ v : Spacetime4, (f v).im = 0) :
    (∫ v : Spacetime4, f v).im = 0 := by
  have h := Complex.imCLM.integral_comp_comm (f.integrable (μ := volume))
  have h2 : (∫ v : Spacetime4, f v).im = ∫ v : Spacetime4, (f v).im := h.symm
  rw [h2]
  simp only [hf, integral_zero]

/-! ## The integral of a chain -/

/-- The product of the integrals of the functions of a chain. -/
def chainInt {r : ℕ} (f : Fin r → SchwartzMap Spacetime4 ℂ) : ℂ :=
  ∏ i : Fin r, ∫ v : Spacetime4, f i v

lemma chainInt_im_eq_zero {r : ℕ} {f : Fin r → SchwartzMap Spacetime4 ℂ}
    (hf : ∀ (k : Fin r) (v : Spacetime4), (f k v).im = 0) : (chainInt f).im = 0 := by
  unfold chainInt
  refine Finset.prod_induction (fun i : Fin r ↦ ∫ v : Spacetime4, f i v) (fun z : ℂ ↦ z.im = 0)
    (fun a b ha hb ↦ ?_) Complex.one_im (fun i _ ↦ integral_im_eq_zero (hf i))
  rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]

/-- **C1: THE REFLECTED PRODUCT OF TWO CHAINS INTEGRATES TO THE PRODUCT OF THE INTEGRALS.** -/
theorem integral_timeOrderedOSPair (C₁ C₂ : SlabOrderedChain4D) :
    ∫ x : SpacetimeN (C₁.r + C₂.r), (timeOrderedOSPairOffDiag C₁ C₂).1 x =
      chainInt C₁.f * chainInt C₂.f := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin (C₁.r + C₂.r))
    (E := fun _ ↦ Spacetime4) (𝕜 := ℂ)
    (fun k : Fin (C₁.r + C₂.r) ↦ (osPairFactors C₁ C₂ k : Spacetime4 → ℂ))
  have h1 : ∫ x : SpacetimeN (C₁.r + C₂.r), (timeOrderedOSPairOffDiag C₁ C₂).1 x =
      ∫ x : SpacetimeN (C₁.r + C₂.r), ∏ k : Fin (C₁.r + C₂.r), osPairFactors C₁ C₂ k (x k) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      timeOrderedOSPairOffDiag_apply C₁ C₂ x)
  refine h1.trans (h.trans ?_)
  rw [Fin.prod_univ_add]
  unfold chainInt
  congr 1
  · refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      (Equiv.prod_comp Fin.revPerm (fun i : Fin C₁.r ↦ ∫ v : Spacetime4, C₁.f i v))
    rw [osPairFactors_left]
    exact integral_reflFn _
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [osPairFactors_right]

/-! ## The generators: their real integral -/

/-- The integral of a generator, as a real number. -/
def chainRe (P : PChain) : ℝ := (chainInt P.f).re

lemma chainInt_eq_ofReal (P : PChain) : chainInt P.f = ((chainRe P : ℝ) : ℂ) := by
  have him : (chainInt P.f).im = 0 := chainInt_im_eq_zero (fun k v ↦ P.toChain.hReal k v)
  exact Complex.ext (by simp [chainRe]) (by simp [him])

lemma chainRe_vac : chainRe vac = 1 := by
  show (∏ i : Fin 0, ∫ v : Spacetime4, vac.f i v).re = 1
  rw [Fin.prod_univ_zero]
  exact Complex.one_re

lemma shiftT_r {t : ℝ} (ht : 0 ≤ t) (P : PChain) : (shiftT t P).r = P.r := by
  rw [shiftT_of_nonneg ht P]

lemma chainRe_shiftT {t : ℝ} (ht : 0 ≤ t) (P : PChain) : chainRe (shiftT t P) = chainRe P := by
  rw [shiftT_of_nonneg ht P]
  show (∏ i : Fin P.r, ∫ v : Spacetime4, shiftFn t (P.f i) v).re =
    (∏ i : Fin P.r, ∫ v : Spacetime4, P.f i v).re
  rw [Finset.prod_congr rfl fun i _ ↦ integral_shiftFn t (P.f i)]

/-! ## Linear functionals on the combinations of the generators -/

lemma linComb_mul (g h : PChain → ℝ) (x y : PChain →₀ ℝ) :
    Finsupp.linearCombination ℝ g x * Finsupp.linearCombination ℝ h y =
      ∑ P ∈ x.support, ∑ Q ∈ y.support, x P * y Q * (g P * h Q) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]
  ring

lemma linComb_single_vac (g : PChain → ℝ) :
    Finsupp.linearCombination ℝ g (Finsupp.single vac 1) = g vac := by
  rw [Finsupp.linearCombination_single, one_smul]

lemma linComb_shiftLin (g : PChain → ℝ) {t : ℝ} (hg : ∀ P : PChain, g (shiftT t P) = g P)
    (x : PChain →₀ ℝ) :
    Finsupp.linearCombination ℝ g (shiftLin t x) = Finsupp.linearCombination ℝ g x := by
  have hc : g ∘ shiftT t = g := funext hg
  rw [shiftLin_apply, Finsupp.linearCombination_mapDomain, hc]

/-- The functional of a weight `u`: the generator `P` goes to `u_{r_P} I_P`. -/
def gU (u : ℕ → ℝ) (P : PChain) : ℝ := u P.r * chainRe P

lemma gU_shiftT (u : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    gU u (shiftT t P) = gU u P := by
  unfold gU
  rw [shiftT_r ht P, chainRe_shiftT ht P]

/-! ## C2. Weight families -/

section Weight

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {W u v : ℕ → ℝ}

/-- The value of a weight family on the reflected product of two generators. -/
theorem weight_pairVal
    (hSW : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n F = ((W n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x) (P Q : PChain) :
    pairVal S P Q = ((W (P.r + Q.r) * (chainRe P * chainRe Q) : ℝ) : ℂ) := by
  unfold pairVal
  rw [hSW]
  have hI : ∫ x : SpacetimeN (P.r + Q.r), (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x =
      chainInt P.f * chainInt Q.f := integral_timeOrderedOSPair P.toChain Q.toChain
  rw [hI, chainInt_eq_ofReal P, chainInt_eq_ofReal Q]
  push_cast
  ring

/-- The kernel of a weight family. -/
theorem weight_kern
    (hSW : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n F = ((W n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x) (P Q : PChain) :
    kern S P Q = W (P.r + Q.r) * (chainRe P * chainRe Q) := by
  unfold kern
  rw [weight_pairVal hSW P Q, weight_pairVal hSW Q P, Complex.ofReal_re, Complex.ofReal_re,
    Nat.add_comm Q.r P.r]
  ring

/-- **THE FORM OF A WEIGHT FAMILY IS `L_u ⊗ L_u + L_v ⊗ L_v`.** -/
theorem weight_form
    (hSW : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n F = ((W n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x)
    (hW : ∀ m n : ℕ, W (m + n) = u m * u n + v m * v n) (x y : PChain →₀ ℝ) :
    form S x y =
      Finsupp.linearCombination ℝ (gU u) x * Finsupp.linearCombination ℝ (gU u) y +
        Finsupp.linearCombination ℝ (gU v) x * Finsupp.linearCombination ℝ (gU v) y := by
  rw [form_apply, linComb_mul, linComb_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [weight_kern hSW P Q, hW]
  unfold gU
  ring

/-- **C2: A WEIGHT FAMILY HAS THE FOUR PROPERTIES OF SECTION 29.** -/
theorem weight_osHyp
    (hSW : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n F = ((W n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x)
    (hW : ∀ m n : ℕ, W (m + n) = u m * u n + v m * v n) (hWb : ∀ n : ℕ, |W n| ≤ 1)
    (hzero : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0)
    (hshift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagShiftN n a F) = S n F) :
    OffDiagOSHyp S := by
  refine ⟨hzero, hshift, ?_, ?_⟩
  · intro n δ hδ
    refine ⟨1, zero_le_one, fun F _ ↦ ?_⟩
    rw [hSW, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |W n| * ‖∫ x : SpacetimeN n, F.1 x‖
        ≤ 1 * ‖∫ x : SpacetimeN n, F.1 x‖ :=
          mul_le_mul_of_nonneg_right (hWb n) (norm_nonneg _)
      _ = ‖∫ x : SpacetimeN n, F.1 x‖ := one_mul _
      _ ≤ ∫ x : SpacetimeN n, ‖F.1 x‖ := norm_integral_le_integral_norm _
  · intro M C α
    have hcr : ∀ p : Fin M, ∃ c : ℝ, chainInt (C p).f = ((c : ℝ) : ℂ) := fun p ↦ by
      have him : (chainInt (C p).f).im = 0 := chainInt_im_eq_zero (fun k w ↦ (C p).hReal k w)
      exact ⟨(chainInt (C p).f).re, Complex.ext (by simp) (by simp [him])⟩
    choose cr hcr using hcr
    have hval : ∀ p q : Fin M,
        S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q)) =
          (((u (C p).r * cr p) * (u (C q).r * cr q) +
            (v (C p).r * cr p) * (v (C q).r * cr q) : ℝ) : ℂ) := fun p q ↦ by
      rw [hSW, integral_timeOrderedOSPair, hW, hcr p, hcr q]
      push_cast
      ring
    have hterm : ∀ p q : Fin M,
        (star (α p) * α q *
          S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re =
          ((α p).re * (u (C p).r * cr p)) * ((α q).re * (u (C q).r * cr q)) +
          ((α p).im * (u (C p).r * cr p)) * ((α q).im * (u (C q).r * cr q)) +
          ((α p).re * (v (C p).r * cr p)) * ((α q).re * (v (C q).r * cr q)) +
          ((α p).im * (v (C p).r * cr p)) * ((α q).im * (v (C q).r * cr q)) := fun p q ↦ by
      rw [hval p q]
      have hstar : star (α p) = (starRingEnd ℂ) (α p) := rfl
      rw [hstar]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsq : ∀ g : Fin M → ℝ, (∑ p : Fin M, g p) ^ 2 = ∑ p : Fin M, ∑ q : Fin M, g p * g q :=
      fun g ↦ by rw [sq, Finset.sum_mul_sum]
    have key : ∑ p : Fin M, ∑ q : Fin M,
        (star (α p) * α q *
          S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re =
        (∑ p : Fin M, (α p).re * (u (C p).r * cr p)) ^ 2 +
        (∑ p : Fin M, (α p).im * (u (C p).r * cr p)) ^ 2 +
        (∑ p : Fin M, (α p).re * (v (C p).r * cr p)) ^ 2 +
        (∑ p : Fin M, (α p).im * (v (C p).r * cr p)) ^ 2 := by
      rw [hsq, hsq, hsq, hsq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ hterm p q
    rw [key]
    positivity

/-- The difference of a combination and its time translate is a null vector of a weight family. -/
theorem weight_form_shift_sub
    (hSW : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n F = ((W n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x)
    (hW : ∀ m n : ℕ, W (m + n) = u m * u n + v m * v n) {t : ℝ} (ht : 0 ≤ t)
    (x : PChain →₀ ℝ) :
    form S (shiftLin t x - x) (shiftLin t x - x) = 0 := by
  rw [weight_form hSW hW]
  have h1 : Finsupp.linearCombination ℝ (gU u) (shiftLin t x - x) = 0 := by
    rw [map_sub, linComb_shiftLin (gU u) (fun P ↦ gU_shiftT u ht P), sub_self]
  have h2 : Finsupp.linearCombination ℝ (gU v) (shiftLin t x - x) = 0 := by
    rw [map_sub, linComb_shiftLin (gU v) (fun P ↦ gU_shiftT v ht P), sub_self]
  rw [h1, h2]
  ring

/-- **C2: A WEIGHT FAMILY HAS NO TIME EVOLUTION.**  Its transfer semigroup is the identity on the
whole Hilbert space, at every time `t ≥ 0`. -/
theorem weight_semigroup_eq_self (hS : OffDiagOSHyp S)
    (hSW : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n F = ((W n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x)
    (hW : ∀ m n : ℕ, W (m + n) = u m * u n + v m * v n) {t : ℝ} (ht : 0 ≤ t)
    (ψ : OSHilbert (osDataOfOffDiag hS)) :
    osSemigroup (osDataOfOffDiag hS) t ψ = ψ := by
  have hfix : ∀ x : PChain →₀ ℝ,
      osSemigroup (osDataOfOffDiag hS) t (osEmbed (osDataOfOffDiag hS) x) =
        osEmbed (osDataOfOffDiag hS) x := by
    intro x
    rw [osSemigroup_embed (osDataOfOffDiag hS) ht x]
    have hn : ‖osEmbed (osDataOfOffDiag hS) (shiftLin t x - x)‖ ^ 2 = 0 := by
      rw [osEmbed_norm_sq]
      exact weight_form_shift_sub hSW hW ht x
    have hz : osEmbed (osDataOfOffDiag hS) (shiftLin t x - x) = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  refine UniformSpace.Completion.induction_on ψ
    (isClosed_eq (osSemigroup (osDataOfOffDiag hS) t).continuous continuous_id) (fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hfix x

end Weight

/-! ## C3. The field 1: the negative answer -/

/-- The weight that is 1 at every order. -/
def oneW : ℕ → ℝ := fun _ ↦ 1

/-- The weight that is 0 at every order. -/
def zeroW : ℕ → ℝ := fun _ ↦ 0

lemma triv_hSW (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    Aperanton.ClaySpecTrivialCore4D.trivS n F =
      ((oneW n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x := by
  rw [Aperanton.ClaySpecTrivialCore4D.trivS_apply]
  show _ = (((1 : ℝ) : ℝ) : ℂ) * _
  rw [Complex.ofReal_one, one_mul]

lemma triv_hW (m n : ℕ) : oneW (m + n) = oneW m * oneW n + zeroW m * zeroW n := by
  show (1 : ℝ) = 1 * 1 + 0 * 0
  norm_num

lemma triv_hWb (n : ℕ) : |oneW n| ≤ 1 := by
  show |(1 : ℝ)| ≤ 1
  rw [abs_one]

/-- **C3: THE FIELD 1 HAS THE FOUR PROPERTIES.** -/
theorem triv_osHyp : OffDiagOSHyp Aperanton.ClaySpecTrivialCore4D.trivS :=
  weight_osHyp triv_hSW triv_hW triv_hWb Aperanton.ClaySpecTrivialCore4D.trivS_zero
    Aperanton.ClaySpecTrivialCore4D.trivS_shift

lemma linComb_gU_zeroW (y : PChain →₀ ℝ) : Finsupp.linearCombination ℝ (gU zeroW) y = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  show y P • (zeroW P.r * chainRe P) = 0
  show y P • ((0 : ℝ) * chainRe P) = 0
  rw [zero_mul, smul_zero]

/-- **C3: THE HILBERT SPACE OF THE FIELD 1 IS THE LINE OF THE VACUUM.**  The negative answer of the
datum of section 29. -/
theorem triv_no_excited_offDiag :
    ¬ ∃ ψ : OSHilbert (osDataOfOffDiag triv_osHyp),
      inner ℝ (osVacuum (osDataOfOffDiag triv_osHyp)) ψ = 0 ∧ ψ ≠ 0 := by
  rw [offDiag_exists_excited_iff]
  rintro ⟨x, hx⟩
  rw [weight_form triv_hSW triv_hW, weight_form triv_hSW triv_hW, linComb_single_vac,
    linComb_single_vac, linComb_gU_zeroW x] at hx
  have hu0 : gU oneW vac = 1 := by
    show (1 : ℝ) * chainRe vac = 1
    rw [chainRe_vac, mul_one]
  rw [hu0, one_mul, mul_zero, add_zero, mul_zero, add_zero, sq] at hx
  exact lt_irrefl _ hx

/-! ## C4. One fair sign: the positive answer, and a dead one -/

/-- The `n`-th moment of a fair sign, as a real number. -/
def ewR (n : ℕ) : ℝ := if Even n then 1 else 0

/-- The indicator of the odd orders. -/
def owR (n : ℕ) : ℝ := if Even n then 0 else 1

lemma evenWeight_eq (n : ℕ) : evenWeight n = ((ewR n : ℝ) : ℂ) := by
  unfold evenWeight ewR
  split_ifs <;> simp

lemma ewR_add (m n : ℕ) : ewR (m + n) = ewR m * ewR n + owR m * owR n := by
  unfold ewR owR
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [Nat.even_add, hm, hn]

lemma ewR_abs (n : ℕ) : |ewR n| ≤ 1 := by
  unfold ewR
  split_ifs <;> simp

lemma coin_hSW (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    modelS n F = ((ewR n : ℝ) : ℂ) * ∫ x : SpacetimeN n, F.1 x := by
  rw [modelS_apply, evenWeight_eq]

/-- **C4: THE FAIR SIGN HAS THE FOUR PROPERTIES.** -/
theorem coin_osHyp : OffDiagOSHyp modelS :=
  weight_osHyp coin_hSW ewR_add ewR_abs modelS_zero modelS_shift

lemma norm_modelS_le (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    ‖modelS n F‖ ≤ ∫ x : SpacetimeN n, ‖F.1 x‖ := by
  rw [modelS_apply, norm_mul]
  calc ‖evenWeight n‖ * ‖∫ x : SpacetimeN n, F.1 x‖
      ≤ 1 * ‖∫ x : SpacetimeN n, F.1 x‖ :=
        mul_le_mul_of_nonneg_right (norm_evenWeight_le n) (norm_nonneg _)
    _ = ‖∫ x : SpacetimeN n, F.1 x‖ := one_mul _
    _ ≤ ∫ x : SpacetimeN n, ‖F.1 x‖ := norm_integral_le_integral_norm _

/-- **C4: THE FAIR SIGN HAS ALL THE LAWS OF A LIMIT OF THE LATTICE**, with `C₀ = 1`. -/
theorem coin_limitLaws : OffDiagLimitLaws 1 modelS := by
  refine ⟨modelS_zero, ?_, ?_, modelS_shift, modelS_perm, ?_, ?_⟩
  · intro n δ R F hsep
    rw [one_mul]
    exact modelS_tempered n δ R F hsep
  · intro n δ hδ F _
    have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
    have hI : 0 ≤ ∫ x : SpacetimeN n, ‖F.1 x‖ := integral_nonneg fun x ↦ norm_nonneg _
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
    have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := one_le_pow₀ hfac1
    have hone : (1 : ℝ) ≤ 1 ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by
      rw [one_pow, one_mul]
      exact one_le_mul_of_one_le_of_one_le hfac (by linarith)
    calc ‖modelS n F‖ ≤ ∫ x : SpacetimeN n, ‖F.1 x‖ := norm_modelS_le n F
      _ = 1 * ∫ x : SpacetimeN n, ‖F.1 x‖ := (one_mul _).symm
      _ ≤ 1 ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
            ∫ x : SpacetimeN n, ‖F.1 x‖ := mul_le_mul_of_nonneg_right hone hI
  · intro R hR t₀ ht₀ f hf_bdd hf_pos
    rw [modelS_reflPair]
    exact Complex.normSq_nonneg _
  · intro M C α
    exact coin_osHyp.pos C α

lemma three_pos' : (0 : ℝ) < 3 := by norm_num

/-- The variance of the fair sign at the witness of the lane. -/
lemma coin_variance :
    0 < (modelS 2 (reflPairOffDiag 3 three_pos' 1 one_pos witnessF witnessF_bdd witnessF_pos)).re -
      ‖modelS 1 (oneOffDiag 3 three_pos' witnessF witnessF_bdd)‖ ^ 2 := by
  have hone : modelS 1 (oneOffDiag 3 three_pos' witnessF witnessF_bdd) = 0 := by
    rw [modelS_apply, evenWeight_one, zero_mul]
  rw [modelS_reflPair, hone, norm_zero]
  have hpos : 0 < Complex.normSq (∫ v : Spacetime4, witnessF v) :=
    Complex.normSq_pos.mpr witnessF_integral_ne_zero
  simpa using hpos

/-- **C4: A1 OF 32.2 ON THE FAIR SIGN RETURNS THE RECORD `EuclideanFields`**: the theorem
`euclideanFields_modelS` of the lane by a second road. -/
theorem coin_euclideanFields : EuclideanFields modelS (1 * (2 ^ 16 * Real.pi ^ 4)) 8 :=
  coin_limitLaws.euclideanFields le_rfl modelS_o4
    ⟨3, 1, three_pos', one_pos, witnessF, witnessF_bdd, witnessF_pos, coin_variance⟩

/-- **C4: THE HILBERT SPACE OF THE FAIR SIGN HAS A VECTOR OUTSIDE THE LINE OF THE VACUUM.**  The
positive answer of the datum of section 29. -/
theorem coin_excited :
    ∃ ψ : OSHilbert (osDataOfOffDiag coin_osHyp),
      inner ℝ (osVacuum (osDataOfOffDiag coin_osHyp)) ψ = 0 ∧ ψ ≠ 0 := by
  refine offDiag_excited_of_variance 3 three_pos' 1 one_pos witnessF
    (fun v ↦ cubeBump4D_im_eq_zero (1 / 2) (by norm_num) witnessCentre v) witnessF_bdd
    witnessF_pos coin_osHyp ?_ ?_ ?_
  · rw [modelS_apply, evenWeight_one, zero_mul]
  · rw [modelS_apply, evenWeight_one, zero_mul]
  · rw [modelS_reflPair]
    exact Complex.normSq_pos.mpr witnessF_integral_ne_zero

/-- **C4: THE FAIR SIGN HAS NO TIME EVOLUTION.** -/
theorem coin_semigroup_eq_self {t : ℝ} (ht : 0 ≤ t)
    (ψ : OSHilbert (osDataOfOffDiag coin_osHyp)) :
    osSemigroup (osDataOfOffDiag coin_osHyp) t ψ = ψ :=
  weight_semigroup_eq_self coin_osHyp coin_hSW ewR_add ht ψ

/-- **C4: THE FAIR SIGN IS NOT A PURE PHASE**: the excited vector is a second vacuum. -/
theorem coin_not_purePhase : ¬ IsPurePhase (osDataOfOffDiag coin_osHyp) := by
  intro hpure
  obtain ⟨ψ, hperp, hne⟩ := coin_excited
  obtain ⟨z, hz⟩ := hpure one_pos ψ (coin_semigroup_eq_self zero_le_one ψ)
  apply hne
  have h0 : z = 0 := by
    have h := hperp
    rw [hz, inner_smul_right, osVacuum_inner_self, mul_one] at h
    exact h
  rw [hz, h0, zero_smul]

/-- **C4: THE FAIR SIGN HAS NO GAP**: no `m > 0` bounds the transfer semigroup by `e^{−m t}` on the
orthogonal complement of the vacuum. -/
theorem coin_no_gap :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert (osDataOfOffDiag coin_osHyp),
      inner ℝ (osVacuum (osDataOfOffDiag coin_osHyp)) ψ = 0 →
      ‖osSemigroup (osDataOfOffDiag coin_osHyp) t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖ := by
  rintro ⟨m, hm, hgap⟩
  obtain ⟨ψ, hperp, hne⟩ := coin_excited
  have h := hgap zero_le_one ψ hperp
  rw [coin_semigroup_eq_self zero_le_one ψ] at h
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hne
  have hlt : Real.exp (-m * 1) < 1 := by
    have h2 := Real.exp_lt_exp.mpr (by linarith : -m * 1 < 0)
    rwa [Real.exp_zero] at h2
  nlinarith [mul_pos (sub_pos.mpr hlt) hpos]

/-- **G4 (page section 35): THE FAIR SIGN HAS NO GAP AT ANY `Δ`.** -/
theorem coin_not_hasMassGap (Δ : ℝ) :
    ¬ Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag coin_osHyp) Δ := by
  intro h
  exact coin_no_gap ⟨Δ, h.1, fun {t} ht ψ hψ ↦ (h.2.1 ht ψ hψ).1⟩

/-- **G4: THE FAIR SIGN REFUSES THE HYPOTHESIS OF G2**, as the constant sequence, at every
`Δ > 0`.  The other side of `offDiag_hasMassGap_of_contraction`. -/
theorem coin_refuses_contraction {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ k : ℕ in atTop,
      |form modelS x (shiftLin t x) - (form modelS x (Finsupp.single vac 1)) ^ 2| ≤
        (form modelS x x - (form modelS x (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t) := by
  intro h
  exact coin_not_hasMassGap Δ (offDiag_hasMassGap_of_contraction coin_osHyp
    (Sk := fun _ ↦ modelS) (fun n F ↦ tendsto_const_nhds) hΔ h)

/-! ## C4. The fourth cumulant of the fair sign -/

lemma evenWeight_three : evenWeight 3 = 0 := by
  have h : ¬ Even 3 := by decide
  simp [evenWeight, h]

lemma evenWeight_four : evenWeight 4 = 1 := by
  have h : Even 4 := by decide
  simp [evenWeight, h]

lemma modelS_subProd (T : SeparatedTestQuadruple4D) {m : ℕ} (ι : Fin m ↪ Fin 4) :
    modelS m (T.subProd ι) = evenWeight m * ∏ k : Fin m, ∫ v : Spacetime4, T.f (ι k) v := by
  rw [modelS_apply]
  congr 1
  exact Aperanton.ClaySpecTrivialCore4D.integral_prodOfCpt m T.R T.hR (fun k ↦ T.f (ι k))
    (fun k v hv ↦ T.hf_bdd (ι k) v hv)

/-- **C4: THE FOURTH CUMULANT OF THE FAIR SIGN IS `−2 ∏ ∫ f_k`**: the fourth cumulant of a fair sign
is `1 − 3`. -/
theorem ursellCumulant4_modelS (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 modelS T =
      -2 * ((∫ v : Spacetime4, T.f 0 v) * (∫ v : Spacetime4, T.f 1 v) *
        (∫ v : Spacetime4, T.f 2 v) * (∫ v : Spacetime4, T.f 3 v)) := by
  unfold ursellCumulant4
  simp only [modelS_subProd, evenWeight_one, evenWeight_two, evenWeight_three, evenWeight_four,
    zero_mul, one_mul, Fin.prod_univ_two, Fin.prod_univ_four]
  show ursellPoly4 0 0 0 0
    ((∫ v : Spacetime4, T.f 0 v) * ∫ v : Spacetime4, T.f 1 v)
    ((∫ v : Spacetime4, T.f 0 v) * ∫ v : Spacetime4, T.f 2 v)
    ((∫ v : Spacetime4, T.f 0 v) * ∫ v : Spacetime4, T.f 3 v)
    ((∫ v : Spacetime4, T.f 1 v) * ∫ v : Spacetime4, T.f 2 v)
    ((∫ v : Spacetime4, T.f 1 v) * ∫ v : Spacetime4, T.f 3 v)
    ((∫ v : Spacetime4, T.f 2 v) * ∫ v : Spacetime4, T.f 3 v)
    0 0 0 0
    ((∫ v : Spacetime4, T.f 0 v) * (∫ v : Spacetime4, T.f 1 v) *
      (∫ v : Spacetime4, T.f 2 v) * ∫ v : Spacetime4, T.f 3 v) = _
  unfold ursellPoly4
  ring

/-! ### A quadruple of bumps

The four bumps on the time axis at the centres `0, 3, 6, 9` are the quadruple that lane ΚΥΚΛΟΔΕΣΜΟΣ
builds inside the proof of `derangementSchwinger_ursell4_ne_zero`; it is made a definition here. -/

lemma quadHalf : (0 : ℝ) < 1 / 2 := by norm_num

/-- The centre of the `k`-th bump. -/
def quadCentre (k : Fin 4) : Spacetime4 := Pi.single 0 (3 * (k.1 : ℝ))

/-- The `k`-th bump. -/
def quadF (k : Fin 4) : SchwartzMap Spacetime4 ℂ := cubeBump4D (1 / 2) quadHalf (quadCentre k)

lemma quadF_coord {k : Fin 4} {v : Spacetime4} (hv : quadF k v ≠ 0) (μ : Fin 4) :
    |v μ - quadCentre k μ| < (1 / 2 : ℝ) :=
  cubeBump4DRaw_coord_lt_of_ne_zero quadHalf hv μ

lemma quadF_bdd : ∀ k : Fin 4, ∀ v : Spacetime4, quadF k v ≠ 0 →
    euclidNormSq4 v ≤ (14 : ℝ) ^ 2 := by
  intro k v hv
  have hv0 : |v 0| ≤ 12 + 1 / 2 := by
    have h0 := abs_lt.mp (quadF_coord hv 0)
    have hk : (k.1 : ℝ) ≤ 4 := by exact_mod_cast k.2.le
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
    simp only [quadCentre, Pi.single_eq_same] at h0
    rw [abs_le]
    constructor <;> linarith
  have hv1 : |v 1| ≤ (1 / 2 : ℝ) := by
    have h1 := abs_lt.mp (quadF_coord hv 1)
    simp only [quadCentre, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)] at h1
    rw [abs_le]
    constructor <;> linarith
  have hv2 : |v 2| ≤ (1 / 2 : ℝ) := by
    have h2 := abs_lt.mp (quadF_coord hv 2)
    simp only [quadCentre, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)] at h2
    rw [abs_le]
    constructor <;> linarith
  have hv3 : |v 3| ≤ (1 / 2 : ℝ) := by
    have h3 := abs_lt.mp (quadF_coord hv 3)
    simp only [quadCentre, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h3
    rw [abs_le]
    constructor <;> linarith
  rw [euclidNormSq4_eq]
  have hs0 : (v 0) ^ 2 ≤ (25 / 2 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 25 / 2)]; linarith)
  have hs1 : (v 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos quadHalf])
  have hs2 : (v 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos quadHalf])
  have hs3 : (v 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos quadHalf])
  nlinarith

lemma quadF_sep : ∀ i j : Fin 4, i ≠ j → ∀ u v : Spacetime4,
    quadF i u ≠ 0 → quadF j v ≠ 0 → (1 : ℝ) ^ 2 ≤ euclidNormSq4 (u - v) := by
  intro i j hij u v hu hv
  have hu0 := abs_lt.mp (quadF_coord hu 0)
  have hv0 := abs_lt.mp (quadF_coord hv 0)
  simp only [quadCentre, Pi.single_eq_same] at hu0 hv0
  have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  have hgap : (1 : ℝ) ≤ |u 0 - v 0| := by
    rcases lt_or_gt_of_ne hij_val with hlt | hgt
    · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hsq0 : (1 : ℝ) ^ 2 ≤ (u 0 - v 0) ^ 2 := sq_le_sq.mpr (by simpa using hgap)
  rw [euclidNormSq4_eq]
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]

/-- The quadruple of bumps. -/
def coinQuad : SeparatedTestQuadruple4D where
  δ := 1
  R := 14
  hδ := one_pos
  hR := by norm_num
  f := quadF
  hf_bdd := quadF_bdd
  hf_sep := quadF_sep

lemma quadF_integral_ne_zero (k : Fin 4) : (∫ v : Spacetime4, quadF k v) ≠ 0 := by
  intro h
  have hpos := cubeBump_integral_re_pos (1 / 2) quadHalf (quadCentre k)
  have h' : (∫ v : Spacetime4, cubeBump4D (1 / 2) quadHalf (quadCentre k) v) = 0 := h
  rw [h'] at hpos
  simp at hpos

/-- **C4: THE FOURTH CUMULANT OF THE FAIR SIGN IS NOT 0** on the quadruple of bumps. -/
theorem coin_ursell4_ne_zero : ursellCumulant4 modelS coinQuad ≠ 0 := by
  rw [ursellCumulant4_modelS]
  exact mul_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (quadF_integral_ne_zero 0) (quadF_integral_ne_zero 1))
      (quadF_integral_ne_zero 2)) (quadF_integral_ne_zero 3))

/-! ## The control -/

/-- **THE CONTROL: THE FAIR SIGN HOLDS EVERY EUCLIDEAN FIELD, ALL THE LAWS OF A LIMIT, A VECTOR
OUTSIDE THE LINE OF THE VACUUM AND A FOURTH CUMULANT THAT IS NOT 0, AND IT HAS NO TIME EVOLUTION, IS
NOT A PURE PHASE AND HAS NO GAP.** -/
theorem coin_control :
    EuclideanFields modelS (1 * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
    OffDiagLimitLaws 1 modelS ∧
    (∃ ψ : OSHilbert (osDataOfOffDiag coin_osHyp),
      inner ℝ (osVacuum (osDataOfOffDiag coin_osHyp)) ψ = 0 ∧ ψ ≠ 0) ∧
    ursellCumulant4 modelS coinQuad ≠ 0 ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert (osDataOfOffDiag coin_osHyp),
      osSemigroup (osDataOfOffDiag coin_osHyp) t ψ = ψ) ∧
    ¬ IsPurePhase (osDataOfOffDiag coin_osHyp) :=
  ⟨coin_euclideanFields, coin_limitLaws, coin_excited, coin_ursell4_ne_zero,
    fun ht ψ ↦ coin_semigroup_eq_self ht ψ, coin_not_purePhase⟩

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.integral_timeOrderedOSPair
#print axioms Aperanton.OffDiagOSDatum.weight_form
#print axioms Aperanton.OffDiagOSDatum.weight_osHyp
#print axioms Aperanton.OffDiagOSDatum.weight_semigroup_eq_self
#print axioms Aperanton.OffDiagOSDatum.triv_osHyp
#print axioms Aperanton.OffDiagOSDatum.triv_no_excited_offDiag
#print axioms Aperanton.OffDiagOSDatum.coin_osHyp
#print axioms Aperanton.OffDiagOSDatum.coin_limitLaws
#print axioms Aperanton.OffDiagOSDatum.coin_euclideanFields
#print axioms Aperanton.OffDiagOSDatum.coin_excited
#print axioms Aperanton.OffDiagOSDatum.coin_semigroup_eq_self
#print axioms Aperanton.OffDiagOSDatum.coin_not_purePhase
#print axioms Aperanton.OffDiagOSDatum.coin_no_gap
#print axioms Aperanton.OffDiagOSDatum.coin_not_hasMassGap
#print axioms Aperanton.OffDiagOSDatum.coin_refuses_contraction
#print axioms Aperanton.OffDiagOSDatum.ursellCumulant4_modelS
#print axioms Aperanton.OffDiagOSDatum.coin_ursell4_ne_zero
#print axioms Aperanton.OffDiagOSDatum.coin_control
