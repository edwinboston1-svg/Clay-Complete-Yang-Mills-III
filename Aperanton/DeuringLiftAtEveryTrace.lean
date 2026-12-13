/-
  Aperanton/DeuringLiftAtEveryTrace.lean -- THE ASSEMBLY OF THE LANE 2 GLUE: `DeuringLiftAt p t` AT
  EVERY PRIME `p ≥ 5` AND EVERY TRACE `t² < 4p`, A TERM OF `CMDeuringCompleteDatum p`, AND THE LAW OF
  `Δ` AT EVERY PRIME `p ≥ 5`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 45 (staked before this module, commit 7f4a5ac3f2).  Seat iii-6f, 2026-11-17.  It composes
  the place, the good model, TM4 (`exists_frobenius_model`) and FM5 (`scale_comm_frob`) of seat
  bb5b99c7 with `KernelHomothety`, `ReducedFormUnique`, `ScalingLift`, `ReducedFormLattices` of this
  seat.

    DA1 `exists_scale_good`: the good model of a scaled lattice, with its scale.
    DA2 `Model`, `exists_model`: the data of one reduced form and one pair over `𝔽_p`.
    DA3 `scaling_comm`: the scaling between two models commutes with the two Frobenius maps.
    DA4 `forms_eq_of_orbit`: the orbit clause.
    DA5 `stab_pow_eq_one`: the stabiliser clause, as `u ^ autOrderForm = 1`.
    DA6 `deuringLiftAt`.
    DA7 `cmDeuringCompleteDatum`, `lawAt_of_prime_ge_five`.

  W = 0 (Deuring 1941; Eichler, Selberg): the claim is the build.  It is Lane 2 of the operator's
  paste of 2026-11-17.  It is not a statement on the four-dimensional continuum gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.ScalingLift
public import Aperanton.ReducedFormLattices
public import Aperanton.TraceOfTheModel
public import Aperanton.CMFpStabBound
public import Aperanton.Lane2LanglandsLawAtClosure

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.DeuringLiftAtEveryTrace

open Aperanton.ReductionOfPoints Aperanton.EvaluationValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.ReductionOfValues
  Aperanton.WeierstrassAddition Aperanton.WeierstrassUniformization Aperanton.WeierstrassIsogeny
  Aperanton.MapsOfACurve Aperanton.ReductionOfLatticeMaps Aperanton.MapsOfTwoCurves
  Aperanton.FrobeniusOnTheModel Aperanton.KernelHomothety Aperanton.ScalingLift
  Aperanton.TraceOfTheModel Aperanton.ReducedFormUnique Aperanton.ReducedFormLattices

open Aperanton.DeltaLaw Aperanton.DeuringGroupoidMass Aperanton.DeuringTarget
  Aperanton.CMFpStabBound Aperanton.DeuringLattice
open Aperanton.FrobeniusDescentAndDeuringLaw (fpEmb scalePeriodPair mem_lattice_scalePeriodPair
  g₂_g₃_scalePeriodPair)
open Aperanton.ComplexValuationPlace Aperanton.CMModularIntegrality Aperanton.LatticeEisenstein
open Aperanton.Lane2LanglandsLawAtClosure (reducedForm_A_lt_prime)

noncomputable section

/-! ### Two integer lemmas -/

/-- `4 ∣ x² − y²` forces `2 ∣ x − y`. -/
theorem two_dvd_sub_of_four_dvd {x y : ℤ} (h : (4 : ℤ) ∣ x ^ 2 - y ^ 2) : (2 : ℤ) ∣ x - y := by
  have heven : Even (x ^ 2 - y ^ 2) := even_iff_two_dvd.mpr (dvd_trans (by norm_num) h)
  rw [Int.even_sub, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at heven
  exact even_iff_two_dvd.mp (Int.even_sub.mpr heven)

/-- The first coefficient of a reduced form of discriminant `t² − 4p` is less than `p`. -/
theorem lt_prime_of_isRed {p : ℕ} (hp5 : 5 ≤ p) {t a b c : ℤ} (hr : IsRed a b c)
    (hc : 4 * a * c = b ^ 2 + (4 * (p : ℤ) - t ^ 2)) : a < p := by
  have ha := hr.pos
  have hcpos : 0 < c := lt_of_lt_of_le ha hr.ac
  have eA : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
  have eC : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hcpos.le
  have hac := hr.ac
  have h := reducedForm_A_lt_prime (p := p) (A := a.toNat) (C := c.toNat) (t := t) (B := b) hp5
    (by omega) (by rw [eA, abs_le]; exact ⟨hr.lo.le, hr.hi⟩) (by omega)
    (by rw [eA, eC]; linarith)
  omega

/-! ### DA1. The good model of a scaled lattice, with its scale -/

/-- **DA1.** `FrobeniusDescentAndDeuringLaw.exists_scaled_periodPair_good` with its scale kept. -/
theorem exists_scale_good (L : PeriodPair) {p : ℕ} [Fact p.Prime] {t : ℤ}
    (hhasse : t ^ 2 < 4 * (p : ℤ)) {ω : ℂ} (hquad : ω ^ 2 - (t : ℂ) * ω + (p : ℂ) = 0)
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) (A : ValuationSubring ℂ) (h2A : IsUnit (2 : A))
    (h3A : IsUnit (3 : A)) :
    ∃ (e : ℂ) (he : e ≠ 0) (a b : A), (a : ℂ) = aL (scalePeriodPair he L) ∧
      (b : ℂ) = bL (scalePeriodPair he L) ∧ Good A a b := by
  have hdisc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := (exists_tau_jInv L).1
  obtain ⟨_, u, a, b, ha, hb, _, hgood⟩ :=
    cm_periodPair_good_model_of_quadratic L hdisc hhasse hquad hω A h2A h3A
  have hu : (u : ℂ)⁻¹ ≠ 0 := inv_ne_zero u.ne_zero
  obtain ⟨hg2, hg3⟩ := g₂_g₃_scalePeriodPair hu L
  rw [inv_inv] at hg2 hg3
  refine ⟨(u : ℂ)⁻¹, hu, a, b, ?_, ?_, hgood⟩
  · rw [ha]
    unfold aL
    rw [hg2]
    ring
  · rw [hb]
    unfold bL
    rw [hg3]
    ring

/-! ### DA2. The model of one reduced form -/

section Assembly

variable (A : ValuationSubring ℂ) [IsAlgClosed (ResidueField A)] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField A) p]

open Classical in
/-- **DA2.** The data of one reduced form `q` and one pair `ab` over `𝔽_p`: a scaled lattice of the
form, stable under `ω`, with a good model whose reduction is scaled by `γ` onto the curve of `ab`,
and on which the conjugate of the map of the reduced points of `ω` agrees with the Frobenius point. -/
structure Model (hp : 0 < p) (hp5 : 5 ≤ p) {t : ℤ} {ω : ℂ} (hq : ω ^ 2 - t * ω + p = 0) (s : ℂ)
    (q : Σ _a : ℤ, ℤ) (ab : ZMod p × ZMod p) where
  /-- the scale -/
  e : ℂ
  he : e ≠ 0
  /-- the lattice -/
  L : PeriodPair
  /-- the good model -/
  a : A
  /-- the good model -/
  b : A
  hg : Good A a b
  ha : (a : ℂ) = aL L
  hb : (b : ℂ) = bL L
  hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice
  hL : ∀ z, z ∈ L.lattice ↔ InLat q.1 q.2 s (e⁻¹ * z)
  /-- the scaling to the pair over the prime field -/
  γ : ResidueField A
  hγ : γ ≠ 0
  hd' : 4 * (fpEmb (k := ResidueField A) p ab.1) ^ 3 +
    27 * (fpEmb (k := ResidueField A) p ab.2) ^ 2 ≠ 0
  ha' : fpEmb (k := ResidueField A) p ab.1 = γ ^ 4 * residue A a
  hb' : fpEmb (k := ResidueField A) p ab.2 = γ ^ 6 * residue A b
  hab : residue A a = γ⁻¹ ^ 4 * fpEmb (k := ResidueField A) p ab.1
  hbb : residue A b = γ⁻¹ ^ 6 * fpEmb (k := ResidueField A) p ab.2
  ha1 : (1 : ResidueField A) ^ 4 * (fpEmb (k := ResidueField A) p ab.1) ^ p =
    fpEmb (k := ResidueField A) p ab.1
  hb1 : (1 : ResidueField A) ^ 6 * (fpEmb (k := ResidueField A) p ab.2) ^ p =
    fpEmb (k := ResidueField A) p ab.2
  hag : AgreesH (hg.two_ne_zero (residue A)) hd'
    (frobTw p hp5 1 (hg.two_ne_zero (residue A)) hd' ha1 hb1)
    ((scaleMap (hg.two_ne_zero (residue A)) hd' γ hγ ha' hb').comp
      ((redMap A hg hg L L ha hb ha hb (isMap_of_quadratic L hω hp hq)).comp
        (scaleMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) γ⁻¹
          (inv_ne_zero hγ) hab hbb)))

open Classical in
/-- **DA2.** Every member of `reducedForms (4p − t²)` has a pair of trace `t` with a model. -/
theorem exists_model (hp : 0 < p) (hp5 : 5 ≤ p) (h2A : IsUnit (2 : A)) (h3A : IsUnit (3 : A))
    {t : ℤ} (hlt : t ^ 2 < 4 * (p : ℤ)) {ω : ℂ} (hq : ω ^ 2 - t * ω + p = 0) (wA : A)
    (hw : (wA : ℂ) = ω) (hw0 : residue A wA = 0) {q : Σ _a : ℤ, ℤ}
    (hqm : q ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2))) :
    ∃ ab : ZMod p × ZMod p, ab ∈ tracePairsFinset p t ∧
      Nonempty (Model A hp hp5 hq (2 * ω - t) q ab) := by
  have hNpos : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  have hNcast : ((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ) = 4 * (p : ℤ) - t ^ 2 :=
    Int.toNat_of_nonneg hNpos.le
  obtain ⟨hr, hc⟩ := isRed_of_mem_reducedForms hqm
  obtain ⟨a, b⟩ := q
  simp only at hr hc
  rw [hNcast] at hr hc
  set c : ℤ := (b ^ 2 + (4 * (p : ℤ) - t ^ 2)) / (4 * a) with hcdef
  have hs : (2 * ω - t) ^ 2 = -((4 * (p : ℤ) - t ^ 2 : ℤ) : ℂ) := by
    push_cast
    linear_combination 4 * hq
  have him := im_ne_zero_of_sq hNpos hs
  have hpar : (2 : ℤ) ∣ t - b :=
    two_dvd_sub_of_four_dvd ⟨p - a * c, by linarith⟩
  have ha0 : a ≠ 0 := hr.pos.ne'
  have hω₀ : ω = ((t : ℂ) + (2 * ω - t)) / 2 := by ring
  have hstab₀ : ∀ z ∈ (formPair a b (2 * ω - t) ha0 him).lattice,
      ω * z ∈ (formPair a b (2 * ω - t) ha0 him).lattice := by
    intro z hz
    rw [mem_formPair] at hz ⊢
    exact inLat_stable hc hs hω₀ hpar hz
  obtain ⟨e, he, a', b', ha', hb', hg⟩ :=
    exists_scale_good (formPair a b (2 * ω - t) ha0 him) hlt hq hstab₀ A h2A h3A
  have hL : ∀ z, z ∈ (scalePeriodPair he (formPair a b (2 * ω - t) ha0 him)).lattice ↔
      InLat a b (2 * ω - t) (e⁻¹ * z) := mem_scaled_formPair a b _ ha0 him he
  have hstab := stable_of_form hc hs hω₀ hpar
    (scalePeriodPair he (formPair a b (2 * ω - t) ha0 him)) hL
  obtain ⟨γ, a₀, b₀, hγ, hd', haγ, hbγ, hab, hbb, ha1, hb1, -, hag, hmem⟩ :=
    exists_frobenius_model A hg (scalePeriodPair he (formPair a b (2 * ω - t) ha0 him)) ha' hb'
      hstab hp hp5 hlt hq wA hw hw0
  exact ⟨(a₀, b₀), hmem, ⟨{
    e := e
    he := he
    L := scalePeriodPair he (formPair a b (2 * ω - t) ha0 him)
    a := a'
    b := b'
    hg := hg
    ha := ha'
    hb := hb'
    hω := hstab
    hL := hL
    γ := γ
    hγ := hγ
    hd' := hd'
    ha' := haγ
    hb' := hbγ
    hab := hab
    hbb := hbb
    ha1 := ha1
    hb1 := hb1
    hag := hag }⟩⟩

/-! ### DA3. The scaling between two models commutes with the two Frobenius maps -/

open Classical in
/-- **DA3.** For two models and `u ∈ 𝔽_pˣ` with `scalePair u ab₁ = ab₂`, the scaling by
`γ₂⁻¹ (fpEmb u · γ₁)` of the first reduced curve to the second commutes with the two maps of the
reduced points of `ω`. -/
theorem scaling_comm (hp : 0 < p) (hp5 : 5 ≤ p) {t : ℤ} {ω : ℂ} (hq : ω ^ 2 - t * ω + p = 0)
    {s : ℂ} {q₁ q₂ : Σ _a : ℤ, ℤ} {ab₁ ab₂ : ZMod p × ZMod p} (M₁ : Model A hp hp5 hq s q₁ ab₁)
    (M₂ : Model A hp hp5 hq s q₂ ab₂) (u : (ZMod p)ˣ) (hu : scalePair u ab₁ = ab₂) :
    ∃ (hv : M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ) ≠ 0)
      (hav : residue A M₂.a =
        (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)) ^ 4 * residue A M₁.a)
      (hbv : residue A M₂.b =
        (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)) ^ 6 * residue A M₁.b),
      ∀ P, scaleMap (M₂.hg.two_ne_zero (residue A)) (M₂.hg.disc_ne_zero (residue A))
          (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)) hv hav hbv
          (redMap A M₁.hg M₁.hg M₁.L M₁.L M₁.ha M₁.hb M₁.ha M₁.hb
            (isMap_of_quadratic M₁.L M₁.hω hp hq) P) =
        redMap A M₂.hg M₂.hg M₂.L M₂.L M₂.ha M₂.hb M₂.ha M₂.hb
          (isMap_of_quadratic M₂.L M₂.hω hp hq)
          (scaleMap (M₂.hg.two_ne_zero (residue A)) (M₂.hg.disc_ne_zero (residue A))
            (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)) hv hav hbv P) := by
  have h2k : (2 : ResidueField A) ≠ 0 := M₁.hg.two_ne_zero (residue A)
  have hd₁ := M₁.hg.disc_ne_zero (residue A)
  have hd₂ := M₂.hg.disc_ne_zero (residue A)
  have hû0 : fpEmb (k := ResidueField A) p (u : ZMod p) ≠ 0 :=
    (map_ne_zero (fpEmb (k := ResidueField A) p)).mpr u.ne_zero
  have hûp : (fpEmb (k := ResidueField A) p (u : ZMod p)) ^ p = fpEmb p (u : ZMod p) :=
    fpEmb_pow p _
  have hu1 : ab₂.1 = (u : ZMod p) ^ 4 * ab₁.1 := by
    rw [← hu]
    rfl
  have hu2 : ab₂.2 = (u : ZMod p) ^ 6 * ab₁.2 := by
    rw [← hu]
    rfl
  have hûa : fpEmb (k := ResidueField A) p ab₂.1 =
      (fpEmb (k := ResidueField A) p (u : ZMod p)) ^ 4 * fpEmb (k := ResidueField A) p ab₁.1 := by
    rw [hu1, map_mul, map_pow]
  have hûb : fpEmb (k := ResidueField A) p ab₂.2 =
      (fpEmb (k := ResidueField A) p (u : ZMod p)) ^ 6 * fpEmb (k := ResidueField A) p ab₁.2 := by
    rw [hu2, map_mul, map_pow]
  -- FM5: the scaling by `fpEmb u` intertwines the two conjugates
  have hFM := scale_comm_frob p hp5 h2k M₁.hd' M₂.hd' (fpEmb (k := ResidueField A) p (u : ZMod p))
    hû0 hûp hûa hûb M₁.ha1 M₁.hb1 M₂.ha1 M₂.hb1 M₁.hag M₂.hag
  -- the scalings back
  have hback₁ : ∀ P, scaleMap h2k hd₁ M₁.γ⁻¹ (inv_ne_zero M₁.hγ) M₁.hab M₁.hbb
      (scaleMap h2k M₁.hd' M₁.γ M₁.hγ M₁.ha' M₁.hb' P) = P := fun P =>
    DFunLike.congr_fun (scaleMap_back h2k hd₁ M₁.hd' M₁.γ M₁.hγ M₁.ha' M₁.hb' M₁.hab M₁.hbb) P
  have hback₂ : ∀ Q, scaleMap h2k hd₂ M₂.γ⁻¹ (inv_ne_zero M₂.hγ) M₂.hab M₂.hbb
      (scaleMap h2k M₂.hd' M₂.γ M₂.hγ M₂.ha' M₂.hb' Q) = Q := fun Q =>
    DFunLike.congr_fun (scaleMap_back h2k hd₂ M₂.hd' M₂.γ M₂.hγ M₂.ha' M₂.hb' M₂.hab M₂.hbb) Q
  -- the composite of the three scalings is one scaling
  have hA1 : fpEmb (k := ResidueField A) p ab₂.1 =
      (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ) ^ 4 * residue A M₁.a := by
    rw [hûa, M₁.ha']
    ring
  have hB1 : fpEmb (k := ResidueField A) p ab₂.2 =
      (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ) ^ 6 * residue A M₁.b := by
    rw [hûb, M₁.hb']
    ring
  have hc1 := scaleMap_comp h2k M₁.hd' M₂.hd' M₁.γ (fpEmb (k := ResidueField A) p (u : ZMod p))
    M₁.hγ hû0 M₁.ha' M₁.hb' hûa hûb hA1 hB1
  have hA2 : residue A M₂.a =
      (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)) ^ 4 * residue A M₁.a := by
    rw [M₂.hab, hA1]
    ring
  have hB2 : residue A M₂.b =
      (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)) ^ 6 * residue A M₁.b := by
    rw [M₂.hbb, hB1]
    ring
  have hc2 := scaleMap_comp h2k M₂.hd' hd₂ (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ)
    M₂.γ⁻¹ (mul_ne_zero hû0 M₁.hγ) (inv_ne_zero M₂.hγ) hA1 hB1 M₂.hab M₂.hbb hA2 hB2
  have key : ∀ P, scaleMap h2k hd₂ (M₂.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M₁.γ))
      (mul_ne_zero (inv_ne_zero M₂.hγ) (mul_ne_zero hû0 M₁.hγ)) hA2 hB2 P =
      scaleMap h2k hd₂ M₂.γ⁻¹ (inv_ne_zero M₂.hγ) M₂.hab M₂.hbb
        (scaleMap h2k M₂.hd' (fpEmb (k := ResidueField A) p (u : ZMod p)) hû0 hûa hûb
          (scaleMap h2k M₁.hd' M₁.γ M₁.hγ M₁.ha' M₁.hb' P)) := by
    intro P
    rw [← hc2, ← hc1]
    rfl
  refine ⟨mul_ne_zero (inv_ne_zero M₂.hγ) (mul_ne_zero hû0 M₁.hγ), hA2, hB2, fun P => ?_⟩
  have h := DFunLike.congr_fun hFM (scaleMap h2k M₁.hd' M₁.γ M₁.hγ M₁.ha' M₁.hb' P)
  simp only [AddMonoidHom.comp_apply] at h
  rw [hback₁] at h
  exact (key _).trans ((congrArg (scaleMap h2k hd₂ M₂.γ⁻¹ (inv_ne_zero M₂.hγ) M₂.hab M₂.hbb)
    h).trans ((hback₂ _).trans (congrArg _ (key P).symm)))

/-! ### DA4. The orbit clause -/

open Classical in
/-- **DA4.** Two members of `reducedForms (4p − t²)` with models at two pairs of one orbit are
equal. -/
theorem forms_eq_of_orbit (hp : 0 < p) (hp5 : 5 ≤ p) {t : ℤ} (hlt : t ^ 2 < 4 * (p : ℤ)) {ω : ℂ}
    (hq : ω ^ 2 - t * ω + p = 0) {q₁ q₂ : Σ _a : ℤ, ℤ}
    (hq₁ : q₁ ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2)))
    (hq₂ : q₂ ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2))) {ab₁ ab₂ : ZMod p × ZMod p}
    (M₁ : Model A hp hp5 hq (2 * ω - t) q₁ ab₁) (M₂ : Model A hp hp5 hq (2 * ω - t) q₂ ab₂)
    (horb : ab₂ ∈ orbitFinset ab₁) : q₁ = q₂ := by
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp horb
  obtain ⟨hv, hav, hbv, hcomm⟩ := scaling_comm A hp hp5 hq M₁ M₂ u hu
  have hNpos : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  have hNcast : ((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ) = 4 * (p : ℤ) - t ^ 2 :=
    Int.toNat_of_nonneg hNpos.le
  have hNnat : 0 < Int.toNat (4 * (p : ℤ) - t ^ 2) := by omega
  obtain ⟨hr₁, hc₁⟩ := isRed_of_mem_reducedForms hq₁
  obtain ⟨hr₂, hc₂⟩ := isRed_of_mem_reducedForms hq₂
  have hs : (2 * ω - t) ^ 2 = -(((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ) : ℂ) := by
    rw [hNcast]
    push_cast
    linear_combination 4 * hq
  have hpar : (2 : ℤ) ∣ q₁.2 - q₂.2 :=
    two_dvd_sub_of_four_dvd ⟨q₁.1 * ((q₁.2 ^ 2 + ((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ)) /
      (4 * q₁.1)) - q₂.1 * ((q₂.2 ^ 2 + ((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ)) /
      (4 * q₂.1)), by linarith⟩
  have H := isMap_of_forms hr₁.pos hr₂.pos hpar M₁.L M₂.L M₁.he M₂.he M₁.hL M₂.hL
  have ha₁p : q₁.1 < p := lt_prime_of_isRed hp5 hr₁ (by rw [hc₁, hNcast])
  have ha₂p : q₂.1 < p := lt_prime_of_isRed hp5 hr₂ (by rw [hc₂, hNcast])
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hn : ¬ p ∣ (q₁.1 * q₂.1).toNat := by
    intro hdvd
    have h1 : (p : ℤ) ∣ q₁.1 * q₂.1 := by
      have h := Int.natCast_dvd_natCast.mpr hdvd
      rwa [Int.toNat_of_nonneg (mul_pos hr₁.pos hr₂.pos).le] at h
    rcases hpint.dvd_or_dvd h1 with h | h
    · have := Int.le_of_dvd hr₁.pos h
      omega
    · have := Int.le_of_dvd hr₂.pos h
      omega
  obtain ⟨N₀, x, y, hN₀, -, hμ, -, hii⟩ := scaling_lift A M₁.hg M₂.hg M₁.L M₂.L M₁.ha M₁.hb
    M₂.ha M₂.hb M₁.hω M₂.hω hp hp5 hlt hq H hn _ hv hav hbv hcomm
  exact form_eq_of_homothety hNnat hq₁ hq₂ hs M₁.L M₂.L M₁.he M₂.he M₁.hL M₂.hL
    (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN₀.ne') H.ne) hμ) hii

/-! ### DA5. The stabiliser clause -/

open Classical in
/-- **DA5.** For a member `q` with a model at `ab`, every `u` of the stabiliser of `ab` has
`u ^ autOrderForm q = 1`. -/
theorem stab_pow_eq_one (hp : 0 < p) (hp5 : 5 ≤ p) {t : ℤ} (hlt : t ^ 2 < 4 * (p : ℤ)) {ω : ℂ}
    (hq : ω ^ 2 - t * ω + p = 0) {q : Σ _a : ℤ, ℤ}
    (hqm : q ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2))) {ab : ZMod p × ZMod p}
    (M : Model A hp hp5 hq (2 * ω - t) q ab) {u : (ZMod p)ˣ} (hu : u ∈ stabFinset ab) :
    u ^ autOrderForm (Int.toNat (4 * (p : ℤ) - t ^ 2)) q = 1 := by
  have hu' : scalePair u ab = ab := (Finset.mem_filter.mp hu).2
  obtain ⟨hv, hav, hbv, hcomm⟩ := scaling_comm A hp hp5 hq M M u hu'
  have hNpos : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  have hNcast : ((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ) = 4 * (p : ℤ) - t ^ 2 :=
    Int.toNat_of_nonneg hNpos.le
  have hNnat : 0 < Int.toNat (4 * (p : ℤ) - t ^ 2) := by omega
  have hs : (2 * ω - t) ^ 2 = -(((Int.toNat (4 * (p : ℤ) - t ^ 2) : ℕ) : ℤ) : ℂ) := by
    rw [hNcast]
    push_cast
    linear_combination 4 * hq
  have h1 : ¬ p ∣ 1 := fun h => (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h)
  obtain ⟨N₀, x, y, hN₀, -, hμ, hi, hii⟩ := scaling_lift A M.hg M.hg M.L M.L M.ha M.hb M.ha M.hb
    M.hω M.hω hp hp5 hlt hq (isMap_one M.L) h1 _ hv hav hbv hcomm
  have hrel : ∀ z : ℂ, (N₀ : ℤ) • redSp A M.hg M.ha M.hb (ptL M.L z) =
      scaleMap (M.hg.two_ne_zero (residue A)) (M.hg.disc_ne_zero (residue A))
        (M.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M.γ)) hv hav hbv
        (redSp A M.hg M.ha M.hb (ptL M.L (((y : ℂ) + x * ω) * z))) := by
    intro z
    have h := hi z
    rw [redMap_apply, one_mul] at h
    exact h
  have hν : (N₀ : ℂ) * 1 / ((y : ℂ) + x * ω) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN₀.ne') one_ne_zero) hμ
  have hk := pow_autOrder_eq_one hNnat hqm hs M.L M.he M.hL hν hii
  rw [mul_one] at hk
  have hvk := scaling_pow_eq_one A M.hg M.L M.ha M.hb _ hv hav hbv hN₀ hμ hrel hk
  have hvû : M.γ⁻¹ * (fpEmb (k := ResidueField A) p (u : ZMod p) * M.γ) =
      fpEmb (k := ResidueField A) p (u : ZMod p) := by
    rw [mul_comm (fpEmb (k := ResidueField A) p (u : ZMod p)) M.γ, ← mul_assoc,
      inv_mul_cancel₀ M.hγ, one_mul]
  rw [hvû] at hvk
  have h3 : (u : ZMod p) ^ autOrderForm (Int.toNat (4 * (p : ℤ) - t ^ 2)) q = 1 := by
    apply (fpEmb (k := ResidueField A) p).injective
    rw [map_pow, map_one]
    exact hvk
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact h3

end Assembly

/-! ### DA6, DA7. The target -/

/-- **DA6.** `DeuringLiftAt p t` at every prime `p ≥ 5` and every trace of the Hasse range. -/
theorem deuringLiftAt (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t : ℤ) (hlt : t ^ 2 < 4 * (p : ℤ)) :
    DeuringLiftAt p t := by
  classical
  obtain ⟨A, hpmax, hchar, halg, hunits⟩ := exists_complex_place_above_prime p
  obtain ⟨h2A, h3A⟩ := hunits hp5
  have := hchar
  have := halg
  have hp : 0 < p := (Fact.out : p.Prime).pos
  -- a root of `X² − tX + p` in `A` with residue zero
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq ((t : ℂ) ^ 2 - 4 * (p : ℂ)) zero_lt_two
  have hquad : (((t : ℂ) + s₀) / 2) ^ 2 - (t : ℂ) * (((t : ℂ) + s₀) / 2) + (p : ℂ) = 0 := by
    linear_combination (1 / 4 : ℂ) * hs₀
  obtain ⟨ω, -, hq, wA, hw, hw0⟩ := omega_or_conj_mem_maximalIdeal hquad A hpmax
  -- the map `Φ`
  have hex : ∀ q ∈ reducedForms (Int.toNat (4 * (p : ℤ) - t ^ 2)),
      ∃ ab : ZMod p × ZMod p, ab ∈ tracePairsFinset p t ∧
        Nonempty (Model A hp hp5 hq (2 * ω - t) q ab) :=
    fun q hqm => exists_model A hp hp5 h2A h3A hlt hq wA hw hw0 hqm
  refine ⟨fun q => Classical.epsilon fun ab : ZMod p × ZMod p =>
    ab ∈ tracePairsFinset p t ∧ Nonempty (Model A hp hp5 hq (2 * ω - t) q ab), ?_, ?_, ?_⟩
  · intro q hqm
    exact (Classical.epsilon_spec (hex q hqm)).1
  · intro q₁ hq₁ q₂ hq₂ hne horb
    obtain ⟨M₁⟩ := (Classical.epsilon_spec (hex q₁ hq₁)).2
    obtain ⟨M₂⟩ := (Classical.epsilon_spec (hex q₂ hq₂)).2
    exact hne (forms_eq_of_orbit A hp hp5 hlt hq hq₁ hq₂ M₁ M₂ horb)
  · intro q hqm
    obtain ⟨M⟩ := (Classical.epsilon_spec (hex q hqm)).2
    refine le_trans (Finset.card_le_card (t := Finset.univ.filter fun u : (ZMod p)ˣ =>
      u ^ autOrderForm (Int.toNat (4 * (p : ℤ) - t ^ 2)) q = 1) ?_)
      (IsCyclic.card_pow_eq_one_le (autOrderForm_pos _ q))
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, stab_pow_eq_one A hp hp5 hlt hq hqm M hu⟩

/-- **DA7.** A term of `CMDeuringCompleteDatum p` at every prime `p ≥ 5`. -/
theorem cmDeuringCompleteDatum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : CMDeuringCompleteDatum p :=
  ⟨fun t ht => deuringLiftAt p hp5 t ht⟩

/-- **DA7.** Deuring's count at every trace of the Hasse range and the law of `Δ`, at every prime
`p ≥ 5`. -/
theorem lawAt_of_prime_ge_five (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ LawAt p :=
  lawAt_of_cmDeuringCompleteDatum p hp5 (cmDeuringCompleteDatum p hp5)

end

end Aperanton.DeuringLiftAtEveryTrace

#print axioms Aperanton.DeuringLiftAtEveryTrace.exists_model
#print axioms Aperanton.DeuringLiftAtEveryTrace.scaling_comm
#print axioms Aperanton.DeuringLiftAtEveryTrace.forms_eq_of_orbit
#print axioms Aperanton.DeuringLiftAtEveryTrace.stab_pow_eq_one
#print axioms Aperanton.DeuringLiftAtEveryTrace.deuringLiftAt
#print axioms Aperanton.DeuringLiftAtEveryTrace.cmDeuringCompleteDatum
#print axioms Aperanton.DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five
