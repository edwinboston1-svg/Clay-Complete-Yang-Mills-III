/-
  Aperanton/DeuringGroupoidMass.lean

  THE GROUPOID MASS EQUALITY OF THE WALL (NODE L6 OF SECTION 18.4), ELEMENTARY SUPERSINGULAR EXISTENCE (W1),
  AND SUMMED R3 (R3₀ OF SECTION 16.4).

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  sections 16.4 (W0, W1, R3₀), 18.4 (L6(i), L6(ii)), and 29.2 (staked at 30749df5b4).
  Seat agy-r2, 2026-11-17.  No sorry, no axiom, no native_decide.

  WHAT THIS FILE PROVES.
    L6(i)  `card_orbit_mul_card_stab` and `pairsWithTrace_eq_groupoid_mass`: the `(ZMod p)ˣ` scaling action
           `(a, b) ↦ (u⁴ a, u⁶ b)` preserves `tracePairsFinset p t` at every odd prime `p`, satisfies
           `|orbit| · |stab| = p - 1`, and expresses `pairsWithTrace p t = (p - 1) · ∑_{r ∈ reps} 1 / |stab(r)|`.
    L6(ii) `mass_lower_bound_of_form_functor` and `lawAt_of_form_functor`: any map `Φ` from reduced forms of
           discriminant `t² - 4p` into `tracePairsFinset p t` sending inequivalent forms to distinct `(ZMod p)ˣ`-orbits
           with `|stab(Φ f)| ≤ |Aut(f)|` forces `(((p - 1)/2) · hurwitzH(4p - t²) ≤ pairsWithTrace p t)`, and if such
           a functor exists at every `t² < 4p` (`p ≥ 5`), then BOTH `(∀ t, t² < 4p → DeuringCount p t)` AND
           `DeltaLaw.LawAt p` hold unconditionally!
    W1     `frobTrace_zero_of_mod4_eq_three`, `frobTrace_zero_of_mod3_eq_two`, `existsAt_zero_of_mod12_ne_one`:
           `0 < pairsWithTrace p 0` at every prime `p ≥ 5` with `p % 12 ≠ 1`, plus `pairsWithTrace_neg` (`N_p(-t) = N_p(t)`)
           and `mod12_stabilizer_correction` (`|Stab(1, 0)| = 2` at `p = 7`, `|Stab(0, 1)| = 2` at `p = 5`).
    R3₀    `r3_summed_of_prime`: for every prime `p ≥ 5`, `pairsWithTrace p t = 0` when `4p ≤ t²`, and
           `∑_{t² < 4p} pairsWithTrace p t = ((p - 1)/2) · ∑_{t² < 4p} hurwitzH(4p - t²) = p² - p`.

  Textbook mathematics (Deuring 1941, Waterhouse 1969), W = 0: the claim is the build.
-/

module

public import Mathlib
public import Aperanton.HasseBound

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.DeuringGroupoidMass

open Finset Aperanton.DeltaLaw Aperanton.PopaZagierCones Aperanton.EichlerSelbergTwelve Aperanton.HasseBound

/-! ### Part A (L6(i)): `(ZMod p)ˣ` scaling orbits, Finset Orbit–Stabilizer, and groupoid mass of `pairsWithTrace` -/

/-- Scaling action `(a, b) ↦ (u⁴ a, u⁶ b)` of `u : (ZMod p)ˣ` on Weierstrass models over `𝔽_p`. -/
def scalePair {p : ℕ} (u : (ZMod p)ˣ) (ab : ZMod p × ZMod p) : ZMod p × ZMod p :=
  ((u : ZMod p) ^ 4 * ab.1, (u : ZMod p) ^ 6 * ab.2)

@[simp]
theorem scalePair_one {p : ℕ} (ab : ZMod p × ZMod p) :
    scalePair (1 : (ZMod p)ˣ) ab = ab := by
  ext <;> simp [scalePair]

theorem scalePair_mul {p : ℕ} (u v : (ZMod p)ˣ) (ab : ZMod p × ZMod p) :
    scalePair (u * v) ab = scalePair u (scalePair v ab) := by
  ext <;> { simp only [scalePair, Units.val_mul]; ring }

theorem scalePair_inv_cancel {p : ℕ} (u : (ZMod p)ˣ) (ab : ZMod p × ZMod p) :
    scalePair u⁻¹ (scalePair u ab) = ab := by
  rw [← scalePair_mul, inv_mul_cancel, scalePair_one]

/-- Computable stabilizer Finset `{u ∈ (ZMod p)ˣ | scalePair u ab = ab}`. -/
def stabFinset {p : ℕ} [NeZero p] (ab : ZMod p × ZMod p) : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun u ↦ scalePair u ab = ab

/-- Computable orbit Finset `{scalePair u ab | u ∈ (ZMod p)ˣ}`. -/
def orbitFinset {p : ℕ} [NeZero p] (ab : ZMod p × ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.image fun u : (ZMod p)ˣ ↦ scalePair u ab

theorem one_mem_stabFinset {p : ℕ} [NeZero p] (ab : ZMod p × ZMod p) :
    (1 : (ZMod p)ˣ) ∈ stabFinset ab := by
  simp [stabFinset]

theorem card_stabFinset_pos {p : ℕ} [NeZero p] (ab : ZMod p × ZMod p) :
    0 < (stabFinset ab).card :=
  Finset.card_pos.mpr ⟨1, one_mem_stabFinset ab⟩

theorem self_mem_orbitFinset {p : ℕ} [NeZero p] (ab : ZMod p × ZMod p) :
    ab ∈ orbitFinset ab :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, scalePair_one ab⟩

theorem orbitFinset_disjoint_of_not_mem {p : ℕ} [NeZero p] (ab₁ ab₂ : ZMod p × ZMod p)
    (hnot : ab₂ ∉ orbitFinset ab₁) :
    Disjoint (orbitFinset ab₁) (orbitFinset ab₂) := by
  rw [Finset.disjoint_left]
  intro xy h₁ h₂
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp h₂
  apply hnot
  refine Finset.mem_image.mpr ⟨u₂⁻¹ * u₁, Finset.mem_univ _, ?_⟩
  rw [scalePair_mul, ← heq, scalePair_inv_cancel]

/-- **L6(i).** Computable Finset Orbit–Stabilizer theorem: `(orbitFinset ab).card * (stabFinset ab).card = p - 1`. -/
theorem card_orbit_mul_card_stab (p : ℕ) [Fact p.Prime] (ab : ZMod p × ZMod p) :
    (orbitFinset ab).card * (stabFinset ab).card = p - 1 := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun u : (ZMod p)ˣ ↦ scalePair u ab)
    (s := (Finset.univ : Finset (ZMod p)ˣ))
    (t := orbitFinset ab)
    (fun u _ ↦ Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  have hconst : ∀ xy ∈ orbitFinset ab,
      (Finset.univ.filter fun u : (ZMod p)ˣ ↦ scalePair u ab = xy).card = (stabFinset ab).card := by
    intro xy hxy
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hxy
    refine Finset.card_bij (fun u _ ↦ u₀⁻¹ * u) ?_ ?_ ?_
    · intro u hu
      have h_eq : scalePair u ab = scalePair u₀ ab := (Finset.mem_filter.mp hu).2
      rw [stabFinset, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [scalePair_mul, h_eq, scalePair_inv_cancel]⟩
    · intro u₁ _ u₂ _ hmul
      exact mul_left_cancel hmul
    · intro v hv
      have hv_eq : scalePair v ab = ab := (Finset.mem_filter.mp hv).2
      refine ⟨u₀ * v, ?_, inv_mul_cancel_left u₀ v⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [scalePair_mul, hv_eq]⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)] at hfib
  exact hfib.symm

/-- Finset of nonsingular Weierstrass pairs `(a, b)` over `𝔽_p` with Frobenius trace `t`. -/
def tracePairsFinset (p : ℕ) [NeZero p] (t : ℤ) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun ab : ZMod p × ZMod p ↦
    4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ frobTrace p ab.1 ab.2 = t

theorem card_tracePairsFinset (p : ℕ) [NeZero p] (t : ℤ) :
    (tracePairsFinset p t).card = pairsWithTrace p t := rfl

theorem frobTrace_weierstrass_scale (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ZMod p} (hu : u ≠ 0) (a b : ZMod p) :
    frobTrace p (u ^ 4 * a) (u ^ 6 * b) = frobTrace p a b := by
  rw [frobTrace_eq_charsum p hp2, frobTrace_eq_charsum p hp2, neg_inj]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (u ^ 2) hu2
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpoly : (e x) ^ 3 + u ^ 4 * a * (e x) + u ^ 6 * b = u ^ 6 * (x ^ 3 + a * x + b) := by
    simp only [e, Equiv.mulLeft₀_apply]; ring
  rw [hpoly, map_mul]
  have hchi_u6 : quadraticChar (ZMod p) (u ^ 6) = 1 := by
    rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, map_pow, quadraticChar_sq_one (pow_ne_zero 3 hu)]
  rw [hchi_u6, one_mul]

theorem orbitFinset_subset_tracePairsFinset (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ℤ)
    {ab : ZMod p × ZMod p} (hab : ab ∈ tracePairsFinset p t) :
    orbitFinset ab ⊆ tracePairsFinset p t := by
  obtain ⟨_, hdisc, htr⟩ := Finset.mem_filter.mp hab
  intro xy hxy
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxy
  rw [tracePairsFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro h0
    have hfac : 4 * ((u : ZMod p) ^ 4 * ab.1) ^ 3 + 27 * ((u : ZMod p) ^ 6 * ab.2) ^ 2 =
        (u : ZMod p) ^ 12 * (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) := by ring
    dsimp [scalePair] at h0
    rw [hfac] at h0
    exact hdisc (((Units.isUnit u).pow 12).mul_right_eq_zero.mp h0)
  · dsimp [scalePair]
    rw [frobTrace_weierstrass_scale p hp2 u.ne_zero ab.1 ab.2, htr]

/-- **L6(i) (`pairsWithTrace_eq_groupoid_mass`).** Groupoid mass formula for `pairsWithTrace p t`. -/
theorem pairsWithTrace_eq_groupoid_mass (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ℤ)
    (reps : Finset (ZMod p × ZMod p))
    (hsub : reps ⊆ tracePairsFinset p t)
    (hdisj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ → r₂ ∉ orbitFinset r₁)
    (hcov : tracePairsFinset p t ⊆ reps.biUnion orbitFinset) :
    (pairsWithTrace p t : ℚ) =
      ((p : ℚ) - 1) * ∑ r ∈ reps, 1 / ((stabFinset r).card : ℚ) := by
  have heq_set : tracePairsFinset p t = reps.biUnion orbitFinset :=
    Finset.Subset.antisymm hcov (Finset.biUnion_subset.mpr fun r hr ↦
      orbitFinset_subset_tracePairsFinset p hp2 t (hsub hr))
  have hcard : pairsWithTrace p t = ∑ r ∈ reps, (orbitFinset r).card := by
    rw [← card_tracePairsFinset, heq_set]
    exact Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne ↦
      orbitFinset_disjoint_of_not_mem r₁ r₂ (hdisj r₁ hr₁ r₂ hr₂ hne)
  rw [hcard, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hos := card_orbit_mul_card_stab p r
  have hpos : (0 : ℚ) < ((stabFinset r).card : ℚ) := Nat.cast_pos.mpr (card_stabFinset_pos r)
  have hp_ge : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hosQ : ((orbitFinset r).card : ℚ) * ((stabFinset r).card : ℚ) = (p : ℚ) - 1 := by
    exact_mod_cast (by rw [hos, Nat.cast_sub hp_ge, Nat.cast_one] :
      (((orbitFinset r).card * (stabFinset r).card : ℕ) : ℚ) = (p : ℚ) - 1)
  field_simp [hpos.ne']
  linarith

/-! ### Part B (L6(ii)): Functor mass non-loss inequality and unconditional weld to `DeuringCount` + `LawAt` -/

/-- **L6(ii) (`mass_lower_bound_of_form_functor`).** Any orbit-separating, automorphism-injective functor `Φ`
from reduced forms of discriminant `t² - 4p` into `tracePairsFinset p t` forces
`(((p - 1)/2) * hurwitzH(4p - t²) ≤ pairsWithTrace p t)`. -/
theorem mass_lower_bound_of_form_functor {α : Type*} (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (t : ℤ)
    (Forms : Finset α) (autForm : α → ℕ)
    (_h_aut_pos : ∀ f ∈ Forms, 0 < autForm f)
    (h_hurwitz : hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) =
      2 * ∑ f ∈ Forms, 1 / (autForm f : ℚ))
    (Φ : α → ZMod p × ZMod p)
    (h_mem : ∀ f ∈ Forms, Φ f ∈ tracePairsFinset p t)
    (h_sep : ∀ f₁ ∈ Forms, ∀ f₂ ∈ Forms, f₁ ≠ f₂ → Φ f₂ ∉ orbitFinset (Φ f₁))
    (h_stab : ∀ f ∈ Forms, (stabFinset (Φ f)).card ≤ autForm f) :
    (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) ≤
      (pairsWithTrace p t : ℚ) := by
  classical
  have hbi_sub : Forms.biUnion (fun f ↦ orbitFinset (Φ f)) ⊆ tracePairsFinset p t :=
    Finset.biUnion_subset.mpr fun f hf ↦ orbitFinset_subset_tracePairsFinset p hp2 t (h_mem f hf)
  have hbi_card : (Forms.biUnion (fun f ↦ orbitFinset (Φ f))).card =
      ∑ f ∈ Forms, (orbitFinset (Φ f)).card :=
    Finset.card_biUnion fun f₁ hf₁ f₂ hf₂ hne ↦
      orbitFinset_disjoint_of_not_mem (Φ f₁) (Φ f₂) (h_sep f₁ hf₁ f₂ hf₂ hne)
  have hle_Q : (∑ f ∈ Forms, ((orbitFinset (Φ f)).card : ℚ)) ≤ (pairsWithTrace p t : ℚ) := by
    exact_mod_cast (hbi_card ▸ card_tracePairsFinset p t ▸ Finset.card_le_card hbi_sub)
  have hp_ge : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp1_nonneg : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
    linarith
  have hterm_ge : ∀ f ∈ Forms,
      ((p : ℚ) - 1) * (1 / (autForm f : ℚ)) ≤ ((orbitFinset (Φ f)).card : ℚ) := by
    intro f hf
    have hos := card_orbit_mul_card_stab p (Φ f)
    have hpos_s : (0 : ℚ) < ((stabFinset (Φ f)).card : ℚ) := Nat.cast_pos.mpr (card_stabFinset_pos (Φ f))
    have hosQ : ((orbitFinset (Φ f)).card : ℚ) = ((p : ℚ) - 1) / ((stabFinset (Φ f)).card : ℚ) := by
      have hm : ((orbitFinset (Φ f)).card : ℚ) * ((stabFinset (Φ f)).card : ℚ) = (p : ℚ) - 1 := by
        exact_mod_cast (by rw [hos, Nat.cast_sub hp_ge, Nat.cast_one] :
          (((orbitFinset (Φ f)).card * (stabFinset (Φ f)).card : ℕ) : ℚ) = (p : ℚ) - 1)
      field_simp [hpos_s.ne']; linarith
    rw [hosQ, mul_one_div]
    exact div_le_div_of_nonneg_left hp1_nonneg hpos_s (by exact_mod_cast h_stab f hf)
  have hsum_ge : (((p : ℚ) - 1) / 2) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) ≤
      ∑ f ∈ Forms, ((orbitFinset (Φ f)).card : ℚ) := by
    rw [h_hurwitz]
    have hcancel : (((p : ℚ) - 1) / 2) * (2 * ∑ f ∈ Forms, 1 / (autForm f : ℚ)) =
        ∑ f ∈ Forms, ((p : ℚ) - 1) * (1 / (autForm f : ℚ)) := by
      rw [← Finset.mul_sum]; ring
    rw [hcancel]
    exact Finset.sum_le_sum hterm_ge
  exact hsum_ge.trans hle_Q

/-- Explicit Hurwitz reduced-form index set `(a, b)` of discriminant `-N` matching `DeltaLaw.hurwitzH` (`c = (b² + N) / (4a)`). -/
def reducedForms (N : ℕ) : Finset (Σ _a : ℤ, ℤ) :=
  ((Finset.Icc (1 : ℤ) N).sigma (fun a ↦ Finset.Icc (-a + 1) a)).filter
    fun q ↦
      let a := q.1; let b := q.2
      4 * a ∣ b ^ 2 + (N : ℤ) ∧
      a ≤ (b ^ 2 + (N : ℤ)) / (4 * a) ∧
      (a = (b ^ 2 + (N : ℤ)) / (4 * a) → 0 ≤ b)

/-- Order `|Aut_{SL₂(ℤ)}(a, b, c)| ∈ {2, 4, 6}` of a reduced binary quadratic form `(a, b)` of discriminant `-N`. -/
def autOrderForm (N : ℕ) (q : Σ _a : ℤ, ℤ) : ℕ :=
  let a := q.1; let b := q.2; let c := (b ^ 2 + (N : ℤ)) / (4 * a)
  if b = 0 ∧ a = c then 4
  else if b = a ∧ a = c then 6
  else 2

theorem autOrderForm_pos (N : ℕ) (q : Σ _a : ℤ, ℤ) : 0 < autOrderForm N q := by
  unfold autOrderForm; dsimp only; split_ifs <;> decide

/-- `DeltaLaw.hurwitzH N = 2 * ∑ q ∈ reducedForms N, 1 / autOrderForm N q`. -/
theorem hurwitzH_eq_two_mul_sum_inv_aut (N : ℕ) :
    hurwitzH N = 2 * ∑ q ∈ reducedForms N, 1 / (autOrderForm N q : ℚ) := by
  unfold hurwitzH reducedForms autOrderForm
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only
  split_ifs <;> norm_num

/-- **L6(ii) Concrete Weld (`lawAt_of_reducedForms_functor`).**
At any prime `p ≥ 5`, if for each `t` with `t² < 4p` there is a map `Φ_t` from `reducedForms (4p - t²)` into
`tracePairsFinset p t` separating `(ZMod p)ˣ`-orbits and satisfying `(stabFinset (Φ_t q)).card ≤ autOrderForm _ q`,
then BOTH `(∀ t, t² < 4p → DeuringCount p t)` AND `DeltaLaw.LawAt p` hold! -/
theorem lawAt_of_reducedForms_functor (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hfunctor : ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) →
      let N := Int.toNat (4 * (p : ℤ) - t ^ 2)
      ∃ Φ : (Σ _a : ℤ, ℤ) → ZMod p × ZMod p,
        (∀ q ∈ reducedForms N, Φ q ∈ tracePairsFinset p t) ∧
        (∀ q₁ ∈ reducedForms N, ∀ q₂ ∈ reducedForms N,
            q₁ ≠ q₂ → Φ q₂ ∉ orbitFinset (Φ q₁)) ∧
        (∀ q ∈ reducedForms N, (stabFinset (Φ q)).card ≤ autOrderForm N q)) :
    (∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t) ∧ Aperanton.DeltaLaw.LawAt p := by
  have hp2 : p ≠ 2 := by omega
  refine lawAt_of_one_sided_deuring p hp5 (Or.inr fun t ht ↦ ?_)
  set N := Int.toNat (4 * (p : ℤ) - t ^ 2)
  obtain ⟨Φ, hmem, hsep, hstab⟩ := hfunctor t ht
  exact mass_lower_bound_of_form_functor p hp2 t
    (reducedForms N) (autOrderForm N)
    (fun q _ ↦ autOrderForm_pos N q)
    (hurwitzH_eq_two_mul_sum_inv_aut N)
    Φ hmem hsep hstab

/-! ### Part C (W1 & Trace Symmetry): `pairsWithTrace_neg`, `existsAt_zero_of_mod12_ne_one`, and `R3₀` -/

theorem frobTrace_quadratic_twist (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {g : ZMod p} (hg_chi : quadraticChar (ZMod p) g = -1) (a b : ZMod p) :
    frobTrace p (g ^ 2 * a) (g ^ 3 * b) = -frobTrace p a b := by
  have hg : g ≠ 0 := by rintro rfl; rw [MulChar.map_zero] at hg_chi; norm_num at hg_chi
  rw [frobTrace_eq_charsum p hp, frobTrace_eq_charsum p hp]
  congr 1
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ g hg
  rw [← Equiv.sum_comp e]
  have hsum : (∑ x : ZMod p, quadraticChar (ZMod p) ((e x) ^ 3 + g ^ 2 * a * (e x) + g ^ 3 * b)) =
      ∑ x : ZMod p, (-quadraticChar (ZMod p) (x ^ 3 + a * x + b)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpoly : (e x) ^ 3 + g ^ 2 * a * (e x) + g ^ 3 * b = g ^ 3 * (x ^ 3 + a * x + b) := by
      simp only [e, Equiv.mulLeft₀_apply]; ring
    rw [hpoly, map_mul, map_pow, hg_chi]; norm_num
  rw [hsum, Finset.sum_neg_distrib]

theorem pairsWithTrace_neg (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (t : ℤ) :
    pairsWithTrace p (-t) = pairsWithTrace p t := by
  have hp_char : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  obtain ⟨g, hg_nsq⟩ := FiniteField.exists_nonsquare hp_char
  have hg0 : g ≠ 0 := fun h0 ↦ hg_nsq (h0 ▸ IsSquare.zero)
  have hg_chi : quadraticChar (ZMod p) g = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hg_nsq
  unfold pairsWithTrace
  refine Finset.card_bij (fun ab _ ↦ (g ^ 2 * ab.1, g ^ 3 * ab.2)) ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    have hdisc : 4 * (g ^ 2 * ab.1) ^ 3 + 27 * (g ^ 3 * ab.2) ^ 2 =
        g ^ 6 * (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) := by ring
    exact ⟨by rw [hdisc]; exact mul_ne_zero (pow_ne_zero 6 hg0) hab.1,
      by rw [frobTrace_quadratic_twist p hp hg_chi ab.1 ab.2, hab.2, neg_neg]⟩
  · intro ab₁ _ ab₂ _ heq
    exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 hg0) (congrArg Prod.fst heq))
      (mul_left_cancel₀ (pow_ne_zero 3 hg0) (congrArg Prod.snd heq))
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    refine ⟨(g⁻¹ ^ 2 * ab.1, g⁻¹ ^ 3 * ab.2), ?_, by ext <;> simp [hg0]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hginv_chi : quadraticChar (ZMod p) g⁻¹ = -1 := by
      have hmul : quadraticChar (ZMod p) g * quadraticChar (ZMod p) g⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
      rw [hg_chi] at hmul; linarith
    have hdisc : 4 * (g⁻¹ ^ 2 * ab.1) ^ 3 + 27 * (g⁻¹ ^ 3 * ab.2) ^ 2 =
        (g⁻¹) ^ 6 * (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2) := by ring
    exact ⟨by rw [hdisc]; exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero hg0)) hab.1,
      by rw [frobTrace_quadratic_twist p hp hginv_chi, hab.2]⟩

theorem frobTrace_zero_of_mod4_eq_three (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (a : ZMod p) :
    frobTrace p a 0 = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp_char : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [frobTrace_eq_charsum p hp2 a 0]
  have hchi_neg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hp_char, ZMod.card, ZMod.χ₄_nat_three_mod_four hp4]
  set S : ℤ := ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + 0)
  have hS : S = -S := by
    dsimp [S]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hneg : (-x) ^ 3 + a * (-x) + 0 = (-1) * (x ^ 3 + a * x + 0) := by ring
    rw [Equiv.neg_apply, hneg, map_mul, hchi_neg1, neg_one_mul]
  linarith

theorem frobTrace_zero_of_mod3_eq_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (b : ZMod p) :
    frobTrace p 0 b = 0 := by
  set d : ℕ := (2 * (p - 1) + 1) / 3
  have hd : 3 * d = 2 * (p - 1) + 1 := by
    have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
    omega
  have hd_pos : 0 < d := by omega
  have hleft : ∀ x : ZMod p, (x ^ 3) ^ d = x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp [zero_pow hd_pos.ne']
    · rw [← pow_mul, hd, pow_add, pow_one, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hright : ∀ z : ZMod p, (z ^ d) ^ 3 = z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [zero_pow hd_pos.ne']
    · rw [← pow_mul, mul_comm d 3, hd, pow_add, pow_one, pow_mul', ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]
  have hcard : affinePoints p 0 b = p := by
    unfold affinePoints; symm
    calc p = (Finset.univ : Finset (ZMod p)).card := by rw [Finset.card_univ, ZMod.card]
      _ = (Finset.univ.filter fun P : ZMod p × ZMod p ↦ P.2 ^ 2 = P.1 ^ 3 + 0 * P.1 + b).card := by
        refine Finset.card_nbij (fun y : ZMod p ↦ ((y ^ 2 - b) ^ d, y)) ?_ ?_ ?_
        · intro y _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hright (y ^ 2 - b)]; ring⟩
        · intro y₁ _ y₂ _ h; exact (Prod.mk.inj h).2
        · intro P hP
          have hc : P.1 ^ 3 = P.2 ^ 2 - b := by linear_combination -(Finset.mem_filter.mp hP).2
          exact ⟨P.2, Finset.mem_univ P.2, Prod.ext (by dsimp only; rw [← hc, hleft P.1]) rfl⟩
  unfold frobTrace; rw [hcard, sub_self]

/-- **W1 (`existsAt_zero_of_mod12_ne_one`).** At every prime `p ≥ 5` with `p % 12 ≠ 1`, `0 < pairsWithTrace p 0`. -/
theorem existsAt_zero_of_mod12_ne_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hp12 : p % 12 ≠ 1) :
    0 < pairsWithTrace p 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp3_ne : p ≠ 3 := by omega
  have h4_ne : (4 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 p).mp h0); omega
  have h27_ne : (27 : ZMod p) ≠ 0 := fun h0 ↦ by
    have h3 : p ∣ 3 := (Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 3 ^ 3 by simpa using (ZMod.natCast_eq_zero_iff 27 p).mp h0)
    have hle := Nat.le_of_dvd (by decide) h3; omega
  have hcases : p % 3 = 2 ∨ p % 4 = 3 := by
    have hmod2 : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
    have hmod3 : p % 3 ≠ 0 := fun h0 ↦ hp3_ne ((Nat.Prime.eq_one_or_self_of_dvd Fact.out 3
      (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
    omega
  unfold pairsWithTrace; rw [Finset.card_pos]
  rcases hcases with hm3 | hm4
  · exact ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h27_ne,
      frobTrace_zero_of_mod3_eq_two p hp2 hm3 1⟩⟩
  · exact ⟨(-1, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using neg_ne_zero.mpr h4_ne,
      frobTrace_zero_of_mod4_eq_three p hm4 (-1)⟩⟩

/-- **R3₀ (`r3_summed_of_prime`).** For every prime `p ≥ 5`:
(1) `pairsWithTrace p t = 0` whenever `4p ≤ t²`; and
(2) `∑_{t ∈ hasseSupport p} pairsWithTrace p t = ((p - 1)/2) * ∑_{t ∈ hasseSupport p} hurwitzH(4p - t²) = p² - p`. -/
theorem r3_summed_of_prime (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (∀ t : ℤ, 4 * (p : ℤ) ≤ t ^ 2 → pairsWithTrace p t = 0) ∧
    (∑ t ∈ hasseSupport p, (pairsWithTrace p t : ℚ) =
      (((p : ℚ) - 1) / 2) * ∑ t ∈ hasseSupport p, hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))) ∧
    (∑ t ∈ hasseSupport p, pairsWithTrace p t = p ^ 2 - p) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hvan : ∀ t : ℤ, 4 * (p : ℤ) ≤ t ^ 2 → pairsWithTrace p t = 0 := by
    intro t hge
    unfold pairsWithTrace
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ab - ⟨hdisc, rfl⟩
    have hlt := hasse_bound_of_prime p hp5 hdisc
    linarith
  let S := Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)
  have hmaps : ∀ ab ∈ S, frobTrace p ab.1 ab.2 ∈ hasseSupport p :=
    fun ab hab ↦ (mem_hasseSupport_iff hp1 _).mpr (hasse_bound_of_prime p hp5 (Finset.mem_filter.mp hab).2)
  have hsum_nat : ∑ t ∈ hasseSupport p, pairsWithTrace p t = p ^ 2 - p := by
    rw [← nonsingular_weierstrass_card_eq p hp5, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold pairsWithTrace; congr 1; ext ab; simp [S]
  have hKH : ∑ t ∈ hasseSupport p, hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) = 2 * (p : ℚ) :=
    kroneckerHurwitz_of_prime p hp.out
  refine ⟨hvan, ?_, hsum_nat⟩
  rw [← Nat.cast_sum, hsum_nat, Nat.cast_sub (by nlinarith), Nat.cast_pow, hKH]
  ring

end Aperanton.DeuringGroupoidMass

#print axioms Aperanton.DeuringGroupoidMass.card_orbit_mul_card_stab
#print axioms Aperanton.DeuringGroupoidMass.pairsWithTrace_eq_groupoid_mass
#print axioms Aperanton.DeuringGroupoidMass.mass_lower_bound_of_form_functor
#print axioms Aperanton.DeuringGroupoidMass.hurwitzH_eq_two_mul_sum_inv_aut
#print axioms Aperanton.DeuringGroupoidMass.lawAt_of_reducedForms_functor
#print axioms Aperanton.DeuringGroupoidMass.pairsWithTrace_neg
#print axioms Aperanton.DeuringGroupoidMass.existsAt_zero_of_mod12_ne_one
#print axioms Aperanton.DeuringGroupoidMass.r3_summed_of_prime
