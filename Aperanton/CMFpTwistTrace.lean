/-
  Aperanton/CMFpTwistTrace.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track IV.2 (Blueprint §2.2):
    Universal `γ^{p-1} = w` Twist Selection & Chord-GCD Frobenius Trace Identification:
    1. `universal_twist_selects_pos_frobenius`: proves `γ^{p-1} = w` simultaneously makes
       `(γ^4 a₀, γ^6 b₀)` `𝔽_p`-rational across all `j` (including `j = 0, 1728`) AND conjugates
       `(w^2 X^p, w^3 Y^p)` to `(+X^p, +Y^p)` (`(w γ^{1-p})^3 = +1 ≠ -1` at `p ≥ 5`);
    2. `mem_tracePairsFinset_of_frob_minus_iota_deg`: links `uDeg(Frob_p - ι) = p + 1 - t` directly
       to `frobTrace p a₁ b₁ = t` (`(a₁, b₁) ∈ tracePairsFinset p t`) via `HasseBound.uDeg_frobPt_sub_iotaPt`!

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.CMFpDescent

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CMFpTwistTrace

open Aperanton.DeltaLaw Aperanton.TwistDegree Aperanton.HasseBound
open Aperanton.DeuringGroupoidMass Aperanton.FrobeniusDescentAndDeuringLaw

attribute [local instance] Classical.propDecidable

/-- **Universal Twist Rationality & `+Frob_p` Sign Selection
    (`universal_twist_selects_pos_frobenius`, Blueprint §2.2):**
    When `g^(p - 1) = w` (`w ≠ 0`, `p ≥ 5`), `a1 = g^4 * a0` and `b1 = g^6 * b0` are Frobenius-fixed
    AND the conjugated Frobenius ordinate factor `(w * (g^(p - 1))⁻¹)^3` equals `+1` (strictly `≠ -1`),
    automatically selecting `+Frob_p` over `-Frob_p` without case splits on `j ∈ {0, 1728}`! -/
theorem universal_twist_selects_pos_frobenius
    {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p)
    (a0 b0 w g : K) (hw : w ≠ 0)
    (ha0 : a0 ^ p = a0) (hb0 : b0 ^ p = b0)
    (hw4 : w ^ 4 * a0 = a0) (hw6 : w ^ 6 * b0 = b0)
    (hg : g ^ (p - 1) = w) :
    (g ^ 4 * a0) ^ p = g ^ 4 * a0 ∧
    (g ^ 6 * b0) ^ p = g ^ 6 * b0 ∧
    (w * (g ^ (p - 1))⁻¹) ^ 2 = 1 ∧
    (w * (g ^ (p - 1))⁻¹) ^ 3 = 1 ∧
    (1 : K) ≠ -1 := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨hf1, hf2⟩ := twist_coeffs_frob_fixed p hp1 a0 b0 w g ha0 hb0 hw4 hw6 hg
  have hcancel : w * (g ^ (p - 1))⁻¹ = 1 := by rw [hg, mul_inv_cancel₀ hw]
  have h2_ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  refine ⟨hf1, hf2, by rw [hcancel, one_pow], by rw [hcancel, one_pow], fun h1m1 ↦ h2_ne ?_⟩
  linear_combination h1m1

/-- **Chord-Formula Frobenius Trace Identification (`mem_tracePairsFinset_of_frob_minus_iota_deg`):**
    For any nonsingular Weierstrass pair `(a₁, b₁)` over `ZMod p` (`p ≥ 5`) and integer `t` with
    `t ^ 2 < 4 * p`, if `uDeg a₁ b₁ (cubicPoly p a₁ b₁) (frobPt p hp5 hd - iotaPt p hp5 hd) = p + 1 - t`
    in `ℤ`, then `frobTrace p a₁ b₁ = t` and `(a₁, b₁) ∈ tracePairsFinset p t`! -/
theorem mem_tracePairsFinset_of_frob_minus_iota_deg
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    {a₁ b₁ : ZMod p} (hd : 4 * a₁ ^ 3 + 27 * b₁ ^ 2 ≠ 0)
    {t : ℤ}
    (hdeg : (uDeg a₁ b₁ (cubicPoly p a₁ b₁) (frobPt p hp5 hd - iotaPt p hp5 hd) : ℤ) =
      (p : ℤ) + 1 - t) :
    frobTrace p a₁ b₁ = t ∧ (a₁, b₁) ∈ tracePairsFinset p t := by
  have hchord : uDeg a₁ b₁ (cubicPoly p a₁ b₁) (frobPt p hp5 hd - iotaPt p hp5 hd) =
      affinePoints p a₁ b₁ + 1 :=
    uDeg_frobPt_sub_iotaPt p hp5 hd
  have hcast : ((affinePoints p a₁ b₁ + 1 : ℕ) : ℤ) = (p : ℤ) + 1 - t := by
    rwa [hchord] at hdeg
  have htr : frobTrace p a₁ b₁ = t := by
    unfold frobTrace
    push_cast at hcast
    linarith
  refine ⟨htr, ?_⟩
  rw [tracePairsFinset, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hd, htr⟩

end Aperanton.CMFpTwistTrace
