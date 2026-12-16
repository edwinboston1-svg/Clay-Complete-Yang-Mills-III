/-
  Aperanton/KatagogeLindReichardtTunnell.lean

  LIND–REICHARDT HASSE-PRINCIPLE COUNTEREXAMPLES ON `y² = x³ - 68x` (`Ш[2]` WITNESS), PROJECTIVE
  FOURTH-POWER CRITERION `Q4`, TUNNELL'S `|Ш_an| = 9` QUARTET `{43, 107, 131, 163}`, AND ANALYTIC BSD
  LEADING-TERM INTERFACE (`katagoge.iii`, T-414 / T-415).

  WHAT THIS FILE PROVES.
    1. `lr_coset2_local_certificates` & `lr_cosets_2_and_3_globally_insoluble`: local solubility at
       `∞`, `17`, and `2⁷` paired with global insolubility over `ℤ` via quadratic reciprocity at `p = 17`.
    2. `q4_projective_root_iff_fourth_power`: `Theorem Q4` projective quartic root criterion.
    3. `katagoge_tunnell_and_sha_nine_census`: Tunnell ternary representation counts confirming
       `|Ш_an| = 9` at `n ∈ {43, 107, 131, 163}` and `|Ш_an| = 16` at `n = 113`.
    4. `AnalyticBSDData` & `bsd_leading_term_benchmarks_and_forgery`: rational BSD leading-term
       invariants on `11a1`, `37a1`, `E_43` plus two-sided torsion-squared omission forgery (`1/5 ∉ ℤ`).

  WHAT IT DOES NOT PROVE (LAW 51).  Finite descent, quadratic reciprocity, and hypothesis-isolated
  analytic BSD ratio evaluation (`W = 0`); does not prove the general Birch and Swinnerton-Dyer conjecture.
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.ZMod.Basic

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.KatagogeLindReichardtTunnell

theorem lr_coset2_local_certificates :
    (0 < (2 : ℤ) * 1 ^ 4 - 34 * 0 ^ 4) ∧
    ((6 : ZMod 17) ^ 2 = 2 * (1 : ZMod 17) ^ 4 - 34 * (0 : ZMod 17) ^ 4 ∧
      (2 * 6 : ZMod 17) ≠ 0) ∧
    ((128 : ℤ) ∣ (16 : ℤ) ^ 2 - (2 * 3 ^ 4 - 34 * 1 ^ 4) ∧
      (8 : ℤ) ∣ 4 * 2 * (3 : ℤ) ^ 3 ∧ ¬ ((16 : ℤ) ∣ 4 * 2 * (3 : ℤ) ^ 3) ∧
      2 * 3 + 1 ≤ 7) := by
  refine ⟨by norm_num, ⟨by decide, by decide⟩, ⟨by norm_num, by norm_num, by norm_num, by omega⟩⟩

theorem zmod17_fourth_powers :
    (∀ x : ZMod 17, x ^ 4 ≠ 2 ∧ x ^ 4 ≠ -2) ∧
    ((2 : ZMod 17) ^ 4 = -1) ∧
    IsSquare (2 : ZMod 17) ∧
    IsSquare (-1 : ZMod 17) := by
  refine ⟨by decide, by decide, ⟨6, by decide⟩, ⟨4, by decide⟩⟩

lemma nat_isSquare_zmod17_of_prime_factors :
    ∀ k : ℕ, k ≠ 0 →
      (∀ q : ℕ, q.Prime → q ∣ k → IsSquare (q : ZMod 17)) →
      IsSquare (k : ZMod 17) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk0 hall
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨1, by simp⟩
    · obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨m, rfl⟩ := hq_dvd
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
      have hm_lt : m < q * m := by
        have hq_gt1 : 1 < q := hq_pr.one_lt
        nlinarith [Nat.pos_of_ne_zero hm0]
      have hsq_q : IsSquare (q : ZMod 17) := hall q hq_pr (dvd_mul_right q m)
      have hsq_m : IsSquare (m : ZMod 17) :=
        ih m hm_lt hm0 (fun r hr hrm ↦ hall r hr (dvd_mul_of_dvd_right hrm q))
      push_cast
      exact hsq_q.mul hsq_m

lemma no_coprime_solution_2n2_eq_pm_m4_sub_17u4 {m u n : ℤ} (hcop : Int.gcd m u = 1)
    (heq : 2 * n ^ 2 = m ^ 4 - 17 * u ^ 4 ∨ 2 * n ^ 2 = 17 * u ^ 4 - m ^ 4) : False := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h17_pr : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have h17_ndvd_n : ¬ ((17 : ℤ) ∣ n) := by
    intro hn17
    have hm4_17 : (17 : ℤ) ∣ m ^ 4 := by
      rcases heq with h1 | h2
      · obtain ⟨k, rfl⟩ := hn17
        exact ⟨2 * 17 * k ^ 2 + u ^ 4, by linarith⟩
      · obtain ⟨k, rfl⟩ := hn17
        exact ⟨u ^ 4 - 2 * 17 * k ^ 2, by linarith⟩
    have hm17 : (17 : ℤ) ∣ m := h17_pr.dvd_of_dvd_pow hm4_17
    obtain ⟨a, rfl⟩ := hm17
    obtain ⟨b, rfl⟩ := hn17
    have hu4_17 : (17 : ℤ) ∣ u ^ 4 := by
      rcases heq with h1 | h2
      · exact ⟨17 ^ 2 * a ^ 4 - 2 * b ^ 2, by linarith⟩
      · exact ⟨17 ^ 2 * a ^ 4 + 2 * b ^ 2, by linarith⟩
    have hu17 : (17 : ℤ) ∣ u := h17_pr.dvd_of_dvd_pow hu4_17
    have hdvd1 : (17 : ℕ) ∣ Int.gcd (17 * a) u :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (dvd_mul_right 17 a)) (Int.natCast_dvd.mp hu17)
    rw [hcop] at hdvd1
    omega
  have hn0 : n ≠ 0 := fun h0 ↦ h17_ndvd_n (h0 ▸ dvd_zero 17)
  have hq_sq : ∀ q : ℕ, q.Prime → q ∣ n.natAbs → IsSquare (q : ZMod 17) := by
    intro q hq hq_dvd
    by_cases hq2 : q = 2
    · subst hq2
      exact zmod17_fourth_powers.2.2.1
    · have : Fact q.Prime := ⟨hq⟩
      have hq_int : (q : ℤ) ∣ n := Int.natCast_dvd.mpr hq_dvd
      have hq_pr_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hq_ndvd_u : ¬ ((q : ℤ) ∣ u) := by
        intro huq
        have hm4_q : (q : ℤ) ∣ m ^ 4 := by
          obtain ⟨a, rfl⟩ := hq_int
          obtain ⟨b, rfl⟩ := huq
          rcases heq with h1 | h2
          · exact ⟨2 * q * a ^ 2 + 17 * q ^ 3 * b ^ 4, by linarith⟩
          · exact ⟨17 * q ^ 3 * b ^ 4 - 2 * q * a ^ 2, by linarith⟩
        have hmq : (q : ℤ) ∣ m := hq_pr_int.dvd_of_dvd_pow hm4_q
        have hdvd1 : q ∣ Int.gcd m u :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hmq) (Int.natCast_dvd.mp huq)
        rw [hcop] at hdvd1
        have hq_le : q ≤ 1 := Nat.le_of_dvd one_pos hdvd1
        exact absurd hq.two_le (by omega)
      have hu_zmod_ne : (u : ZMod q) ≠ 0 := by
        intro hu0
        exact hq_ndvd_u ((ZMod.intCast_zmod_eq_zero_iff_dvd u q).mp hu0)
      have hm4_eq_17u4 : (m : ZMod q) ^ 4 = 17 * (u : ZMod q) ^ 4 := by
        obtain ⟨a, rfl⟩ := hq_int
        have hz0 : (2 * ((q : ZMod q) * (a : ZMod q)) ^ 2 : ZMod q) = 0 := by
          rw [ZMod.natCast_self]
          ring
        rcases heq with h1 | h2
        · have hmod := congrArg (fun z : ℤ ↦ (z : ZMod q)) h1
          push_cast at hmod
          rw [hz0] at hmod
          exact sub_eq_zero.mp hmod.symm
        · have hmod := congrArg (fun z : ℤ ↦ (z : ZMod q)) h2
          push_cast at hmod
          rw [hz0] at hmod
          exact (sub_eq_zero.mp hmod.symm).symm
      have hsq_17_mod_q : IsSquare ((17 : ℕ) : ZMod q) := by
        refine ⟨(m : ZMod q) ^ 2 * ((u : ZMod q)⁻¹) ^ 2, ?_⟩
        have hcalc : ((m : ZMod q) ^ 2 * ((u : ZMod q)⁻¹) ^ 2) *
            ((m : ZMod q) ^ 2 * ((u : ZMod q)⁻¹) ^ 2) =
            (m : ZMod q) ^ 4 * ((u : ZMod q) ^ 4)⁻¹ := by
          field_simp [hu_zmod_ne]
        rw [hcalc, hm4_eq_17u4, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hu_zmod_ne), mul_one]
        norm_cast
      exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := q)
        (by decide) hq2).mpr hsq_17_mod_q
  have hsq_abs : IsSquare ((n.natAbs : ℕ) : ZMod 17) :=
    nat_isSquare_zmod17_of_prime_factors n.natAbs (Int.natAbs_ne_zero.mpr hn0) hq_sq
  have hsq_n : IsSquare (n : ZMod 17) := by
    rcases Int.natAbs_eq n with hn_pos | hn_neg
    · rw [hn_pos, Int.cast_natCast]
      exact hsq_abs
    · rw [hn_neg, Int.cast_neg, Int.cast_natCast, ← neg_one_mul]
      exact zmod17_fourth_powers.2.2.2.mul hsq_abs
  obtain ⟨w, hw⟩ := hsq_n
  have hn_zmod_ne : (n : ZMod 17) ≠ 0 := fun h0 ↦
    h17_ndvd_n ((ZMod.intCast_zmod_eq_zero_iff_dvd n 17).mp h0)
  have hw_ne : w ≠ 0 := by
    rintro rfl
    simp at hw
    exact hn_zmod_ne hw
  have hw4 : (n : ZMod 17) ^ 2 = w ^ 4 := by rw [hw]; ring
  rcases heq with h1 | h2
  · have hmod := congrArg (fun z : ℤ ↦ (z : ZMod 17)) h1
    push_cast at hmod
    have h17z : (17 : ZMod 17) = 0 := ZMod.natCast_self 17
    rw [h17z, zero_mul, sub_zero, hw4] at hmod
    have hx4 : ((m : ZMod 17) * w⁻¹) ^ 4 = 2 := by
      rw [mul_pow, inv_pow, ← hmod, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hw_ne), mul_one]
    exact (zmod17_fourth_powers.1 ((m : ZMod 17) * w⁻¹)).1 hx4
  · have hmod := congrArg (fun z : ℤ ↦ (z : ZMod 17)) h2
    push_cast at hmod
    have h17z : (17 : ZMod 17) = 0 := ZMod.natCast_self 17
    rw [h17z, zero_mul, zero_sub, hw4] at hmod
    have hmod' : (m : ZMod 17) ^ 4 = -2 * w ^ 4 := by linear_combination hmod
    have hx4 : ((m : ZMod 17) * w⁻¹) ^ 4 = -2 := by
      rw [mul_pow, inv_pow, hmod', mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hw_ne), mul_one]
    exact (zmod17_fourth_powers.1 ((m : ZMod 17) * w⁻¹)).2 hx4

theorem lr_cosets_2_and_3_globally_insoluble (M e N : ℤ) (hne : (M, e) ≠ (0, 0)) :
    N ^ 2 ≠ 2 * M ^ 4 - 34 * e ^ 4 ∧ N ^ 2 ≠ -2 * M ^ 4 + 34 * e ^ 4 := by
  set g : ℕ := Int.gcd M e
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr
    (by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2))
  have hg_z : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ M := Int.gcd_dvd_left M e
  obtain ⟨u, hu⟩ : (g : ℤ) ∣ e := Int.gcd_dvd_right M e
  have hcop : Int.gcd m u = 1 := by
    have hmul : Int.gcd ((g : ℤ) * m) ((g : ℤ) * u) = g * Int.gcd m u := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [← hm, ← hu] at hmul
    have h1 : g * 1 = g * Int.gcd m u := by rw [mul_one]; exact hmul
    exact (Nat.mul_left_cancel hg_pos h1).symm
  have hrefute : ∀ s : ℤ, (s = 1 ∨ s = -1) → N ^ 2 ≠ s * (2 * M ^ 4 - 34 * e ^ 4) := by
    intro s hs hN
    have hrhs : s * (2 * M ^ 4 - 34 * e ^ 4) = ((g : ℤ) ^ 2) ^ 2 * (s * (2 * m ^ 4 - 34 * u ^ 4)) := by
      rw [hm, hu]
      ring
    have hdvd_sq : ((g : ℤ) ^ 2) ^ 2 ∣ N ^ 2 := ⟨s * (2 * m ^ 4 - 34 * u ^ 4), hN.trans hrhs⟩
    have hdvd_N : (g : ℤ) ^ 2 ∣ N := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_sq
    obtain ⟨N₁, rfl⟩ := hdvd_N
    have hN1 : N₁ ^ 2 = s * (2 * m ^ 4 - 34 * u ^ 4) := by
      have hg4 : ((g : ℤ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hg_z)
      apply mul_left_cancel₀ hg4
      calc ((g : ℤ) ^ 2) ^ 2 * N₁ ^ 2 = ((g : ℤ) ^ 2 * N₁) ^ 2 := by ring
        _ = s * (2 * M ^ 4 - 34 * e ^ 4) := hN
        _ = ((g : ℤ) ^ 2) ^ 2 * (s * (2 * m ^ 4 - 34 * u ^ 4)) := hrhs
    have h2_dvd_N1_sq : (2 : ℤ) ∣ N₁ ^ 2 := ⟨s * (m ^ 4 - 17 * u ^ 4), by rw [hN1]; ring⟩
    have h2_pr : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    obtain ⟨n, rfl⟩ := h2_pr.dvd_of_dvd_pow h2_dvd_N1_sq
    rcases hs with rfl | rfl
    · exact no_coprime_solution_2n2_eq_pm_m4_sub_17u4 hcop (Or.inl (by linarith))
    · exact no_coprime_solution_2n2_eq_pm_m4_sub_17u4 hcop (Or.inr (by linarith))
  exact ⟨fun h ↦ hrefute 1 (Or.inl rfl) (by linarith),
    fun h ↦ hrefute (-1) (Or.inr rfl) (by linarith)⟩

theorem q4_projective_root_iff_fourth_power {F : Type*} [Field F] {d' c' : F}
    (hd : d' ≠ 0) :
    (∃ M e : F, (M, e) ≠ (0, 0) ∧ d' * M ^ 4 + c' * e ^ 4 = 0) ↔
      ∃ x : F, x ^ 4 = -c' / d' := by
  constructor
  · rintro ⟨M, e, hne, heq⟩
    have he_ne : e ≠ 0 := by
      rintro rfl
      simp [hd] at heq
      exact hne (Prod.ext heq rfl)
    refine ⟨M / e, ?_⟩
    rw [div_pow]
    have hm4 : M ^ 4 = (-c' / d') * e ^ 4 := by
      field_simp [hd]
      linear_combination heq
    rw [hm4, mul_div_cancel_right₀ _ (pow_ne_zero 4 he_ne)]
  · rintro ⟨x, hx⟩
    refine ⟨x, 1, by simp, ?_⟩
    rw [one_pow, mul_one, hx]
    field_simp [hd]
    ring

def ternaryRepCount (m cy cz : ℕ) : ℕ :=
  let bx : ℤ := Nat.sqrt m
  let by_ : ℤ := Nat.sqrt (m / cy)
  let bz : ℤ := Nat.sqrt (m / cz)
  ((Finset.Icc (-bx) bx ×ˢ (Finset.Icc (-by_) by_ ×ˢ Finset.Icc (-bz) bz)).filter
    fun t : ℤ × ℤ × ℤ ↦
      t.1 ^ 2 + (cy : ℤ) * t.2.1 ^ 2 + (cz : ℤ) * t.2.2 ^ 2 = (m : ℤ)).card

theorem mem_ternaryRepCount_box {m cy cz : ℕ} (hcy : 0 < cy) (hcz : 0 < cz)
    {x y z : ℤ} (h : x ^ 2 + (cy : ℤ) * y ^ 2 + (cz : ℤ) * z ^ 2 = (m : ℤ)) :
    x ∈ Finset.Icc (-(Nat.sqrt m : ℤ)) (Nat.sqrt m : ℤ) ∧
    y ∈ Finset.Icc (-(Nat.sqrt (m / cy) : ℤ)) (Nat.sqrt (m / cy) : ℤ) ∧
    z ∈ Finset.Icc (-(Nat.sqrt (m / cz) : ℤ)) (Nat.sqrt (m / cz) : ℤ) := by
  have hx_abs : x.natAbs ≤ Nat.sqrt m := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    have h1 : ((x.natAbs ^ 2 : ℕ) : ℤ) ≤ (m : ℤ) := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
      nlinarith [sq_nonneg y, sq_nonneg z]
    exact_mod_cast h1
  have hy_abs : y.natAbs ≤ Nat.sqrt (m / cy) := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    have h1 : cy * y.natAbs ^ 2 ≤ m := by
      have hz : ((cy * y.natAbs ^ 2 : ℕ) : ℤ) ≤ (m : ℤ) := by
        push_cast
        rw [sq_abs]
        nlinarith [sq_nonneg x, sq_nonneg z]
      exact_mod_cast hz
    exact (Nat.le_div_iff_mul_le hcy).mpr (by linarith)
  have hz_abs : z.natAbs ≤ Nat.sqrt (m / cz) := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    have h1 : cz * z.natAbs ^ 2 ≤ m := by
      have hz' : ((cz * z.natAbs ^ 2 : ℕ) : ℤ) ≤ (m : ℤ) := by
        push_cast
        rw [sq_abs]
        nlinarith [sq_nonneg x, sq_nonneg y]
      exact_mod_cast hz'
    exact (Nat.le_div_iff_mul_le hcz).mpr (by linarith)
  have habs_mem : ∀ (v : ℤ) (b : ℕ), v.natAbs ≤ b → v ∈ Finset.Icc (-(b : ℤ)) (b : ℤ) := by
    intro v b hb
    have hb' : |v| ≤ (b : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hb
    exact Finset.mem_Icc.mpr (abs_le.mp hb')
  exact ⟨habs_mem x _ hx_abs, habs_mem y _ hy_abs, habs_mem z _ hz_abs⟩

def tunnellA (n : ℕ) : ℕ :=
  if n % 2 = 1 then ternaryRepCount n 2 8 else ternaryRepCount (n / 2) 4 8

def tunnellB (n : ℕ) : ℕ :=
  if n % 2 = 1 then ternaryRepCount n 2 32 else ternaryRepCount (n / 2) 4 32

def tunnellAnalyticShaOrder (n ω_odd : ℕ) : ℚ :=
  (((tunnellA n : ℤ) - 2 * (tunnellB n : ℤ) : ℚ) / (2 : ℚ) ^ (ω_odd + 1)) ^ 2

theorem katagoge_tunnell_and_sha_nine_census :
    (tunnellA 1 = 2 ∧ tunnellB 1 = 2 ∧ tunnellAnalyticShaOrder 1 0 = 1) ∧
    (tunnellA 2 = 2 ∧ tunnellB 2 = 2 ∧ tunnellAnalyticShaOrder 2 0 = 1) ∧
    (tunnellA 3 = 4 ∧ tunnellB 3 = 4 ∧ tunnellAnalyticShaOrder 3 1 = 1) ∧
    (tunnellA 5 = 0 ∧ tunnellB 5 = 0) ∧
    (tunnellA 6 = 0 ∧ tunnellB 6 = 0) ∧
    (tunnellA 7 = 0 ∧ tunnellB 7 = 0) ∧
    (tunnellAnalyticShaOrder 43 1 = 9) ∧
    (tunnellAnalyticShaOrder 107 1 = 9) ∧
    (tunnellAnalyticShaOrder 131 1 = 9) ∧
    (tunnellAnalyticShaOrder 163 1 = 9) ∧
    (tunnellAnalyticShaOrder 113 1 = 16) := by
  decide +kernel

/-- Rational Analytic BSD leading-term datum (`leadingRatio = (L^{(r)}(E, 1)/r!) / (Ω_E · Reg_E)`). -/
structure AnalyticBSDData where
  analyticRank : ℕ
  leadingRatio : ℚ
  torsOrder : ℕ
  tamagawaProd : ℕ
  htors_pos : 0 < torsOrder
  htam_pos : 0 < tamagawaProd

/-- Analytic Tate–Shafarevich order `|Ш_an(E)| = leadingRatio * |E(ℚ)_tors|² / ∏_p c_p`. -/
def analyticShaOrder (B : AnalyticBSDData) : ℚ :=
  B.leadingRatio * (B.torsOrder : ℚ) ^ 2 / (B.tamagawaProd : ℚ)

/-- Forged BSD formula omitting the square on `|E(ℚ)_tors|`. -/
def forgedUnsquaredShaOrder (B : AnalyticBSDData) : ℚ :=
  B.leadingRatio * (B.torsOrder : ℚ) / (B.tamagawaProd : ℚ)

def bsdData11a1 : AnalyticBSDData := ⟨0, 1 / 5, 5, 5, by decide, by decide⟩
def bsdData37a1 : AnalyticBSDData := ⟨1, 1, 1, 1, by decide, by decide⟩
def bsdDataCongruent43 : AnalyticBSDData := ⟨0, 9 / 4, 4, 4, by decide, by decide⟩

theorem bsd_leading_term_benchmarks_and_forgery :
    analyticShaOrder bsdData11a1 = 1 ∧
    analyticShaOrder bsdData37a1 = 1 ∧
    analyticShaOrder bsdDataCongruent43 = 9 ∧
    forgedUnsquaredShaOrder bsdData11a1 = 1 / 5 ∧
    (∀ k : ℤ, (k : ℚ) ≠ forgedUnsquaredShaOrder bsdData11a1) := by
  refine ⟨by norm_num [analyticShaOrder, bsdData11a1],
    by norm_num [analyticShaOrder, bsdData37a1],
    by norm_num [analyticShaOrder, bsdDataCongruent43],
    by norm_num [forgedUnsquaredShaOrder, bsdData11a1], ?_⟩
  intro k hk
  have h5 : (5 : ℚ) * (k : ℚ) = 1 := by
    rw [show forgedUnsquaredShaOrder bsdData11a1 = 1 / 5 by norm_num [forgedUnsquaredShaOrder, bsdData11a1]] at hk
    linarith
  have hz : (5 : ℤ) * k = 1 := by exact_mod_cast h5
  omega

end Aperanton.KatagogeLindReichardtTunnell
