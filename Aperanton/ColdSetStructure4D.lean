/-
  Aperanton/ColdSetStructure4D.lean -- ΨΥΧΡΟΤΗΣ (`psychrotes` / `psyr_`), THE COLDNESS:
    the set of cold couplings of the four-dimensional swap defect, measured.
    1. The coupling-Lipschitz constant of `log Z` and of `swapDefect4D` (`192 d L⁴`).
    2. One-link translation: the Haar mean of a plaquette weight is its Haar integral; it vanishes
       for the character of every gauge carrier; `1 ≤ Z ≤ cosh(|β| d P)`; the second-order bound
       `swapDefect4D ≤ (48 d L⁴ β)²` for every carrier.
    3. Doubly exponential decay along the doublings of a cold side; persistence of a cold box
       under a change of the coupling.
    4. The cold set of a carrier: the side-one interval `β ≤ 1/(430 d)`, quantitative openness
       (radius `1/(1638400 d N⁴)`), the structure of a first non-cold coupling, and the
       equivalence of coldness on a ray with a bounded cold side.
    5. Wilson's SU(2) theory (fundamental character): the same with numerals
       (`384 N⁴`, `9216 N⁸ β²`, `β ≤ 1/859`, `1/(3276800 N⁴)`).

  Serves: `DOCS/III-PSYCHROTES-THE-COLD-SET.md`.
  What the module holds:
    Every statement here holds for EVERY `CompactNonAbelianGaugeCarrier`, whatever the carrier.
    The cold set is open with an explicit radius, and it contains `(-∞, 1/(430 d)]`.  A first
    non-cold coupling, where there is one, is approached with the cold side diverging at least like    
    `(βc - β)^(-1/4)`.  Root 1333 proves that the zeros of the partition functions of the    
    doubling boxes arrive at such a coupling, and that every coupling is cold at some side where  
    those zeros keep away from every coupling; root 1331 proves cold boxes at unbounded        
    couplings from them.     
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.ClayYangMillsDefs

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.Psychrotes

open Filter Set Topology MeasureTheory
open Aperanton.LatticeGaugeModel4D

noncomputable section

/-! ## Section 1. The coupling-Lipschitz bound of the partition function and of the swap defect -/

/-- Pointwise comparison of the Boltzmann weights at two couplings. -/
lemma wilsonBoltzmann4D_le_exp_mul {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β β' : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β' U ≤
      Real.exp (|β' - β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))) * wilsonBoltzmann4D s β U := by
  have hcard : (Fintype.card (Plaquette4D N) : ℝ) = 6 * ∏ μ : Fin 4, (N μ : ℝ) := by
    rw [card_plaquette4D]
    push_cast
    rfl
  have hsum_abs : |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)| ≤
      (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B := by
    calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
        ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D N, B := Finset.sum_le_sum fun p _ ↦ hB _
      _ = (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set T : ℝ := ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)
  have h1 : (β' - β) * T ≤ |β' - β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) := by
    calc (β' - β) * T ≤ |(β' - β) * T| := le_abs_self _
      _ = |β' - β| * |T| := abs_mul _ _
      _ ≤ |β' - β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) :=
          mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
  have e1 : β' * T = (β' - β) * T + β * T := by ring
  have e2 : |β' - β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) =
      |β' - β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ)) := by ring
  linarith

/-- The partition function at `β'` is at most `exp(|β' - β| B P)` times the one at `β`
    (`P = 6 ∏ N_μ` plaquettes, `|s| ≤ B`). -/
theorem wilsonPartition4D_le_exp_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (β β' : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β' N ≤
      Real.exp (|β' - β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))) * wilsonPartition4D G s β N := by
  unfold wilsonPartition4D
  rw [← integral_const_mul]
  exact integral_mono
    (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β'))
    ((integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)).const_mul _)
    (fun U ↦ wilsonBoltzmann4D_le_exp_mul hB β β' U)

/-- `β ↦ log Z_N(β)` is Lipschitz with the constant `B · 6 ∏ N_μ`. -/
theorem abs_log_wilsonPartition4D_sub_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (β β' : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    |Real.log (wilsonPartition4D G s β' N) - Real.log (wilsonPartition4D G s β N)| ≤
      |β' - β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ)) := by
  have hpos := wilsonPartition4D_pos G hs β N
  have hpos' := wilsonPartition4D_pos G hs β' N
  have h1 := wilsonPartition4D_le_exp_mul hs hB β β' N
  have h2 := wilsonPartition4D_le_exp_mul hs hB β' β N
  rw [abs_sub_comm β β'] at h2
  have hl1 : Real.log (wilsonPartition4D G s β' N) ≤
      |β' - β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ)) + Real.log (wilsonPartition4D G s β N) := by
    have h := Real.log_le_log hpos' h1
    rwa [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h
  have hl2 : Real.log (wilsonPartition4D G s β N) ≤
      |β' - β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ)) + Real.log (wilsonPartition4D G s β' N) := by
    have h := Real.log_le_log hpos h2
    rwa [Real.log_mul (Real.exp_pos _).ne' hpos'.ne', Real.log_exp] at h
  rw [abs_le]
  constructor <;> linarith

/-- **The swap defect is Lipschitz in the coupling, with the constant `192 d L⁴`.** -/
theorem swapDefect4D_lipschitz {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (β β' : ℝ) (L : ℕ) :
    |swapDefect4D G (charPlaq G R) β' L - swapDefect4D G (charPlaq G R) β L| ≤
      192 * (d : ℝ) * (L : ℝ) ^ 4 * |β' - β| := by
  by_cases hL : 0 < L
  · have : NeZero L := ⟨hL.ne'⟩
    have hs := continuous_charPlaq G R
    have hB := abs_charPlaq_le_dim G R
    have hmax : |max β' 0 - max β 0| ≤ |β' - β| := abs_max_sub_max_le_abs β' β 0
    have hh := abs_log_wilsonPartition4D_sub_le hs hB (max β 0) (max β' 0) (boxHalf4D L)
    have hf := abs_log_wilsonPartition4D_sub_le hs hB (max β 0) (max β' 0) (boxFull4D L)
    have hprod_half : (∏ μ : Fin 4, (boxHalf4D L μ : ℝ)) = 8 * (L : ℝ) ^ 4 := by
      simp [Fin.prod_univ_four, boxHalf4D]
      ring
    have hprod_full : (∏ μ : Fin 4, (boxFull4D L μ : ℝ)) = 16 * (L : ℝ) ^ 4 := by
      simp [Fin.prod_univ_four, boxFull4D]
      ring
    rw [hprod_half] at hh
    rw [hprod_full] at hf
    have hstep : 192 * (d : ℝ) * (L : ℝ) ^ 4 * |max β' 0 - max β 0| ≤
        192 * (d : ℝ) * (L : ℝ) ^ 4 * |β' - β| :=
      mul_le_mul_of_nonneg_left hmax (by positivity)
    have ha := abs_le.mp hh
    have hb := abs_le.mp hf
    unfold swapDefect4D
    simp only [hL, ↓reduceDIte]
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hstep]
  · have hL0 : L = 0 := by omega
    subst hL0
    simp [swapDefect4D]

/-- `β ↦ swapDefect4D G (charPlaq G R) β L` is continuous (from the Lipschitz bound). -/
theorem continuous_swapDefect4D_charPlaq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (L : ℕ) :
    Continuous (fun β : ℝ ↦ swapDefect4D G (charPlaq G R) β L) := by
  have hK : (0 : ℝ) ≤ 192 * (d : ℝ) * (L : ℝ) ^ 4 := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (192 * (d : ℝ) * (L : ℝ) ^ 4))
    fun β' β ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact swapDefect4D_lipschitz R β β' L

/-! ## Section 2. One-link translation, plaquette means, and the second-order bound -/

open Classical in
/-- Left translation of the single link `e₀` by `c`. -/
def linkMul {G : Type*} [Mul G] {N : Fin 4 → ℕ} (e₀ : Link4D N) (c : G)
    (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if e = e₀ then c * U e else U e

/-- Translating one link preserves the product Haar measure. -/
lemma measurePreserving_linkMul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (c : G) :
    MeasurePreserving (linkMul e₀ c) (linkHaar4D G N) (linkHaar4D G N) := by
  classical
  have hf : ∀ e : Link4D N, MeasurePreserving (fun u : G ↦ if e = e₀ then c * u else u)
      (probHaar G) (probHaar G) := by
    intro e
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte]
      exact ⟨measurable_const_mul c, probHaar_mul_left G c⟩
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id _
  have h := MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
    (fun _ : Link4D N ↦ probHaar G) hf
  have heq : (fun (a : Link4D N → G) (i : Link4D N) ↦ if i = e₀ then c * a i else a i) =
      linkMul e₀ c := by
    funext a i
    unfold linkMul
    split_ifs <;> rfl
  rw [← heq]
  exact h

/-- On a torus whose side in the direction `ν` exceeds one, the shift in `ν` moves every site. -/
lemma shiftSite4D_ne_self {N : Fin 4 → ℕ} (x : Site4D N) (ν : Fin 4) (hν : 1 < N ν) :
    shiftSite4D x ν ≠ x := by
  intro h
  have h1 := congrFun h ν
  simp only [shiftSite4D, Function.update_self] at h1
  have : Fact (1 < N ν) := ⟨hν⟩
  have h2 : (1 : ZMod (N ν)) = 0 := by
    have h3 : x ν + 1 = x ν + 0 := by rw [add_zero]; exact h1
    exact add_left_cancel h3
  exact one_ne_zero h2

/-- Translating the first link of a plaquette translates its holonomy. -/
lemma plaquetteHolonomy4D_linkMul {G : Type*} [Group G] {N : Fin 4 → ℕ} (U : Link4D N → G)
    (c : G) (x : Site4D N) (μ ν : Fin 4) (hlt : μ < ν) (hx : shiftSite4D x ν ≠ x) :
    plaquetteHolonomy4D (linkMul (x, μ) c U) (x, ⟨(μ, ν), hlt⟩) =
      c * plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩) := by
  have hne : μ ≠ ν := ne_of_lt hlt
  have h2 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (x, μ) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have h3 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (x, μ) :=
    fun h ↦ hx (Prod.ext_iff.mp h).1
  have h4 : ((x, ν) : Link4D N) ≠ (x, μ) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  simp only [plaquetteHolonomy4D, linkMul, h2, h3, h4, ↓reduceIte]
  group

/-- The Haar mean over the links of `s (c * U_p)` does not depend on `c`, on every plaquette
    whose second direction has a side larger than one. -/
lemma integral_plaquette_translate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (c : G)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) :
    ∫ U : Link4D N → G, s (c * plaquetteHolonomy4D U p) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  have hmp := measurePreserving_linkMul (G := G) (N := N) (x, μ) c
  have hcont : Continuous (fun U : Link4D N → G ↦
      s (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩))) :=
    hs.comp (continuous_plaquetteHolonomy4D G _)
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩)))
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  have hflip : ∀ U : Link4D N → G,
      s (plaquetteHolonomy4D (linkMul (x, μ) c U) (x, ⟨(μ, ν), hlt⟩)) =
        s (c * plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩)) := fun U ↦ by
    rw [plaquetteHolonomy4D_linkMul U c x μ ν hlt (shiftSite4D_ne_self x ν hp)]
  simp_rw [hflip] at hmap
  exact hmap.symm

/-- **The plaquette holonomy is Haar distributed in the mean.**  On every plaquette whose second
    direction has a side larger than one, the Haar mean over the links of a continuous function
    of the holonomy is the Haar integral of the function over the group. -/
theorem integral_plaquette_eq_integral_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) :
    ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) =
      ∫ g : G, s g ∂(probHaar G) := by
  have hF : Continuous (fun q : G × (Link4D N → G) ↦ s (q.1 * plaquetteHolonomy4D q.2 p)) :=
    hs.comp (continuous_fst.mul ((continuous_plaquetteHolonomy4D G p).comp continuous_snd))
  have hint : Integrable
      (Function.uncurry fun (c : G) (U : Link4D N → G) ↦ s (c * plaquetteHolonomy4D U p))
      ((probHaar G).prod (linkHaar4D G N)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap := integral_integral_swap hint
  have h1 : ∀ c : G, ∫ U : Link4D N → G, s (c * plaquetteHolonomy4D U p) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) :=
    fun c ↦ integral_plaquette_translate hs c p hp
  have h2 : ∀ U : Link4D N → G, ∫ c : G, s (c * plaquetteHolonomy4D U p) ∂(probHaar G) =
      ∫ g : G, s g ∂(probHaar G) :=
    fun U ↦ integral_mul_right_eq_self (fun g : G ↦ s g) (plaquetteHolonomy4D U p)
  simp_rw [h1, h2] at hswap
  simpa using hswap

/-- The Haar integral of the real character of a subspace-irreducible representation of
    dimension at least two vanishes. -/
lemma integral_charPlaq_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (hd2 : 2 ≤ d)
    (R : ContUnitaryRep G d) (hR : IsSubspaceIrreducible R) :
    ∫ g : G, charPlaq G R g ∂(probHaar G) = 0 := by
  have hnequiv : ¬ IsEquivRep R (trivialContUnitaryRep G) := by
    rintro ⟨e_lin, _⟩
    have hcard := LinearEquiv.finrank_eq e_lin
    simp only [Module.finrank_fin_fun] at hcard
    omega
  have horth := schur_subspace_character_orthog R (trivialContUnitaryRep G)
    hR (trivialContUnitaryRep_isSubspaceIrreducible G) hnequiv
  have htriv_char : ∀ g : G, (trivialContUnitaryRep G).char g = 1 := by
    intro g
    simp [ContUnitaryRep.char, trivialContUnitaryRep, Matrix.trace]
  simp_rw [htriv_char, map_one, mul_one] at horth
  have hint_c : Integrable R.char (probHaar G) :=
    R.continuous_char.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint_c
  change (∫ x : G, Complex.reCLM (R.char x) ∂probHaar G) = 0
  rw [hre, horth]
  rfl

/-- **The plaquette means of a gauge carrier vanish.** -/
theorem carrier_plaquette_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p : Plaquette4D N) (hp : 1 < N p.2.1.2) :
    ∫ U : Link4D N → G, charPlaq G C.rep (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) = 0 := by
  rw [integral_plaquette_eq_integral_haar (continuous_charPlaq G C.rep) p hp]
  exact integral_charPlaq_eq_zero C.two_le_dim C.rep C.subspace_irred

/-- The chord of the exponential over `[-m, m]`. -/
lemma exp_le_chord {m y : ℝ} (hm : 0 < m) (hy : |y| ≤ m) :
    Real.exp y ≤ (Real.exp m + Real.exp (-m)) / 2 +
      y * ((Real.exp m - Real.exp (-m)) / (2 * m)) := by
  have hy' := abs_le.mp hy
  have ha : 0 ≤ (m - y) / (2 * m) := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (m + y) / (2 * m) := div_nonneg (by linarith) (by linarith)
  have hab : (m - y) / (2 * m) + (m + y) / (2 * m) = 1 := by
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ (-m)) (Set.mem_univ m) ha hb hab
  simp only [smul_eq_mul] at h
  have e : (m - y) / (2 * m) * (-m) + (m + y) / (2 * m) * m = y := by
    field_simp
    ring
  rw [e] at h
  have e2 : (m - y) / (2 * m) * Real.exp (-m) + (m + y) / (2 * m) * Real.exp m =
      (Real.exp m + Real.exp (-m)) / 2 + y * ((Real.exp m - Real.exp (-m)) / (2 * m)) := by
    field_simp
    ring
  linarith

/-- With vanishing plaquette means the Haar mean of the whole action sum vanishes. -/
lemma integral_action_eq_zero_of_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hmean : ∀ p : Plaquette4D N,
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) = 0) :
    ∫ U : Link4D N → G, ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)
      ∂(linkHaar4D G N) = 0 := by
  have hint : ∀ p ∈ (Finset.univ : Finset (Plaquette4D N)),
      Integrable (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) (linkHaar4D G N) :=
    fun p _ ↦ integrable_continuous_linkHaar4D G (hs.comp (continuous_plaquetteHolonomy4D G p))
  rw [integral_finsetSum _ hint]
  exact Finset.sum_eq_zero fun p _ ↦ hmean p

/-- With vanishing plaquette means the partition function is at least one. -/
theorem one_le_wilsonPartition4D_of_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hmean : ∀ p : Plaquette4D N,
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) = 0)
    (β : ℝ) : 1 ≤ wilsonPartition4D G s β N := by
  have hSc : Continuous (fun U : Link4D N → G ↦
      ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) :=
    continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hSint := integral_action_eq_zero_of_mean_zero hs N hmean
  have hi1 : Integrable (fun U : Link4D N → G ↦
      β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hSc)
  have hlow : ∫ U : Link4D N → G,
      (β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) + 1) ∂(linkHaar4D G N) = 1 := by
    rw [integral_add hi1 (integrable_const _), integral_const_mul, hSint]
    simp
  rw [← hlow]
  unfold wilsonPartition4D
  refine integral_mono
    (integrable_continuous_linkHaar4D G ((continuous_const.mul hSc).add continuous_const))
    (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β))
    fun U ↦ ?_
  unfold wilsonBoltzmann4D wilsonAction4D
  exact Real.add_one_le_exp _

/-- With vanishing plaquette means the partition function is at most `cosh (|β| B P)`. -/
theorem wilsonPartition4D_le_cosh_of_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hmean : ∀ p : Plaquette4D N,
      ∫ U : Link4D N → G, s (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) = 0)
    (β : ℝ) :
    wilsonPartition4D G s β N ≤ Real.cosh (|β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have hP0 : (0 : ℝ) ≤ 6 * ∏ μ : Fin 4, (N μ : ℝ) :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _)
  set P : ℝ := 6 * ∏ μ : Fin 4, (N μ : ℝ) with hPdef
  set m : ℝ := |β| * B * P with hmdef
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (abs_nonneg β) hB0) hP0
  have hcard : (Fintype.card (Plaquette4D N) : ℝ) = P := by
    rw [card_plaquette4D]
    push_cast
    rfl
  have hSc : Continuous (fun U : Link4D N → G ↦
      ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) :=
    continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)
  have hbound : ∀ U : Link4D N → G,
      |β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)| ≤ m := by
    intro U
    have hsum_abs : |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)| ≤ P * B := by
      calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D N, B := Finset.sum_le_sum fun p _ ↦ hB _
        _ = P * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [abs_mul]
    calc |β| * |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
        ≤ |β| * (P * B) := mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
      _ = m := by rw [hmdef]; ring
  have hSint := integral_action_eq_zero_of_mean_zero hs N hmean
  rcases hm0.eq_or_lt with hm | hm
  · have hz : ∀ U : Link4D N → G,
        β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) = 0 := fun U ↦
      abs_eq_zero.mp (le_antisymm ((hbound U).trans hm.symm.le) (abs_nonneg _))
    have hZ1 : wilsonPartition4D G s β N = 1 := by
      unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
      simp_rw [hz]
      simp
    rw [hZ1, ← hm]
    simp
  · have hpt : ∀ U : Link4D N → G, wilsonBoltzmann4D s β U ≤
        (Real.exp m + Real.exp (-m)) / 2 +
          (β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) *
            ((Real.exp m - Real.exp (-m)) / (2 * m)) := fun U ↦ exp_le_chord hm (hbound U)
    have hi2 : Integrable (fun U : Link4D N → G ↦
        (β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) *
          ((Real.exp m - Real.exp (-m)) / (2 * m))) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((continuous_const.mul hSc).mul continuous_const)
    have hint : ∫ U : Link4D N → G, ((Real.exp m + Real.exp (-m)) / 2 +
        (β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) *
          ((Real.exp m - Real.exp (-m)) / (2 * m))) ∂(linkHaar4D G N) =
        (Real.exp m + Real.exp (-m)) / 2 := by
      rw [integral_add (integrable_const _) hi2, integral_mul_const, integral_const_mul, hSint]
      simp
    calc wilsonPartition4D G s β N
        ≤ ∫ U : Link4D N → G, ((Real.exp m + Real.exp (-m)) / 2 +
          (β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)) *
            ((Real.exp m - Real.exp (-m)) / (2 * m))) ∂(linkHaar4D G N) :=
          integral_mono
            (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β))
            (integrable_continuous_linkHaar4D G
              (continuous_const.add ((continuous_const.mul hSc).mul continuous_const)))
            hpt
      _ = (Real.exp m + Real.exp (-m)) / 2 := hint
      _ = Real.cosh m := (Real.cosh_eq m).symm

/-- The second direction of every plaquette of the half box has a side larger than one. -/
lemma boxHalf4D_snd_gt_one {L : ℕ} (hL : 0 < L) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    1 < boxHalf4D L pq.1.2 := by
  obtain ⟨⟨μ, ν⟩, hlt⟩ := pq
  simp only at hlt
  have hν : ν ≠ 0 := fun h ↦ by
    subst h
    exact absurd hlt (Fin.not_lt_zero μ)
  fin_cases ν
  · exact absurd rfl hν
  all_goals (simp [boxHalf4D]; omega)

/-- The second direction of every plaquette of the full box has a side larger than one. -/
lemma boxFull4D_snd_gt_one {L : ℕ} (hL : 0 < L) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    1 < boxFull4D L pq.1.2 := by
  obtain ⟨⟨μ, ν⟩, hlt⟩ := pq
  fin_cases ν <;> simp [boxFull4D] <;> omega

/-- **The second-order bound of the swap defect, for every gauge carrier:**
    `A(β, L) ≤ (48 d L⁴ β)²` at `β ≥ 0`. -/
theorem carrier_defect_le_sq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    swapDefect4D G C.wilsonPlaq β L ≤ (48 * (d : ℝ) * (L : ℝ) ^ 4 * β) ^ 2 := by
  have : NeZero L := ⟨hL.ne'⟩
  have hs := continuous_charPlaq G C.rep
  have hB := abs_charPlaq_le_dim G C.rep
  have hprod_half : (∏ μ : Fin 4, (boxHalf4D L μ : ℝ)) = 8 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  have hup := wilsonPartition4D_le_cosh_of_mean_zero hs hB (boxHalf4D L)
    (fun p ↦ carrier_plaquette_mean_zero C p (boxHalf4D_snd_gt_one hL p.2)) β
  rw [hprod_half, abs_of_nonneg hβ] at hup
  have hlow := one_le_wilsonPartition4D_of_mean_zero hs (boxFull4D L)
    (fun p ↦ carrier_plaquette_mean_zero C p (boxFull4D_snd_gt_one hL p.2)) β
  have hZh_pos := wilsonPartition4D_pos G hs β (boxHalf4D L)
  set m : ℝ := β * (d : ℝ) * (6 * (8 * (L : ℝ) ^ 4)) with hmdef
  have hlogh : Real.log (wilsonPartition4D G (charPlaq G C.rep) β (boxHalf4D L)) ≤ m ^ 2 / 2 := by
    have h1 := Real.log_le_log hZh_pos (hup.trans (Real.cosh_le_exp_half_sq m))
    rwa [Real.log_exp] at h1
  have hlogf : 0 ≤ Real.log (wilsonPartition4D G (charPlaq G C.rep) β (boxFull4D L)) :=
    Real.log_nonneg hlow
  have hdef : swapDefect4D G C.wilsonPlaq β L =
      2 * Real.log (wilsonPartition4D G (charPlaq G C.rep) β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G (charPlaq G C.rep) β (boxFull4D L)) :=
    swapDefect4D_of_nonneg G (charPlaq G C.rep) hβ hL
  have hm_eq : m ^ 2 = (48 * (d : ℝ) * (L : ℝ) ^ 4 * β) ^ 2 := by
    rw [hmdef]
    ring
  rw [hdef]
  linarith

/-! ## Section 3. Abstract consequences of the doubling law -/

/-- Along the doublings of a cold side the defect decays doubly exponentially:
    `68 A(β, 2^k N) ≤ (17/20)^(2^k)`. -/
theorem dyadic_decay {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {β : ℝ} {N : ℕ}
    (h : A β N ≤ 1 / 80) (k : ℕ) :
    68 * A β (2 ^ k * N) ≤ (17 / 20 : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    linarith
  | succ k ih =>
    have h0 := IC.hA_nonneg β (2 ^ k * N)
    have hpow : (17 / 20 : ℝ) ^ (2 ^ k) ≤ 17 / 20 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero k two_ne_zero)
    have hle : A β (2 ^ k * N) ≤ 1 / 80 := by linarith
    have hd := IC.hdoub β (2 ^ k * N) hle
    have e : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
    rw [e]
    have hsq : (68 * A β (2 ^ k * N)) ^ 2 ≤ ((17 / 20 : ℝ) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    calc 68 * A β (2 * (2 ^ k * N)) ≤ 68 * (68 * A β (2 ^ k * N) ^ 2) := by linarith
      _ = (68 * A β (2 ^ k * N)) ^ 2 := by ring
      _ ≤ ((17 / 20 : ℝ) ^ (2 ^ k)) ^ 2 := hsq
      _ = (17 / 20 : ℝ) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]

/-- A cold box at `(β, N)` gives a cold box at `(β', 2N)` whenever the Lipschitz increment of the
    doubled side is at most the budget `3/1600 = 1/80 - 17/1600`. -/
theorem cold_persists_of_lipschitz {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) {K : ℝ}
    {β β' : ℝ} {N : ℕ} (hLip : |A β' (2 * N) - A β (2 * N)| ≤ K * |β' - β|)
    (hcold : A β N ≤ 1 / 80) (hstep : K * |β' - β| ≤ 3 / 1600) :
    A β' (2 * N) ≤ 1 / 80 := by
  have hd := IC.hdoub β N hcold
  have h0 := IC.hA_nonneg β N
  have hsq : (A β N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hcold 2
  have hsq' : (A β N) ^ 2 ≤ 1 / 6400 := by
    have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  have hup := (abs_le.mp hLip).2
  linarith

/-! ## Section 4. The cold set of a gauge carrier -/

section CarrierColdSet

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

/-- The cold set of a carrier: the couplings that are cold at some positive side. -/
def coldSet (C : CompactNonAbelianGaugeCarrier G d) : Set ℝ :=
  {β : ℝ | ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80}

/-- The defect of a carrier is Lipschitz in the coupling with the constant `192 d N⁴`. -/
theorem carrier_defect_lipschitz (C : CompactNonAbelianGaugeCarrier G d) (β β' : ℝ) (N : ℕ) :
    |swapDefect4D G C.wilsonPlaq β' N - swapDefect4D G C.wilsonPlaq β N| ≤
      192 * (d : ℝ) * (N : ℝ) ^ 4 * |β' - β| :=
  swapDefect4D_lipschitz C.rep β β' N

/-- The defect of a carrier is continuous in the coupling. -/
theorem carrier_defect_continuous (C : CompactNonAbelianGaugeCarrier G d) (N : ℕ) :
    Continuous (fun β : ℝ ↦ swapDefect4D G C.wilsonPlaq β N) :=
  continuous_swapDefect4D_charPlaq C.rep N

/-- Every coupling `β ≤ 1/(430 d)` is cold at the side one, for every carrier. -/
theorem carrier_cold_side_one (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hle : β ≤ 1 / (430 * (d : ℝ))) : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  rcases le_total β 0 with h | h
  · have hmax : swapDefect4D G C.wilsonPlaq β 1 = swapDefect4D G C.wilsonPlaq 0 1 := by
      unfold swapDefect4D
      simp [max_eq_right h]
    rw [hmax, swapDefect4D_beta_zero]
    norm_num
  · have h1 := carrier_defect_le_sq C h (L := 1) one_pos
    have hdβ : (d : ℝ) * β ≤ 1 / 430 := by
      have h2 := mul_le_mul_of_nonneg_left hle hd_pos.le
      have e : (d : ℝ) * (1 / (430 * (d : ℝ))) = 1 / 430 := by
        field_simp
      linarith
    have hx0 : (0 : ℝ) ≤ 48 * (d : ℝ) * ((1 : ℕ) : ℝ) ^ 4 * β := by positivity
    have hx1 : 48 * (d : ℝ) * ((1 : ℕ) : ℝ) ^ 4 * β ≤ 48 / 430 := by
      push_cast
      nlinarith
    have hsq : (48 * (d : ℝ) * ((1 : ℕ) : ℝ) ^ 4 * β) ^ 2 ≤ (48 / 430 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hx0 hx1 2
    have hnum : (48 / 430 : ℝ) ^ 2 ≤ 1 / 80 := by norm_num
    exact h1.trans (hsq.trans hnum)

/-- **Quantitative openness.**  A cold box `(β, N)` gives the cold box `(β', 2N)` for every `β'`
    with `1638400 d N⁴ |β' - β| ≤ 1`. -/
theorem carrier_cold_persists (C : CompactNonAbelianGaugeCarrier G d) {β β' : ℝ} {N : ℕ}
    (hcold : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (hstep : 1638400 * (d : ℝ) * (N : ℝ) ^ 4 * |β' - β| ≤ 1) :
    swapDefect4D G C.wilsonPlaq β' (2 * N) ≤ 1 / 80 := by
  have hLip := carrier_defect_lipschitz C β β' (2 * N)
  refine cold_persists_of_lipschitz C.interfaceICrit_swapDefect4D hLip hcold ?_
  push_cast
  nlinarith [abs_nonneg (β' - β)]

/-- Around a coupling cold at the side `N`, the closed interval of the radius
    `1/(1638400 d N⁴)` lies in the cold set. -/
theorem carrier_coldSet_ball (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} {N : ℕ}
    (hN : 0 < N) (hcold : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) {β' : ℝ}
    (hstep : 1638400 * (d : ℝ) * (N : ℝ) ^ 4 * |β' - β| ≤ 1) : β' ∈ coldSet C :=
  ⟨2 * N, by omega, carrier_cold_persists C hcold hstep⟩

/-- The cold set of a carrier is open (with the explicit radius above). -/
theorem carrier_isOpen_coldSet (C : CompactNonAbelianGaugeCarrier G d) : IsOpen (coldSet C) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  rw [Metric.isOpen_iff]
  rintro β ⟨N, hN, hcold⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < 1638400 * (d : ℝ) * (N : ℝ) ^ 4 := by positivity
  refine ⟨1 / (1638400 * (d : ℝ) * (N : ℝ) ^ 4), by positivity, fun β' hβ' ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hβ'
  refine carrier_coldSet_ball C hN hcold ?_
  have := (lt_div_iff₀ hpos).mp hβ'
  linarith [mul_comm (|β' - β|) (1638400 * (d : ℝ) * (N : ℝ) ^ 4)]

/-- **The structure of a first non-cold coupling.**  If some coupling is not cold, there is a
    LEAST non-cold coupling `βc > 1/(430 d)`; every smaller coupling is cold, no side is cold at
    `βc`, and a coupling `b < βc` that is cold at the side `N` has `1638400 d N⁴ (βc - b) > 1`:
    the cold side diverges at least like `(βc - b)^(-1/4)`. -/
theorem carrier_first_noncold (C : CompactNonAbelianGaugeCarrier G d) {β₁ : ℝ}
    (h : β₁ ∉ coldSet C) :
    ∃ βc : ℝ, βc ≤ β₁ ∧ 1 / (430 * (d : ℝ)) < βc ∧ βc ∉ coldSet C ∧
      (∀ b : ℝ, b < βc → b ∈ coldSet C) ∧
      (∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq βc N) ∧
      ∀ (b : ℝ) (N : ℕ), b < βc → 0 < N → swapDefect4D G C.wilsonPlaq b N ≤ 1 / 80 →
        1 < 1638400 * (d : ℝ) * (N : ℝ) ^ 4 * (βc - b) := by
  set S : Set ℝ := (coldSet C)ᶜ with hS
  have hclosed : IsClosed S := (carrier_isOpen_coldSet C).isClosed_compl
  have hne : S.Nonempty := ⟨β₁, h⟩
  have hbdd : BddBelow S := ⟨1 / (430 * (d : ℝ)), fun b hb ↦ by
    by_contra hlt
    push Not at hlt
    exact hb ⟨1, one_pos, carrier_cold_side_one C hlt.le⟩⟩
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  refine ⟨sInf S, csInf_le hbdd h, ?_, hmem, ?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    exact hmem ⟨1, one_pos, carrier_cold_side_one C hle⟩
  · intro b hb
    by_contra hnb
    exact absurd (csInf_le hbdd hnb) (not_le.mpr hb)
  · intro N hN
    by_contra hle
    push Not at hle
    exact hmem ⟨N, hN, hle⟩
  · intro b N hb hN hcold
    by_contra hle
    push Not at hle
    apply hmem
    refine carrier_coldSet_ball C hN hcold ?_
    rw [abs_of_pos (sub_pos.mpr hb)]
    exact hle

/-- On a ray `(-∞, B]` the couplings are all cold iff they are cold at uniformly bounded sides. -/
theorem carrier_cold_on_Iic_iff_bounded_side (C : CompactNonAbelianGaugeCarrier G d) (B : ℝ) :
    (∀ β : ℝ, β ≤ B → β ∈ coldSet C) ↔
      ∃ Nmax : ℕ, ∀ β : ℝ, β ≤ B →
        ∃ N : ℕ, 0 < N ∧ N ≤ Nmax ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := by
  have IC := C.interfaceICrit_swapDefect4D
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  constructor
  · intro hall
    let V : ℕ → Set ℝ := fun n ↦ {β : ℝ | swapDefect4D G C.wilsonPlaq β (n + 1) < 1 / 80}
    have hVopen : ∀ n, IsOpen (V n) := fun n ↦
      isOpen_lt (carrier_defect_continuous C (n + 1)) continuous_const
    have hcover : Set.Icc (0 : ℝ) B ⊆ ⋃ n, V n := by
      intro β hβ
      obtain ⟨N, hN, hcold⟩ := hall β hβ.2
      have hd := IC.hdoub β N hcold
      have h0 := IC.hA_nonneg β N
      have hsq : (swapDefect4D G C.wilsonPlaq β N) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
        pow_le_pow_left₀ h0 hcold 2
      have hlt : swapDefect4D G C.wilsonPlaq β (2 * N) < 1 / 80 := by
        have : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
        linarith
      refine Set.mem_iUnion.mpr ⟨2 * N - 1, ?_⟩
      have e : 2 * N - 1 + 1 = 2 * N := by omega
      change swapDefect4D G C.wilsonPlaq β (2 * N - 1 + 1) < 1 / 80
      rw [e]
      exact hlt
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover V hVopen hcover
    refine ⟨t.sup id + 1, fun β hβ ↦ ?_⟩
    rcases le_total β 0 with hneg | hpos
    · refine ⟨1, one_pos, by omega, carrier_cold_side_one C ?_⟩
      have : (0 : ℝ) ≤ 1 / (430 * (d : ℝ)) := by positivity
      linarith
    · have hmemU := ht ⟨hpos, hβ⟩
      simp only [Set.mem_iUnion, exists_prop] at hmemU
      obtain ⟨n, hn, hβn⟩ := hmemU
      have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
      exact ⟨n + 1, Nat.succ_pos n, by omega, le_of_lt hβn⟩
  · rintro ⟨Nmax, hN⟩ β hβ
    obtain ⟨N, hpos, _, hcold⟩ := hN β hβ
    exact ⟨N, hpos, hcold⟩

/-- **Coldness on a ray is a finite certificate.**  All couplings `β ≤ B` are cold iff there is
    a FINITE set of cold boxes `(β_i, N_i)` whose persistence intervals
    `1638400 d N_i⁴ |β - β_i| ≤ 1` cover `[0, B]`. -/
theorem carrier_cold_on_Iic_iff_finite_certificate (C : CompactNonAbelianGaugeCarrier G d)
    (B : ℝ) :
    (∀ β : ℝ, β ≤ B → β ∈ coldSet C) ↔
      ∃ F : Finset (ℝ × ℕ),
        (∀ q ∈ F, 0 < q.2 ∧ swapDefect4D G C.wilsonPlaq q.1 q.2 ≤ 1 / 80) ∧
        ∀ β : ℝ, 0 ≤ β → β ≤ B →
          ∃ q ∈ F, 1638400 * (d : ℝ) * (q.2 : ℝ) ^ 4 * |β - q.1| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := C.two_le_dim
    exact_mod_cast (by omega : 0 < d)
  constructor
  · intro hall
    have hchoice : ∀ β : Set.Icc (0 : ℝ) B,
        ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β.1 N ≤ 1 / 80 := fun β ↦ hall β.1 β.2.2
    choose Nf hNpos hNcold using hchoice
    have hrad : ∀ β : Set.Icc (0 : ℝ) B,
        (0 : ℝ) < 1638400 * (d : ℝ) * (Nf β : ℝ) ^ 4 := fun β ↦ by
      have hN : (0 : ℝ) < (Nf β : ℝ) := by exact_mod_cast hNpos β
      positivity
    let W : Set.Icc (0 : ℝ) B → Set ℝ := fun β ↦
      Metric.ball β.1 (1 / (1638400 * (d : ℝ) * (Nf β : ℝ) ^ 4))
    have hWopen : ∀ β, IsOpen (W β) := fun β ↦ Metric.isOpen_ball
    have hcover : Set.Icc (0 : ℝ) B ⊆ ⋃ β, W β := fun β hβ ↦
      Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, Metric.mem_ball_self (one_div_pos.mpr (hrad ⟨β, hβ⟩))⟩
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover W hWopen hcover
    classical
    refine ⟨t.image (fun β ↦ (β.1, Nf β)), ?_, ?_⟩
    · intro q hq
      obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hNpos β, hNcold β⟩
    · intro β h0 hB
      have hmemU := ht ⟨h0, hB⟩
      simp only [Set.mem_iUnion, exists_prop] at hmemU
      obtain ⟨β₀, hβ₀t, hβ₀⟩ := hmemU
      refine ⟨(β₀.1, Nf β₀), Finset.mem_image.mpr ⟨β₀, hβ₀t, rfl⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hβ₀
      have := (lt_div_iff₀ (hrad β₀)).mp hβ₀
      linarith [mul_comm (|β - β₀.1|) (1638400 * (d : ℝ) * (Nf β₀ : ℝ) ^ 4)]
  · rintro ⟨F, hF, hcov⟩ β hβ
    rcases le_total β 0 with hneg | hpos
    · refine ⟨1, one_pos, carrier_cold_side_one C ?_⟩
      have : (0 : ℝ) ≤ 1 / (430 * (d : ℝ)) := by positivity
      linarith
    · obtain ⟨q, hq, hstep⟩ := hcov β hpos hβ
      exact carrier_coldSet_ball C (hF q hq).1 (hF q hq).2 hstep

omit [T2Space G] [SecondCountableTopology G] in
/-- A coupling is cold iff the interface `InterfaceIBase` of `MassGapChain` is inhabited there. -/
theorem carrier_mem_coldSet_iff_interfaceIBase (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) :
    β ∈ coldSet C ↔ Nonempty (InterfaceIBase (swapDefect4D G C.wilsonPlaq) β) :=
  ⟨fun ⟨N, hN, h⟩ ↦ ⟨⟨N, hN, h⟩⟩, fun ⟨I⟩ ↦ ⟨I.L_ss, I.hL_ss, I.hcold⟩⟩

end CarrierColdSet

/-! ## Section 5. Wilson's SU(2) theory (fundamental character) -/

/-- The swap defect of Wilson's SU(2) theory (fundamental character). -/
abbrev su2Defect (β : ℝ) (N : ℕ) : ℝ :=
  swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N

/-- The carrier of `su2IsCompactConnectedSimpleLieGroup` is `su2GaugeCarrier`: the defect of this
    section is the defect of the Clay bundle's SU(2) instance. -/
theorem su2Defect_eq_clay_carrier (β : ℝ) (N : ℕ) :
    su2Defect β N =
      swapDefect4D SU2Group
        Aperanton.ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N :=
  rfl

/-- The cold set of Wilson's SU(2) theory. -/
abbrev su2ColdSet : Set ℝ := coldSet su2GaugeCarrier

/-- The SU(2) defect is Lipschitz in the coupling with the constant `384 N⁴`. -/
theorem su2Defect_lipschitz (β β' : ℝ) (N : ℕ) :
    |su2Defect β' N - su2Defect β N| ≤ 384 * (N : ℝ) ^ 4 * |β' - β| := by
  have h := carrier_defect_lipschitz su2GaugeCarrier β β' N
  have e : 192 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 * |β' - β| = 384 * (N : ℝ) ^ 4 * |β' - β| := by
    push_cast
    ring
  linarith

/-- **The second-order bound of the SU(2) defect:** `A(β, N) ≤ 9216 N⁸ β²` at `β ≥ 0`. -/
theorem su2Defect_le_sq {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    su2Defect β N ≤ 9216 * (N : ℝ) ^ 8 * β ^ 2 := by
  have h := carrier_defect_le_sq su2GaugeCarrier hβ hN
  have e : (48 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 * β) ^ 2 = 9216 * (N : ℝ) ^ 8 * β ^ 2 := by
    push_cast
    ring
  linarith

/-- **Every coupling `β ≤ 1/859` is cold at the side one.** -/
theorem su2_cold_below_859 {β : ℝ} (hle : β ≤ 1 / 859) : su2Defect β 1 ≤ 1 / 80 := by
  rcases le_total β 0 with h | h
  · refine carrier_cold_side_one su2GaugeCarrier ?_
    have : (0 : ℝ) ≤ 1 / (430 * ((2 : ℕ) : ℝ)) := by positivity
    linarith
  · have h1 := su2Defect_le_sq h (N := 1) one_pos
    have hsq : β ^ 2 ≤ (1 / 859 : ℝ) ^ 2 := pow_le_pow_left₀ h hle 2
    have hnum : (9216 : ℝ) * (1 / 859) ^ 2 ≤ 1 / 80 := by norm_num
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    linarith

/-- Along the doublings of a cold side the SU(2) defect decays doubly exponentially. -/
theorem su2_dyadic_decay {β : ℝ} {N : ℕ} (h : su2Defect β N ≤ 1 / 80) (k : ℕ) :
    68 * su2Defect β (2 ^ k * N) ≤ (17 / 20 : ℝ) ^ (2 ^ k) :=
  dyadic_decay su2GaugeCarrier.interfaceICrit_swapDefect4D h k

/-- **Quantitative openness for SU(2).**  A cold box `(β, N)` gives the cold box `(β', 2N)` for
    every `β'` with `3276800 N⁴ |β' - β| ≤ 1`. -/
theorem su2_cold_persists {β β' : ℝ} {N : ℕ} (hcold : su2Defect β N ≤ 1 / 80)
    (hstep : 3276800 * (N : ℝ) ^ 4 * |β' - β| ≤ 1) :
    su2Defect β' (2 * N) ≤ 1 / 80 := by
  refine carrier_cold_persists su2GaugeCarrier hcold ?_
  push_cast
  linarith

/-- The SU(2) cold set is open. -/
theorem su2_isOpen_coldSet : IsOpen su2ColdSet :=
  carrier_isOpen_coldSet su2GaugeCarrier

/-- **The structure of a first non-cold coupling of Wilson's SU(2) theory.**  If some coupling
    is not cold, there is a LEAST non-cold coupling `βc > 1/859`; every smaller coupling is cold,
    no side is cold at `βc`, and a coupling `b < βc` that is cold at the side `N` has
    `3276800 N⁴ (βc - b) > 1`. -/
theorem su2_first_noncold {β₁ : ℝ} (h : β₁ ∉ su2ColdSet) :
    ∃ βc : ℝ, βc ≤ β₁ ∧ 1 / 859 < βc ∧ βc ∉ su2ColdSet ∧
      (∀ b : ℝ, b < βc → b ∈ su2ColdSet) ∧
      (∀ N : ℕ, 0 < N → 1 / 80 < su2Defect βc N) ∧
      ∀ (b : ℝ) (N : ℕ), b < βc → 0 < N → su2Defect b N ≤ 1 / 80 →
        1 < 3276800 * (N : ℝ) ^ 4 * (βc - b) := by
  obtain ⟨βc, hle, _, hnot, hbelow, hall, hrate⟩ := carrier_first_noncold su2GaugeCarrier h
  refine ⟨βc, hle, ?_, hnot, hbelow, hall, fun b N hb hN hcold ↦ ?_⟩
  · by_contra hc
    push Not at hc
    exact hnot ⟨1, one_pos, su2_cold_below_859 hc⟩
  · have h1 := hrate b N hb hN hcold
    have e : 1638400 * ((2 : ℕ) : ℝ) * (N : ℝ) ^ 4 * (βc - b) =
        3276800 * (N : ℝ) ^ 4 * (βc - b) := by
      push_cast
      ring
    linarith

/-- On a ray `(-∞, B]` the SU(2) couplings are all cold iff they are cold at uniformly bounded
    sides. -/
theorem su2_cold_on_Iic_iff_bounded_side (B : ℝ) :
    (∀ β : ℝ, β ≤ B → β ∈ su2ColdSet) ↔
      ∃ Nmax : ℕ, ∀ β : ℝ, β ≤ B → ∃ N : ℕ, 0 < N ∧ N ≤ Nmax ∧ su2Defect β N ≤ 1 / 80 :=
  carrier_cold_on_Iic_iff_bounded_side su2GaugeCarrier B

/-- **Coldness of Wilson's SU(2) theory on a ray is a finite certificate:** all `β ≤ B` are cold
    iff finitely many cold boxes `(β_i, N_i)` cover `[0, B]` by their persistence intervals
    `3276800 N_i⁴ |β - β_i| ≤ 1`. -/
theorem su2_cold_on_Iic_iff_finite_certificate (B : ℝ) :
    (∀ β : ℝ, β ≤ B → β ∈ su2ColdSet) ↔
      ∃ F : Finset (ℝ × ℕ),
        (∀ q ∈ F, 0 < q.2 ∧ su2Defect q.1 q.2 ≤ 1 / 80) ∧
        ∀ β : ℝ, 0 ≤ β → β ≤ B → ∃ q ∈ F, 3276800 * (q.2 : ℝ) ^ 4 * |β - q.1| ≤ 1 := by
  rw [carrier_cold_on_Iic_iff_finite_certificate su2GaugeCarrier B]
  have e : ∀ (q : ℝ × ℕ) (β : ℝ), 1638400 * ((2 : ℕ) : ℝ) * (q.2 : ℝ) ^ 4 * |β - q.1| =
      3276800 * (q.2 : ℝ) ^ 4 * |β - q.1| := fun q β ↦ by
    push_cast
    ring
  simp_rw [e]

/-- A coupling is cold for Wilson's SU(2) theory iff `InterfaceIBase` is inhabited there. -/
theorem su2_mem_coldSet_iff_interfaceIBase (β : ℝ) :
    β ∈ su2ColdSet ↔ Nonempty (InterfaceIBase su2Defect β) :=
  carrier_mem_coldSet_iff_interfaceIBase su2GaugeCarrier β

/-! ## Section 6. Kernel axiom verification -/

#print axioms swapDefect4D_lipschitz
#print axioms continuous_swapDefect4D_charPlaq
#print axioms integral_plaquette_eq_integral_haar
#print axioms carrier_plaquette_mean_zero
#print axioms one_le_wilsonPartition4D_of_mean_zero
#print axioms wilsonPartition4D_le_cosh_of_mean_zero
#print axioms carrier_defect_le_sq
#print axioms dyadic_decay
#print axioms cold_persists_of_lipschitz
#print axioms carrier_cold_side_one
#print axioms carrier_cold_persists
#print axioms carrier_isOpen_coldSet
#print axioms carrier_first_noncold
#print axioms carrier_cold_on_Iic_iff_bounded_side
#print axioms carrier_cold_on_Iic_iff_finite_certificate
#print axioms carrier_mem_coldSet_iff_interfaceIBase
#print axioms su2Defect_eq_clay_carrier
#print axioms su2Defect_lipschitz
#print axioms su2Defect_le_sq
#print axioms su2_cold_below_859
#print axioms su2_dyadic_decay
#print axioms su2_cold_persists
#print axioms su2_isOpen_coldSet
#print axioms su2_first_noncold
#print axioms su2_cold_on_Iic_iff_bounded_side
#print axioms su2_cold_on_Iic_iff_finite_certificate
#print axioms su2_mem_coldSet_iff_interfaceIBase

end

end Aperanton.Psychrotes
