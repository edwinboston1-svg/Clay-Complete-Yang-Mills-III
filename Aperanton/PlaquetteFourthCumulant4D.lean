/-
  Aperanton/PlaquetteFourthCumulant4D.lean -- the plaquette field of Wilson's SU(2) lattice theory
  has a negative fourth cumulant, at `β = 0` and on an interval of couplings that does not depend
  on the box.

  The field is `X(U) = charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)`, the fundamental
  character of the holonomy of one plaquette `p`: a gauge-invariant local field of the lattice
  theory.  The expectation is the tree's own `ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N`
  (product Haar measure `linkHaar4D`, weight `wilsonBoltzmann4D`, normalised by
  `wilsonPartition4D`), on any box `N` in which the second direction of `p` has a side `≥ 2`.

    1. `su2_plaquette_fourth_cumulant_beta_zero`: at `β = 0` the fourth cumulant
       `E[(X - E X)⁴] - 3 (E[(X - E X)²])²` is exactly `-1`
       (`su2_plaquette_fourth_cumulant_beta_zero_neg`: negative for every plaquette of a box with
       all sides `≥ 2`).
    2. `su2_plaquette_fourth_cumulant_le`: for `|β| ≤ 1/250` it is at most `-1/10`, in every box;
       `su2_plaquette_fourth_cumulant_neg` and `su2_plaquette_fourth_cumulant_neg_of_sides`
       (all sides `≥ 2`, every plaquette, `0 ≤ β ≤ 1/250`) are its corollaries.
    3. By-products, at EVERY coupling and in every box: `su2_plaquette_bounds`
       (`|E X| ≤ 2 (exp (24 |β|) - 1)` and the two centred-moment bounds) and
       `su2_plaquette_variance_ge` (the variance of `X` is at least `exp (-24 |β|)`).

  The engine (Sections 1-2) is for EVERY compact group and every continuous plaquette action
  `|s| ≤ B`: translating one link of a plaquette moves the action by at most `12 B` (six plaquettes
  contain a link), so the law of one plaquette holonomy under the Wilson measure has a density
  between `exp (-12 B |β|)` and `exp (12 B |β|)` with respect to Haar measure, in every box
  (`ymExpect4D_plaquette_bounds`); hence `abs_ymExpect4D_plaquette_sub_haar_le`:
  `|⟨f (U_p)⟩ - ∫ f dHaar| ≤ (exp (12 B |β|) - 1) ∫ |f| dHaar` for every continuous `f`.
  Section 3 computes the Haar moments `0, 1, 0, 2` of the fundamental character of SU(2) from the
  Weyl integration formula `Ekpyrosis.su2_probHaar_charPlaq_eq_weyl`.

  Serves: `DOCS/III-PLAQUETTE-FOURTH-CUMULANT-4D-THE-PLAQUETTE-FIELD-HAS-A-NEGATIVE-FOURTH-CUMULANT-AT-STRONG-COUPLING.md`
  (lane A13, 2026-11-15; the target is item 2 of section 5 of
  `DOCS/III-THE-HOT-WITNESS-AND-THE-TWO-FIELDS.md`).
  Honest scope boundary.
    * This is a one-plaquette fact at strong coupling.  The comparison holds for every compact
      group, and nothing in it is special to four dimensions beyond the count of six plaquettes
      on a link.  It says NOTHING about the cold rate, about a schedule `β → ∞`, or about a field
      smeared over a growing region.
    * The interval `|β| ≤ 1/250` does not come from a bound on a derivative in `β`: it comes from
      the two-sided density bound above.  A bound on `d/dβ` of the cumulant that is uniform in the
      box at `β ≠ 0` is NOT proved here.
    * The average of the plaquette field over a time slice is NOT treated in this module.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.ColdSetStructure4D
import Aperanton.HotDeconfinementAndLinkGap

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.PlaquetteFourthCumulant4D

open Filter Set Topology MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes

noncomputable section

/-! ## Section 1. The plaquettes through one link -/

/-- The backward unit shift `x - e_μ` on `Site4D N`. -/
def unshiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

lemma eq_unshiftSite4D_of_shiftSite4D_eq {N : Fin 4 → ℕ} {x y : Site4D N} {μ : Fin 4}
    (h : shiftSite4D y μ = x) : y = unshiftSite4D x μ := by
  subst h
  unfold shiftSite4D unshiftSite4D
  rw [Function.update_self, Function.update_idem, add_sub_cancel_right, Function.update_eq_self]

/-- The plane spanned by two distinct directions, as an ordered pair. -/
def planeOf (μ ν : Fin 4) (h : ν ≠ μ) : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if hlt : μ < ν then ⟨(μ, ν), hlt⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp hlt) h⟩

lemma planeOf_of_lt {μ ν : Fin 4} (hlt : μ < ν) :
    planeOf μ ν hlt.ne' = ⟨(μ, ν), hlt⟩ := by
  simp only [planeOf, hlt, ↓reduceDIte]

lemma planeOf_of_gt {μ ν : Fin 4} (hlt : ν < μ) :
    planeOf μ ν hlt.ne = ⟨(ν, μ), hlt⟩ := by
  simp only [planeOf, not_lt.mpr hlt.le, ↓reduceDIte]

/-- The six plaquettes through the link `(x, μ)`: for each direction `ν ≠ μ`, the plaquette of the
    plane `{μ, ν}` based at `x` (`false`) and the one based at `x - e_ν` (`true`). -/
def plaqThrough {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (j : { ν : Fin 4 // ν ≠ e₀.2 } × Bool) : Plaquette4D N :=
  (if j.2 then unshiftSite4D e₀.1 j.1.1 else e₀.1, planeOf e₀.2 j.1.1 j.1.2)

/-- A plaquette one of whose four links is `e₀` is one of the six plaquettes through `e₀`. -/
lemma exists_plaqThrough_eq {N : Fin 4 → ℕ} (e₀ : Link4D N) (q : Plaquette4D N)
    (h : (q.1, q.2.1.1) = e₀ ∨ (shiftSite4D q.1 q.2.1.1, q.2.1.2) = e₀ ∨
      (shiftSite4D q.1 q.2.1.2, q.2.1.1) = e₀ ∨ (q.1, q.2.1.2) = e₀) :
    ∃ j, plaqThrough e₀ j = q := by
  obtain ⟨y, ⟨⟨a, b⟩, hab⟩⟩ := q
  obtain ⟨x, μ⟩ := e₀
  have hab' : a < b := hab
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨(⟨b, hab'.ne'⟩, false), ?_⟩
    simp only [plaqThrough, Bool.false_eq_true, ↓reduceIte]
    rw [planeOf_of_lt hab']
  · refine ⟨(⟨a, hab'.ne⟩, true), ?_⟩
    simp only [plaqThrough, ↓reduceIte]
    rw [planeOf_of_gt hab', ← eq_unshiftSite4D_of_shiftSite4D_eq h1]
  · refine ⟨(⟨b, hab'.ne'⟩, true), ?_⟩
    simp only [plaqThrough, ↓reduceIte]
    rw [planeOf_of_lt hab', ← eq_unshiftSite4D_of_shiftSite4D_eq h1]
  · refine ⟨(⟨a, hab'.ne⟩, false), ?_⟩
    simp only [plaqThrough, Bool.false_eq_true, ↓reduceIte]
    rw [planeOf_of_gt hab']

/-- Translating a link leaves the holonomy of every plaquette that does not contain it. -/
lemma plaquetteHolonomy4D_linkMul_of_not_mem {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (c : G) (U : Link4D N → G) (q : Plaquette4D N)
    (h1 : (q.1, q.2.1.1) ≠ e₀) (h2 : (shiftSite4D q.1 q.2.1.1, q.2.1.2) ≠ e₀)
    (h3 : (shiftSite4D q.1 q.2.1.2, q.2.1.1) ≠ e₀) (h4 : (q.1, q.2.1.2) ≠ e₀) :
    plaquetteHolonomy4D (linkMul e₀ c U) q = plaquetteHolonomy4D U q := by
  simp only [plaquetteHolonomy4D, linkMul, h1, h2, h3, h4, ↓reduceIte]

/-- **At most six plaquettes feel a link.**  There is a set of at most six plaquettes outside of
    which the holonomy does not change when the link `e₀` is translated. -/
lemma exists_finset_linkMul_invariant {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (e₀ : Link4D N) :
    ∃ T : Finset (Plaquette4D N), T.card ≤ 6 ∧ ∀ q ∉ T, ∀ (c : G) (U : Link4D N → G),
      plaquetteHolonomy4D (linkMul e₀ c U) q = plaquetteHolonomy4D U q := by
  classical
  refine ⟨Finset.image (plaqThrough e₀) Finset.univ, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have h3 : ∀ μ : Fin 4, Fintype.card { ν : Fin 4 // ν ≠ μ } = 3 := by decide
    rw [h3]
  · intro q hq c U
    have hno : ¬ ((q.1, q.2.1.1) = e₀ ∨ (shiftSite4D q.1 q.2.1.1, q.2.1.2) = e₀ ∨
        (shiftSite4D q.1 q.2.1.2, q.2.1.1) = e₀ ∨ (q.1, q.2.1.2) = e₀) := by
      intro h
      obtain ⟨j, hj⟩ := exists_plaqThrough_eq e₀ q h
      exact hq (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    push Not at hno
    exact plaquetteHolonomy4D_linkMul_of_not_mem e₀ c U q hno.1 hno.2.1 hno.2.2.1 hno.2.2.2

/-- **The action moves by at most `12 B` under a one-link translation** (`|s| ≤ B`; six
    plaquettes, each term moving by at most `2 B`).  The bound does not depend on the box. -/
lemma abs_sum_plaquette_linkMul_sub_le {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {s : G → ℝ} {B : ℝ} (hB : ∀ u : G, |s u| ≤ B)
    (e₀ : Link4D N) (c : G) (U : Link4D N → G) :
    |∑ q : Plaquette4D N, s (plaquetteHolonomy4D (linkMul e₀ c U) q) -
        ∑ q : Plaquette4D N, s (plaquetteHolonomy4D U q)| ≤ 12 * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  obtain ⟨T, hT, hout⟩ := exists_finset_linkMul_invariant (G := G) e₀
  rw [← Finset.sum_sub_distrib]
  have hsub : ∑ q : Plaquette4D N, (s (plaquetteHolonomy4D (linkMul e₀ c U) q) -
      s (plaquetteHolonomy4D U q)) =
      ∑ q ∈ T, (s (plaquetteHolonomy4D (linkMul e₀ c U) q) - s (plaquetteHolonomy4D U q)) := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun q _ hq ↦ ?_).symm
    rw [hout q hq c U, sub_self]
  rw [hsub]
  have hterm : ∀ q ∈ T, |s (plaquetteHolonomy4D (linkMul e₀ c U) q) -
      s (plaquetteHolonomy4D U q)| ≤ 2 * B := fun q _ ↦ by
    have h1 := abs_le.mp (hB (plaquetteHolonomy4D (linkMul e₀ c U) q))
    have h2 := abs_le.mp (hB (plaquetteHolonomy4D U q))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcard : (T.card : ℝ) ≤ 6 := by exact_mod_cast hT
  calc |∑ q ∈ T, (s (plaquetteHolonomy4D (linkMul e₀ c U) q) - s (plaquetteHolonomy4D U q))|
      ≤ ∑ q ∈ T, |s (plaquetteHolonomy4D (linkMul e₀ c U) q) - s (plaquetteHolonomy4D U q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ T, 2 * B := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 6 * (2 * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 12 * B := by ring

/-- **The Boltzmann weight under a one-link translation.**  It changes by a factor between
    `exp (-12 B |β|)` and `exp (12 B |β|)`, in every box. -/
lemma wilsonBoltzmann4D_linkMul_le {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {s : G → ℝ} {B : ℝ} (hB : ∀ u : G, |s u| ≤ B) (β : ℝ)
    (e₀ : Link4D N) (c : G) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (linkMul e₀ c U) ≤
        Real.exp (12 * B * |β|) * wilsonBoltzmann4D s β U ∧
      wilsonBoltzmann4D s β U ≤
        Real.exp (12 * B * |β|) * wilsonBoltzmann4D s β (linkMul e₀ c U) := by
  have hosc := abs_sum_plaquette_linkMul_sub_le hB e₀ c U
  set S' : ℝ := ∑ q : Plaquette4D N, s (plaquetteHolonomy4D (linkMul e₀ c U) q)
  set S : ℝ := ∑ q : Plaquette4D N, s (plaquetteHolonomy4D U q)
  have hmul : |β * (S' - S)| ≤ 12 * B * |β| := by
    rw [abs_mul]
    calc |β| * |S' - S| ≤ |β| * (12 * B) := mul_le_mul_of_nonneg_left hosc (abs_nonneg β)
      _ = 12 * B * |β| := by ring
  have hb := abs_le.mp hmul
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    change β * S' ≤ 12 * B * |β| + β * S
    nlinarith [hb.1, hb.2]
  · apply Real.exp_le_exp.mpr
    change β * S ≤ 12 * B * |β| + β * S'
    nlinarith [hb.1, hb.2]

lemma continuous_linkMul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (e₀ : Link4D N) (c : G) :
    Continuous (linkMul (N := N) e₀ c) := by
  classical
  refine continuous_pi fun e ↦ ?_
  by_cases h : e = e₀
  · simp only [linkMul, h, ↓reduceIte]
    exact continuous_const.mul (continuous_apply e₀)
  · simp only [linkMul, h, ↓reduceIte]
    exact continuous_apply e

/-! ## Section 2. The law of one plaquette is comparable to Haar measure, in every box -/

section Comparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Translating the first link of the plaquette `p` by `c` inside the weighted integral: the
    holonomy of `p` is multiplied by `c` on the left and the integral does not change. -/
lemma integral_weight_plaquette_linkMul {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (p : Plaquette4D N) (hp : 1 < N p.2.1.2)
    {f : G → ℝ} (hf : Continuous f) (c : G) :
    ∫ U : Link4D N → G, wilsonBoltzmann4D s β (linkMul (p.1, p.2.1.1) c U) *
        f (c * plaquetteHolonomy4D U p) ∂(linkHaar4D G N) =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U p)
        ∂(linkHaar4D G N) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  have hmp := measurePreserving_linkMul (G := G) (N := N) (x, μ) c
  have hcont : Continuous (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩))) :=
    (continuous_wilsonBoltzmann4D G hs β).mul (hf.comp (continuous_plaquetteHolonomy4D G _))
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩)))
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  have hflip : ∀ U : Link4D N → G,
      plaquetteHolonomy4D (linkMul (x, μ) c U) (x, ⟨(μ, ν), hlt⟩) =
        c * plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩) := fun U ↦
    plaquetteHolonomy4D_linkMul U c x μ ν hlt (shiftSite4D_ne_self x ν hp)
  simp_rw [hflip] at hmap
  exact hmap.symm

/-- Averaging the left translate of the holonomy over the group, under the Boltzmann weight:
    the average is the partition function times the Haar integral. -/
lemma integral_integral_weight_translate {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (p : Plaquette4D N)
    {f : G → ℝ} (hf : Continuous f) :
    Integrable (fun c : G ↦ ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p) ∂(linkHaar4D G N))
        (probHaar G) ∧
      ∫ c : G, ∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p) ∂(linkHaar4D G N)
          ∂(probHaar G) =
        wilsonPartition4D G s β N * ∫ g : G, f g ∂(probHaar G) := by
  have hF : Continuous (fun q : G × (Link4D N → G) ↦
      wilsonBoltzmann4D s β q.2 * f (q.1 * plaquetteHolonomy4D q.2 p)) :=
    ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul
      (hf.comp (continuous_fst.mul ((continuous_plaquetteHolonomy4D G p).comp continuous_snd)))
  have hint : Integrable
      (Function.uncurry fun (c : G) (U : Link4D N → G) ↦
        wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p))
      ((probHaar G).prod (linkHaar4D G N)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  have h2 : ∀ U : Link4D N → G,
      ∫ c : G, wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p) ∂(probHaar G) =
        wilsonBoltzmann4D s β U * ∫ g : G, f g ∂(probHaar G) := fun U ↦ by
    rw [integral_const_mul]
    congr 1
    exact integral_mul_right_eq_self (fun g : G ↦ f g) (plaquetteHolonomy4D U p)
  simp_rw [h2]
  rw [integral_mul_const]
  rfl

/-- **The one-plaquette comparison, unnormalised.**  For a continuous `f ≥ 0` on the group, the
    Boltzmann-weighted integral of `f (U_p)` lies between `exp (-12 B |β|)` and `exp (12 B |β|)`
    times `Z · ∫ f dHaar`.  The constant does not depend on the box. -/
theorem plaquette_weighted_integral_bounds {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {f : G → ℝ} (hf : Continuous f)
    (hf0 : ∀ g : G, 0 ≤ f g) :
    ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U p)
        ∂(linkHaar4D G N) ≤
        Real.exp (12 * B * |β|) * (wilsonPartition4D G s β N * ∫ g : G, f g ∂(probHaar G)) ∧
      wilsonPartition4D G s β N * ∫ g : G, f g ∂(probHaar G) ≤
        Real.exp (12 * B * |β|) *
          ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U p)
            ∂(linkHaar4D G N) := by
  obtain ⟨hgint, hgval⟩ := integral_integral_weight_translate hs β p hf
  have hA := fun c : G ↦ integral_weight_plaquette_linkMul hs β p hp hf c
  have hc1 : ∀ c : G, Continuous (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β (linkMul (p.1, p.2.1.1) c U) * f (c * plaquetteHolonomy4D U p)) :=
    fun c ↦ ((continuous_wilsonBoltzmann4D G hs β).comp (continuous_linkMul _ c)).mul
      (hf.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p)))
  have hc2 : ∀ c : G, Continuous (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p)) :=
    fun c ↦ (continuous_wilsonBoltzmann4D G hs β).mul
      (hf.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p)))
  have hup : ∀ c : G,
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U p)
        ∂(linkHaar4D G N) ≤
      Real.exp (12 * B * |β|) * ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p) ∂(linkHaar4D G N) := fun c ↦ by
    rw [← hA c, ← integral_const_mul]
    refine integral_mono (integrable_continuous_linkHaar4D G (hc1 c))
      ((integrable_continuous_linkHaar4D G (hc2 c)).const_mul _) fun U ↦ ?_
    have h := (wilsonBoltzmann4D_linkMul_le hB β (p.1, p.2.1.1) c U).1
    calc wilsonBoltzmann4D s β (linkMul (p.1, p.2.1.1) c U) * f (c * plaquetteHolonomy4D U p)
        ≤ (Real.exp (12 * B * |β|) * wilsonBoltzmann4D s β U) *
            f (c * plaquetteHolonomy4D U p) := mul_le_mul_of_nonneg_right h (hf0 _)
      _ = Real.exp (12 * B * |β|) *
            (wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p)) := by ring
  have hlow : ∀ c : G,
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p)
        ∂(linkHaar4D G N) ≤
      Real.exp (12 * B * |β|) * ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * f (plaquetteHolonomy4D U p) ∂(linkHaar4D G N) := fun c ↦ by
    rw [← hA c, ← integral_const_mul]
    refine integral_mono (integrable_continuous_linkHaar4D G (hc2 c))
      ((integrable_continuous_linkHaar4D G (hc1 c)).const_mul _) fun U ↦ ?_
    have h := (wilsonBoltzmann4D_linkMul_le hB β (p.1, p.2.1.1) c U).2
    calc wilsonBoltzmann4D s β U * f (c * plaquetteHolonomy4D U p)
        ≤ (Real.exp (12 * B * |β|) * wilsonBoltzmann4D s β (linkMul (p.1, p.2.1.1) c U)) *
            f (c * plaquetteHolonomy4D U p) := mul_le_mul_of_nonneg_right h (hf0 _)
      _ = Real.exp (12 * B * |β|) *
            (wilsonBoltzmann4D s β (linkMul (p.1, p.2.1.1) c U) *
              f (c * plaquetteHolonomy4D U p)) := by ring
  constructor
  · have h := integral_mono (integrable_const _) (hgint.const_mul (Real.exp (12 * B * |β|))) hup
    rw [integral_const_mul, hgval] at h
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono hgint (integrable_const _) hlow
    rw [hgval] at h
    simpa only [integral_const, probReal_univ, one_smul] using h

/-- **The law of one plaquette under the Wilson measure is within `exp (± 12 B |β|)` of Haar
    measure, in every box.**  For a continuous `f ≥ 0` on the group and a plaquette `p` whose
    second direction has a side larger than one,
    `exp (-12 B |β|) ∫ f dHaar ≤ ⟨f (U_p)⟩_{β, N} ≤ exp (12 B |β|) ∫ f dHaar`. -/
theorem ymExpect4D_plaquette_bounds {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {f : G → ℝ} (hf : Continuous f)
    (hf0 : ∀ g : G, 0 ≤ f g) :
    ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U p)) ≤
        Real.exp (12 * B * |β|) * ∫ g : G, f g ∂(probHaar G) ∧
      ∫ g : G, f g ∂(probHaar G) ≤
        Real.exp (12 * B * |β|) * ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U p)) := by
  have hZ := wilsonPartition4D_pos G hs β N
  obtain ⟨h1, h2⟩ := plaquette_weighted_integral_bounds hs hB β p hp hf hf0
  unfold ymExpect4D
  constructor
  · rw [div_le_iff₀ hZ]
    exact le_of_le_of_eq h1 (by ring)
  · rw [← mul_div_assoc, le_div_iff₀ hZ]
    exact le_of_eq_of_le (by ring) h2

/-- At `β = 0` the expectation of a continuous function of one plaquette holonomy is its Haar
    integral. -/
theorem ymExpect4D_beta_zero_plaquette (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {f : G → ℝ} (hf : Continuous f) :
    ymExpect4D G s 0 N (fun U ↦ f (plaquetteHolonomy4D U p)) = ∫ g : G, f g ∂(probHaar G) := by
  unfold ymExpect4D
  rw [wilsonPartition4D_beta_zero, div_one]
  simp only [wilsonBoltzmann4D_beta_zero, one_mul]
  exact integral_plaquette_eq_integral_haar hf p hp

/-- Affine functions pass through the Wilson expectation. -/
lemma ymExpect4D_const_add_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (a b : ℝ) :
    ymExpect4D G s β N (fun U ↦ a + b * F U) = a + b * ymExpect4D G s β N F := by
  have hZ := (wilsonPartition4D_pos G hs β N).ne'
  have hw := continuous_wilsonBoltzmann4D G (N := N) hs β
  have i1 : Integrable (fun U : Link4D N → G ↦ a * wilsonBoltzmann4D s β U)
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (continuous_const.mul hw)
  have i2 : Integrable (fun U : Link4D N → G ↦ b * (wilsonBoltzmann4D s β U * F U))
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (continuous_const.mul (hw.mul hF))
  have hsplit : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (a + b * F U)) =
      fun U ↦ a * wilsonBoltzmann4D s β U + b * (wilsonBoltzmann4D s β U * F U) := by
    funext U
    ring
  change (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (a + b * F U) ∂(linkHaar4D G N)) /
      wilsonPartition4D G s β N =
    a + b * ((∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) /
      wilsonPartition4D G s β N)
  rw [hsplit, integral_add i1 i2, integral_const_mul, integral_const_mul]
  have hZdef : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N) =
      wilsonPartition4D G s β N := rfl
  rw [hZdef]
  field_simp

/-- Differences pass through the Wilson expectation. -/
lemma ymExpect4D_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F H : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hH : Continuous H) :
    ymExpect4D G s β N (fun U ↦ F U - H U) =
      ymExpect4D G s β N F - ymExpect4D G s β N H := by
  have hw := continuous_wilsonBoltzmann4D G (N := N) hs β
  have i1 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U)
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hw.mul hF)
  have i2 : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * H U)
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hw.mul hH)
  have hsplit : (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (F U - H U)) =
      fun U ↦ wilsonBoltzmann4D s β U * F U - wilsonBoltzmann4D s β U * H U := by
    funext U
    ring
  change (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (F U - H U) ∂(linkHaar4D G N)) /
      wilsonPartition4D G s β N =
    (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N -
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * H U ∂(linkHaar4D G N)) /
        wilsonPartition4D G s β N
  rw [hsplit, integral_sub i1 i2, sub_div]

/-- **One-plaquette expectations move from their Haar value by at most
    `(exp (12 B |β|) - 1) ∫ |f| dHaar`, in every box.**  For every continuous `f` on the group
    (no sign condition).  The right side is `O(β)` and does not depend on the box. -/
theorem abs_ymExpect4D_plaquette_sub_haar_le {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {f : G → ℝ} (hf : Continuous f) :
    |ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U p)) - ∫ g : G, f g ∂(probHaar G)| ≤
      (Real.exp (12 * B * |β|) - 1) * ∫ g : G, |f g| ∂(probHaar G) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1)
  have hT1 : 1 ≤ Real.exp (12 * B * |β|) := Real.one_le_exp (by positivity)
  set T : ℝ := Real.exp (12 * B * |β|) with hT
  have hT0 : 0 < T := by linarith
  have hfp : Continuous (fun g : G ↦ max (f g) 0) := hf.max continuous_const
  have hfn : Continuous (fun g : G ↦ max (-f g) 0) := hf.neg.max continuous_const
  have hhol := continuous_plaquetteHolonomy4D G p
  obtain ⟨hp1, hp2⟩ := ymExpect4D_plaquette_bounds hs hB β p hp hfp (fun g ↦ le_max_right _ _)
  obtain ⟨hn1, hn2⟩ := ymExpect4D_plaquette_bounds hs hB β p hp hfn (fun g ↦ le_max_right _ _)
  have hEsplit : ymExpect4D G s β N (fun U ↦ f (plaquetteHolonomy4D U p)) =
      ymExpect4D G s β N (fun U ↦ max (f (plaquetteHolonomy4D U p)) 0) -
        ymExpect4D G s β N (fun U ↦ max (-f (plaquetteHolonomy4D U p)) 0) := by
    have hsub := ymExpect4D_sub hs β N
      (F := fun U : Link4D N → G ↦ max (f (plaquetteHolonomy4D U p)) 0)
      (H := fun U : Link4D N → G ↦ max (-f (plaquetteHolonomy4D U p)) 0)
      (hfp.comp hhol) (hfn.comp hhol)
    rw [← hsub]
    congr 1
    funext U
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hIsplit : ∫ g : G, f g ∂(probHaar G) =
      ∫ g : G, max (f g) 0 ∂(probHaar G) - ∫ g : G, max (-f g) 0 ∂(probHaar G) := by
    rw [← integral_sub (continuous_integrable_probHaar hfp) (continuous_integrable_probHaar hfn)]
    congr 1
    funext g
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hIabs : ∫ g : G, |f g| ∂(probHaar G) =
      ∫ g : G, max (f g) 0 ∂(probHaar G) + ∫ g : G, max (-f g) 0 ∂(probHaar G) := by
    rw [← integral_add (continuous_integrable_probHaar hfp) (continuous_integrable_probHaar hfn)]
    congr 1
    funext g
    exact (max_zero_add_max_neg_zero_eq_abs_self _).symm
  have ha0 : 0 ≤ ∫ g : G, max (f g) 0 ∂(probHaar G) :=
    integral_nonneg fun g ↦ le_max_right _ _
  have hb0 : 0 ≤ ∫ g : G, max (-f g) 0 ∂(probHaar G) :=
    integral_nonneg fun g ↦ le_max_right _ _
  rw [hEsplit, hIsplit, hIabs]
  set a : ℝ := ∫ g : G, max (f g) 0 ∂(probHaar G)
  set b : ℝ := ∫ g : G, max (-f g) 0 ∂(probHaar G)
  set A : ℝ := ymExpect4D G s β N (fun U ↦ max (f (plaquetteHolonomy4D U p)) 0)
  set Bq : ℝ := ymExpect4D G s β N (fun U ↦ max (-f (plaquetteHolonomy4D U p)) 0)
  -- `a ≤ T A` and `T ≥ 1` give `(2 - T) a ≤ A`; the same for `b`, `Bq`
  have hAlow : (2 - T) * a ≤ A := by
    have h : T * ((2 - T) * a) ≤ T * A := by nlinarith [mul_nonneg ha0 (sq_nonneg (T - 1))]
    exact le_of_mul_le_mul_left h hT0
  have hBlow : (2 - T) * b ≤ Bq := by
    have h : T * ((2 - T) * b) ≤ T * Bq := by nlinarith [mul_nonneg hb0 (sq_nonneg (T - 1))]
    exact le_of_mul_le_mul_left h hT0
  rw [abs_le]
  constructor <;> nlinarith [hp1, hn1, hAlow, hBlow]

end Comparison

/-! ## Section 3. The Haar moments of the fundamental character of SU(2) -/

section Moments

open Real

lemma integral_sin_sq_zero_pi : ∫ x in (0 : ℝ)..π, sin x ^ 2 = π / 2 := by
  rw [integral_sin_sq]
  simp

lemma integral_sin_pow_four_zero_pi : ∫ x in (0 : ℝ)..π, sin x ^ 4 = 3 * π / 8 := by
  have h := integral_sin_pow_even 2
  norm_num [Finset.prod_range_succ] at h
  linarith

lemma integral_sin_pow_six_zero_pi : ∫ x in (0 : ℝ)..π, sin x ^ 6 = 5 * π / 16 := by
  have h := integral_sin_pow_even 3
  norm_num [Finset.prod_range_succ] at h
  linarith

lemma weyl_integral_one : ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 1 * sin θ ^ 2 = 0 := by
  have h : (fun θ : ℝ ↦ (2 * cos θ) ^ 1 * sin θ ^ 2) =
      fun θ ↦ 2 * (sin θ ^ 2 * cos θ ^ (2 * 0 + 1)) := by
    funext θ
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_pow_odd, sin_zero, sin_pi,
    intervalIntegral.integral_same, mul_zero]

lemma weyl_integral_three : ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 3 * sin θ ^ 2 = 0 := by
  have h : (fun θ : ℝ ↦ (2 * cos θ) ^ 3 * sin θ ^ 2) =
      fun θ ↦ 8 * (sin θ ^ 2 * cos θ ^ (2 * 1 + 1)) := by
    funext θ
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_pow_odd, sin_zero, sin_pi,
    intervalIntegral.integral_same, mul_zero]

lemma weyl_integral_two : ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 2 * sin θ ^ 2 = π / 2 := by
  have h : (fun θ : ℝ ↦ (2 * cos θ) ^ 2 * sin θ ^ 2) =
      fun θ ↦ 4 * sin θ ^ 2 - 4 * sin θ ^ 4 := by
    funext θ
    linear_combination (4 * sin θ ^ 2) * sin_sq_add_cos_sq θ
  have hi : ∀ (a : ℝ) (n : ℕ), IntervalIntegrable (fun θ : ℝ ↦ a * sin θ ^ n) volume 0 π :=
    fun a n ↦ (continuous_const.mul (continuous_sin.pow n)).intervalIntegrable 0 π
  rw [h, intervalIntegral.integral_sub (hi 4 2) (hi 4 4), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq_zero_pi, integral_sin_pow_four_zero_pi]
  ring

lemma weyl_integral_four : ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 4 * sin θ ^ 2 = π := by
  have h : (fun θ : ℝ ↦ (2 * cos θ) ^ 4 * sin θ ^ 2) =
      fun θ ↦ 16 * sin θ ^ 2 - 32 * sin θ ^ 4 + 16 * sin θ ^ 6 := by
    funext θ
    linear_combination (16 * sin θ ^ 2 * (cos θ ^ 2 + 1 - sin θ ^ 2)) * sin_sq_add_cos_sq θ
  have hi : ∀ (a : ℝ) (n : ℕ), IntervalIntegrable (fun θ : ℝ ↦ a * sin θ ^ n) volume 0 π :=
    fun a n ↦ (continuous_const.mul (continuous_sin.pow n)).intervalIntegrable 0 π
  rw [h, intervalIntegral.integral_add ((hi 16 2).sub (hi 32 4)) (hi 16 6),
    intervalIntegral.integral_sub (hi 16 2) (hi 32 4), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_zero_pi, integral_sin_pow_four_zero_pi, integral_sin_pow_six_zero_pi]
  ring

/-- The Haar moments of the fundamental character of SU(2) by the Weyl integration formula. -/
lemma su2_haar_char_pow (k : ℕ) :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ k ∂(probHaar SU2Group) =
      2 / π * ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ k * sin θ ^ 2 :=
  Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (fun x ↦ x ^ k) (continuous_pow k)

/-- First Haar moment of the fundamental character of SU(2): `0`. -/
theorem su2_haar_char_moment_one :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ 1 ∂(probHaar SU2Group) = 0 := by
  rw [su2_haar_char_pow 1, weyl_integral_one, mul_zero]

/-- Second Haar moment of the fundamental character of SU(2): `1`. -/
theorem su2_haar_char_moment_two :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ 2 ∂(probHaar SU2Group) = 1 := by
  rw [su2_haar_char_pow 2, weyl_integral_two]
  have := pi_ne_zero
  field_simp

/-- Third Haar moment of the fundamental character of SU(2): `0`. -/
theorem su2_haar_char_moment_three :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ 3 ∂(probHaar SU2Group) = 0 := by
  rw [su2_haar_char_pow 3, weyl_integral_three, mul_zero]

/-- Fourth Haar moment of the fundamental character of SU(2): `2`. -/
theorem su2_haar_char_moment_four :
    ∫ g : SU2Group, charPlaq SU2Group su2FundRep g ^ 4 ∂(probHaar SU2Group) = 2 := by
  rw [su2_haar_char_pow 4, weyl_integral_four]
  have := pi_ne_zero
  field_simp

end Moments

/-- The integral of a quartic polynomial in a random variable with integrable powers. -/
lemma integral_quartic {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (X : α → ℝ) (hX : ∀ k : ℕ, Integrable (fun a ↦ X a ^ k) μ) (c0 c1 c2 c3 c4 : ℝ) :
    ∫ a, (c0 + c1 * X a ^ 1 + c2 * X a ^ 2 + c3 * X a ^ 3 + c4 * X a ^ 4) ∂μ =
      c0 + c1 * ∫ a, X a ^ 1 ∂μ + c2 * ∫ a, X a ^ 2 ∂μ + c3 * ∫ a, X a ^ 3 ∂μ +
        c4 * ∫ a, X a ^ 4 ∂μ := by
  have i0 : Integrable (fun _ : α ↦ c0) μ := integrable_const c0
  have i1 : Integrable (fun a ↦ c1 * X a ^ 1) μ := (hX 1).const_mul c1
  have i2 : Integrable (fun a ↦ c2 * X a ^ 2) μ := (hX 2).const_mul c2
  have i3 : Integrable (fun a ↦ c3 * X a ^ 3) μ := (hX 3).const_mul c3
  have i4 : Integrable (fun a ↦ c4 * X a ^ 4) μ := (hX 4).const_mul c4
  have i01 : Integrable (fun a ↦ c0 + c1 * X a ^ 1) μ := i0.add i1
  have i012 : Integrable (fun a ↦ c0 + c1 * X a ^ 1 + c2 * X a ^ 2) μ := i01.add i2
  have i0123 : Integrable (fun a ↦ c0 + c1 * X a ^ 1 + c2 * X a ^ 2 + c3 * X a ^ 3) μ :=
    i012.add i3
  rw [integral_add i0123 i4, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-! ## Section 4. The plaquette field of Wilson's SU(2) theory -/

section SU2Plaquette

lemma abs_su2_char_le_two (g : SU2Group) : |charPlaq SU2Group su2FundRep g| ≤ 2 := by
  have h := abs_charPlaq_le_dim SU2Group su2FundRep g
  simpa using h

/-- The Haar integral of a quartic polynomial in the fundamental character of SU(2):
    the moments are `0, 1, 0, 2`. -/
lemma su2_haar_quartic (c0 c1 c2 c3 c4 : ℝ) :
    ∫ g : SU2Group, (c0 + c1 * charPlaq SU2Group su2FundRep g ^ 1 +
        c2 * charPlaq SU2Group su2FundRep g ^ 2 + c3 * charPlaq SU2Group su2FundRep g ^ 3 +
        c4 * charPlaq SU2Group su2FundRep g ^ 4) ∂(probHaar SU2Group) = c0 + c2 + 2 * c4 := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  rw [integral_quartic (probHaar SU2Group) (charPlaq SU2Group su2FundRep)
    (fun k ↦ continuous_integrable_probHaar (hχ.pow k)), su2_haar_char_moment_one,
    su2_haar_char_moment_two, su2_haar_char_moment_three, su2_haar_char_moment_four]
  ring

/-- **The three bounds of the plaquette field, at every coupling and in every box.**  With
    `T = exp (24 |β|)`, `E` the Wilson expectation and `X` the plaquette field, for every real `m`:
    `|E X| ≤ 2 (T - 1)`, `1 + m² ≤ T · E[(X - m)²]`, `E[(X - m)⁴] ≤ T (2 + 6 m² + m⁴)`. -/
theorem su2_plaquette_bounds {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) (m : ℝ) :
    |ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))| ≤
        2 * (Real.exp (24 * |β|) - 1) ∧
      1 + m ^ 2 ≤ Real.exp (24 * |β|) *
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - m) ^ 2) ∧
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - m) ^ 4) ≤
        Real.exp (24 * |β|) * (2 + 6 * m ^ 2 + m ^ 4) := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have hB : ∀ u : SU2Group, |charPlaq SU2Group su2FundRep u| ≤ 2 := abs_su2_char_le_two
  have hT : (12 * 2 * |β| : ℝ) = 24 * |β| := by ring
  have hX : Continuous (fun U : Link4D N → SU2Group ↦
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) :=
    hχ.comp (continuous_plaquetteHolonomy4D SU2Group p)
  -- the mean, from `2 + χ ≥ 0` and `2 - χ ≥ 0`
  have hplus := (ymExpect4D_plaquette_bounds hχ hB β p hp
    (f := fun g ↦ 2 + 1 * charPlaq SU2Group su2FundRep g)
    (continuous_const.add (continuous_const.mul hχ))
    (fun g ↦ by have := abs_le.mp (hB g); linarith [this.1])).1
  have hminus := (ymExpect4D_plaquette_bounds hχ hB β p hp
    (f := fun g ↦ 2 + (-1) * charPlaq SU2Group su2FundRep g)
    (continuous_const.add (continuous_const.mul hχ))
    (fun g ↦ by have := abs_le.mp (hB g); linarith [this.2])).1
  have hIplus : ∫ g : SU2Group, (2 + 1 * charPlaq SU2Group su2FundRep g)
      ∂(probHaar SU2Group) = 2 := by
    have h := su2_haar_quartic 2 1 0 0 0
    have e : (fun g : SU2Group ↦ 2 + 1 * charPlaq SU2Group su2FundRep g) =
        fun g ↦ 2 + 1 * charPlaq SU2Group su2FundRep g ^ 1 +
          0 * charPlaq SU2Group su2FundRep g ^ 2 + 0 * charPlaq SU2Group su2FundRep g ^ 3 +
          0 * charPlaq SU2Group su2FundRep g ^ 4 := by
      funext g
      ring
    rw [e, h]
    ring
  have hIminus : ∫ g : SU2Group, (2 + (-1) * charPlaq SU2Group su2FundRep g)
      ∂(probHaar SU2Group) = 2 := by
    have h := su2_haar_quartic 2 (-1) 0 0 0
    have e : (fun g : SU2Group ↦ 2 + (-1) * charPlaq SU2Group su2FundRep g) =
        fun g ↦ 2 + (-1) * charPlaq SU2Group su2FundRep g ^ 1 +
          0 * charPlaq SU2Group su2FundRep g ^ 2 + 0 * charPlaq SU2Group su2FundRep g ^ 3 +
          0 * charPlaq SU2Group su2FundRep g ^ 4 := by
      funext g
      ring
    rw [e, h]
    ring
  rw [hIplus, hT] at hplus
  rw [hIminus, hT] at hminus
  have hEplus := ymExpect4D_const_add_mul hχ β N hX 2 1
  have hEminus := ymExpect4D_const_add_mul hχ β N hX 2 (-1)
  -- the second and fourth centred moments
  have hvar := (ymExpect4D_plaquette_bounds hχ hB β p hp
    (f := fun g ↦ (charPlaq SU2Group su2FundRep g - m) ^ 2)
    ((hχ.sub continuous_const).pow 2) (fun g ↦ sq_nonneg _)).2
  have hfour := (ymExpect4D_plaquette_bounds hχ hB β p hp
    (f := fun g ↦ (charPlaq SU2Group su2FundRep g - m) ^ 4)
    ((hχ.sub continuous_const).pow 4) (fun g ↦ by positivity)).1
  have hI2 : ∫ g : SU2Group, (charPlaq SU2Group su2FundRep g - m) ^ 2
      ∂(probHaar SU2Group) = 1 + m ^ 2 := by
    have h := su2_haar_quartic (m ^ 2) (-2 * m) 1 0 0
    have e : (fun g : SU2Group ↦ (charPlaq SU2Group su2FundRep g - m) ^ 2) =
        fun g ↦ m ^ 2 + (-2 * m) * charPlaq SU2Group su2FundRep g ^ 1 +
          1 * charPlaq SU2Group su2FundRep g ^ 2 + 0 * charPlaq SU2Group su2FundRep g ^ 3 +
          0 * charPlaq SU2Group su2FundRep g ^ 4 := by
      funext g
      ring
    rw [e, h]
    ring
  have hI4 : ∫ g : SU2Group, (charPlaq SU2Group su2FundRep g - m) ^ 4
      ∂(probHaar SU2Group) = 2 + 6 * m ^ 2 + m ^ 4 := by
    have h := su2_haar_quartic (m ^ 4) (-4 * m ^ 3) (6 * m ^ 2) (-4 * m) 1
    have e : (fun g : SU2Group ↦ (charPlaq SU2Group su2FundRep g - m) ^ 4) =
        fun g ↦ m ^ 4 + (-4 * m ^ 3) * charPlaq SU2Group su2FundRep g ^ 1 +
          (6 * m ^ 2) * charPlaq SU2Group su2FundRep g ^ 2 +
          (-4 * m) * charPlaq SU2Group su2FundRep g ^ 3 +
          1 * charPlaq SU2Group su2FundRep g ^ 4 := by
      funext g
      ring
    rw [e, h]
    ring
  rw [hI2, hT] at hvar
  rw [hI4, hT] at hfour
  refine ⟨?_, hvar, hfour⟩
  rw [abs_le]
  constructor
  · have h1 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ 2 + (-1) * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ≤
        Real.exp (24 * |β|) * 2 := hminus
    rw [hEminus] at h1
    linarith
  · have h1 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ 2 + 1 * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ≤
        Real.exp (24 * |β|) * 2 := hplus
    rw [hEplus] at h1
    linarith

/-- **The plaquette field has a positive variance at every coupling and in every box**: at
    least `exp (-24 |β|)`. -/
theorem su2_plaquette_variance_ge {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) :
    Real.exp (-(24 * |β|)) ≤
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2) := by
  set m : ℝ := ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
    (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)) with hm
  obtain ⟨-, hvar, -⟩ := su2_plaquette_bounds β p hp m
  have h1 : 1 ≤ Real.exp (24 * |β|) *
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - m) ^ 2) := by
    nlinarith [sq_nonneg m]
  have h2 : Real.exp (-(24 * |β|)) * Real.exp (24 * |β|) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(24 * |β|))).le
  rw [mul_one, ← mul_assoc, h2, one_mul] at h3
  exact h3

/-- The arithmetic of the interval: the three bounds with `1 ≤ T ≤ 125/113` force a fourth
    cumulant `q - 3 v²` at most `-1/10`. -/
lemma fourth_cumulant_le_of_bounds {T m v q : ℝ} (hT1 : 1 ≤ T) (hT : T ≤ 125 / 113)
    (hm : |m| ≤ 2 * (T - 1)) (hv : 1 + m ^ 2 ≤ T * v)
    (hq : q ≤ T * (2 + 6 * m ^ 2 + m ^ 4)) : q - 3 * v ^ 2 ≤ -(1 / 10) := by
  have hT0 : 0 < T := by linarith
  have hm2 : m ^ 2 ≤ 1 / 20 := by
    have h1 : |m| ≤ 24 / 113 := by linarith
    have h2 : m ^ 2 ≤ (24 / 113 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg m) h1 2
    have h3 : (24 / 113 : ℝ) ^ 2 ≤ 1 / 20 := by norm_num
    linarith
  have hT3 : T ^ 3 ≤ 34 / 25 := by
    have h := pow_le_pow_left₀ hT0.le hT 3
    have h3 : (125 / 113 : ℝ) ^ 3 ≤ 34 / 25 := by norm_num
    linarith
  have hT2 : T ^ 2 ≤ 5 / 4 := by
    have h := pow_le_pow_left₀ hT0.le hT 2
    have h3 : (125 / 113 : ℝ) ^ 2 ≤ 5 / 4 := by norm_num
    linarith
  have hm4 : m ^ 4 = (m ^ 2) ^ 2 := by ring
  rw [hm4] at hq
  set y : ℝ := m ^ 2 with hy
  have hy0 : 0 ≤ y := sq_nonneg m
  have hP0 : 0 ≤ 2 + 6 * y + y ^ 2 := by positivity
  have hkey : T ^ 3 * (2 + 6 * y + y ^ 2) + T ^ 2 * (1 / 10) ≤ 3 * (1 + y) ^ 2 := by
    have h1 : T ^ 3 * (2 + 6 * y + y ^ 2) ≤ 34 / 25 * (2 + 6 * y + y ^ 2) :=
      mul_le_mul_of_nonneg_right hT3 hP0
    nlinarith [sq_nonneg y]
  have hTv : (1 + y) ^ 2 ≤ (T * v) ^ 2 := pow_le_pow_left₀ (by positivity) hv 2
  have h2 : T ^ 2 * (T * (2 + 6 * y + y ^ 2) + 1 / 10) ≤ T ^ 2 * (3 * v ^ 2) := by
    nlinarith [hkey, hTv]
  have h3 : T * (2 + 6 * y + y ^ 2) + 1 / 10 ≤ 3 * v ^ 2 :=
    le_of_mul_le_mul_left h2 (by positivity)
  linarith

/-- **Item 2, with a ceiling.**  For `|β| ≤ 1/250`, in every box in which the second direction of
    the plaquette `p` has a side at least two, the fourth cumulant of the plaquette field of
    Wilson's SU(2) theory is at most `-1/10`. -/
theorem su2_plaquette_fourth_cumulant_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {β : ℝ} (hβ : |β| ≤ 1 / 250) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 ≤
      -(1 / 10) := by
  set m : ℝ := ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
    (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)) with hm
  obtain ⟨hmean, hvar, hfour⟩ := su2_plaquette_bounds β p hp m
  have hx0 : (0 : ℝ) ≤ 24 * |β| := by positivity
  have hx1 : 24 * |β| ≤ 12 / 125 := by linarith
  have hT1 : 1 ≤ Real.exp (24 * |β|) := Real.one_le_exp hx0
  have hT : Real.exp (24 * |β|) ≤ 125 / 113 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith : 24 * |β| < 1)
    have h2 : 1 / (1 - 24 * |β|) ≤ 1 / (113 / 125 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : (1 / (113 / 125) : ℝ) = 125 / 113 := by norm_num
    linarith
  exact fourth_cumulant_le_of_bounds hT1 hT hmean hvar hfour

/-- **Item 2.**  For `|β| ≤ 1/250` the fourth cumulant of the plaquette field of Wilson's SU(2)
    theory is negative, in every box in which the second direction of the plaquette has a side at
    least two.  The interval does not depend on the box. -/
theorem su2_plaquette_fourth_cumulant_neg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) {β : ℝ} (hβ : |β| ≤ 1 / 250) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 < 0 := by
  have h := su2_plaquette_fourth_cumulant_le p hp hβ
  linarith

/-- **Item 2 on a box with all sides at least two: every plaquette, every `0 ≤ β ≤ 1/250`.** -/
theorem su2_plaquette_fourth_cumulant_neg_of_sides {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (p : Plaquette4D N) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 250) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 < 0 :=
  su2_plaquette_fourth_cumulant_neg p (hN _) (by rw [abs_of_nonneg hβ0]; exact hβ)

/-- **Item 1.**  At `β = 0` the fourth cumulant of the plaquette field of Wilson's SU(2) theory
    is exactly `-1` (the Haar moments of the character are `0, 1, 0, 2`). -/
theorem su2_plaquette_fourth_cumulant_beta_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (p : Plaquette4D N) (hp : 1 < N p.2.1.2) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 = -1 := by
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have hmean : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
      (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p)) = 0 := by
    have h := ymExpect4D_beta_zero_plaquette (charPlaq SU2Group su2FundRep) p hp
      (f := fun g ↦ charPlaq SU2Group su2FundRep g ^ 1) (hχ.pow 1)
    rw [su2_haar_char_moment_one] at h
    simpa only [pow_one] using h
  rw [hmean]
  have h4 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
      (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - 0) ^ 4) = 2 := by
    have h := ymExpect4D_beta_zero_plaquette (charPlaq SU2Group su2FundRep) p hp
      (f := fun g ↦ (charPlaq SU2Group su2FundRep g - 0) ^ 4) ((hχ.sub continuous_const).pow 4)
    rw [h]
    simp only [sub_zero]
    exact su2_haar_char_moment_four
  have h2 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
      (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - 0) ^ 2) = 1 := by
    have h := ymExpect4D_beta_zero_plaquette (charPlaq SU2Group su2FundRep) p hp
      (f := fun g ↦ (charPlaq SU2Group su2FundRep g - 0) ^ 2) ((hχ.sub continuous_const).pow 2)
    rw [h]
    simp only [sub_zero]
    exact su2_haar_char_moment_two
  rw [h4, h2]
  norm_num

/-- **Item 1 on a box with all sides at least two: every plaquette.** -/
theorem su2_plaquette_fourth_cumulant_beta_zero_neg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (p : Plaquette4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 4) -
      3 * (ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
        (fun U ↦ (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 N
            (fun V ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D V p))) ^ 2)) ^ 2 < 0 := by
  rw [su2_plaquette_fourth_cumulant_beta_zero p (hN _)]
  norm_num

end SU2Plaquette

end

#print axioms ymExpect4D_plaquette_bounds
#print axioms abs_ymExpect4D_plaquette_sub_haar_le
#print axioms su2_plaquette_variance_ge
#print axioms ymExpect4D_beta_zero_plaquette
#print axioms su2_haar_char_moment_two
#print axioms su2_haar_char_moment_four
#print axioms su2_plaquette_bounds
#print axioms su2_plaquette_fourth_cumulant_le
#print axioms su2_plaquette_fourth_cumulant_neg
#print axioms su2_plaquette_fourth_cumulant_neg_of_sides
#print axioms su2_plaquette_fourth_cumulant_beta_zero
#print axioms su2_plaquette_fourth_cumulant_beta_zero_neg

end Aperanton.PlaquetteFourthCumulant4D
