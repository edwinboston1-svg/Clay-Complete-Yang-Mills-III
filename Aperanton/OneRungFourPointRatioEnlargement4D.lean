/-
  Aperanton.OneRungFourPointRatioEnlargement4D
  The four-point ratio inequality of the one-rung integrals over a set of fine links passes to
  every larger set, and gives the two-sided ratio form of the one-rung conditional means.
-/
import Aperanton.RegionalChartIntegralAtFixedExterior4D

/-!
# The four-point ratio inequality of one rung, from a region to every larger region

For a set `S` of fine links, a coarse field `Vc` and a continuous `h`, the ONE-RUNG INTEGRAL

    stepSetIntegral S h Vc U = ∫ kernel(patch u U, Vc) · Wilson(patch u U) · h(patch u U) du

is the numerator of root 894's `stepSetCondExpect S h Vc U`; root 896's `stepSetPartition` is
its value at `h = 1`. For two continuous `f`, `g` and a constant `C`, the FOUR-POINT RATIO
INEQUALITY over `S` says that for every two configurations `U₁`, `U₀`,

    I_S(f; U₁) · I_S(g; U₀) ≤ C · (I_S(f; U₀) · I_S(g; U₁)).

It is homogeneous in the normalisations, and it is the form of statement that survives rough
cells: with `g = χ` a cutoff of a clean group of shells and `f = F χ`, it says that the
conditional mean of `F` on the clean group is the same, within the factor `C`, at every two
surroundings.

WHAT THE MODULE PROVES.

* `FPR0` (`continuous_patchLinks_pair`, `integral_patchLinks_union_eq`). The patch is
  continuous in the pair; FUBINI FOR PATCHES of the fine lattice over two disjoint sets.
* `FPR1` (`stepSetIntegral`, `stepSetCondExpect_eq_div`, `stepSetPartition_eq_stepSetIntegral`,
  `continuous_stepSetIntegral`, `stepSetIntegral_union_eq`). The one-rung integral; it is
  continuous in the configuration; over a disjoint union it is the integral, over the second
  set, of the one-rung integral over the first.
* `FPR2` (`stepSetIntegral_fourPoint_union`). THE ENLARGEMENT: if the four-point ratio
  inequality holds over `S_a` at every two configurations, it holds over `S_a ∪ S_b` at every
  two configurations, with the same constant. No finite-range property is used.
* `FPR3` (`stepSetPartition_pos`, `stepSetIntegral_two_sided_of_fourPoint`,
  `stepSetCondExpect_two_sided_of_fourPoint`). The partition integral is positive; from the
  four-point inequality and a reference configuration `U₀` with `I(g; U₀) > 0`, with
  `μ = I(f; U₀) / I(g; U₀)`: for every `U`, `I(f; U) ≤ C μ I(g; U)` and `μ I(g; U) ≤ C I(f; U)`,
  and the same for the conditional means `stepSetCondExpect`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every `a`, `β`, coarse field and fine box with nonzero sides, every decidable set (in `FPR2`
every disjoint pair of sets) of fine links, every continuous `f`, `g` and real `C`; in `FPR3`
a reference configuration with `I(g; U₀) > 0`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungFourPointRatioEnlargement4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D

noncomputable section

/-! ## Section 0 (`FPR0`). Patches of the fine lattice -/

/-- **`FPR0` (`continuous_patchLinks_pair`).** The patch is continuous in the pair
    (configuration, values on the set). -/
theorem continuous_patchLinks_pair (G : Type*) [TopologicalSpace G] {N : Fin 4 → ℕ}
    (S : Link4D N → Prop) [DecidablePred S] :
    Continuous (fun p : (Link4D N → G) × (Subtype S → G) ↦ patchLinks S p.2 p.1) := by
  refine continuous_pi fun e ↦ ?_
  by_cases he : S e
  · have h1 : (fun p : (Link4D N → G) × (Subtype S → G) ↦ patchLinks S p.2 p.1 e) =
        fun p ↦ p.2 ⟨e, he⟩ := by
      funext p
      exact patchLinks_of_pos S p.2 p.1 he
    rw [h1]
    exact (continuous_apply (⟨e, he⟩ : Subtype S)).comp continuous_snd
  · have h1 : (fun p : (Link4D N → G) × (Subtype S → G) ↦ patchLinks S p.2 p.1 e) =
        fun p ↦ p.1 e := by
      funext p
      exact patchLinks_of_neg S p.2 p.1 he
    rw [h1]
    exact (continuous_apply e).comp continuous_fst

/-- **`FPR0` (`integral_patchLinks_union_eq`).** FUBINI FOR PATCHES OVER TWO DISJOINT SETS OF
    FINE LINKS. -/
theorem integral_patchLinks_union_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (S_a S_b : Link4D N → Prop) [DecidablePred S_a] [DecidablePred S_b]
    (hdisj : ∀ e : Link4D N, S_a e → ¬ S_b e)
    {g : (Link4D N → G) → ℝ} (hg : Continuous g) (U : Link4D N → G) :
    (∫ u : Subtype (fun e ↦ S_a e ∨ S_b e) → G,
        g (patchLinks (fun e ↦ S_a e ∨ S_b e) u U)
        ∂(Measure.pi fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G)) =
      ∫ u_b : Subtype S_b → G, ∫ u_a : Subtype S_a → G,
        g (patchLinks S_a u_a (patchLinks S_b u_b U))
        ∂(Measure.pi fun _ : Subtype S_a ↦ probHaar G)
        ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) := by
  let idx : Subtype S_a ⊕ Subtype S_b ≃ Subtype (fun e ↦ S_a e ∨ S_b e) :=
    unionLinkEquiv S_a S_b hdisj
  let Θ : ((Subtype S_a → G) × (Subtype S_b → G)) ≃ᵐ
      (Subtype (fun e ↦ S_a e ∨ S_b e) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Subtype S_a ⊕ Subtype S_b ↦ G)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ G) idx)
  have hΘ : MeasurePreserving Θ
      ((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G))
      (Measure.pi fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G) :=
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G) idx).comp
      (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Subtype S_a ⊕ Subtype S_b ↦ probHaar G))
  have hpatch : ∀ (u_a : Subtype S_a → G) (u_b : Subtype S_b → G),
      patchLinks (fun e ↦ S_a e ∨ S_b e) (Θ (u_a, u_b)) U =
        patchLinks S_a u_a (patchLinks S_b u_b U) := by
    intro u_a u_b
    funext e
    by_cases ha : S_a e
    · rw [patchLinks_of_pos (fun e ↦ S_a e ∨ S_b e) _ U (Or.inl ha),
        patchLinks_of_pos S_a u_a _ ha]
      change Equiv.piCongrLeft (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ G) idx
        ((Equiv.sumPiEquivProdPi (fun _ : Subtype S_a ⊕ Subtype S_b ↦ G)).symm (u_a, u_b))
        (idx (Sum.inl ⟨e, ha⟩)) = u_a ⟨e, ha⟩
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · by_cases hb : S_b e
      · rw [patchLinks_of_pos (fun e ↦ S_a e ∨ S_b e) _ U (Or.inr hb),
          patchLinks_of_neg S_a u_a _ ha, patchLinks_of_pos S_b u_b U hb]
        change Equiv.piCongrLeft (fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ G) idx
          ((Equiv.sumPiEquivProdPi (fun _ : Subtype S_a ⊕ Subtype S_b ↦ G)).symm (u_a, u_b))
          (idx (Sum.inr ⟨e, hb⟩)) = u_b ⟨e, hb⟩
        rw [Equiv.piCongrLeft_apply_apply]
        rfl
      · rw [patchLinks_of_neg (fun e ↦ S_a e ∨ S_b e) _ U (fun h ↦ h.elim ha hb),
          patchLinks_of_neg S_a u_a _ ha, patchLinks_of_neg S_b u_b U hb]
  have hin : Continuous (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      patchLinks S_b p.2 U) :=
    (continuous_patchLinks_pair G S_b).comp
      ((continuous_const : Continuous
        fun _ : (Subtype S_a → G) × (Subtype S_b → G) ↦ U).prodMk continuous_snd)
  have hout : Continuous (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      patchLinks S_a p.1 (patchLinks S_b p.2 U)) :=
    (continuous_patchLinks_pair G S_a).comp (hin.prodMk continuous_fst)
  have hint : Integrable (fun p : (Subtype S_a → G) × (Subtype S_b → G) ↦
      g (patchLinks S_a p.1 (patchLinks S_b p.2 U)))
      ((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
    (hg.comp hout).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (∫ u : Subtype (fun e ↦ S_a e ∨ S_b e) → G,
        g (patchLinks (fun e ↦ S_a e ∨ S_b e) u U)
        ∂(Measure.pi fun _ : Subtype (fun e ↦ S_a e ∨ S_b e) ↦ probHaar G))
      = ∫ p : (Subtype S_a → G) × (Subtype S_b → G),
          g (patchLinks (fun e ↦ S_a e ∨ S_b e) (Θ p) U)
          ∂((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
            (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
        (hΘ.integral_comp' (fun u : Subtype (fun e ↦ S_a e ∨ S_b e) → G ↦
          g (patchLinks (fun e ↦ S_a e ∨ S_b e) u U))).symm
    _ = ∫ p : (Subtype S_a → G) × (Subtype S_b → G),
          g (patchLinks S_a p.1 (patchLinks S_b p.2 U))
          ∂((Measure.pi fun _ : Subtype S_a ↦ probHaar G).prod
            (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        change g (patchLinks (fun e ↦ S_a e ∨ S_b e) (Θ (p.1, p.2)) U) =
          g (patchLinks S_a p.1 (patchLinks S_b p.2 U))
        rw [hpatch p.1 p.2]
    _ = ∫ u_b : Subtype S_b → G, ∫ u_a : Subtype S_a → G,
          g (patchLinks S_a u_a (patchLinks S_b u_b U))
          ∂(Measure.pi fun _ : Subtype S_a ↦ probHaar G)
          ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) :=
        MeasureTheory.integral_prod_symm _ hint

/-! ## Section 1 (`FPR1`). The one-rung integral -/

/-- The one-rung integral of `h` over the links of a set `S` of the fine lattice, given the
    coarse field `Vc` and the fine links off `S`: the numerator of `stepSetCondExpect`. -/
def stepSetIntegral (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  ∫ u : Subtype S → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
      wilsonBoltzmann4D s β (patchLinks S u U) * h (patchLinks S u U)
    ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)

/-- **`FPR1` (`stepSetCondExpect_eq_div`).** The one-rung conditional mean is the one-rung
    integral over the partition integral. -/
theorem stepSetCondExpect_eq_div (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h Vc U /
        stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U :=
  rfl

/-- **`FPR1` (`stepSetPartition_eq_stepSetIntegral`).** The partition integral is the one-rung
    integral of the constant 1. -/
theorem stepSetPartition_eq_stepSetIntegral (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U =
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ (1 : ℝ)) Vc U := by
  unfold stepSetPartition stepSetIntegral
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  exact (mul_one _).symm

/-- **`FPR1` (`continuous_stepSetIntegral`).** The one-rung integral of a continuous function
    is continuous in the configuration. -/
theorem continuous_stepSetIntegral (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h : (Link4D Nf → G) → ℝ} (hh : Continuous h) (Vc : Link4D Nc → G) :
    Continuous (fun U : Link4D Nf → G ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S h Vc U) := by
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * h U') :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)).mul hh
  have hcomp := hw.comp (continuous_patchLinks_pair G S)
  have hpar := continuous_parametric_integral_of_continuous
    (μ := Measure.pi (fun _ : Subtype S ↦ probHaar G))
    (f := fun (U : Link4D Nf → G) (u : Subtype S → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
        wilsonBoltzmann4D s β (patchLinks S u U) * h (patchLinks S u U))
    hcomp isCompact_univ
  simp only [Measure.restrict_univ] at hpar
  exact hpar

/-- **`FPR1` (`stepSetIntegral_union_eq`).** Over a disjoint union the one-rung integral is
    the integral, over the second set, of the one-rung integral over the first. -/
theorem stepSetIntegral_union_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b]
    (hdisj : ∀ e : Link4D Nf, S_a e → ¬ S_b e)
    {h : (Link4D Nf → G) → ℝ} (hh : Continuous h) (Vc : Link4D Nc → G)
    (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) h Vc U =
      ∫ u_b : Subtype S_b → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a h Vc (patchLinks S_b u_b U)
        ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) := by
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * h U') :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)).mul hh
  exact integral_patchLinks_union_eq G S_a S_b hdisj hw U

/-! ## Section 2 (`FPR2`). The enlargement -/

/-- **`FPR2` (`stepSetIntegral_fourPoint_union`).** THE ENLARGEMENT: IF THE FOUR-POINT RATIO
    INEQUALITY OF THE ONE-RUNG INTEGRALS HOLDS OVER `S_a` AT EVERY TWO CONFIGURATIONS, IT HOLDS
    OVER `S_a ∪ S_b` AT EVERY TWO CONFIGURATIONS, WITH THE SAME CONSTANT. -/
theorem stepSetIntegral_fourPoint_union (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b]
    (hdisj : ∀ e : Link4D Nf, S_a e → ¬ S_b e)
    {f g : (Link4D Nf → G) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ U₁ U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₀ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc U₁))
    (U₁ U₀ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U₀ ≤
      C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U₁) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Link4D Nf → G) → (Subtype S_b → G) → ℝ, φ = fun U u ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a f Vc (patchLinks S_b u U) :=
    ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : (Link4D Nf → G) → (Subtype S_b → G) → ℝ, γ = fun U u ↦
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S_a g Vc (patchLinks S_b u U) :=
    ⟨_, rfl⟩
  have hpc : ∀ U : Link4D Nf → G, Continuous (fun u : Subtype S_b → G ↦ patchLinks S_b u U) :=
    fun U ↦ (continuous_patchLinks_pair G S_b).comp
      ((continuous_const : Continuous fun _ : Subtype S_b → G ↦ U).prodMk continuous_id)
  have hφc : ∀ U : Link4D Nf → G, Continuous (φ U) := fun U ↦ by
    rw [hφ]
    exact (continuous_stepSetIntegral G hs a β S_a hf Vc).comp (hpc U)
  have hγc : ∀ U : Link4D Nf → G, Continuous (γ U) := fun U ↦ by
    rw [hγ]
    exact (continuous_stepSetIntegral G hs a β S_a hg Vc).comp (hpc U)
  have hF : ∀ U : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) f Vc U =
        ∫ u : Subtype S_b → G, φ U u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) :=
    fun U ↦ by
      rw [hφ]
      exact stepSetIntegral_union_eq G hs a β S_a S_b hdisj hf Vc U
  have hG : ∀ U : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun e ↦ S_a e ∨ S_b e) g Vc U =
        ∫ u : Subtype S_b → G, γ U u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G) :=
    fun U ↦ by
      rw [hγ]
      exact stepSetIntegral_union_eq G hs a β S_a S_b hdisj hg Vc U
  have hpt : ∀ z : (Subtype S_b → G) × (Subtype S_b → G),
      φ U₁ z.1 * γ U₀ z.2 ≤ C * (φ U₀ z.2 * γ U₁ z.1) := fun z ↦ by
    rw [hφ, hγ]
    exact hfour (patchLinks S_b z.1 U₁) (patchLinks S_b z.2 U₀)
  have hL : (∫ u : Subtype S_b → G, φ U₁ u
        ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) *
      (∫ u : Subtype S_b → G, γ U₀ u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) =
      ∫ z : (Subtype S_b → G) × (Subtype S_b → G), φ U₁ z.1 * γ U₀ z.2
        ∂((Measure.pi fun _ : Subtype S_b ↦ probHaar G).prod
          (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
    (MeasureTheory.integral_prod_mul (φ U₁) (γ U₀)).symm
  have hR : (∫ u : Subtype S_b → G, φ U₀ u
        ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) *
      (∫ u : Subtype S_b → G, γ U₁ u ∂(Measure.pi fun _ : Subtype S_b ↦ probHaar G)) =
      ∫ z : (Subtype S_b → G) × (Subtype S_b → G), φ U₀ z.2 * γ U₁ z.1
        ∂((Measure.pi fun _ : Subtype S_b ↦ probHaar G).prod
          (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) := by
    have h1 := MeasureTheory.integral_prod_mul
      (μ := Measure.pi fun _ : Subtype S_b ↦ probHaar G)
      (ν := Measure.pi fun _ : Subtype S_b ↦ probHaar G) (γ U₁) (φ U₀)
    have h2 : (fun z : (Subtype S_b → G) × (Subtype S_b → G) ↦ φ U₀ z.2 * γ U₁ z.1) =
        fun z ↦ γ U₁ z.1 * φ U₀ z.2 := by
      funext z
      exact mul_comm _ _
    rw [h2, h1]
    exact mul_comm _ _
  have hintL : Integrable (fun z : (Subtype S_b → G) × (Subtype S_b → G) ↦
      φ U₁ z.1 * γ U₀ z.2)
      ((Measure.pi fun _ : Subtype S_b ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
    (((hφc U₁).comp continuous_fst).mul
      ((hγc U₀).comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable (fun z : (Subtype S_b → G) × (Subtype S_b → G) ↦
      φ U₀ z.2 * γ U₁ z.1)
      ((Measure.pi fun _ : Subtype S_b ↦ probHaar G).prod
        (Measure.pi fun _ : Subtype S_b ↦ probHaar G)) :=
    (((hφc U₀).comp continuous_snd).mul
      ((hγc U₁).comp continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hF U₁, hG U₀, hF U₀, hG U₁, hL, hR, ← integral_const_mul]
  exact integral_mono hintL (hintR.const_mul C) hpt

/-! ## Section 3 (`FPR3`). The two-sided ratio form -/

/-- **`FPR3` (`stepSetPartition_pos`).** The one-rung partition integral is positive. -/
theorem stepSetPartition_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U := by
  let w : (Subtype S → G) → ℝ := fun u ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (patchLinks S u U) Vc *
      wilsonBoltzmann4D s β (patchLinks S u U)
  have hpc : Continuous (fun u : Subtype S → G ↦ patchLinks S u U) :=
    (continuous_patchLinks_pair G S).comp
      ((continuous_const : Continuous fun _ : Subtype S → G ↦ U).prodMk continuous_id)
  have hw_cont : Continuous w :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)).comp hpc
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  have hu₀_pos : 0 < w u₀ :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  have hmono : (∫ _u : Subtype S → G, w u₀ ∂(Measure.pi fun _ : Subtype S ↦ probHaar G)) ≤
      stepSetPartition G (Nf := Nf) (Nc := Nc) s a β S Vc U :=
    integral_mono (integrable_const _)
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

/-- **`FPR3` (`stepSetIntegral_two_sided_of_fourPoint`).** From the four-point ratio
    inequality and a reference configuration `U₀` with `I(g; U₀) > 0`: with
    `μ = I(f; U₀) / I(g; U₀)`, at every configuration `I(f; U) ≤ C μ I(g; U)` and
    `μ I(g; U) ≤ C I(f; U)`. -/
theorem stepSetIntegral_two_sided_of_fourPoint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (f g : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ U₁ U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₁))
    (U₀ : Link4D Nf → G)
    (hpos : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀)
    (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ /
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀) *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U ∧
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ /
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U ≤
        C * stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U := by
  obtain ⟨If, hIf⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U :=
    ⟨_, rfl⟩
  obtain ⟨Ig, hIg⟩ : ∃ x : ℝ, x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U :=
    ⟨_, rfl⟩
  obtain ⟨If₀, hIf₀⟩ : ∃ x : ℝ,
      x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ := ⟨_, rfl⟩
  obtain ⟨Ig₀, hIg₀⟩ : ∃ x : ℝ,
      x = stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀ := ⟨_, rfl⟩
  have h1 := hfour U U₀
  have h2 := hfour U₀ U
  rw [← hIf, ← hIg, ← hIf₀, ← hIg₀] at h1 h2
  rw [← hIg₀] at hpos
  rw [← hIf, ← hIg, ← hIf₀, ← hIg₀]
  constructor
  · -- If * Ig₀ ≤ C * (If₀ * Ig)
    have e : C * (If₀ / Ig₀) * Ig = C * (If₀ * Ig) / Ig₀ := by
      field_simp
    rw [e, le_div_iff₀ hpos]
    exact h1
  · -- If₀ * Ig ≤ C * (If * Ig₀)
    have e : If₀ / Ig₀ * Ig = If₀ * Ig / Ig₀ := by
      field_simp
    rw [e, div_le_iff₀ hpos]
    have e' : C * If * Ig₀ = C * (If * Ig₀) := by ring
    rw [e']
    exact h2

/-- **`FPR3` (`stepSetCondExpect_two_sided_of_fourPoint`).** THE TWO-SIDED RATIO FORM FOR THE
    ONE-RUNG CONDITIONAL MEANS: with `μ = I(f; U₀) / I(g; U₀)` at a reference configuration,
    at every configuration `E_U[f] ≤ C μ E_U[g]` and `μ E_U[g] ≤ C E_U[f]`. -/
theorem stepSetCondExpect_two_sided_of_fourPoint (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (f g : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ U₁ U₀ : Link4D Nf → G,
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀ ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₁))
    (U₀ : Link4D Nf → G)
    (hpos : 0 < stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀)
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U ≤
        C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ /
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀) *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S g Vc U ∧
      stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S f Vc U₀ /
          stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β S g Vc U₀ *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S g Vc U ≤
        C * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U := by
  obtain ⟨h1, h2⟩ := stepSetIntegral_two_sided_of_fourPoint G s a β S f g Vc C hfour U₀ hpos U
  have hZ := stepSetPartition_pos G hs a β S Vc U
  rw [stepSetCondExpect_eq_div, stepSetCondExpect_eq_div]
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hZ.le
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 hZ.le

end

end Aperanton.OneRungFourPointRatioEnlargement4D
