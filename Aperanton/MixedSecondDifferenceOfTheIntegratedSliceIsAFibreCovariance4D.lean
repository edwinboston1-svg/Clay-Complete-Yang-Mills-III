/-
  Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
  The stapled block kernel is a product over the coarse links, so a change of one coarse link
  multiplies it by the ratio of two values of that link's kernel. The first difference of the
  integrated slice in one coarse link is minus the logarithm of the fibre mean of that ratio,
  and the MIXED second difference in two coarse links is minus the logarithm of the fibre mean
  of the product of the two ratios over the product of their fibre means: it lies between the
  fibre covariance of the two ratios, with the minus sign, over the product of the means and
  over the mean of the product.
-/
import Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
import Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D

set_option linter.style.header false

/-!
# The mixed second difference of the integrated slice is a fibre covariance

## What it binds

Wilson's expectation `ymExpect4D`, the fibre mean `softFibreMean`, the stapled link kernel
`stapledLinkKer` and block kernel `stapledBlockKer`, and the integrated slice of one block
step, minus the logarithm of Wilson's mean of the block kernel at a coarse field (the density
of the block field, root 1036).

## What it proves

* `MSD0` (`linkKerRatio`, `linkKerRatio_pos`, `continuous_linkKerRatio`,
  `softFibreMean_pos_of_pos`). The ratio `r_ℓ(U) = ker_ℓ(U, g) / ker_ℓ(U, v)` of two values of
  one link kernel is a continuous positive function of the fine field; the fibre mean of a
  continuous positive function is positive.
* `MSD1` (`stapledBlockKer_update`, `stapledBlockKer_update_update`). A CHANGE OF ONE COARSE
  LINK MULTIPLIES THE BLOCK KERNEL BY THE RATIO: `ker(U, V[ℓ ↦ g]) = ker(U, V) r_ℓ(U)`, and for
  two distinct links `ker(U, V[ℓ ↦ g][ℓ' ↦ g']) = ker(U, V) r_ℓ(U) r_ℓ'(U)`.
* `MSD2` (`ymExpect4D_stapledBlockKer_update`, `stapled_integratedSlice_link_firstDifference`).
  THE FIRST DIFFERENCE IN ONE LINK: Wilson's mean of the kernel at `V[ℓ ↦ g]` is its mean at
  `V` times the fibre mean of `r_ℓ`; the integrated slice changes by `−log E_V[r_ℓ]`.
* `MSD3` (`stapled_integratedSlice_mixedSecondDifference`). THE MIXED SECOND DIFFERENCE IN TWO
  DISTINCT LINKS: `F(V[ℓ ↦ g][ℓ' ↦ g']) − F(V[ℓ ↦ g]) − F(V[ℓ' ↦ g']) + F(V) =
  −log (E_V[r_ℓ r_ℓ'] / (E_V[r_ℓ] E_V[r_ℓ']))`.
* `MSD4` (`stapled_integratedSlice_mixedSecondDifference_sandwich`). THE SANDWICH BY THE FIBRE
  COVARIANCE: with `c = E_V[r_ℓ] E_V[r_ℓ'] − E_V[r_ℓ r_ℓ']` (minus the fibre covariance of the
  two ratios), the mixed second difference is at least `c / (E_V[r_ℓ] E_V[r_ℓ'])` and at most
  `c / E_V[r_ℓ r_ℓ']`.

## How it meets the other roots

Root 1036 gives the rise of the integrated slice in ONE coarse link at every state of the
other links from a ceiling of the second differences in that link; its header names what a
comparison of the coarse fields of the two boxes reads beside it, the mixed second difference
in two links summed over the second. `MSD3` and `MSD4` are that quantity in the fibre's words,
at every coupling and every coarse field, with no hypothesis: it is a normalised covariance,
under the fibre law at `V`, of the two links' kernel ratios. The statement that the second
route to S2 asks at the depth where the stiffness is small is therefore a decay of this
covariance in the distance of the two links, summed over the second link: a statement on the
correlations of the fibre at the block scale. For two links whose kernels read disjoint sets
of fine links it is `0` exactly when the two ratios are uncorrelated under the fibre law. The
count read from root 961 stays seven.

## Its strength

Every statement holds with no hypothesis beyond the continuity of the plaquette function and
`ℓ ≠ ℓ'`. `MSD3` is an identity; `MSD4` is two inequalities with no constant.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous plaquette function, every
pair of boxes with nonzero sides, every sharpness and coupling, every coarse field, every pair
of distinct coarse links and every pair of values.
-/

set_option autoImplicit false

namespace Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D

noncomputable section

/-! ## Section 0 (`MSD0`). The ratio of two values of a link kernel -/

/-- **`MSD0` (`linkKerRatio`).** The ratio of the stapled kernel of the coarse link `ℓ` at the
    value `g` to its value at `v`, as a function of the fine field. -/
def linkKerRatio (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} (s : G → ℝ)
    (a : ℝ) (ℓ : Link4D Nc) (v g : G) (U : Link4D Nf → G) : ℝ :=
  stapledLinkKer G s a U ℓ g / stapledLinkKer G s a U ℓ v

/-- **`MSD0` (`linkKerRatio_pos`).** The ratio is positive. -/
theorem linkKerRatio_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) (v g : G) (U : Link4D Nf → G) :
    0 < linkKerRatio G s a ℓ v g U :=
  div_pos (stapledLinkKer_pos G hs a U ℓ g) (stapledLinkKer_pos G hs a U ℓ v)

/-- **`MSD0` (`continuous_linkKerRatio`).** The ratio is a continuous function of the fine
    field. -/
theorem continuous_linkKerRatio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (ℓ : Link4D Nc) (v g : G) :
    Continuous fun U : Link4D Nf → G ↦ linkKerRatio G s a ℓ v g U :=
  (Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D.continuous_stapledLinkKer_left
      G hs a ℓ g).div
    (Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D.continuous_stapledLinkKer_left
      G hs a ℓ v)
    fun U ↦ (stapledLinkKer_pos G hs a U ℓ v).ne'

/-- **`MSD0` (`softFibreMean_pos_of_pos`).** The fibre mean of a continuous positive function
    under a continuous positive weight is positive. -/
theorem softFibreMean_pos_of_pos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (hFpos : ∀ U, 0 < F U) :
    0 < softFibreMean G s β κ F :=
  div_pos (ymExpect4D_pos_of_pos hs β (hκ.mul hF) fun U ↦ mul_pos (hκpos U) (hFpos U))
    (ymExpect4D_pos_of_pos hs β hκ hκpos)

/-! ## Section 1 (`MSD1`). A change of one coarse link multiplies the block kernel -/

/-- **`MSD1` (`stapledBlockKer_update`).** A CHANGE OF ONE COARSE LINK MULTIPLIES THE BLOCK
    KERNEL BY THE RATIO of the two values of that link's kernel. -/
theorem stapledBlockKer_update (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * linkKerRatio G s a ℓ (V ℓ) g U := by
  unfold stapledBlockKer linkKerRatio
  have hmem : ℓ ∈ (Finset.univ : Finset (Link4D Nc)) := Finset.mem_univ ℓ
  rw [← Finset.mul_prod_erase Finset.univ
      (fun x : Link4D Nc ↦ stapledLinkKer G s a U x (Function.update V ℓ g x)) hmem,
    ← Finset.mul_prod_erase Finset.univ
      (fun x : Link4D Nc ↦ stapledLinkKer G s a U x (V x)) hmem]
  have herase : ∏ x ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ,
        stapledLinkKer G s a U x (Function.update V ℓ g x) =
      ∏ x ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ, stapledLinkKer G s a U x (V x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [herase, Function.update_self]
  have hB : stapledLinkKer G s a U ℓ (V ℓ) * (stapledLinkKer G s a U ℓ (V ℓ))⁻¹ = 1 :=
    mul_inv_cancel₀ (stapledLinkKer_pos G hs a U ℓ (V ℓ)).ne'
  rw [div_eq_mul_inv]
  linear_combination (-(stapledLinkKer G s a U ℓ g *
    ∏ x ∈ (Finset.univ : Finset (Link4D Nc)).erase ℓ, stapledLinkKer G s a U x (V x))) * hB

/-- **`MSD1` (`stapledBlockKer_update_update`).** TWO DISTINCT COARSE LINKS: the block kernel
    is multiplied by the product of the two ratios. -/
theorem stapledBlockKer_update_update (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc} (hne : ℓ' ≠ ℓ) (g g' : G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (Function.update (Function.update V ℓ g) ℓ' g') =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        (linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U) := by
  rw [stapledBlockKer_update G hs a U (Function.update V ℓ g) ℓ' g',
    stapledBlockKer_update G hs a U V ℓ g, Function.update_of_ne hne, mul_assoc]

/-! ## Section 2 (`MSD2`). The first difference in one link -/

/-- **`MSD2` (`ymExpect4D_stapledBlockKer_update`).** Wilson's mean of the block kernel at
    `V[ℓ ↦ g]` is its mean at `V` times the fibre mean at `V` of the ratio. -/
theorem ymExpect4D_stapledBlockKer_update (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G)
    (ℓ : Link4D Nc) (g : G) :
    ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g)) =
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) *
        softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) := by
  have hZ := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β V
  have hfun : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g)) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        linkKerRatio G s a ℓ (V ℓ) g U :=
    funext fun U ↦ stapledBlockKer_update G hs a U V ℓ g
  rw [hfun]
  change _ = ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) *
    (ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        linkKerRatio G s a ℓ (V ℓ) g U) /
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hZ.ne']

/-- **`MSD2` (`stapled_integratedSlice_link_firstDifference`).** THE FIRST DIFFERENCE IN ONE
    LINK: the integrated slice at `V[ℓ ↦ g]` is the integrated slice at `V` minus the
    logarithm of the fibre mean at `V` of the ratio. -/
theorem stapled_integratedSlice_link_firstDifference (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) (g : G) :
    -Real.log (ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g))) =
      -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) -
        Real.log (softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U)) := by
  have hZ := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β V
  have hm := softFibreMean_pos_of_pos G hs β
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V)
    (fun U ↦ stapledBlockKer_pos G hs a U V)
    (continuous_linkKerRatio G (Nf := Nf) hs a ℓ (V ℓ) g)
    (fun U ↦ linkKerRatio_pos G hs a ℓ (V ℓ) g U)
  rw [ymExpect4D_stapledBlockKer_update G hs a β V ℓ g, Real.log_mul hZ.ne' hm.ne']
  ring

/-! ## Section 3 (`MSD3`, `MSD4`). The mixed second difference in two links -/

/-- **`MSD3` (`stapled_integratedSlice_mixedSecondDifference`).** THE MIXED SECOND DIFFERENCE
    OF THE INTEGRATED SLICE IN TWO DISTINCT COARSE LINKS is minus the logarithm of the fibre
    mean of the product of the two kernel ratios over the product of their fibre means. -/
theorem stapled_integratedSlice_mixedSecondDifference (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc} (hne : ℓ' ≠ ℓ) (g g' : G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
            (Function.update (Function.update V ℓ g) ℓ' g'))) -
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g))) -
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
            (Function.update V ℓ' g'))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) =
      -Real.log (softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U) /
          (softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
              (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
              (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') g' U))) := by
  have hκ := continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hr := continuous_linkKerRatio G (Nf := Nf) hs a ℓ (V ℓ) g
  have hr' := continuous_linkKerRatio G (Nf := Nf) hs a ℓ' (V ℓ') g'
  have hrpos := linkKerRatio_pos G (Nf := Nf) hs a ℓ (V ℓ) g
  have hr'pos := linkKerRatio_pos G (Nf := Nf) hs a ℓ' (V ℓ') g'
  have hZ := ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β V
  have hm1 := softFibreMean_pos_of_pos G hs β hκ hκpos hr hrpos
  have hm2 := softFibreMean_pos_of_pos G hs β hκ hκpos hr' hr'pos
  have hrr : Continuous fun U : Link4D Nf → G ↦
      linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U := hr.mul hr'
  have hm12 := softFibreMean_pos_of_pos G hs β hκ hκpos hrr
    (fun U ↦ mul_pos (hrpos U) (hr'pos U))
  have hfun : (fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (Function.update (Function.update V ℓ g) ℓ' g')) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        (linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U) :=
    funext fun U ↦ stapledBlockKer_update_update G hs a U V hne g g'
  have h12 : ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
        (Function.update (Function.update V ℓ g) ℓ' g')) =
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) *
        softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U *
            linkKerRatio G s a ℓ' (V ℓ') g' U) := by
    rw [hfun]
    change _ = ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) *
      (ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          (linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U)) /
        ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hZ.ne']
  rw [h12, ymExpect4D_stapledBlockKer_update G hs a β V ℓ g,
    ymExpect4D_stapledBlockKer_update G hs a β V ℓ' g', Real.log_mul hZ.ne' hm12.ne',
    Real.log_mul hZ.ne' hm1.ne', Real.log_mul hZ.ne' hm2.ne',
    Real.log_div hm12.ne' (mul_pos hm1 hm2).ne', Real.log_mul hm1.ne' hm2.ne']
  ring

/-- **`MSD4` (`stapled_integratedSlice_mixedSecondDifference_sandwich`).** THE SANDWICH BY THE
    FIBRE COVARIANCE: with `m₁`, `m₂` the fibre means of the two kernel ratios and `m₁₂` the
    fibre mean of their product, the mixed second difference of the integrated slice in the
    two links is at least `(m₁ m₂ − m₁₂) / (m₁ m₂)` and at most `(m₁ m₂ − m₁₂) / m₁₂`. -/
theorem stapled_integratedSlice_mixedSecondDifference_sandwich (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (V : Link4D Nc → G) {ℓ ℓ' : Link4D Nc} (hne : ℓ' ≠ ℓ) (g g' : G) :
    (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') g' U) -
        softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U)) /
        (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') g' U)) ≤
      -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update (Function.update V ℓ g) ℓ' g'))) -
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ g))) -
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ' g'))) +
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ∧
    -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update (Function.update V ℓ g) ℓ' g'))) -
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ g))) -
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ' g'))) +
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) *
          softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') g' U) -
        softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U)) /
        softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U) := by
  have hκ := continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hr := continuous_linkKerRatio G (Nf := Nf) hs a ℓ (V ℓ) g
  have hr' := continuous_linkKerRatio G (Nf := Nf) hs a ℓ' (V ℓ') g'
  have hrpos := linkKerRatio_pos G (Nf := Nf) hs a ℓ (V ℓ) g
  have hr'pos := linkKerRatio_pos G (Nf := Nf) hs a ℓ' (V ℓ') g'
  have hm1 := softFibreMean_pos_of_pos G hs β hκ hκpos hr hrpos
  have hm2 := softFibreMean_pos_of_pos G hs β hκ hκpos hr' hr'pos
  have hrr : Continuous fun U : Link4D Nf → G ↦
      linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U := hr.mul hr'
  have hm12 := softFibreMean_pos_of_pos G hs β hκ hκpos hrr
    (fun U ↦ mul_pos (hrpos U) (hr'pos U))
  rw [stapled_integratedSlice_mixedSecondDifference G hs a β V hne g g']
  obtain ⟨m1, hm1def⟩ : ∃ m1 : ℝ, m1 = softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
      (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U) := ⟨_, rfl⟩
  obtain ⟨m2, hm2def⟩ : ∃ m2 : ℝ, m2 = softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
      (fun U ↦ linkKerRatio G s a ℓ' (V ℓ') g' U) := ⟨_, rfl⟩
  obtain ⟨m12, hm12def⟩ : ∃ m12 : ℝ, m12 = softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
      (fun U ↦ linkKerRatio G s a ℓ (V ℓ) g U * linkKerRatio G s a ℓ' (V ℓ') g' U) :=
    ⟨_, rfl⟩
  rw [← hm1def, ← hm2def, ← hm12def]
  rw [← hm1def] at hm1
  rw [← hm2def] at hm2
  rw [← hm12def] at hm12
  have hp : 0 < m1 * m2 := mul_pos hm1 hm2
  have hx : 0 < m12 / (m1 * m2) := div_pos hm12 hp
  have hy : 0 < m1 * m2 / m12 := div_pos hp hm12
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos hy
  have hinv : Real.log (m1 * m2 / m12) = -Real.log (m12 / (m1 * m2)) := by
    rw [← Real.log_inv, inv_div]
  have e1 : (m1 * m2 - m12) / (m1 * m2) = 1 - m12 / (m1 * m2) := by
    rw [sub_div, div_self hp.ne']
  have e2 : (m1 * m2 - m12) / m12 = m1 * m2 / m12 - 1 := by
    rw [sub_div, div_self hm12.ne']
  rw [e1, e2]
  constructor
  · linarith
  · linarith

end

end Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
