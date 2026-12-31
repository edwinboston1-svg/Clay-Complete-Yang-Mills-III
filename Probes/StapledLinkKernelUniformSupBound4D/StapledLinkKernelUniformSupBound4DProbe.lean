import Aperanton.StapledLinkKernelUniformSupBound4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.ClayYangMillsDefs
open Aperanton.StapledLinkKernelUniformSupBound4D

/- PROBE 1 (the claim of the control is false). The link kernel integrates to one over the
   coarse link value, so it is not at most 1/2 at every value: at every fine field, link and
   sharpness some value has a kernel above 1/2. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    ¬ ∀ v : G, stapledLinkKer G (charPlaq G R) a U ℓ v ≤ 1 / 2 := by
  intro h
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hint := integral_stapledLinkKer G hs a U ℓ
  have hle : ∫ v : G, stapledLinkKer G (charPlaq G R) a U ℓ v ∂(probHaar G) ≤
      ∫ _v : G, (1 / 2 : ℝ) ∂(probHaar G) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun v ↦ (stapledLinkKer_pos G hs a U ℓ v).le)
      (integrable_const _) (Eventually.of_forall h)
  have h2 : ∫ _v : G, (1 / 2 : ℝ) ∂(probHaar G) = 1 / 2 := by simp
  rw [hint, h2] at hle
  norm_num at hle

/- PROBE 2 (the use of the bound). A value whose link action is below the action of some `v₀`
   by at least `c` has a kernel at most the constant times `exp (-c)`, at every fine field. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) {c : ℝ}
    (hc : c ≤ stapledLinkAct (charPlaq G R) a U ℓ v₀ - stapledLinkAct (charPlaq G R) a U ℓ v) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2)) * Real.exp (-c) :=
  (stapledLinkKer_le_poly G R hd a U ℓ v v₀).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

/- PROBE 3 (the lattice's sharpness). For a compact connected simple Lie group at the sharpness
   `a_ker β` of the block step the kernel of a coarse link is at most a power of
   `1 + a_ker β`, at every fine field. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} {a_ker β : ℝ} (ha : 0 ≤ a_ker) (hβ : 0 ≤ β)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkKer G L.carrier.wilsonPlaq (a_ker * β) U ℓ v ≤
      Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + a_ker * β)) ^ (L.repDim * (L.repDim * 2)) := by
  have h := simple_stapledLinkKer_le_poly L (a_ker * β) U ℓ v v
  rw [sub_self, neg_zero, Real.exp_zero, mul_one, abs_of_nonneg (mul_nonneg ha hβ)] at h
  exact h

#print axioms stapledLinkKer_le_poly
#print axioms simple_stapledLinkKer_le_poly
