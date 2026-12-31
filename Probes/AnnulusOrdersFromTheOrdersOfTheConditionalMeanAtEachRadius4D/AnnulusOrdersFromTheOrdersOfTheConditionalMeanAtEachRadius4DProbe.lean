/-
  Known answers of root 1673,
  AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D.
  KA1: with one term, the moment bounds pass to a variable below that term.
  KA2: at the radius `0` the annulus has no radius and the moment bounds hold.
  KA3: with one term, the moment bounds pass to the variable `0`.
-/
import Aperanton.AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.DyadicMomentsToExponentialTailsAndIntegrals4D
open Aperanton.JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D
open Aperanton.AnnulusOrdersFromTheOrdersOfTheConditionalMeanAtEachRadius4D

namespace Aperanton.OrdersAtEachRadiusProbe

noncomputable section

theorem ka1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w X X0 : Ω → ℝ} {n : ℕ} {B : ℝ}
    (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) (hm : Measurable X0) (h0 : ∀ x, 0 ≤ X0 x)
    (hb : ∀ x, X0 x ≤ 2 * n) (hX0 : ∀ x, 0 ≤ X x) (hle : ∀ x, X x ≤ X0 x)
    (ho : Orders μ w X0 n B) : Orders μ w X n B :=
  orders_of_average hw hp (R := 1) one_pos (Xj := fun _ ↦ X0) (fun _ ↦ hm) (fun _ ↦ h0)
    (fun _ ↦ hb) hX0 (fun x ↦ by simpa using hle x) (fun _ ↦ ho)

theorem ka2 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M : ℕ} [NeZero M] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (r : ℕ)
    {S : Set (Link4D (cube4 M) → G)} (hS : MeasurableSet S) (W : Link4D (cube4 M) → G)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ : Continuous (ψ 0))
    {a : ℝ} (ha : 0 ≤ a) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hn : a * (2 * siteZeroSupNorm ψ) ≤ 2 * n) :
    Orders (ballLinkHaar G M r 0) (ballDensity s β r S W)
      (fun u ↦ a * |annulusCondCentred G s β M 0 ψ 0 (patchBallLinks M r 0 u W)|) n B :=
  annulus_orders_of_orders_at_each_radius hs β r 0 hS W ψ hψ ha hB hn (fun j ↦ j.elim0)

theorem ka3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w X0 : Ω → ℝ} {n : ℕ} {B : ℝ}
    (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) (hm : Measurable X0) (h0 : ∀ x, 0 ≤ X0 x)
    (hb : ∀ x, X0 x ≤ 2 * n) (ho : Orders μ w X0 n B) :
    Orders μ w (fun _ ↦ (0 : ℝ)) n B :=
  ka1 hw hp hm h0 hb (fun _ ↦ le_rfl) h0 ho

end
end Aperanton.OrdersAtEachRadiusProbe

#print axioms Aperanton.OrdersAtEachRadiusProbe.ka1
#print axioms Aperanton.OrdersAtEachRadiusProbe.ka2
#print axioms Aperanton.OrdersAtEachRadiusProbe.ka3
