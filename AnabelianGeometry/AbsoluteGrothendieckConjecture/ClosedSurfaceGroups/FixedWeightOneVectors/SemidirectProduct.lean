import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.ProPCriterion

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Hi
open AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
noncomputable section

def hc_P (p : ℕ) [Fact p.Prime] (Q : Type) : Type := (Q → ℤ_[p]) × Q

variable {p : ℕ} [Fact p.Prime] {Q : Type} [CommGroup Q]

instance : Mul (hc_P p Q) := ⟨fun u v => ((fun q => u.1 q + v.1 (q * u.2), u.2 * v.2) : (Q → ℤ_[p]) × Q)⟩
instance : One (hc_P p Q) := ⟨((0, 1) : (Q → ℤ_[p]) × Q)⟩
instance : Inv (hc_P p Q) := ⟨fun u => ((fun q => -u.1 (q * u.2⁻¹), u.2⁻¹) : (Q → ℤ_[p]) × Q)⟩
theorem hc_m1 (u v : hc_P p Q) (q : Q) : (u * v).1 q = u.1 q + v.1 (q * u.2) := rfl
theorem hc_m2 (u v : hc_P p Q) : (u * v).2 = u.2 * v.2 := rfl
theorem hc_o1 (q : Q) : (1 : hc_P p Q).1 q = 0 := rfl
theorem hc_o2 : (1 : hc_P p Q).2 = 1 := rfl
theorem hc_i1 (u : hc_P p Q) (q : Q) : u⁻¹.1 q = -u.1 (q * u.2⁻¹) := rfl
theorem hc_i2 (u : hc_P p Q) : u⁻¹.2 = u.2⁻¹ := rfl
theorem hc_eq {u v : hc_P p Q} (h1 : ∀ q, u.1 q = v.1 q) (h2 : u.2 = v.2) : u = v := Prod.ext (funext h1) h2

instance instGroupHc_P : Group (hc_P p Q) := Group.ofLeftAxioms
  (fun x y z => hc_eq (fun q => by simp only [hc_m1, hc_m2, add_assoc, mul_assoc]) (mul_assoc x.2 y.2 z.2))
  (fun x => hc_eq (fun q => by simp only [hc_m1, hc_o1, hc_o2, mul_one, zero_add]) (one_mul x.2))
  (fun x => hc_eq (fun q => by simp only [hc_m1, hc_i1, hc_i2, hc_o1, neg_add_cancel]) (inv_mul_cancel x.2))

variable [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
instance instTopologicalSpaceHc_P : TopologicalSpace (hc_P p Q) := inferInstanceAs (TopologicalSpace ((Q → ℤ_[p]) × Q))
instance instCompactSpaceHc_P : CompactSpace (hc_P p Q) := inferInstanceAs (CompactSpace ((Q → ℤ_[p]) × Q))
instance instT2SpaceHc_P : T2Space (hc_P p Q) := inferInstanceAs (T2Space ((Q → ℤ_[p]) × Q))
instance instTotallyDisconnectedSpaceHc_P : TotallyDisconnectedSpace (hc_P p Q) := inferInstanceAs (TotallyDisconnectedSpace ((Q → ℤ_[p]) × Q))

theorem continuous_semidirect_fst : Continuous fun u : hc_P p Q => u.1 := continuous_fst (X := Q → ℤ_[p]) (Y := Q)
theorem hc_cs : Continuous fun u : hc_P p Q => u.2 := continuous_snd (X := Q → ℤ_[p]) (Y := Q)
theorem hc_ev : Continuous fun z : (Q → ℤ_[p]) × Q => z.1 z.2 :=
  continuous_prod_of_discrete_right.2 fun q => continuous_apply q

instance : IsTopologicalGroup (hc_P p Q) where
  continuous_mul := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) ?_
    · exact ((continuous_apply q).comp (continuous_semidirect_fst.comp continuous_fst)).add (hc_ev.comp ((continuous_semidirect_fst.comp continuous_snd).prodMk
        ((continuous_of_discreteTopology (f := fun x : Q => q * x)).comp (hc_cs.comp continuous_fst))))
    · exact (continuous_of_discreteTopology (f := fun z : Q × Q => z.1 * z.2)).comp
        ((hc_cs.comp continuous_fst).prodMk (hc_cs.comp continuous_snd))
  continuous_inv := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) ?_
    · exact (hc_ev.comp (continuous_semidirect_fst.prodMk
        ((continuous_of_discreteTopology (f := fun x : Q => q * x⁻¹)).comp hc_cs))).neg
    · exact (continuous_of_discreteTopology (f := fun x : Q => x⁻¹)).comp hc_cs

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Hi
