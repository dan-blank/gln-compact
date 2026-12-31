import AnabelianGeometry.Foundations.FieldTheory.FiniteFields.CloseRoot
import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Defs
import AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.GeometricKernel
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFrobeniusProduct

open B HR AffineCurveCorrespondences

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem one (w : ValuationSubring (HE.Cl K)) : HE.InertAt (1 : HE.GK K) w :=
  ⟨fun _ => Iff.rfl, fun a _ => by
    show w.valuation (a - a) < 1
    rw [sub_self, Valuation.map_zero]; exact zero_lt_one⟩

omit [Fact p.Prime] [CharP K p] in
theorem mul {i j : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hi : HE.InertAt i w) (hj : HE.InertAt j w) :
    HE.InertAt (i * j) w := by
  have hmul : ∀ x, (i * j) x = i (j x) := fun x => rfl
  refine ⟨fun x => by rw [hmul, hi.1, hj.1], fun a ha => ?_⟩
  rw [hmul]
  have e : i (j a) - a = (i (j a) - j a) + (j a - a) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.valuation.map_add _ _) (max_lt (hi.2 _ ((hj.1 a).2 ha)) (hj.2 a ha))

omit [Fact p.Prime] [CharP K p] in
theorem inv {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hi : HE.InertAt i w) : HE.InertAt i⁻¹ w := by
  have hii : ∀ x, i (i⁻¹ x) = x := fun x => by simp
  have hinv : ∀ x, i⁻¹ x ∈ w ↔ x ∈ w := fun x => by
    have := hi.1 (i⁻¹ x); rw [hii] at this; exact this.symm
  refine ⟨hinv, fun a ha => ?_⟩
  have h := hi.2 _ ((hinv a).2 ha)
  rw [hii] at h
  rw [← Valuation.map_neg, neg_sub]; exact h

end InertiaFrobeniusProduct
end G
end PadicSections
