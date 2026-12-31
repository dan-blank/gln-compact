import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finite_places_valuation_ne_one₃ [IsAlgClosed k] (hK : IsFunField k K) {f : K} (hf : f ≠ 0) :
    {P : HPlace k K | P.1.valuation f ≠ 1}.Finite := by
  have hB := functionFieldDivisorFacts_of hK
  obtain ⟨D, hD⟩ := hB.ex f hf
  refine (D.support.finite_toSet).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hB.unif P
  apply hP
  rw [hD P t ht, h0, zpow_zero]

theorem finite_places_valuation_lt_one [IsAlgClosed k] (hK : IsFunField k K) {f : K} (hf : f ≠ 0) :
    {P : HPlace k K | P.1.valuation f < 1}.Finite :=
  (finite_places_valuation_ne_one₃ hK hf).subset fun _ hP => ne_of_lt hP

end G
end PadicSections

end
