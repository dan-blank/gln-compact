import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.Defs
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Tower
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import AnabelianGeometry.Foundations.FunctionFields.Genus.FiniteDimension

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace SUnitFiniteGeneration

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem unif_ex (hF : IsFunField ka K) (P : HPlace ka K) : ∃ t : K, IsUnif P t := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF P
  exact ⟨t, ht⟩

end SUnitFiniteGeneration

end G
end PadicSections
