import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.SquareZeroDeterminants
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ExtensionToClosure
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.FrobeniusExistence
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Tau
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.IdeleDivisors
import AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalDivisorValues
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.ClassOfPointDifference

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace IdeleDegreeCharacter

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_isFrobeniusOverPlace [Finite ka] (hK : B.IsFunField ka K) (x : B.HPlace ka K) : ∃ g, IsFrobeniusOverPlace x g := by
  obtain ⟨w, hw⟩ := liftEx_holds K x.1
  have hwt : w ≠ ⊤ := ne_top_of_below_ne_top w (by rw [hw]; exact x.2.2)
  obtain ⟨g, hg⟩ := frobEx_holds ka K hK w hwt
  exact ⟨g, w, hw, hg⟩

end IdeleDegreeCharacter
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
