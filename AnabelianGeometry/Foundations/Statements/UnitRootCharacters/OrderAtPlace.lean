import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def Og (v : B.HPlace ka K) (x : K) (k : ℤ) : Prop := ∀ t, B.IsUnif v t → v.1.valuation x ≤ v.1.valuation t ^ k
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
