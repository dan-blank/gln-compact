import Mathlib
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ Matrix

def IsFixedDivisor {X : Type} (σ : Equiv.Perm X) (D : X →₀ ℕ) : Prop := ∀ x, D (σ x) = D x
def tv {X K : Type} [CommRing K] (τ : X → K) (D : X →₀ ℕ) : K := D.prod fun x k => τ x ^ k
noncomputable def an {X K : Type} [CommRing K] (σ : Equiv.Perm X) (τ : X → K) (n : ℕ) : K := ∑ᶠ D ∈ {D | IsFixedDivisor σ D ∧ (D.sum fun _ k => k) = n}, tv τ D
end Kal
end G
end PadicSections
