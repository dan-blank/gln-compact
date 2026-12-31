import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def ClosureConstantField (p : ℕ) : Subfield (Cl K) := Subfield.closure (kSet (K := K) p)

def SubfieldInclusionAlgebra {k L : Subfield (Cl K)} (h : k ≤ L) : Algebra k L :=
  (Subfield.inclusion h).toAlgebra

def GeometricGroupOfSubfield (L : Subfield (Cl K)) : Set (GK K) := {g | ∀ x ∈ L, g x = x}

end G
end PadicSections

end
