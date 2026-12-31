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

def IsUnramifiedGeometricCharacter (n : ℕ) (L : Subfield (Cl K)) (χ : GK K → Cl K) : Prop :=
  (∀ g ∈ GeometricGroupOfSubfield L, ∀ h ∈ GeometricGroupOfSubfield L, χ (g * h) = χ g * χ h) ∧
  (∀ g ∈ GeometricGroupOfSubfield L, χ g ^ n = 1) ∧
  (∃ N : Subgroup (GK K), IsOpen (N : Set (GK K)) ∧ ∀ g ∈ N, g ∈ GeometricGroupOfSubfield L → χ g = 1) ∧
  ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → χ g = 1

end G
end PadicSections

end
