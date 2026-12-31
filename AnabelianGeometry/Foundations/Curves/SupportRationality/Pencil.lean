import Mathlib
import AnabelianGeometry.Foundations.Curves.SupportRationality.Statement
import AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree
import AnabelianGeometry.Foundations.Curves.RationalSpan.FieldOfDefinition

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

def RationalPointOfUniformizer : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (h : C.F) (V : C.CurvePlace₂), IsSepClosed L → h ∈ C.FunctionSubfieldOver L →
    B.IsUnif V h → C.IsRationalPointOver L V

end PadicSections.G.ThetaVarieties
