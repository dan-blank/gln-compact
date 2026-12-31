import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
structure BadPlacesBaseData (p : ℕ) (K : Type) [Field K] where
  S₀ : Set (ValuationSubring K)
  up : ValuationSubring K → ValuationSubring (HE.Cl K)
  dg : ValuationSubring K → ℕ
  ze : ℕ → kF (K := K) p
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K)
variable {n : ℕ} (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A)
end
end LabelledCurveModuli
end G
end PadicSections
