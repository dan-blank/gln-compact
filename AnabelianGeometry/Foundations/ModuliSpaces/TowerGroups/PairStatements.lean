import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence
import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.IntegerPolynomials
import AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.Sequences
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR CurveSequenceGaloisGroups
noncomputable section
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) {ι : Type} (y : ValuationSubring K → ι → kF (K := K) p)
def ForAllBaseData (P : ∀ (p l : ℕ) (K : Type) [Field K] (_ : BadPlacesBaseData p K) (ι : Type) (_ : ValuationSubring K → ι → kF (K := K) p), Prop) : Prop :=
  ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    IsFunField ka K → ∀ (Β : BadPlacesBaseData p K) (ι : Type) [Finite ι] y, Β.IsValidBase l → Rat Β y → P p l K Β ι y
variable {n : ℕ} (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A)
end
end LabelledCurveModuli
end G
end PadicSections
