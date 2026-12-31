import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion

noncomputable section

namespace PadicSections
namespace G

open HE

def FrobeniusFixingFiniteExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K → ∀ (E : IntermediateField K (Cl K)),
    FiniteDimensional K E → ∃ s ∈ E.fixingSubgroup, ∃ d : ℕ, 1 ≤ d ∧
      ∀ x ∈ kSet (K := K) p, s x = x ^ (p ^ d)

end G
end PadicSections

end
