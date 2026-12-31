import Mathlib
import AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Statement
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

noncomputable section

namespace PadicSections
namespace G

open HE

def InertiaTransferFiniteExt : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → p.Prime → l.Prime → p ≠ l →
    (∀ (F : IntermediateField K (Cl K)), FiniteDimensional K F →
      ∀ (r : ℕ) [Fact r.Prime], r ≠ p → TameGeneratorAndFrattiniForm p F (Cl K) r) → ProLInertiaInProcyclicClosure (K := K) p l

def FunctionFieldPlaceCondition : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → l.Prime → p ≠ l → ∀ D : Datum K, DensityEvaluationRootConditions p l D → ∀ io ch, EmbeddingWithCharacters p l D io ch →
      KummerClassZeroOfUnramified p l D

end G
end PadicSections

end
