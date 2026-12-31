import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def Cx1 (ka K ka' K' : Type) [Field ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] (m : ℕ) (bl : B.HPlace ka' K' → B.HPlace ka K) : Prop :=
  Nat.card ka' = Nat.card ka ^ m ∧ B.IsFunField ka' K' ∧ (∀ a, algebraMap K K' (algebraMap ka K a) = algebraMap ka' K' (algebraMap ka ka' a)) ∧
  Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤ ∧ ∀ y, (bl y).1 = y.1.comap (algebraMap K K')
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
