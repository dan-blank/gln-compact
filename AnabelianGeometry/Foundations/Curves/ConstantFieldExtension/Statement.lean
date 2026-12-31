import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def ConstantExtensionsExist : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (m : ℕ), B.IsFunField ka K → 1 ≤ m →
  ∃ (ka' K' : Type) (_ : Field ka') (_ : Field K') (_ : Algebra ka' K') (_ : Algebra ka ka') (_ : Algebra K K'), ∃ bl, Cx1 ka K ka' K' m bl
def BC0Gen : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl (g : ℤ), B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m → B.IsGenus ka K g → B.IsGenus ka' K' g
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
