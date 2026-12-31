import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def PDv : Prop := ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (n : ℕ), B.IsFunField κ F → (n : κ) ≠ 0 → ∀ x : B.PicardZero κ F, ∃ y, n • y = x
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
