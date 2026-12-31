import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (T : UnitRootTestData ka K k) (D : DualNodeData k L T.m)
def DualNodeData.P (n : ℤ) : Submodule k L := B.LSp (Finsupp.single D.a₀ n : B.HDiv k L)
end
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
