import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def RaySubgroupOfDivisor (f : B.HDiv ka K) : Subgroup (Ide ka K) := Subgroup.closure {h : Ide ka K | ∃ a : Kˣ, ∀ v, (h : B.HPlace ka K → Kˣ) v = a} ⊔ UnitIdelesOneModDivisor f
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
