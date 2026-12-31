import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_LSp_iff_inL₂ {D : B.HDiv ka K} {f : K} : f ∈ B.LSp D ↔ B.InL D f :=
  ⟨PadicSections.K.inL_of_mem_LSp, fun h => Submodule.subset_span h⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
