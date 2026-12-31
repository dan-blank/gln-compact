import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDecompositionRestriction

open InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem y_mem (C : IntermediateField (RationalBaseField₂ k0 y) Kt) : y ∈ C := by
  have := C.algebraMap_mem (⟨y, IntermediateField.mem_adjoin_simple_self k0 y⟩ : RationalBaseField₂ k0 y)
  simpa using this

variable {q : ℕ}

variable [NeZero q]

end FrobeniusDecompositionRestriction
end G
end PadicSections
