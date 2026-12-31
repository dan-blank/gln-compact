import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace CapD

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IsPlaceOverConstants (V : ValuationSubring K) : Prop := V ≠ ⊤ ∧ ∀ c : ka, algebraMap ka K c ∈ V

def SUnit (S : Set (ValuationSubring K)) (f : K) : Prop :=
  f ≠ 0 ∧ ∀ V : ValuationSubring K, IsPlaceOverConstants (ka := ka) V → V ∉ S → f ∈ V ∧ f⁻¹ ∈ V

end CapD

open CapD

end G
end PadicSections
