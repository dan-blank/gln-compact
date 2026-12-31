import Mathlib

namespace PadicSections
namespace G
namespace MarkedLineValuations

open IntermediateField

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem relfinrank_adjoin_eq_finrank_adjoin (S : L) (T : Set L) (hT : S ∈ T) :
    (adjoin k {S}).relfinrank (adjoin k T) = Module.finrank (adjoin k {S}) (adjoin (adjoin k {S}) T) := by
  have h : adjoin k {S} ≤ adjoin k T := adjoin_simple_le_iff.2 (subset_adjoin _ _ hT)
  rw [relfinrank_eq_finrank_of_le h, extendScalars_adjoin h]

end

end MarkedLineValuations
end G
end PadicSections
