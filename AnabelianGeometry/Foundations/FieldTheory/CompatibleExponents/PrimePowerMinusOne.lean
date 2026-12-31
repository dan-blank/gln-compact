import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FieldTheory.CompatibleExponents.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsRootsOfUnity

open HE

variable {K : Type} [Field K]

theorem card_eq {p : ℕ} (k : Type) [Field k] [Finite k] [CharP k p] (hp : p.Prime) :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card k = p ^ f := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨n, _, hn⟩ := FiniteField.card k p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

end ConstantsRootsOfUnity
end G
end PadicSections
