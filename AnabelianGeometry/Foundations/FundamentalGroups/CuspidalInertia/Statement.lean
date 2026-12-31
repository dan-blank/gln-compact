import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedCharsFinite₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
      {ch : H →* Multiplicative (ZMod (l ^ c)) | IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch}.Finite

end G
end PadicSections

end
