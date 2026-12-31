import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms

noncomputable section

namespace PadicSections
namespace G
namespace TowerTransport₂

open B CompatibleAutomorphismTransport

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']

variable (k L A) in
def Idx (l : ℕ) (S : Set (HPlace k L)) (E : IntermediateField L A) : Prop :=
  FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E

end

end TowerTransport₂
end G
end PadicSections
