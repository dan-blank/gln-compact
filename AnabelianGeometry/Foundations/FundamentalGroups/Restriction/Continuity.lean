import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionExistence₂

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem normal_unramifiedTower (l : ℕ) (S : Set (HPlace k L)) : Normal L (twT k L A l S) := by
  unfold twT
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => by have := E.2.2.1; infer_instance
  infer_instance

end RestrictionExistence₂
end G
end PadicSections
