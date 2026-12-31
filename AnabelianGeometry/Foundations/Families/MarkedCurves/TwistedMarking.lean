import Mathlib
import AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import AnabelianGeometry.Foundations.Families.TowerTransport.EqualIntermediateFields
import AnabelianGeometry.Foundations.Families.TowerTransport.EqualFieldsGaloisGroups

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConstantsMarking

open B HR TwistedConstantsFunctionField
open EqualIntermediateFieldCast (tc fieldCast_algebraMap)
open EqualFieldGaloisCast (dc)
open scoped Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem stab_iff {T1 T2 : IntermediateField L A} (h : T1 = T2) (W2 : ValuationSubring T2) (τ : T1 ≃ₐ[L] T1) :
    (∀ a, τ a ∈ W2.comap (tc h).toRingHom ↔ a ∈ W2.comap (tc h).toRingHom) ↔
      ∀ b, dc h τ b ∈ W2 ↔ b ∈ W2 := by
  subst h; exact Iff.rfl

variable {n l : ℕ} (σ : k ≃+* k) (S0 : Fin n → HPlace k L)
  (hT : @twT k L A _ _ (twA σ) _ _ l (Set.range fun i => twistedConstantsPlace σ (S0 i)) = twT k L A l (Set.range S0))

end TwistedConstantsMarking
end G
end PadicSections
