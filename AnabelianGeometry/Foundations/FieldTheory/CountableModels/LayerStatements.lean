import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionModels

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels

def ConstantExtensionRestrictionIso : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ),
    CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A) (T : Set (HPlace Md.k1 Md.L1))
    (T' : Set (HPlace K L)), T.Finite → T' = Md.e '' T →
    (∀ y : twT Md.k1 Md.L1 Md.A1 l T, ∃ y' : twT K L A l T', (y' : A) = Md.jA (y : Md.A1)) ∧
    ∃ rh : towerGaloisGroup₂ K L A l T' ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T, Continuous rh ∧ Continuous rh.symm ∧
      IsModelRestriction l Md rh.toMonoidHom

def AuxiliaryStatementFifteen : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l m b n s : ℕ)
    (Q : Type) [Group Q], CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A)
    (S1 : Fin n → HPlace Md.k1 Md.L1) (P1 : Fin s → HPlace Md.k1 Md.L1) (ze1 : Md.k1)
    (nu : towerGaloisGroup₂ K L A l (Set.range (Md.e ∘ S1)) →* Q)
    (rh : towerGaloisGroup₂ K L A l (Set.range (Md.e ∘ S1)) ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l (Set.range S1)),
    IsModelRestriction l Md rh.toMonoidHom →
    FramedObjectHypotheses (A := A) l m b (Md.e ∘ S1) nu (algebraMap Md.k1 K ze1) (Md.e ∘ P1) →
    FramedObjectHypotheses (A := Md.A1) l m b S1 (nu.comp rh.symm.toMonoidHom) ze1 P1 ∧
    ∀ j, Same (dat K L A l m b j (Md.e ∘ S1) nu (algebraMap Md.k1 K ze1) (Md.e ∘ P1))
      (dat Md.k1 Md.L1 Md.A1 l m b j S1 (nu.comp rh.symm.toMonoidHom) ze1 P1)

end ConstantExtensionModels
end G
end PadicSections
