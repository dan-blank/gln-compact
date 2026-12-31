import Mathlib
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ExtensionIsSnoc

open B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

def New {F : Fam} (o : MarkedFamilyMember F) (Y : HPlace F.k (F.L o.i)) : Prop :=
  (∀ a, Y ≠ o.P a) ∧ ∀ c, Y ≠ F.S o.i c

def snocObject {F : Fam} (o : MarkedFamilyMember F) (Y : HPlace F.k (F.L o.i)) (hY : New o Y) : MarkedFamilyMember F where
  i := o.i
  s := o.s + 1
  P := Fin.snoc o.P Y
  inj := Fin.snoc_injective_of_injective o.inj (by rintro ⟨a, ha⟩; exact hY.1 a ha.symm)
  off := by
    intro a c
    induction a using Fin.lastCases with
    | cast a => simpa only [Fin.snoc_castSucc] using o.off a c
    | last => simpa only [Fin.snoc_last] using hY.2 c

theorem snocObject_ext {F : Fam} (o : MarkedFamilyMember F) (Y : HPlace F.k (F.L o.i)) (hY : New o Y) :
    Ext F o (snocObject o Y hY) :=
  ⟨rfl, rfl, fun a => by simp [snocObject]⟩

end ExtensionIsSnoc
end G
end PadicSections
