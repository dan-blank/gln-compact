import Mathlib
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace NewPointExtension

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

def New {F : Fam} (o : MarkedFamilyMember F) (x : HPlace F.k (F.L o.i)) : Prop :=
  (∀ a, x ≠ o.P a) ∧ ∀ c, x ≠ F.S o.i c

def snocObject {F : Fam} (o : MarkedFamilyMember F) (x : HPlace F.k (F.L o.i)) (hx : New o x) : MarkedFamilyMember F where
  i := o.i
  s := o.s + 1
  P := Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x
  inj := by
    intro a c h
    refine Fin.lastCases (motive := fun a => _ = Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x c → a = c) ?_ ?_ a h
    · refine Fin.lastCases (motive := fun c => Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x (Fin.last _) = Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x c → Fin.last _ = c) ?_ ?_ c
      · intro _; rfl
      · intro c h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hx.1 c)
    · intro a
      refine Fin.lastCases (motive := fun c => Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x a.castSucc = Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x c → a.castSucc = c) ?_ ?_ c
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hx.1 a)
      · intro c h; simp only [Fin.snoc_castSucc] at h; rw [o.inj h]
  off := by
    intro a c
    refine Fin.lastCases (motive := fun a => Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x a ≠ F.S o.i c) ?_ ?_ a
    · simp only [Fin.snoc_last]; exact hx.2 c
    · intro a; simp only [Fin.snoc_castSucc]; exact o.off a c

end NewPointExtension
end G
end PadicSections
