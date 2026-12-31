import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM

@[ext] structure r1_H {A C : Type} [AddCommGroup A] [AddCommGroup C] (B : A →+ A →+ C) where
  x : A
  z : C

section
variable {A C : Type} [AddCommGroup A] [AddCommGroup C] {B : A →+ A →+ C}

instance r1_HMul : Mul (r1_H B) := ⟨fun a b => ⟨a.x + b.x, a.z + b.z + B a.x b.x⟩⟩
instance r1_HOne : One (r1_H B) := ⟨⟨0, 0⟩⟩
instance r1_HInv : Inv (r1_H B) := ⟨fun a => ⟨-a.x, -a.z + B a.x a.x⟩⟩

@[simp] theorem r1_Hmul_x (a b : r1_H B) : (a * b).x = a.x + b.x := rfl
@[simp] theorem r1_Hmul_z (a b : r1_H B) : (a * b).z = a.z + b.z + B a.x b.x := rfl
@[simp] theorem bilinearExtension_one_x : (1 : r1_H B).x = 0 := rfl
@[simp] theorem bilinearExtension_one_z : (1 : r1_H B).z = 0 := rfl
@[simp] theorem bilinearExtension_inv_x (a : r1_H B) : (a⁻¹).x = -a.x := rfl
@[simp] theorem bilinearExtension_inv_z (a : r1_H B) : (a⁻¹).z = -a.z + B a.x a.x := rfl

instance r1_HGroup : Group (r1_H B) :=
  Group.ofLeftAxioms (fun a b c => by ext <;> simp <;> abel) (fun a => by ext <;> simp)
    (fun a => by ext <;> simp)

def bilinearExtensionEquivProd (B : A →+ A →+ C) : r1_H B ≃ A × C where
  toFun a := (a.x, a.z)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end

variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

instance r1_HFin (B : (Fin h → ZMod (p ^ k)) →+ (Fin h → ZMod (p ^ k)) →+ ZMod (p ^ k)) : Finite (r1_H B) :=
  Finite.of_equiv _ (bilinearExtensionEquivProd B).symm

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
