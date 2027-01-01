import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def IsModel : Prop :=
  IsAlgClosed k1 ∧ IsAlgClosed KK ∧ IsFunField k1 F1 ∧ IsFunField KK F ∧
    IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤ ∧
    ∃ t : F1, Transcendental KK (algebraMap F1 F t)

variable {k1 KK F1 F}

def Over (x : HPlace k1 F1) (V : HPlace KK F) : Prop := V.1.comap (algebraMap F1 F) = x.1

def Off (V : HPlace KK F) : Prop := ∀ a : F1, algebraMap F1 F a ∈ V.1

variable (k1 KK F1 F)

def C1 : Prop :=
  IsModel k1 KK F1 F → (∀ x : HPlace k1 F1, ∃! V : HPlace KK F, Over x V) ∧
    ∀ V : HPlace KK F, Off (F1 := F1) V ∨ ∃ x : HPlace k1 F1, Over x V

def C2 : Prop :=
  IsModel k1 KK F1 F → ∀ e : HPlace k1 F1 → HPlace KK F, (∀ x, Over x (e x)) →
    (∀ D : HDiv k1 F1, FiniteDimensional k1 (LSp D) →
      FiniteDimensional KK (LSp (D.mapDomain e)) ∧
        Module.finrank KK (LSp (D.mapDomain e)) = Module.finrank k1 (LSp D)) ∧
    ∀ g : ℤ, IsGenus k1 F1 g ↔ IsGenus KK F g

def GG : Set (F ≃ₐ[F1] F) :=
  {σ | Set.range (fun c : KK => σ (algebraMap KK F c)) = Set.range (algebraMap KK F)}

variable {k1 KK F1 F}

variable (k1 KK F1 F)

end UltralimitFunctionField
end G
end PadicSections
