import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConstantsFunctionField

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

abbrev twA (σ : k ≃+* k) : Algebra k L := ((algebraMap k L).comp (σ : k →+* k)).toAlgebra

def twistedConstantsPlace (σ : k ≃+* k) (V : HPlace k L) : @HPlace k L _ _ (twA σ) :=
  ⟨V.1, fun c => V.2.1 (σ c), V.2.2⟩

@[simp] theorem twistedConstantsPlace_val (σ : k ≃+* k) (V : HPlace k L) : (twistedConstantsPlace σ V).1 = V.1 := rfl

end TwistedConstantsFunctionField
end G
end PadicSections
