import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Extension

noncomputable section

namespace PadicSections
namespace G

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace CapConvC

open CapConvA CapConvB

variable {K : Type} [Field K] {p : ℕ} {L : Type} [Field L] [Algebra (kF (K := K) p) L]

variable {A : Type} [Field A] [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A]
  [IsScalarTower L0 L A] {T : IntermediateField L A}

def Phi (pi : L →+* HE.Cl K) [Algebra.IsAlgebraic L T]
    (hfix : ∀ g ∈ GeometricGaloisSubgroup₅ K p, ∀ y, g (pi y) = pi y) : IntermediateField L T :=
  Subfield.toIntermediateField
    ((IntermediateField.fixedField (GeometricGaloisSubgroup₅ K p)).toSubfield.comap (pe (T := T) pi))
    (fun y => by
      show pe pi (algebraMap L T y) ∈ IntermediateField.fixedField (GeometricGaloisSubgroup₅ K p)
      rw [pe_algebraMap]
      rintro ⟨g, hg⟩
      exact hfix g hg y)

end CapConvC

end G
end PadicSections
