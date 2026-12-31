import Mathlib
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces
import AnabelianGeometry.Foundations.Curves.GenusExistence.LinearIndependence
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace CharacterLPolynomial

open B

attribute [local instance] constantExtensionAlgebra

theorem finiteDimensional_LSp_of_constant_extension {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : IsFunField ka K) (D : HDiv ka K) (E : HDiv (closureConstantSubfield ka K) (ConstantFieldCompositum₃ ka K))
    [FiniteDimensional (closureConstantSubfield ka K) (LSp E)]
    (hup : ∀ f : K, f ∈ LSp D → algebraMap K (ConstantFieldCompositum₃ ka K) f ∈ LSp E) :
    FiniteDimensional ka (LSp D) := by
  let b := Module.Basis.ofVectorSpace ka (LSp D)
  have hb : LinearIndependent ka ((LSp D).subtype ∘ b) :=
    b.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _)
  have hl := ConstantExtensionLinearIndependence.linIndep hK ((LSp D).subtype ∘ b) hb
  let v : _ → LSp E := fun i => ⟨algebraMap K (ConstantFieldCompositum₃ ka K) ((b i : LSp D) : K), hup _ (b i).2⟩
  have hv : LinearIndependent (closureConstantSubfield ka K) v := LinearIndependent.of_comp (LSp E).subtype hl
  have : Finite _ := hv.finite
  exact Module.Finite.of_basis b

end CharacterLPolynomial
end G
end PadicSections

end
