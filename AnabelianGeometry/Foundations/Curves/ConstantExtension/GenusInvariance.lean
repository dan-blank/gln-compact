import AnabelianGeometry.Foundations.Curves.GenusExistence.Main
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.NonspecialDivisor
import AnabelianGeometry.Foundations.Curves.MovingDivisor.Place

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] constantExtensionAlgebra

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem finrank_LSp_conormDivisor (hK : IsFunField ka K) (D : HDiv ka K) :
    FiniteDimensional ka (LSp D) ∧
      Module.finrank (closureConstantSubfield ka K) (LSp (ConormDivisor ka K constExtPlacesCard_holds hK D)) =
        Module.finrank ka (LSp D) := by
  have := isAlgClosed_closureConstantSubfield ka K
  have hF := constantExtension_isFunField ka K hK
  have : FiniteDimensional (closureConstantSubfield ka K) (LSp (ConormDivisor ka K constExtPlacesCard_holds hK D)) :=
    PadicSections.K.riemannRochSpaceFiniteDim_holds _ _ hF _
  have hfD : FiniteDimensional ka (LSp D) :=
    CharacterLPolynomial.finiteDimensional_LSp_of_constant_extension hK D _ (ConstantExtensionLinearIndependence.up_mem hK D)
  refine ⟨hfD, le_antisymm (finrank_LSp_conormDivisor_le constExtPlacesCard_holds constExtPlaceOverUnramified_holds hK D) ?_⟩
  let b := Module.finBasis ka (LSp D)
  have hb : LinearIndependent ka ((LSp D).subtype ∘ b) :=
    b.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _)
  have hl := ConstantExtensionLinearIndependence.linIndep hK ((LSp D).subtype ∘ b) hb
  let v : Fin (Module.finrank ka (LSp D)) → LSp (ConormDivisor ka K constExtPlacesCard_holds hK D) :=
    fun i => ⟨algebraMap K (ConstantFieldCompositum₃ ka K) ((b i : LSp D) : K), ConstantExtensionLinearIndependence.up_mem hK D _ (b i).2⟩
  have hv : LinearIndependent (closureConstantSubfield ka K) v := LinearIndependent.of_comp (Submodule.subtype _) hl
  have := hv.fintype_card_le_finrank
  simpa using this

end G
end PadicSections

end
