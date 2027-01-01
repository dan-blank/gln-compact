import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GaloisTransitiveOnValuationSubrings : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (B₁ B₂ : ValuationSubring L), B₁.comap (algebraMap K L) = B₂.comap (algebraMap K L) →
    ∃ σ : L ≃ₐ[K] L, B₂ = B₁.comap (σ.symm : L →+* L)

end G
end PadicSections
