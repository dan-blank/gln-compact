import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def padicIntAlgebraOfPadicAlgebra (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    Algebra ℤ_[l] E :=
  ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom).toAlgebra

attribute [local instance] padicIntAlgebraOfPadicAlgebra

theorem isScalarTower_padicInt_padic₂ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    IsScalarTower ℤ_[l] ℚ_[l] E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] isScalarTower_padicInt_padic₂

end G
end PadicSections
