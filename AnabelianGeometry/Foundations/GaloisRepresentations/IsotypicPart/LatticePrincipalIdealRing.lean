import Mathlib

noncomputable section

namespace PadicSections
namespace G

@[reducible] def PadicIntAlgebra (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] :
    Algebra ℤ_[l] E := ((algebraMap ℚ_[l] E).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra

attribute [local instance] PadicIntAlgebra

end G
end PadicSections
