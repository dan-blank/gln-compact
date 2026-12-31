import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import AnabelianGeometry.Foundations.Curves.WeilBound.PoleOrderBasis

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalDegreeZero

open B V

theorem mem_Div0_of_mem_Prin {k N : Type} [Field k] [Field N] [Algebra k N] [IsAlgClosed k]
    (hF : IsFunField k N) {P : HDiv k N} (hP : P ∈ Prin k N) : P ∈ DegreeZeroDivisors k N :=
  AddMonoidHom.mem_ker.2 (principal_degree_zero_of_riemannRoch CBaseT_base K.riemannRoch_by_repartitions k N hF P hP)

end PrincipalDegreeZero

open B V

end G
end PadicSections
