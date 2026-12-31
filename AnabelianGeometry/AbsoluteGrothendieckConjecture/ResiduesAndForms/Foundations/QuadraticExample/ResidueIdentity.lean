import Mathlib.Tactic

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
noncomputable section

section QuarticResidueField
variable {E : Type*} [Field E]

def quadraticDeriv (T1 T2 z : E) : E := T1 + 2 * T2 * z

end QuarticResidueField
end
end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
