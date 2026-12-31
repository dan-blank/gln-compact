import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.ChangeOfData
import AnabelianGeometry.Foundations.AbelianVarieties.KummerPairing.RationalNormalization
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaBasisStatements

section E

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Eps (C : Cv K Ω) (T : ThetaVarietyData K Ω) (a : T.M) (e : T.M → C.F) (β x₀ b : T.M) : C.F :=
  (T.ϑ (x₀ + a + β) / T.ϑ (x₀ + a + b)) • (e b * (e β)⁻¹)

end E

end ThetaBasisStatements

end PadicSections.G.Mv
