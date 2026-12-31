import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.GoodPrimes

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleSystemConstruction

open Classical NumberField Finset IsDedekindDomain
open RealQuadraticModularity (Fx)

abbrev FinitePrime₆ (F : Type) [Field F] : Type := HeightOneSpectrum (𝓞 F)
abbrev IntegralParamQuaternionAlgebra {F : Type} [Field F] (a b : 𝓞 F) : Type := QuaternionAlgebra F (a : F) 0 (b : F)

section
variable {F : Type} [Field F] [NumberField F] {a b : 𝓞 F}
def nr (γ : IntegralParamQuaternionAlgebra a b) : F := (γ * star γ).re
def co (γ : IntegralParamQuaternionAlgebra a b) : Fin 4 → F := ![γ.re, γ.imI, γ.imJ, γ.imK]
def od (𝔭 : FinitePrime₆ F) (x : F) : ℤ := - WithZero.log (𝔭.valuation F x)
def IsTotallyDefinite (a b : 𝓞 F) : Prop := IsTotallyReal F ∧ HilbertQuasimodularForms.Pos (-a) ∧ HilbertQuasimodularForms.Pos (-b)
end

end CompatibleSystemConstruction
end G
end PadicSections
