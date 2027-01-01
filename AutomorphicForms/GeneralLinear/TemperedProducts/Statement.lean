import AutomorphicForms.GeneralLinear.InducedParameters.Statement
import AutomorphicForms.GeneralLinear.Background.SphericalAtRealPlace
import AutomorphicForms.GeneralLinear.WeakTransferTowers.Defs
import AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.TemperedProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings

def St_h0 : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) a b m, ProdOff Θ S → Θ.Cusp S a → Θ.Cusp S b → Tm Θ S a b m → (∀ v ∉ S, ∀ z ∈ b v, ‖z‖ = 1) → ∀ x ∈ m, x.1 = 0

end GeneralLinearForms.TemperedProducts
