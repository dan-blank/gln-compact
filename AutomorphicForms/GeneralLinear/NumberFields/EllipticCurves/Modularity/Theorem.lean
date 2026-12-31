import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Main
import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.TateModule
import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.SymmetricPowers
import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.ClebschGordan
import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.ReducibleTateModule
import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.StrongIrreducibility
import AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Composition

namespace GeneralLinearForms.Reciprocity.Curve
open ArithmeticRepresentations₂
section
variable (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
theorem given : Given K ℓ := ⟨base K ℓ, s_integers (base K ℓ), s_closed (base K ℓ), s_pole K, s_inv (base K ℓ), zeros K ℓ⟩
theorem leaves : Leaves K ℓ := ⟨s_module ℓ, s_powers (given K ℓ), s_simple (given K ℓ), fun E => s_field (given K ℓ) E (s_simple (given K ℓ) · · E),
  fun E => s_strong (given · ℓ) (fun F _ _ => s_schur (given F ℓ)) E (s_simple (given K ℓ) · · E)⟩
end

theorem galois : Galois := galois_of leaves fun ℓ _ => s_restricts (base · ℓ)

end GeneralLinearForms.Reciprocity.Curve
