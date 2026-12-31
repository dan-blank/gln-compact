import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Subquotients
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Chart
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.CharacterCorrespondence
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Examples
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.ClosureOperations
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Restriction
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.PoleOrder
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.CyclotomicMultiplicity
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.PurityAndZeros
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.VarietyCohomology
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Composition

namespace GeneralLinearForms.Reciprocity
namespace ArithmeticRepresentations₂
variable (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
theorem base : Base K ℓ := ⟨s_lin, s_chart, fun C j => characterDictionary_of_chart C j (s_chart C j)⟩
theorem zeros : Zeros K ℓ := s_zeros (base K ℓ) (s_pole K) (s_inv (base K ℓ))
theorem cohomologies : SemisimpleCohomologyRepsExist K ℓ := s_cohom (base K ℓ) (s_integers (base K ℓ)) (s_closed (base K ℓ))
end ArithmeticRepresentations₂
open ArithmeticRepresentations₂

theorem galoisSide : GaloisSide := fun K _ _ => ⟨tatePoles (s_pole K) (zeros K) (cohomologies K), fun ℓ _ =>
  ⟨s_examples (base K ℓ), s_closed (base K ℓ), s_restricts (base · ℓ), zeros K ℓ, cohomologies K ℓ,
    fromGeometry (base K ℓ) (s_closed (base K ℓ)) (cohomologies K ℓ) Link.varietiesAreParameters⟩⟩

end GeneralLinearForms.Reciprocity
