import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.IndependenceOfNumberField
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Uniqueness
import AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.SolubleGlobalisation
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Theorem
import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Main
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open RamanujanSelberg

namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local

theorem finalOf [Footing] : Result ∧ EveryField ∧ Deligne.EndClass ∧ Deligne.EndConstants ∧ Correspondence ∧ Uniqueness :=
  ⟨resultOf, s_everyField, Deligne.endClassOf, Deligne.endConstantsOf, s_correspondence, s_unique⟩

end GeneralLinearForms.LocalBijection
