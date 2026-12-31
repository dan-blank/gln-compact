import Results.AllFields.SatoTate.Models
import Results.AllFields.SatoTate.NormalisedFamilies
import Results.AllFields.SatoTate.GlobalParameters
import Results.AllFields.SatoTate.Sums
import Results.AllFields.SatoTate.Groups
import Results.AllFields.SatoTate.AlgebraicFamilies
import Results.AllFields.SatoTate.Components


namespace SectionsAndComplements.Close.Gb

theorem satoTate : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SatoTate ε rec F :=
  glue base s_normal s_twists s_parameters s_sums s_groups s_algebraic s_components

end SectionsAndComplements.Close.Gb
