import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.NumberFieldStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Exponents
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.LarsenAlternative
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.TraceZeroMatrices
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.FourthMoments
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.HaarEquidistribution
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Semicircle
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.DegreeTwoCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.RankTwo
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.UpperHalfPlane

namespace GeneralLinearForms.Link.ST

theorem steps (K : Type) [Field K] [NumberField K] : RankTwo K ∧ St_all K ∧ St_exp K := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h a i K).1
  have inf := st_inf Λ ι h a i
  have core := core_of Λ ι (st_law Λ) (st_norm Λ) inf fun _ _ n => ⟨mixedFourthMoments_holds n K, st_larsen n (st_proj n), st_haar n K⟩
  exact ⟨rankTwo_of Λ ι h a i core (st_chars _) fun J _ => st_circles J K, all_of Λ h a core (satoTateMoments_holds Λ), exp_of Λ ι h a i inf⟩

theorem joinTwo : JoinTwo := ⟨halfPlane (steps ℚ).1, fun K _ _ => (steps K).1⟩

theorem allRanks (K : Type) [Field K] [NumberField K] (forward : ModelCorollaries.Statement.Forward K) : AllRanks K := (steps K).2.1 forward

end GeneralLinearForms.Link.ST
