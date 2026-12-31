import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.FromGeometry

noncomputable section
namespace UnramifiedPlaces.Rank

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Descent

theorem unitModuli_of_unramified {K : Type} [Field K] [NumberField K] (U : Main.Unramified K) : AllRanksTemperedAE K := fun _ f _ h => h.mono fun v ⟨a, ha⟩ => ⟨a, ha, U f v a ha⟩

end

open NumberField Filter RamanujanSelberg
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Descent

end UnramifiedPlaces.Rank
