import AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Equivalence
import AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.HaarMeasure
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Main
import AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.CuspForms

namespace LocalLanglandsTheory.LanglandsGroupFromClaim
open GeneralLinearForms.RamanujanBridge.Top

theorem cusps : GeneralLinearForms.AdelicTransferComparison.Cusps :=
  have mu := GeneralLinearForms.Proofs₂.AdeleHaarMeasure.main adele_basic_properties adelic_box adelic_strong_approximation₂
  have av := GeneralLinearForms.Proofs₂.AdelicAverages.main adele_basic_properties adelic_box adelic_strong_approximation₂ mu
  have cu := GeneralLinearForms.Proofs₂.AdelicCuspForms.main adelic_strong_approximation₂ mu av
  ⟨av, cu, fun _ _ _ _ _ => GeneralLinearForms.Main.SatakeParameterComparison.isCuspForm s_Ra_adelesLocallyCompact adelic_box adelic_strong_approximation₂ av cu⟩

theorem langlandsGroup_of_lFunctionComparison (h : GeneralLinearForms.CompletedLFunctionComparison.Claim) : LocalLanglandsTheory.LanglandsGroup := GeneralLinearForms.CompletedLFunctionComparison.ofClaim cusps h

end LocalLanglandsTheory.LanglandsGroupFromClaim
