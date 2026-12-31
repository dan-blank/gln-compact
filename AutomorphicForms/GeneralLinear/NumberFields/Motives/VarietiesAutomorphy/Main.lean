import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Automorphy
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ExactBaseChange
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersTheorem
import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.ConditionalTheorems
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExactLifts
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Main

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

theorem VarietiesAutomorphy.au {K : Type} [Field K] [NumberField K] {a : Sys K} (h : IsWeaklyAutomorphic a) : V.IsSumOfCuspidalSatake a := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  choose f hf using fun i => (hc i).1
  exact ⟨Fin r, inferInstance, f, S.eventually_cofinite_notMem.mono fun v m => ⟨(c · v), fun i => hf i v m, e v m⟩⟩

end GeneralLinearForms.Link
