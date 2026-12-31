import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Main
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Main
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg

namespace GeneralLinearForms.MainStatements₂
theorem Fields2.aut {K : Type} [Field K] [NumberField K] {a : SatakeSystemBackground.Sys K} (w : LanglandsGroupStatements.IsWeaklyAutomorphic a) : Fields2.Automorphic a :=
  ((Local.s_lr K (Descent.unr K)).full a w).imp fun _ h => h.1

theorem Fields2.free [Footing] : Fields2.Free := ⟨KunzeStein.formItself, Cyclic.main, fun K _ _ r h => ((Footing.two K).artin r h).imp fun _ a => ⟨aut a.1, a.2⟩,
  fun K _ _ f S a n p => aut ((Footing.two K).up S a ⟨f, n, p⟩), fun K _ _ f S a n p => aut ((Footing.two K).down S a ⟨f, n, p⟩)⟩

end GeneralLinearForms.MainStatements₂
