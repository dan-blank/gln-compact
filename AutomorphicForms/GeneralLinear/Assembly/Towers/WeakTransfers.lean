import AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main GeneralLinearForms.Main.Top GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.WeakTransferTowers

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem weakInduction_of_hasInduction (h : HasWeakInductions k K) : WeakInduction k K := Proofs₂.ExactTransfers_ends.wi satake_uniqueness h

theorem weakBaseChange_of_hasLift (h : HasL k K) : WeakBaseChange k K := fun f hf => by
  obtain ⟨D, hD⟩ := h f hf
  exact ⟨D, hD.mono fun w ⟨a, h1, h2⟩ a' h' => satake_uniqueness k f _ _ _ h1 h' ▸ h2⟩

end

end GeneralLinearForms.LanglandsGroupStatements
