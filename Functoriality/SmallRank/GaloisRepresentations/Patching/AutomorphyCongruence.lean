import Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main
import Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting

theorem automorphicForms_complex_to_adic : T.AutomorphicFormsComplexToAdic := fun a l _ K _ ι 𝒰 r T₀ E h hL hT =>
  ⟨DefiniteUnitaryAutomorphy.fac 𝒰.D T₀, DefiniteUnitaryAutomorphy.aut ι 𝒰 r T₀ E h hL hT, Subtype.val, fun _ => rfl, fun Q b χ hA =>
    ⟨fun x _ => x.2, fun x => by
      change DefiniteUnitaryAutomorphy.O ι _ ⊓ _ ≠ ⊥ ↔ _
      rw [DefiniteUnitaryAutomorphy.S_eq ι 𝒰.D T₀ hA _ fun _ => DefiniteUnitaryAutomorphy.one_map E]
      exact DefiniteUnitaryAutomorphy.O_ne ι, fun y hy => ⟨⟨y, DefiniteUnitaryAutomorphy.occursAtTameParahoricLevel_of_occursAtLevel ι hT hA hy⟩, rfl⟩⟩⟩

theorem mono : IwahoriLevelMonotone := fun a K _ 𝒰 Q Q' x hQ h => by
  have hl : 𝒰.D.lev Q' (iwahoriLevelType K a) ≤ 𝒰.D.lev Q (iwahoriLevelType K a) :=
    inf_le_inf_left _ (le_iInf₂ fun w hw => iInf₂_le w (hQ hw))
  have hle : ParahoricCharacterForms 𝒰.D 𝒰.Δ Q (iwahoriLevelType K a) 1 ≤ ParahoricCharacterForms 𝒰.D 𝒰.Δ Q' (iwahoriLevelType K a) 1 := fun f hf =>
    ⟨hf.1, fun u hu x => by simpa [chB] using hf.2 u (hl hu) x⟩
  exact fun e => h (le_bot_iff.1 (e ▸ inf_le_inf_left _ hle))

end RankTwoModularityLifting
