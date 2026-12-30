module
public import AbcConjecture.NumberFields.TorusDescent.SymbolSlopeBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
open Polynomial NumberField IsDedekindDomain AbcNumberFields.TorusTowers AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def DetArch : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

end AbcNumberFields.Extra.Towers.Symbols
