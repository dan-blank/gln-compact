module
public import AbcConjecture.NumberFields.TorusDescent.SymbolSlopeBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
open Polynomial NumberField AbcNumberFields.TorusTowers AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def AbsExtension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

end AbcNumberFields.Extra.Towers.Symbols
