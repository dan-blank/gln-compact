module
public import AbcConjecture.NumberFields.Vojta.Effective.LangVojta.Statement

@[expose] public section

namespace AbcNumberFields.V.Bounded.ExplicitBounds

open AbcVojtaHyperbolicity NumberField Height Module AbcNumberFields.V.EffectiveHeightInequalities

def RootHeightOf : Prop := Lang.RootHeightOf

end AbcNumberFields.V.Bounded.ExplicitBounds
