module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Heights
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Fekete
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Reduction

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def NonarchHeightMap : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

end AbcNumberFields.UniformBound
