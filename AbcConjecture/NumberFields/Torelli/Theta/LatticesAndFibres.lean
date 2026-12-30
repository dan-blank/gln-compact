import AbcConjecture.NumberFields.Torelli.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real

def LatticeLaws : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (Λ : AddSubgroup W), Principal Λ → (∀ R, ((Λ : Set W) ∩ ball 0 R).Finite) ∧ (∃ R, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ R) ∧
    (∀ T, Symp T → Principal (img T Λ)) ∧
    ∀ K : Submodule ℂ W, Splits Λ K → Principal (Λ.comap K.subtype.toAddMonoidHom)

end AbcNumberFields.Torelli
