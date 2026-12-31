module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.AlgebraicStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Gate
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers AbcNumberFields.V.Taylor
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

def valueCount (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (chartCount N s' W + 1)

def valueSize (N g W D l' : ℕ) : ℕ :=
  100 * (chartSize N W D l' + tangentSize N g + 3) * (N + 1) ^ 2 * (tangentSize N g + g + 2)

def combined {σ : Type} {r : ℕ} (𝓛 : Locus σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end AbcNumberFields.Extra.Towers.Gate
