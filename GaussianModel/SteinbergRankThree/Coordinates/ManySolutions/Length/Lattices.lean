import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.SquareMatricesCost

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Matrix
open Fintype (card)

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] {𝕜 : Coef}

variable [∀ i, Fintype (κ i)] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Finite α] (Y : α → K.Sub Unit)
  {Λ Λ₁ Λ₂ : α → ∀ i, Submodule 𝕜.int (ι i → Cl)} {p t : ℝ} {δ : σ → Cl}

variable (s : IsSpace ι)
include s

omit [Datum] in
theorem IsSpace.blocks (β : Type) [Fintype β] [Nonempty β] : IsSpace fun i => β × ι i := .prod ⟨.const _, .of_forall fun _ => ‹_›⟩ s

end SteinbergRankThree.Coordinates.Many.Length
