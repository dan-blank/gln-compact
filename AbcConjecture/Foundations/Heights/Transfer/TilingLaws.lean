module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
import AbcConjecture.Foundations.Heights.JetTiling.Sum

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem isZeta_tile (𝒥 : JetTheory.Jets W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ JetTheory.hi η x ≤ l) :
    IsZeta (tile 𝒥) (∑ x ∈ Λ, JetTheory.lo η x ^ 2 * JetTheory.wd η) (∑ x ∈ Λ, JetTheory.lo η x * JetTheory.wd η) l :=
  JetTiling.isZeta 𝒥 l hη hl
end AbcFoundations.Heights
