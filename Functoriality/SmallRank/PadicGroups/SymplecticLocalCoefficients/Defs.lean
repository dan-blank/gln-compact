import Functoriality.SmallRank.AutomorphicForms.GenericTransfer.ShahidiLocalCoefficient
open NumberField Matrix MeasureTheory Filter
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
section
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (m n : ℕ)
def LongWeylElementProperties (w : Sp (m + n) (Fv F v)) : Prop :=
  (∀ u ∈ MaximalParabolicRadical₂ v m n, w⁻¹ * u * w ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n)) ∧ (∀ u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n), w⁻¹ * u * w ∈ MaximalParabolicRadical₂ v m n) ∧
  ∀ u ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v), u ∈ MaximalParabolicLevi v m n →
    w⁻¹ * u * w ∈ unipotentRadicalSp (wtB (m + n)) (Fv F v) ∧ genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u
variable {v m n} (ψ : AddChar (Fv F v) Circle) (ρ : Rp (GLv (Fin m) v)) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
end
def UnipotentHaarMeasure : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (m n : ℕ),
  (dN v m n).IsHaarMeasure ∧ dN v m n {u | u.1 ∈ Kv (m + n) v} = 1
end LocalCoefficients
