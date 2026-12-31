import Mathlib
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticesAndSeries
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LevelGamma1

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace LatticeNeighbourCongruence

open Classical NumberField Finset
open scoped nonZeroDivisors

section

variable {F : Type} [Field F] [NumberField F]

def HasGamma0LevelOnLatticePairs (x : Ideal (𝓞 F) → ℂ) (M : ℕ) : Prop :=
  ∀ (𝔪 𝔞 𝔟 𝔞' 𝔟' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ ξ' : F) (γ : Matrix.SpecialLinearGroup (Fin 2) F),
    𝔪.1 = FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) → mv (RowLattice₃ 𝔞 𝔟 ξ) γ = RowLattice₃ 𝔞' 𝔟' ξ' →
    mv (RowLattice₃ (𝔪 * 𝔞) 𝔟 ξ) γ = RowLattice₃ (𝔪 * 𝔞') 𝔟' ξ' →
    (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (HilbertQuasimodularForms.sl γ (fun _ => 2) (fs x (𝔞 / 𝔟) ξ)) (fs x (𝔞' / 𝔟') ξ')

def HeckeNeighbourSumRelation (x : Ideal (𝓞 F) → ℂ) (M : ℕ) : Prop :=
  ∀ (𝔭 : Ideal (𝓞 F)), 𝔭.IsMaximal →
  ∀ 𝔭' : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 𝔭'.1 = (𝔭 : FractionalIdeal (𝓞 F)⁰ F) →
  ∀ (𝔱 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ξ : F) (R : Finset F), (M : 𝓞 F) ∉ 𝔭 →
    (∀ j ∈ R, j ∈ (𝔱⁻¹).1) → (∀ i ∈ (𝔱⁻¹).1, ∃! j, j ∈ R ∧ i - j ∈ (𝔭' / 𝔱).1) →
    ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F, fs x (𝔭' * 𝔱) ξ z + ∑ j ∈ R, fs x (𝔱 / 𝔭') (ξ + j) z = x 𝔭 * fs x 𝔱 ξ z

end

end LatticeNeighbourCongruence

end G
end PadicSections
