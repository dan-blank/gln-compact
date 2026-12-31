import AnabelianGeometry.ProPGrothendieckConjecture.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open ProPGrothendieck.MeasureValuedCocycles Module
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (s : MulAut G) (q : ℚ)
variable {p} in
def KernelCharacterEigenspace {U : Subgroup G} (ψ : U →* ℂ_[p]ˣ) : Submodule ℂ_[p] (ψ.ker → ℂ_[p]) := .span _ {f | IsFiniteRankAdditiveMap ⊤ f ∧ ∀ (u : U) (x : ψ.ker), f (MulAut.conjNormal u x) = ψ u * f x}
def b1 (U : Subgroup G) : ℕ := finrank ℂ_[p] (KernelCharacterEigenspace (1 : U →* ℂ_[p]ˣ))
variable (G)
def HasLinearBettiGrowth : Prop := ∃ c : ℕ, ∀ U : OpenSubgroup G, U.toSubgroup.index ≤ c * b1 p U.toSubgroup
end
end ProPGrothendieck.CharacterVariety
