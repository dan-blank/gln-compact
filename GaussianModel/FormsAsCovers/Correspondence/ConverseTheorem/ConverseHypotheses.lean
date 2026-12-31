import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.AnalyticContinuation
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.LocalTerms

namespace FormsAsCovers.Close.Converse

open Complex Filter NumberField ComplexConjugate AutomorphicGLn AutomorphicGLn.Statement AutomorphicGLn.Input
open Automorphic (IsChar Weil isChar_one)

variable {k G : Type} [Field k] [NumberField k] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil k G) {d e N p j : ℕ} {f φ ψ : G → ℂ}
  {F : Forms k} {σ τ : F.Form}

def Matches (φ : G → ℂ) (α : Place k → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ j : ℕ, φ (W.Fr v ^ j) = ((α v).map (· ^ j)).sum

def Carries (α : Place k → Multiset ℂ) : Prop := ∃ d φ, IsChar d φ ∧ Matches W φ α

variable [OpensMeasurableSpace G] [IsImaginaryQuadratic k]

variable {W} (pure : ∀ {d α}, SteinbergRankThree.Full.IsPure d α → Carries W α)
include pure

end FormsAsCovers.Close.Converse
