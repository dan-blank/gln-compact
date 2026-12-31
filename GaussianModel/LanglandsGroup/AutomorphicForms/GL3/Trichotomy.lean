import GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import GaussianModel.LanglandsGroup.AutomorphicForms.GL3.InducedAndTwistedAdjoint
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Main
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.Roots
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.OrthogonalEigenvalues
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.Exponential
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LandauLemma
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroDensity.TaylorCoefficients
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.GramMatrix
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Expansion
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.IntervalGrid
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.LocalRecurrences
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.ApproximateVanishing
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.LFunctionProperties
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.Bound
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.NoEulerFactors
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.AutomorphicInduction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.HeckePolynomialSize
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.Shintani
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.CasimirWhittaker
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Weights
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.EquivariantVectors
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Volume
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Orbits
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.CoreDimension
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeReduction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.TwoVariableAction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SmallForms.Sobolev
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.AnalyticContinuation
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.LocalTerms
import GaussianModel.MaassForms.TwoLegs.Reciprocity.Sign.ZerosDetermineFactors
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.StandardLFunction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.CubicInduction
import GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Main
import GaussianModel.SteinbergRankThree.Automorphic.Twists
import GaussianModel.SteinbergRankThree.Automorphic.Congruence
import GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main

namespace LanglandsGroupTheory.RankThree
open Filter SteinbergRankThree SteinbergRankThree.Full SteinbergRankThree.Full.Cases
open GaussianFoundations (Lin World Sheaves Places)
open SteinbergRankThree.Analysis (Place pnorm IsChar HasStandard)
open SteinbergRankThree.Full.Statement (IsCharacter IsBaseChange RankThreeCuspFormHypotheses)
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)

variable {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L}
  (characters : ∀ (k : Type) [Field k] [NumberField k] (α : Place k → Multiset ℂ), LanglandsGroupTheory.Statement.IsCharacter α → Represents Θ α)
include characters

theorem represents_character {k : Type} [Field k] [NumberField k] {χ : Place k → ℂ} (c : IsCharacter χ) : Represents Θ fun v => {χ v} := by
  obtain ⟨ψ, a⟩ := isCharacter_iff.1 c
  obtain ⟨ξ, b⟩ := Analysis.exists_charAt ψ
  exact (characters k _ ⟨ξ, rfl⟩).congr (by filter_upwards [a, b] with v a b; rw [a, b])

variable [GaussianFoundations.Integers.Large L] (forms : ∀ α : Place ℚ → Multiset ℂ, LanglandsGroupTheory.Statement.IsCuspForm α → Represents Θ α) {Q : RationalCuspForms} {F : AllForms}
  (K : AllSatisfyClassicalTheorems Q F) (pub : ∀ π, Q.rank π = 3 → RankThreeCuspFormHypotheses Q π) {π : Q.Form}
include forms K pub

end LanglandsGroupTheory.RankThree
