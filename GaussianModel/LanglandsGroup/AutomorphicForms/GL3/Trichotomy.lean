import GaussianModel.LanglandsGroup.AutomorphicForms.Statement
import GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Envelope
import GaussianModel.LanglandsGroup.AutomorphicForms.GL3.IrreducibleUniqueness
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
