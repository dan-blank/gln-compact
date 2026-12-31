import GaussianModel.RankTwo.Automorphic.Covers.Conductor.Basic
import GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.PrimePowerMeasures
import GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.QuadraticInduction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.RegularForms
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.LocalTermsDetermine
import GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.InvariantMean
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs

noncomputable section

namespace SteinbergRankThree.Full.Input

open Complex Filter Topology MeasureTheory ComplexConjugate Automorphic Conductor AutomorphicGLn.Input GaussianFoundations.Zeros.LFun

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Motivic G) {d e p j : ℕ} {f χ : G → ℂ}

variable [OpensMeasurableSpace G]

instance instIsFiniteMeasureμ (ξ) : IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩

end SteinbergRankThree.Full.Input
