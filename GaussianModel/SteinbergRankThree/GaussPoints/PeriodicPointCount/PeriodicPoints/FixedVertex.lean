import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Basic
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.IrreducibleElements

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Matrix Filter Topology MeasureTheory
open scoped MatrixGroups Pointwise

variable {p : ℕ} [Fact p.Prime] {b m n : M3 ℚ_[p]}

def Scales (b : M3 ℚ_[p]) : Prop := ∀ v, ‖b *ᵥ v‖ ^ 3 = ‖b.det‖ * ‖v‖ ^ 3

def lifts (S : Set SL(3, ZMod p)) : Set SL(3, ℚ_[p]) :=
  Matrix.SpecialLinearGroup.map PadicInt.Coe.ringHom '' (Matrix.SpecialLinearGroup.map PadicInt.toZMod ⁻¹' S)

variable [Datum]

end SteinbergRankThree.Gauss.Count.Points
