import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open MeasureTheory Filter Topology Metric FormalMultilinearSeries
open Complex (I)
open scoped Real

theorem dist_circle (a b : Circle) : dist a b = ‖(a - b : ℂ)‖ := dist_eq_norm a.1 b.1

instance instIsIsometricSMulCircle : IsIsometricSMul Circle Circle := ⟨fun c => .of_dist_eq fun a b => by simp [dist_circle, ← mul_sub]⟩

end SteinbergRankThree.Analysis.Phase
