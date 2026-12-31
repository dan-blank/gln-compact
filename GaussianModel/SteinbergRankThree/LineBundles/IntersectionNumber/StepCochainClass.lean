import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.StepCochains
import GaussianModel.SteinbergRankThree.LineBundles.Curves.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam MeasureTheory Function Finset Curves

variable [Datum]

variable [TatePeriod] {I α : Type} [Fintype I] {f : RealForm} {θ N : ℝ} {r : I → ZMod 3}

instance {B} : Nonempty (Tr I B) := ⟨.mk 1 0⟩
instance {B} : Nonempty (ProductVertex I B) := ⟨.mk (fun _ => .origin) 0⟩

end SteinbergRankThree.Bundles.Number
