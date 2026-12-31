import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.RealPlaces

namespace SteinbergRankThree

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

variable [Datum]

theorem reducedNorm_surjective_place (v : GaussianFoundations.Ideles.Place E) : Surjective (reducedNorm₂ (R := v.adicCompletion E)) := Places.reducedNorm_surjective_completion v
end SteinbergRankThree
