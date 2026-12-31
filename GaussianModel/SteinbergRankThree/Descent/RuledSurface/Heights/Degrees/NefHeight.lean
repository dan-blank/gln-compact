import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.ConstantFactor
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostMonotonicity
import GaussianModel.RankTwo.BaseChange.Slopes.SlopeAdditivity
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Poles
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Semicontinuous
import GaussianModel.RankTwo.BaseChange.Slopes.FrameExtension

noncomputable section
namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Descent.Heights Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {ι κ : Type} [Finite ι] [Finite κ] {X Y : Ω.Sub Unit} {ε : ℝ}

variable (V) in
abbrev scalars : SubField V.field.lin := V.const.preimage V.field.incl

instance : RankTwoForms.Slopes.Plenty V.scalars := RankTwoForms.Slopes.plenty V.le V.packings V.swaps

variable (s : Variety.Semicontinuous ξ) (n : Nef ξ) (dense : ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, V.field Y → Y ∈ closure {X | V.sheaves X})

end SteinbergRankThree.Hodge.Variety
