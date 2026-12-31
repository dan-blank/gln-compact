import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.VanishingSubsystemsCost.VanishingCalculus
import GaussianModel.SteinbergRankThree.HodgeIndex.Padding.WideVolume
import GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Hodge.Fixed Hodge.Family
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {X Y Y' Z D : Sys Ω} {r w w' c δ ε θ : ℝ}

namespace Surface.Var.Fresh
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {z : P} (o : v.Fresh z) {E : Profile G}

abbrev Fixed (X : Sys Ω) : Prop := o.var.variety.Finite X

variable {o}

theorem Fixed.new (x : o.Fixed X) : v.variety.Finite X := X.sys_source ▸ o.incl.towerHom.finite x
omit [v.Pointed] in
theorem Fixed.old (x : o.Fixed X) : o.IsOverBaseField X := x.over

theorem Van.finite (h : o.Van E δ Z X) (x : o.Fixed X) (e : Z.rank = X.rank) : v.variety.Finite Z := x.new.of_isSub h.isSub (e ▸ x.over.pos)

end Surface.Var.Fresh
end SteinbergRankThree
