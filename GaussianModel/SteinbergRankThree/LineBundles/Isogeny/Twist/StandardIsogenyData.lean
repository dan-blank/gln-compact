import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.TwistSymbols
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Half Equiv Isogeny.World
variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

def toOp : Bop K →+* Op K := asEnd.symm.toRingHom.comp Bop.val

@[simp] theorem asEnd_toOp (a : Bop K) : asEnd (toOp a) = a.val := asEnd.apply_symm_apply _
@[simp] theorem graph_toOp (a : Bop K) : (toOp a).graph = a.val.graph := graph_asEnd_symm _

@[simp] theorem toOp_perm (g : Perm Site) (a : Bop K) : toOp (g • a) = g • toOp a :=
  Op.graph_inj.1 <| .trans (by simp [← Hom.map_graph]) (Op.graph_map ..).symm

variable [Datum] [AdicField σ K] [Tate]

end SteinbergRankThree.Isogeny
