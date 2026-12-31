import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs
import GaussianModel.MaassForms.TwoLegs.Square.Interpolation

noncomputable section
namespace SteinbergRankThree.Line.Frozen
open GaussianFoundations Filter Topology
open GaussianFoundations.Ideles (Place pnorm atFin)

variable {Z : Flow} {G U P : Subgroup Z} {F : Type} [Field F] [NumberField F] {v : Place F}

theorem pos_atFin (x) : Ideles.pos (atFin v x : Ideles.Class F) = -Real.log ‖x.1‖ := by
  rw [Ideles.pos_mk, Ideles.inorm_eq, Ideles.arch_eq_one_iff.2 fun _ => Ideles.inf_atFin _,
    finprod_eq_single _ v fun w h => by rw [← Ideles.fin_eq_ev, Ideles.fin_ne h, Units.val_one, norm_one],
    ← Ideles.fin_eq_ev, Ideles.fin_self, map_one, one_mul]

end SteinbergRankThree.Line.Frozen
