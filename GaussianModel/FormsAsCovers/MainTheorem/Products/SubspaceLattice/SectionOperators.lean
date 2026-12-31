import GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies
import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point}

open GaussianFoundations Grand.Variety
open Model.Over (unspread unspread_mul)

namespace Stage

variable (E : Stage F)

abbrev spread : Stage F := ⟨E.Y, E.unit, fun n => Model.Over.spread (E.M n), E.pos, (E.isTame.plain · |>.spread), (E.isTame.regular · |>.spread),
  fun n ε p => (E.isTame.thick n ε p).imp fun _ => And.imp_right .spread, by simpa using E.isTame.bounded,
  let ⟨m, κ, p, h⟩ := E.isTame.tame; ⟨m, κ, p, h.mono fun _ k θ i => (k θ i).spread⟩, by simpa using E.isTame.linear⟩

variable {E}

def Sub.spread (N : E.Sub) : E.spread.Sub := fun n => ⟨fun a => ⟨((N n).1 a).toAddSubmonoid.comap (unspread _ a).toAddMonoidHom, fun _ _ => ((N n).1 a).smul_mem _⟩, fun a b x v m => by
  induction x using DirectSum.Decomposition.inductionOn ((E.Y n).all.deg H) with
  | zero => rw [map_zero]; exact ((N n).1 b).zero_mem
  | add _ _ p q => rw [map_add]; exact ((N n).1 b).add_mem p q
  | @homogeneous g x =>
    by_cases e : g + a = b
    · obtain ⟨t, k, e⟩ := exists_of (show x.1 ∈ (E.Y n).all.deg H (b - a) by rw [← eq_sub_of_add_eq e]; exact x.2)
      rw [← e]; exact Set.mem_of_eq_of_mem (s := (N n).1 b) (unspread_mul _ k v) (GradedSubmodules.act_mem (N n) m _ _)
    · rw [GrMod.act_of_ne _ x.2 e]; exact ((N n).1 b).zero_mem⟩

end Stage

end FormsAsCovers.Summit.Products.Lat
