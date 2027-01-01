import GaussianModel.SteinbergRankThree.Shimura.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms
import GaussianModel.Foundations.ArtinReciprocity.HerbrandQuotient
import GaussianModel.Foundations.ArtinReciprocity.Main
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.SymbolAlgebras
import Mathlib.FieldTheory.Galois.Infinite
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CubicForm

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Filter Topology Special Polynomial
open GaussianFoundations.Ideles (Place pnorm)

variable [Datum] {Z : Flow} {p : ℕ} [Fact p.Prime] {W : Weil Z} {y : CMPoint} {g : Gt}
  {H : Subgroup Z} {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {x : Special}

def Special.matAt (x : Special) (s : Split ℚ_[p]) (h : Addrˣ) : Away x.prime →+* M3 ℚ_[p] :=
  s.mat.comp ((MulSemiringAction.toRingHom _ Addr (ConjAct.toConjAct h)).comp x.away)

@[fun_prop] theorem Special.continuous_matAt (h) : Continuous (x.matAt s h) :=
  s.continuous_mat.comp ((continuous_const.mul x.continuous_away).mul continuous_const)

end SteinbergRankThree
