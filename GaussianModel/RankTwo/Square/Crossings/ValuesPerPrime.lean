import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Integers.Main
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.BaseField.Windows
import GaussianModel.Foundations.Motives.Crossings.Main
import GaussianModel.Foundations.Motives.GaloisCurves.Places
import GaussianModel.MaassForms.Congruence.Isogenies.Covers.GaloisGroupInvariance

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Sheaf Filter Topology MeasureTheory Set
open Real (exp log)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]
  {p : RayPrime} {v v' : L.Place} {u u' : ℝ} {Z : Flow} {F : SubField L}

theorem dist_val_pack {Φ : L.Sub (ι ⊕ Unit)} {X Y : L.Sub ι} (p : IsPacking Φ) (n : Neutral Φ) (i : Indep X Φ) (j : Indep Y Φ) :
    dist (val v (pack Φ X)) (val v (pack Φ Y)) = dist (val v X) (val v Y) / Nat.card ι :=
  let x : PPoint (Neutral : Class L) ⊤ (Fib v) := ⟨fun X => val v X, le_top, by simp, fun _ _ => (val v).le_comap, fun g _ _ => val_perm v g _, fun f _ => val_map v f⟩
  (congrArg₂ dist (x.map_pack n p trivial i) (x.map_pack n p trivial j)).trans ((x.isPacking n p).dist_pack (indep_val v i) (indep_val v j))

namespace OnOrbit
variable [HasCopies L] 


end RankTwoForms.Square.OnOrbit
