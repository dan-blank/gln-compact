import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Integers.Main
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.BaseField.Windows
import GaussianModel.RankTwo.Planes.Polynomials.Defs
import GaussianModel.RankTwo.Planes.Defs
import GaussianModel.RankTwo.Foundations.ValuedLimits.Defs
import GaussianModel.Foundations.Statement.Germs

noncomputable section
namespace RankTwoForms.Integers.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Maass Planes Filter MeasureTheory Set
open GaussianFoundations.Moduli (Rough)
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ι : Type} [Finite ι]

@[simp] def step {M : Width τ} (F : Frame W M) : Option Fld → ℝ → L.Sub Unit
  | none, t => F.polys Unit t
  | some b, t => F.kernel Unit 1 (datum.emb b) t

variable (W)

def coord (i : ι) : Mat Unit ι := .extend fun _ => i

structure Starts (V : Rough L ι) (i : ι) : Prop where
  zero : V.zero = ⊥
  unit : V.unit = 1
  one : V.A 1 = (⊤ : L.Sub Unit).map (coord i)

end RankTwoForms.Integers.Pascal
