import GaussianModel.Foundations.CodesAndCurves.Symmetry.MeanCrossingRule
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Group
import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Galois
open Function (surjInv surjInv_eq)
open _root_.GaussianFoundations.Flag (lub le_lub lub_le tendsto_lub)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z Z' : Flow} {A : Z → L.Sub Unit}

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z} {θ' : Classes D Z'}

@[simps] def push (θ : Classes D Z) (q : Z.Hom Z') : Classes D Z' :=
  { θ with cls x := q (θ.cls x), measurable := (map_continuous q).measurable.comp θ.measurable, pos_cls := by simp [θ.pos_cls] }

end GaussianFoundations.Integers.Symmetry
