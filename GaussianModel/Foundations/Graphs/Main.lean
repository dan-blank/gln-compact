import GaussianModel.Foundations.Graphs.Thickness
import GaussianModel.Foundations.Graphs.Basic
import GaussianModel.Foundations.Graphs.TranslationDegree
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} [Finite ι] (c : Curve L Z) [MovingDivisors c]

instance [PurePlaces c] [Fibres c] : Graphs c := (Graphs.nonempty c).some

end GaussianFoundations
