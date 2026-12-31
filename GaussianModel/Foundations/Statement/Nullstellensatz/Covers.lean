import GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries
import GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems
import GaussianModel.Foundations.Statement.FieldOfIntegers

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Integers Equiv

def IsCover {L : Lin} [World L] (Θ : Integers.Theta L) (F : SubField L) : Prop := ∃ (Z : Flow) (N : Cover Θ Z), Z.Lie ∧ N.field = F

end GaussianFoundations.Nullstellensatz
