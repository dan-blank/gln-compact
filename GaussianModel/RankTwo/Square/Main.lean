import GaussianModel.RankTwo.Square.Kernels.Main
import GaussianModel.RankTwo.Square.Kernels.Existence
import GaussianModel.RankTwo.Square.Crossings.Orbit
import GaussianModel.RankTwo.Square.Division.Main
import GaussianModel.RankTwo.Square.Margins.Main
import GaussianModel.RankTwo.Square.FunctionField.PolynomialJets
import GaussianModel.RankTwo.Square.FunctionField.Field
import GaussianModel.RankTwo.Square.FarImages.Main
import GaussianModel.RankTwo.Square.Interpolation.Main
import GaussianModel.RankTwo.Square.Reciprocity.Main
import GaussianModel.RankTwo.Square.FixedPointFunctions.Main
import GaussianModel.RankTwo.Square.ModerateSize.RationalFunctions
import GaussianModel.RankTwo.Square.ModerateSize.SectionReplacement
import GaussianModel.RankTwo.Square.ModerateSize.Gluing.Main
import GaussianModel.RankTwo.Square.ModerateSize.Pointwise.Main

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers

variable {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem rules : Q.Kernels ∧ Q.OneOrbit ∧ Q.Division ∧ Q.Margins ∧ Q.Functions ∧ Q.Interpolation ∧ Q.FarImages ∧ Q.Taylor ∧ Q.Reciprocity ∧
    Q.Moderate ∧ Q.Rationals ∧ Q.Smoothing := by
  and_intros <;> infer_instance

end RankTwoForms.Square
