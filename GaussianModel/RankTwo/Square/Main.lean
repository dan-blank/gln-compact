import GaussianModel.RankTwo.Square.Kernels.SharpLiouville
import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Integers.Main
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.BaseField.Windows
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Order
import GaussianModel.Foundations.Motives.Crossings.Main
import GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import GaussianModel.RankTwo.Square.Kernels.Existence
import GaussianModel.Foundations.Motives.GaloisCurves.Places
import GaussianModel.RankTwo.Square.Crossings.ValuesPerPrime
import GaussianModel.RankTwo.Square.FunctionField.PolynomialJets
import GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers
import GaussianModel.Foundations.Motives.Reductions.Order
import GaussianModel.MaassForms.Reduction.Primes.LargePrimes
import GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
import GaussianModel.RankTwo.Lattices.PrimeSums
import GaussianModel.MaassForms.Variety.Defs
import GaussianModel.MaassForms.RichFields.LimitsOfTypes
import GaussianModel.RankTwo.Planes.Defs
import GaussianModel.RankTwo.Planes.Basic
import GaussianModel.Foundations.Motives.Reductions.Main
import GaussianModel.Foundations.Motives.Reductions.Liouville
import GaussianModel.Foundations.Motives.ClassicalTheorems.Main
import GaussianModel.MaassForms.RemoteFields.Depth.Basic
import GaussianModel.Foundations.Motives.Reductions.ConstantMaps
import GaussianModel.MaassForms.Variety.Axiomatic.Counting.ExtremeSlopes

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers

variable {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem rules : Q.Kernels ∧ Q.OneOrbit ∧ Q.Division ∧ Q.Margins ∧ Q.Functions ∧ Q.Interpolation ∧ Q.FarImages ∧ Q.Taylor ∧ Q.Reciprocity ∧
    Q.Moderate ∧ Q.Rationals ∧ Q.Smoothing := by
  and_intros <;> infer_instance

end RankTwoForms.Square
