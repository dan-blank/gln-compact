import GaussianModel.SteinbergRankThree.Frames.ReaderField.Defs
import GaussianModel.SteinbergRankThree.Shimura.SpecialPointLines
import GaussianModel.SteinbergRankThree.Line.Dilation.Embeddings
import GaussianModel.SteinbergRankThree.Labels.GroundFields
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.LineFrames
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.NearbyPoints.RescaledBoxes
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.MultipoleMoments
import GaussianModel.RankTwo.Lattices.PrimeSums
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.ConstantSequences
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Existence
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.Defs
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.ThetaSection
import GaussianModel.SteinbergRankThree.Lamination.Products.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.ShortTestColumns
import GaussianModel.SteinbergRankThree.Adic.OperatorCalculus
import GaussianModel.SteinbergRankThree.Coordinates.Labels
import GaussianModel.SteinbergRankThree.Line.SmallSubfields.Compactness
import GaussianModel.SteinbergRankThree.Line.Theta.Values
import GaussianModel.SteinbergRankThree.Line.Theta.ClassField
import GaussianModel.SteinbergRankThree.Line.Dilation.Main
import GaussianModel.MaassForms.TwoLegs.FixedLeg.Main
import GaussianModel.MaassForms.Descent.Main
import GaussianModel.SteinbergRankThree.Line.Theta.Existence
import GaussianModel.MaassForms.TwoLegs.Square.Main
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.HardSeparating
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Curve
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Divisors
import GaussianModel.SteinbergRankThree.ConstantExtension.DivisorImages.Main
import GaussianModel.SteinbergRankThree.ConstantExtension.Twists.Main
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Codes
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers.GroupSurjective
import GaussianModel.SteinbergRankThree.ConstantExtension.Covers.GroupSurjective
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.ThetaCode
import GaussianModel.SteinbergRankThree.ConstantExtension.ArtinMap
import GaussianModel.SteinbergRankThree.Labels.Approximate.Main
import GaussianModel.SteinbergRankThree.Labels.NormalBasis.Main
import GaussianModel.SteinbergRankThree.Labels.AmbientField.Places
import GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Ultraproduct
import GaussianModel.SteinbergRankThree.Labels.TameFamilies.Basic
import GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Cuts
import GaussianModel.SteinbergRankThree.Labels.RescaledLimit.DeepFields
import GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import GaussianModel.SteinbergRankThree.Adic.Place.FieldAtPlace

noncomputable section
namespace SteinbergRankThree.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Constants.Small

variable [Datum]

instance (O : Origin) : Nonempty O.Stretch :=
  have ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => O.L) (fun n => n.succPNat) Nat.hyperfilter_le_atTop fun _ => by positivity
  ⟨_, Nat.succPNat, (tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop, L, Λ⟩

end SteinbergRankThree.Join
