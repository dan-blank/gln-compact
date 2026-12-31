import GaussianModel.SteinbergRankThree.Coordinates.Defs
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Mass
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Independence
import GaussianModel.SteinbergRankThree.Coordinates.Counts.Cosets
import GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.LineFrames
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.NearbyPoints.RescaledBoxes
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.MultipoleMoments
import GaussianModel.Foundations.Ideles.BoxRadius
import GaussianModel.RankTwo.Lattices.PrimeSums
import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.ConstantSequences
import GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps
import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.FixedPoints
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay
import GaussianModel.SteinbergRankThree.Coordinates.Counts.LevelIndependence
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Existence
import GaussianModel.SteinbergRankThree.Coordinates.Separation.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Separation.LargeValues
import GaussianModel.SteinbergRankThree.Coordinates.Values.Value
import GaussianModel.SteinbergRankThree.Coordinates.Separation.GenericPeriods
import GaussianModel.SteinbergRankThree.Labels.GroundFields

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Half Coordinates

variable [Datum]

@[reducible] def LeafTransversalData.base {Z : Set G} (w : IsWindow Z) : LeafTransversalData := { P := Hs, Γ := SteinbergRankThree.Γ, H := G, window := Z, isWindow := w }

end SteinbergRankThree
