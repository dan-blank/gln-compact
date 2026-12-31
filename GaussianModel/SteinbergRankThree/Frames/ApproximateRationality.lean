import GaussianModel.SteinbergRankThree.Frames.DegreeReduction
import GaussianModel.SteinbergRankThree.Frames.TightSystems.Powers
import GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.Defs
import GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.Multiplicities
import GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.ThickKernels
import GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.ApproximateIsomorphisms
import GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main
import GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.RealRepresentation
import GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.TransferSeries
import GaussianModel.SteinbergRankThree.Frames.Forms.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GenericValue
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates
import GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Kernels
import GaussianModel.SteinbergRankThree.Frames.Forms.Correction.InvertibleForm
import GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Monomials
import GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.LocalGeneration
import GaussianModel.SteinbergRankThree.Frames.Forms.Extension.Defs
import GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Rank
import GaussianModel.RankTwo.FatPointMass.Hamming
import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.TraceBound
import GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.MonomialNorms
import GaussianModel.SteinbergRankThree.Frames.Forms.Stars.Fibre
import GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles
import GaussianModel.SteinbergRankThree.Frames.Forms.Twists.PoincareSeries
import GaussianModel.SteinbergRankThree.Frames.LeftFractions.Main
import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Presentation
import GaussianModel.SteinbergRankThree.Frames.ReaderField.Equicontinuity
import GaussianModel.SteinbergRankThree.Frames.ReaderField.Symmetries
import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.MeanSubspace
import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.SmoothMeasure
import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.PolynomialCells
import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.HolderPowers
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.RationalApproximation.Main
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rationality.ApproximateMaximisers
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Jumps
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Cells
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.TameSystems
import GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.ApproximateKernel
import GaussianModel.SteinbergRankThree.Frames.ReaderField.Main
import GaussianModel.SteinbergRankThree.Generation.Uniformity.RescaledLimit
import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Defs
import GaussianModel.SteinbergRankThree.Generation.Modules.Decay
import GaussianModel.SteinbergRankThree.Generation.Transfer.Points

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Lam.Point}

instance Surface.AtGeneric.instPointed (X : S₀.AtGeneric) : X.v.Pointed :=
  ⟨X.e.tendsto_generic.frequently <| .of_forall fun x T m ψ => by
    obtain ⟨T, n, rfl⟩ := X.image_eq ▸ X.frames_eq ▸ m
    rw [X.const_eq, X.e.K_eq n]; simp⟩

end SteinbergRankThree
