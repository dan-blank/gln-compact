import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.GaloisSubextension
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FiniteConstants
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement
import AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem

noncomputable section

open Polynomial

namespace PadicSections
namespace G

def KloostermanPolyCharacter {F : Type} [Field F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) (f : F[X]) :
    AlgebraicClosure ℚ :=
  ψ (-(if 1 ≤ f.natDegree then f.coeff (f.natDegree - 1) else 0) - t * (f.coeff 1 / f.coeff 0)) *
    χ ((-1) ^ f.natDegree * f.coeff 0)

end G
end PadicSections
