import GaussianModel.SteinbergForms.TrueCovers.Defs
import GaussianModel.LanglandsGroup.PrimeLabels.Uniqueness
import GaussianModel.Foundations.SlidingFunctions.Packets.Torus
import GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension
import GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicPresentation
import GaussianModel.SteinbergRankThree.Automorphic.Twists
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters
import GaussianModel.SteinbergForms.Automorphic.Coefficient
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.PeterWeyl
import GaussianModel.SteinbergForms.Automorphic.Landau
import GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.MatrixModel
import GaussianModel.LanglandsGroup.TransferCountabilityGerms
import GaussianModel.FiniteCovers.MainTheoremPart01
import GaussianModel.FiniteCovers.MainTheoremPart03
import GaussianModel.Ramanujan.Main

noncomputable section
namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology SteinbergForms.Statement
open Automorphic (U)
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (primesAbove eventually_primesAbove)
open SteinbergRankThree.Statement (charAt)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {S T : Subgroup Z} {n : ℕ} {f : CuspForm n} {ℓ : Place ℚ}

namespace Patch

def place (p : Nat.Primes) : Place ℚ := Rat.HeightOneSpectrum.primesEquiv.symm p

@[simp] theorem pnorm_place (p) : pnorm (place p) = p := Forms.pnorm_of_mem (Forms.mem_above_rat.2 rfl)

variable [Integers.Large L]

variable (world : Equipped L) (abs : IsAbsolute N)
include world abs

variable [HasCovers] (transfer : Transfer) (three : 3 ≤ n) (st : f.Steinberg ℓ)
include transfer three st

end Patch

end SteinbergForms.Actual
