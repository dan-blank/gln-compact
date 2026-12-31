import Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Functoriality.SmallRank.LFunctions.Asai.DichotomyMeans
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticHeckeCharacter
import Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Functoriality.SmallRank.AutomorphicForms.SatoTate.NumberFieldTransport
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.RepresentationTheory.BasedRings.SeparatingLinearForm
import Functoriality.SmallRank.RepresentationTheory.BasedRings.RingOfWords
import Functoriality.SmallRank.Lattices.LatticeTheorem.LevelInduction
import Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
import Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Alternants
import Functoriality.SmallRank.Lattices.LatticeTheorem.ClassSums
import Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisData
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DifferenceOperators
section
namespace CyclicBaseChange
theorem levelStep : LevelStep := (gl3 sym2GL3).1
theorem sym3GL3 : SymmetricCubeLiftGL3 := (gl3 sym2GL3).2.1
theorem dichotomy3 : SatoTateDichotomyGL3 := (gl3 sym2GL3).2.2
end CyclicBaseChange
end
section
namespace TotallyRealModularity
structure Core : Prop where
  setup : Setup
  lift : Lift2
theorem modE : ModularityAndHasseBound := modEOf GT.main gm cc upC (toWeightTwoOfLowering_holds GT.main low)
theorem dn : RamanujanSelberg.Dn := RamanujanSelberg.asDn RamanujanSelberg.down RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.jacquetContractingOperatorEigenvalueBound_holds
theorem ofModT (M : ModularityTotallyRealFields) : Main := fun F _ _ _ W _ =>
  have m := M F W
  ⟨(modE F W m).1, hw2 gm F W (modE F W m).2.2 (hw1 RankinSelbergTheory.Main.part F W m),
    stOf CyclicBaseChange.satoTate2 CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad F W m⟩
theorem final (c : Core) : Main := ofModT (modT c.setup c.lift)
end TotallyRealModularity
end
