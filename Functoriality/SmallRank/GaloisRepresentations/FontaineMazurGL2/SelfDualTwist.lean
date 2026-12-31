import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DecompositionGroups
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SmoothRestriction
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalConverse
import Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual HasArithmeticProgressionWeights apM)
open AutomorphicTensorProduct (cf WBC und fd cv sat)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ConjugateSelfDualTwist
theorem gl : BaseChangeAndInduction.Glob := BaseChangeAndInduction.CuspFormLocalComponents₂.glob' (RankinSelbergTheory.Main.all).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {F K : Fld} [NumberField F] [NumberField K]

variable [IsCMField K]
end TotallyRealModularity.ConjugateSelfDualTwist
end
end
