import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.RealGroups.UnitaryExponents.CuspidalMatrixCoefficients
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Main
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
import Functoriality.SmallRank.RealGroups.GodementSections.IwasawaCoordinates
import Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Functoriality.SmallRank.RealGroups.UnitaryExponents.SchurTest
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.Injectivity
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Functoriality.SmallRank.Parts.Part04
import Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Functoriality.SmallRank.Analysis.IntegralTransforms.LandauLemma
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.TwistsAndNonvanishing
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ContDiff
open AutomorphicRepresentationsGL (Cusp RP CP Wh Hecke adelicDet chC localIdeleEmbedding₂)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW Adm AeS ψb lc rI uI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem unr_ae (ξ : Hecke K) : ∀ᶠ v in cofinite, ∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → ξ.loc v x = 1 := by
  obtain ⟨α, a⟩ := RankinSelbergTheory.C4.ae_hecke ξ.cusp
  exact a.mono fun v h x hx => (RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.sphChar K ξ v (α v) h).1 x hx
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
