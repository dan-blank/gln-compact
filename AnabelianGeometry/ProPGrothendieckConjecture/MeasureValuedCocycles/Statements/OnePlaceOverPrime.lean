import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.Centralisers.BasisElementCentraliser
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.PadicPowers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.FoxCalculus.FoxDerivatives
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GeneratorsAtInfinity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.ProfiniteQuotients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.TrivialInertia
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.RestrictionAtFinitePoint
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.RestrictionAtInfinity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Decomposition.TraceSplitting
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.LocalRestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistRestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.GeneratorAtInfinity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.GenusZeroConverse
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ConjugatePlaces
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.EmbeddingStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo)
open AbsoluteGrothendieck.L0 (Qb IsLine1)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre IsMarkedExtension₂ chi InL Can CanI IsEmbeddingOverBase Out Iso IsMarkedExtensionIso)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension ThricePuncturedLineConclusion)
variable (l : ℕ) [Fact l.Prime]
def HasOnePlaceOver (k : Type) [Field k] : Prop := ∀ v v' : Ideal (𝓞 k), v.IsMaximal → v'.IsMaximal → (l : 𝓞 k) ∈ v → (l : 𝓞 k) ∈ v' → v = v'
def Dk {k : Type} [Field k] (ι : Kb k →+* Qb l) (Γ : Subgroup (padicAbsGaloisGroup l)) : Subgroup (AbsGaloisGroup₂ k) :=
  ((Gam (MonoidHom.id (AbsGaloisGroup₂ k)) l ι) ⊓ Γ.comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _)
end ProPGrothendieck.MeasureValuedCocycles
