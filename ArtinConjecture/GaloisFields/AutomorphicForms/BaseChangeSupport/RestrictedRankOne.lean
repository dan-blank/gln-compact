import ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.WeakBaseChange
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.GammaDeterminesFactors
import ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorComparison
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnitaryNormalization
open NumberField Filter Matrix
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

theorem isobaricSupport_singleton₆ {k : Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) :
    isobaricSupport {AutomorphicTensorProduct.cf π hn} v = LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v) := by
  rw [AutomorphicTensorProduct.isobaricSupport, Multiset.singleton_bind]

end ArtinGaloisProofs.SphericalBaseChange
