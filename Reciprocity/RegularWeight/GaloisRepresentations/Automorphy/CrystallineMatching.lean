import Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.FrobeniusWeights
import Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.ProductGroupAlgebras
open scoped NumberField
open DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityAssembly₂
open St

theorem crMatch (l3 : St.GaloisRepExistsAlmostEverywhere) (h : NonPolarizableAndCovers.X.CrystallineSatakeCompat False) : St.CrystallineFrobeniusMatch :=
  CrystallineMatching.crystalline_match_of_laws basic w0Laws w0Calc w0Skel.uniq.1 (World.quadBC W0 basic hodge w0Laws w0Calc)
    (fun p _ _ _ hj => PadicHodgeComparison.ind_max (PadicHodgeComparison.ctx p) hj) l3 h

theorem crMatchAll (l3 : St.GaloisRepExistsAlmostEverywhere) (h : NonPolarizableAndCovers.X.CrystallineSatakeCompat True) : St.CrystallineFrobeniusUnramifiedOverP :=
  CrystallineMatching.crystalline_match_all_of_laws basic w0Laws w0Calc w0Skel.uniq.1 (World.quadBC W0 basic hodge w0Laws w0Calc)
    (fun p _ _ _ hj => PadicHodgeComparison.ind_max (PadicHodgeComparison.ctx p) hj) l3 h

theorem irrC_of_L3irr (h : St.GaloisRepresentationIrreducible) : NonPolarizableAndCovers.X.RegularAlgebraicCMIrreducible := CrystallineMatching.cuspidalMatchIrreducible_of_laws w0Laws h

end RegularReciprocity.ReciprocityAssembly₂
