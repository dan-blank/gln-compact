import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.FieldStatement
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.AnnihilationStatement
import AbcConjecture.NumberFields.AllDegrees.Lattice
import AbcConjecture.NumberFields.Effective.Homogenization.ShapeSize

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

theorem divisionWithSmallRemainder_of (h : SmallRemainder) : DivisionWithSmallRemainder :=
  fun F _ _ a u hu => h F a u hu

end AbcNumberFields.DegreeFree.Homog
