import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.QuotientAction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.UnramifiedRestriction
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G
namespace GaloisReductionSurjection

open HR Polynomial

theorem isGalois_ratFunc_ma {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'} : IsGalois (RatFunc k') (MarkedLineTower l a) :=
  twT_isGalois k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)

attribute [local instance] isGalois_ratFunc_ma

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

end GaloisReductionSurjection

open GaloisReductionSurjection

end G
end PadicSections
