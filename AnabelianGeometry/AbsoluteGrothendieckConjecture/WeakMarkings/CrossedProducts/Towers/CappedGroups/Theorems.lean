import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CuspStabiliser
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.HomomorphismFormsExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.WeightFunctionTransport
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.ActionCompatibility
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.TowerAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.StabiliserGenerator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CuspClassInvariance
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.GaloisAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.BranchPointSum
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CoordinateChange
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.ConjugateTower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.AlgebraicClosureForms


namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers
open AbsoluteGrothendieck.W71 (etaBoundByIndex_holds etaEmbeddingNaturality_holds etaExistsUnique_holds₂
  gaussFieldIsometricEmbeddings_holds₂)
open AbsoluteGrothendieck.WeakMarkings.U.W71
variable (p : ℕ) [Fact p.Prime]

theorem w76_Cus : Cus_Cut p := CP.open_subgroup_fixes_cusps p
theorem placeValuesAndClasses_holds₂ : BasicStatement p := CP.bas_main p
theorem quotientByCuspInertia_holds₃ : QuotientByCuspInertia p := GM.cap_main (p := p) (w71_Ex p) (w76_Cus p)
theorem galoisTheoryStatement_holds₃ : GaloisTheoryStatement p := GA.gal_main (p := p)
theorem w76_Pnt : Pnt_Cut p := GA.points_exist_of_gaussField_existence₂ (p := p) (w71_Ex p)
theorem homomorphism_forms_exist : HomomorphismFormsExist p := DE.homomorphismFormsExist_of_eta_of_galois (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (galoisTheoryStatement_holds₃ p) (w76_Pnt p)
theorem differentialOfCharacter_holds : DifferentialOfCharacter p :=
  OM.differentialOfCharacter_of_galoisTheory₂ (p := p) (w71_Ex p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (galoisTheoryStatement_holds₃ p) (w76_Pnt p) (homomorphism_forms_exist p)
theorem conjugationStatement_holds₂ : ConjugationStatement p := OM.conj_main (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)
theorem gaussPointLambdaExists_holds : GaussPointLambdaExists p := LA.lam_main p (galoisTheoryStatement_holds₃ p) (homomorphism_forms_exist p) (w76_Cus p)

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers
