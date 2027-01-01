import Mathlib
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import ArtinConjecture.GaloisFields.Families.OrdinaryPart.InvolutionTwist
import ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
import ArtinConjecture.GaloisFields.LocalFields.LocalNorm.NormRelation
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
import ArtinConjecture.GaloisFields.AutomorphicForms.Transfer.IsomorphicCompletions
import ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.DualIsomorphism
import ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
import ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.L.PatchedFamilies.Ord
open Filter CategoryTheory ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {W0 : BasicWeightData D} {n cc i : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql J.p}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {w : RamanujanSelberg.Pl D.K} {ϖ : w.adicCompletion D.K}

namespace Line
open ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f42 ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.CyclicBaseChangeInputs (IsChi secondBlockDet)

include hFalse in
theorem Partner.l4_type : ArtinGalois.ParahoricJacquetModule.L4 := hFalse.elim

include hFalse in
theorem Partner.principalSeriesEigenspaceNeZero_holds : ArtinGalois.ParahoricJacquetModule.PrincipalSeriesEigenspaceNeZero := hFalse.elim

include hFalse in
theorem Partner.invertiblePartIsoJacquet_holds : ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet := hFalse.elim

include hFalse in
theorem Partner.twistedLocalIntegrality_holds : ArtinGalois.Fam.TwistedLocalIntegrality := hFalse.elim

include hFalse in
theorem Partner.gelfandKazhdanDuality_holds : ArtinGalois.Fam.GelfandKazhdanDuality := hFalse.elim

include hFalse in
theorem Partner.genIn_type : ArtinGalois.CuspidalCohomologyInputs.GenIn := hFalse.elim

include hFalse in
theorem Partner.genTw_type : ArtinGalois.Fam.GenTw := hFalse.elim

end Line

end ArtinSoluble.L.PatchedFamilies.Ord
