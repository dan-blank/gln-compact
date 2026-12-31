import Mathlib
import AnabelianGeometry.Foundations.Curves.FormChainPoints.FamilyReduction
import AnabelianGeometry.Foundations.Curves.FormChainPoints.JacobianFamily
import AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivision
import AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionFrobenius
import AnabelianGeometry.Foundations.Curves.FormChainPoints.EffectivePoints
import AnabelianGeometry.Foundations.Curves.FormChainPoints.CanonicalFamily
import AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionDifferential
import AnabelianGeometry.Foundations.Curves.FormChainPoints.PrimeToPTorsion

noncomputable section

open Classical

namespace PadicSections.G.PointFamilyExistence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FrobeniusPowerFamilies PadicSections.G.FamilyStatements

theorem torsionFamily_holds (hKp : PlaceDivisorFunctionFieldClause) (hSp0 : RingHomExtendsToSpecialization) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hJ8L : J8L) (hJac : Jac)
    (hJh : PlaceDivisorSeventhStatement) (hS0a : S0a) (hDl : CurveBaseChangeStatement) (hAc : PlaceDivisorThirdStatement) (hPv : PlaceDivisorSecondStatement) (hDe : DerivationStatement) (hRs : ResidueStatement) (hJ5 : J5)
    (hJ12 : JacobianTwelfthClause) (hPc : GaloisActionFirstClause) : ExistsEffectiveDivisorFamily :=
  PadicSections.G.PDivisionStatements.torsionFamily_of (PadicSections.G.CanonicalFamilyReduction.halfCanonicalMultipleDivisorExists_reduction hSp0 hJR hJ8 hJ8L hDe hRs)
    (PadicSections.G.TorsionEffectivePoints.infinitelyManyUniqueEffectiveDivisors_of (PadicSections.G.TorsionOverSubfield.primeToPTorsionFamily_of hKp hSp0 hJR hJ8 hJ8L hJac hJh hS0a hDl hAc hPv)
      (PadicSections.G.EffectivePointExistence.effPt_of hJ5 hJ12 hPc hAc))

theorem pDivisionFieldPowerBound_holds (hDe : DerivationStatement) (hRa : PlaceDivisorFifthStatement) (hCd : CurveDerivationStatementB) (hLD : PlaceDivisorFirstStatement) (hPv : PlaceDivisorSecondStatement) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement)
    (hRs : ResidueStatement) : PDivisionFieldPowerBound :=
  PadicSections.G.SubfieldDivisorMonotone.pDivisionFieldPowerBound_of_parts hDe hRa hCd (PadicSections.G.PDivisionDifferential.pDivisionDifferential_of_premises hLD hPv hDe2 hCa0 hRs) PadicSections.G.PDivisionFrobenius.p_division_frobenius_statement

end PadicSections.G.PointFamilyExistence
