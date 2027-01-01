import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St

noncomputable section
namespace AutomorphyLifting.LiftingStatements
abbrev LadicAlgClValuationRing (l : ℕ) [Fact l.Prime] : ValuationSubring (Ql l) := (Valued.v : Valuation (Ql l) NNReal).valuationSubring
abbrev ladicResidueField (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (LadicAlgClValuationRing l)
variable {l n : ℕ} [Fact l.Prime]
def gen (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing l)) : Rep l n := fun g => Matrix.GeneralLinearGroup.map (LadicAlgClValuationRing l).subtype (r g)
def red (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing l)) : AbsGaloisRat → GL (Fin n) (ladicResidueField l) :=
  fun g => Matrix.GeneralLinearGroup.map (IsLocalRing.residue (LadicAlgClValuationRing l)) (r g)
end AutomorphyLifting.LiftingStatements
