import Results.Clauses.EtaleCohomology.SmoothProper.TraceAdditivity
import Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristic
import Results.Clauses.EtaleCohomology.SmoothProper.FrobeniusPolynomials
import Results.Clauses.EtaleCohomology.SmoothProper.GeometricPure
import Results.Clauses.EtaleCohomology.SmoothProper.RationalCompatibleSystems
import Results.Clauses.EtaleCohomology.SmoothProper.AbstractNumberField
import Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Results.Clauses.EtaleCohomology.Mixed.ExtTowers
import Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Results.Clauses.EtaleCohomology.Mixed.Excision
import Results.Clauses.EtaleCohomology.Mixed.ChangeOfCoefficients
import Results.Clauses.EtaleCohomology.Mixed.ExcisionTowers
import Results.Clauses.EtaleCohomology.Mixed.BaseChange
import Results.Clauses.EtaleCohomology.Mixed.Devissage


open MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

theorem lFunctions_of_summand (s : St_Summand) (m : St_Modification) : SmoothProperLFunctions :=
  have t := towerLimitLaws_holds filt
  have h := hrs subs
  have r := rels subs h (longExactSequence_of_openClosedFunctorLaws subs h) extLaws t
  have e := eulerCharacteristic additive t r h (excisionOverField_of_steps baseChange_laws (chg subs h) r (exc subs h)) (devissage baseChange_laws m)
  lFunctions_of (hasseWeilSerre_of (motive s) (frobenius (motive s) e separate) system)

end MainClauses.ArithmeticGeometry.Proper
