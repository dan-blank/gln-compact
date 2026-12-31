import Results.AllFields.ProperCorrespondences.EliminationOfIndeterminacy
import Results.AllFields.ProperCorrespondences.HironakaChowLemma
import Results.AllFields.ProperCorrespondences.BlowUpTowers
import Results.AllFields.ProperCorrespondences.TraceMap
import Results.AllFields.ProperCorrespondences.PoincareDuality
import Results.AllFields.ProperCorrespondences.DiagonalClass
import Results.AllFields.ProperCorrespondences.InverseAndDirectImages
import Results.AllFields.ProperCorrespondences.AlgebraicFamilies
import Results.AllFields.ProperCorrespondences.BlowUpSquare
import Results.AllFields.ProperCorrespondences.SelfIntersection
import Results.AllFields.ProperCorrespondences.Multisections
import Results.AllFields.ProperCorrespondences.BlowUpFormula
import Results.AllFields.ProperCorrespondences.Motive
import Results.AllFields.ProperCorrespondences.DualityAndExamples
import Results.AllFields.ProperCorrespondences.Roofs
import Results.AllFields.ProperCorrespondences.Endomorphisms
import Results.AllFields.ProperMotives.TwistsAndSubquotients
import Results.AllFields.ProperMotives.AlgebraicCorrespondences
import Results.AllFields.ProperMotives.GoodReduction


namespace MainClauses.ArithmeticGeometry.ProperChow

theorem result : Result :=
  have t := traceMap geo
  have p := perfect geo t
  have c := calculus geo t p
  have a := algebraic geo c
  have m := motive geo (tower (integral_reach ideal top)) multi (square p) c (linear geo p diagonal c) blow a
  have e := examples geo c
  have s := motives (traces geo c a m)
  ⟨duality geo t p c, e, hasMotive geo c a m, roofs geo c a m, traces geo c a m, s, endomorphisms s e, fun F _ _ => ⟨Rest.Proj.traces F, Complete.duality F,
    fun a ε rec L => ⟨endomorphismsOver s e a ε rec L F, Complete.motives a ε rec L F, Complete.twists a ε rec L F, Complete.subquotients a ε rec L F,
      Complete.goodReduction a ε rec L F⟩⟩⟩

end MainClauses.ArithmeticGeometry.ProperChow
