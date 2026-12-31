import Results.AllFields.ProperMotives.EquivariantChowLemma
import Results.AllFields.ProperMotives.EquivariantModification
import Results.AllFields.ProperMotives.PeriodicDevissage
import Results.AllFields.ProperMotives.FiniteOrderDevissage
import Results.AllFields.ProperMotives.TraceVanishing
import Results.AllFields.ProperMotives.EulerLefschetzNumbers
import Results.AllFields.ProperMotives.PeriodicTraces
import Results.AllFields.ProperMotives.CompatibleSystems
import Results.AllFields.ProperMotives.TwistsAndSubquotients
import Results.AllFields.ProperMotives.AlgebraicCorrespondences
import Results.AllFields.ProperMotives.GoodReduction


namespace MainClauses.ArithmeticGeometry.Complete

theorem result : Result :=
  have t := traces (euler (free finiteness) (periodic (finite (modify chow))))
  ⟨endomorphisms t, t, fun F _ _ => ⟨Rest.Proj.traces F, duality F, fun a ε rec L =>
    ⟨Rest.Proj.endomorphisms L F, endomorphismsOver t a ε rec L F, motives a ε rec L F, twists a ε rec L F, subquotients a ε rec L F, goodReduction a ε rec L F⟩⟩⟩

end MainClauses.ArithmeticGeometry.Complete
