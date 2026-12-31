import Results.Clauses.AutomorphicForms.TwistedDescent.CocycleSplitting
import Results.Clauses.AutomorphicForms.TwistedDescent.TateTheorem
import Results.Clauses.AutomorphicForms.TwistedDescent.CliffordObstruction
import Results.Clauses.AutomorphicForms.TwistedDescent.TwistExtension
import Results.Clauses.AutomorphicForms.TwistedDescent.InvariantParameter
import Results.Clauses.AutomorphicForms.TwistedDescent.InvariantCuspForm
import Results.Clauses.AutomorphicForms.TwistedDescent.FiniteOrderCharacters
import Results.Clauses.AutomorphicForms.TwistedDescent.UnitaryCase
import Results.Clauses.AutomorphicForms.TwistedDescent.GeneralCase
import Results.Clauses.AutomorphicForms.Functoriality.Main


open MainClauses.ArithmeticGeometry.Twist in
theorem MainClauses.ArithmeticGeometry.twistedDescent : Words ∧ Transfers ∧ Twist.Tate ∧ Twist.Descent :=
  have t := tate s_split
  ⟨words, transfers_holds, t, descent transfers_holds (s_unitary transfers_holds (s_group t s_clifford) (s_invariant transfers_holds) (s_fixed transfers_holds)
    (s_character exactOperations.2.2.2.1))⟩
