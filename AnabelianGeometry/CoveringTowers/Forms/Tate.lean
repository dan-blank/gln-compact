import AnabelianGeometry.CoveringTowers.Forms.Weil.Circle
import Results.Clauses.AutomorphicForms.TwistedDescent.Main


namespace MainClauses.AnabelianReciprocity.Tower.Forms

theorem satisfiesTate (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    SatisfiesTate p (galoisGroup K) :=
  Weil.satisfiesTate_of_subfields CharactersWithLocalConditions.Qb (fun k _ => MainClauses.ArithmeticGeometry.twistedDescent.2.2.1 k) K p

end MainClauses.AnabelianReciprocity.Tower.Forms
