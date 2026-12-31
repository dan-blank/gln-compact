import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.FreeLieAlgebra.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Lie

variable {K : Type*} [Field K] {m g : ℕ}

open FreeAlgebra

noncomputable def mono (l : List (Gen m g)) : FreeAlgebraOnGenerators K m g := (l.map (freeAlgebraLetter K)).prod

end AbsoluteGrothendieck.ResiduesAndForms.C.Lie
