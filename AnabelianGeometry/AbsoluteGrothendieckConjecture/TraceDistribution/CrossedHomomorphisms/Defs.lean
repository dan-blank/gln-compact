import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev levelQuotientGroup₂ (h n : ℕ) : Type := Fin h → ZMod (p ^ n)

abbrev levelGroupRing (h n : ℕ) : Type := AddMonoidAlgebra ℤ_[p] (levelQuotientGroup₂ p h n)

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def surfaceGenerators {V : Subgroup F} {g : ℕ} (a b : Fin g → V) : Fin (g + g) → F :=
  Fin.append (fun i => (a i : F)) (fun i => (b i : F))

end Group

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
