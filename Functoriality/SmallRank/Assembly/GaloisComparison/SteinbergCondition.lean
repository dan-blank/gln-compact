import Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergLocus

open scoped Matrix NumberField

namespace GaloisComparison
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

variable {m : ℕ} {W : World m} {Q : ℕ → ℕ}

theorem two_le_residueCard₄ {k : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) :
    2 ≤ qq k P := by
  have := nf k
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsPrime.under _ P).ne_top
  exact Finite.one_lt_card

end GaloisComparison
