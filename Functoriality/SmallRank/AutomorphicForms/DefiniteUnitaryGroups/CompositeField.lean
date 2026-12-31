import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms StabTriv)
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem fin_over {k : Type} [Field k] [NumberField k] {N : ℕ} (h : N ≠ 0) :
    {w : Pl k | (N : 𝓞 k) ∈ w.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 k)}) (by simpa using h)).subset fun w hw =>
    Ideal.dvd_span_singleton.2 hw

end DefiniteUnitaryGroup
