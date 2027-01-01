import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.OrdersInSplitAlgebra
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

instance lcB : LocallyCompactSpace (Ad E ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange (Ad E)).equivFun).isClosedEmbedding.locallyCompactSpace
instance scB : SecondCountableTopology (Ad E ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange (Ad E)).equivFun).secondCountableTopology

theorem unitsProj_continuous (w : Pl E) : Continuous (prF (E := E) (B := B) w) := Continuous.units_map _ (continuous_auxiliary w)
variable (L : Lev E)
end UnitaryTraceComparison.AdelicTopologyLemmas
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

include Z
omit Z
end AdelicTopologyLemmas
open AdelicTopologyLemmas

end UnitaryTraceComparison
end
end
