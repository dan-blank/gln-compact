import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange

open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep
open AutomorphyLifting.E.HalfExponentBaseChange (sq sq_add sq_two sq_ne qc_ne)

variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def th (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : G → ℂ :=
  fun g => ι (gen R g).val.trace * ι (eps l g) ^ ((e : ℂ) / 2)

variable {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)}

end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
