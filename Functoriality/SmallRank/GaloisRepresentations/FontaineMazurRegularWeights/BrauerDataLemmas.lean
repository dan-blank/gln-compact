import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.GaloisStepData
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

namespace GaloisDescentBrauerData
variable (b : GaloisDescentBrauerData l n L Lp ι r μ)

def Φ (i : b.I) : G → ℂ := th ι (hf n) r * subgroupExtendByZero₃ fun g : Gal (b.E i) => ((b.c i g : ℂˣ) : ℂ)
def Ψ (i : b.I) : G → ℂ := induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i))

end GaloisDescentBrauerData
end DworkFamily.X.AttachedPairOverSubgroup
end
end
