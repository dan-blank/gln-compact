import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Functoriality.SmallRank.GaloisRepresentations.Basics.Main
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World
structure PadicHodgeAndWeilGroupHypotheses : Prop where
  hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p
  hW : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.WeilDeligneProperties p
  hP : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p
  b14 : LocalLiftingRing.CrystallineQuotientRingExists phD
  cft : WeilDeligneTheory.CFT
  cheb : WeilDeligneTheory.Cheb
  d41 : WeilDeligneTheory.DeligneEpsilonExistsUnique₂
  deligneEpsilonTheorem : WeilDeligneTheory.Del511
  a21 : WeilDeligneTheory.SolvableExtPrescribedCompletions
  a25 : WeilDeligneTheory.CMCharacterExistence
theorem PadicHodgeAndWeilGroupHypotheses.weilGroupTheorems_of_hypotheses (O : PadicHodgeAndWeilGroupHypotheses) : WeilGroupTheorems :=
  have a := WeilDeligneTheory.monodromy_and_kummer_and_steinberg
  ⟨a.1, a.2.2.1, (WeilDeligneTheory.mainCFT O.cft).1, a.2.2.2.2.2.2.2.2.1, (WeilDeligneTheory.mainCFT O.cft).2, (WeilDeligneTheory.mainEps O.cft O.d41 O.deligneEpsilonTheorem).1,
    a.2.2.2.2.1, a.2.2.2.2.2.2.1, (WeilDeligneTheory.mainLoc O.cft O.d41 O.deligneEpsilonTheorem (rest galoisHodgeTateData₂)).2.2, WeilDeligneTheory.chebotarev O.cheb⟩
variable {m : ℕ} (O : PadicHodgeAndWeilGroupHypotheses) (X : Ctx) (hm : m.Prime) (h2 : m ≠ 2)
include O X hm h2
end AutomorphicRepresentationsGL
