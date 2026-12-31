import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.MainConclusions
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting

namespace LocalLiftingRing
theorem liftingRingHypotheses_of_laws {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : LiftingRingHypotheses D :=
  ⟨A.alg, goodLoc, tm, L, K, largeEx, connUnr (curve (funFam A.alg))⟩
theorem univ_exists (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l))
    (fE : FiniteDimensional ℚ_[l] E) (fk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (o : Over E (loc k P) ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUniv E (loc k P) ρb R ρ :=
  univEx l n E _ ρb fE (goodLoc l k P Fact.out fk hP) o
theorem crit' {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.Crit D :=
  crit (funFam A.alg) goodLoc (liftingRingHypotheses_of_laws L K).si
theorem latticesConnectOverExtension_of_laws {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.LatticesConnectOverExtension D := latticesConnectOverExtension_of_laws₂ A.alg goodLoc L (liftingRingHypotheses_of_laws L K).si
theorem prop72 (h : GaloisComparison.Kummer) : T.LiftsConnectAwayFromEll := p72 h (curve (funFam A.alg)) (regAlg A.alg)

end LocalLiftingRing
