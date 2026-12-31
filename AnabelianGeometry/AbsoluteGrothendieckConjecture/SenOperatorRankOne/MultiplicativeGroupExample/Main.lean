import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main

namespace AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
open MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev padicComplexGaloisData : discreteValuedGaloisData p ℂ_[p] (padicInertiaSubgroup p) := galoisDataOfUnramifiedDiscrete (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p)

abbrev multiplicativeFormalGroupData (hp3 : 3 ≤ p) : rankOneKummerData (padicComplexGaloisData p) :=
  kummerDataOfOdd (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
    (taylorSectionCompatible_of_scaledLogTaylorFormula (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))

abbrev multiplicativeFormalGroupLeaf (hp3 : 3 ≤ p) : leafSectionData (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3) :=
  leafSectionDataOfOdd (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
    (taylorSectionCompatible_of_scaledLogTaylorFormula (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))

end

end AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance
