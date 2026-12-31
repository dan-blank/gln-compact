import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.MultiplicativeGroupExample.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev rankOneBaseCp : W4Base p ℂ_[p] (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) := AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p

abbrev multFormalGroupData (hp3 : 3 ≤ p) : LeafData (rankOneBaseCp p) := rankOneLeafData (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3)

abbrev padicIntSeries : Type := MvPowerSeries (Fin 1) ℤ_[p]

def isOneModPow (m : ℕ) (a : ℤ_[p]) : Prop := (p : ℤ_[p]) ^ m ∣ a - 1

abbrev cyclotomicCharPadicInt (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) : ℤ_[p] := (((rankOneBaseCp p).chi σ : ℤ_[p]ˣ) : ℤ_[p])

end

end AbsoluteGrothendieck.SenOperatorRankOne.Stmt
