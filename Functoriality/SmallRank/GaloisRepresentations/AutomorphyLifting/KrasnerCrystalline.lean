import Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
section

open NumberField DworkFamily.St

namespace AutomorphyLifting.KrasnerCrystalline
variable {l n : ℕ} [Fact l.Prime]

theorem exInd {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : ∃ j : Qb →+* Ql l, Ind j P :=
  (PadicHodge.trans l).ex P hP hl

end AutomorphyLifting.KrasnerCrystalline
end
