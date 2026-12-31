import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.CoefficientExtension
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.TypeDimension
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalLifts
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LatticeReductionWeights
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.TameCase
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.PowerSeriesRing
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLiftsIrreducible
section

namespace TameTaylorWilesSystems.L
theorem tDim : T.TameRingSpecialFibreDimension := T.tDim
theorem iA : T.ParahoricIharaAvoidance := T.iA
theorem chi : T.Chi := TameTaylorWilesSystems.chi
theorem tameGal : T.TameGal := TameTaylorWilesSystems.tameGal
theorem kWloc : T.KhareWintenbergerFiniteInertiaFamily := TameTaylorWilesSystems.kWloc
theorem fLtame : T.FontaineLaffailleTameWeights := TameTaylorWilesSystems.fLtame fLex fLmor fontaineLaffailleCrystalline_holds fLsub' fLess'
theorem fLirr : T.FontaineLaffailleIrreducible := TameTaylorWilesSystems.fLirr
theorem rw : T.InducedCharacterLiftingRing := TameTaylorWilesSystems.rw
end TameTaylorWilesSystems.L
end
