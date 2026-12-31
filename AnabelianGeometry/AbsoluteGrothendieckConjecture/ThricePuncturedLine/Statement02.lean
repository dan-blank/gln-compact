import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Defs

namespace AbsoluteGrothendieck.ThricePuncturedLineNumberField
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Mark L0d Frm)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsMarkedMapWithInfinity IsLineGroupMarkedAtInfinity IsEmbeddingOverBase)
open AbsoluteGrothendieck.ProLQuotientsDensityOne (prT Same CofinalWeightConditions ThreeCuspCharactersOccur)
noncomputable section

def ZeroOnePoints (k : Type) [Field k] : Fin (0 + 2) → k := ![0, 1]

end
end AbsoluteGrothendieck.ThricePuncturedLineNumberField
