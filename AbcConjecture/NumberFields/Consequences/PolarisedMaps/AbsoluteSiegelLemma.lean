module
public import AbcConjecture.NumberFields.Consequences.PolarisedMaps.LimitSystem
public import AbcConjecture.NumberFields.Vojta.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised
open Module Real NumberField Matrix AbcVojtaHyperbolicity
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

end AbcNumberFields.Polarised
