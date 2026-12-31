import ForMathlib.Elimination.Specialization.ValuedFieldTransfer

open Set

namespace Size

variable {K K' ι : Type*} [Field K] [Field K'] [Fintype ι] {σ : GrowthScale} {G H : Set (K × K')}
    {s t u : ℕ}

variable (σ G t) in
structure SameRelationsAt : Prop where
  absorbs : σ.Absorbs id
  finite : G.Finite
  sameRelations : SameRelations (σ t) G

end Size
