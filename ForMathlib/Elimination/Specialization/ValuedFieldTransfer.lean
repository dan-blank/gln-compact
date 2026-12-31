import ForMathlib.Elimination.Specialization.Bounds
import ForMathlib.Field.Transcendence.Basis
import ForMathlib.Valuation.Basic
import ForMathlib.Valuation.Extension.Basic
import ForMathlib.Valuation.Place.Chevalley
later_mathlib

open Set FunctionField

namespace Size

variable {σ : GrowthScale} {s t g : ℕ} {K K' ι : Type*} [Field K] [Field K']
  {O : ValuationSubring K} {O' : ValuationSubring K'} {G : Set (K × K')}

local notation "v" => O.valuation
local notation "v'" => O'.valuation

variable (O O' G g) in
@[mk_iff]
structure PreservesIntegrality : Prop where
  sameRelations : SameRelations g G
  mem : ∀ x ∈ boundedFractions g G, x.1 ∈ O → x.2 ∈ O'

variable [IsAlgClosed K] [Fintype ι] (hσ : σ.Absorbs id)
include hσ

end Size
