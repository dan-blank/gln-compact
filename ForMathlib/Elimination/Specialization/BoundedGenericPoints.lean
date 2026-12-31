import ForMathlib.Elimination.Root.Family
import ForMathlib.Field.Embedding
import ForMathlib.Field.Transcendence.Basis
import ForMathlib.Valuation.Basic

open MvPolynomial Set Size

namespace FunctionField.Specialization

variable {K F ι : Type*} [Field K] [Field F]
  {z : Specialization K F} {σ : GrowthScale} {s g g' : ℕ} {B Y : Set K} {a : K}

structure IsGenericUpTo (z : Specialization K F) (g : ℕ) (B : Set K) : Prop where
  subset : B ⊆ z.domain
  smallRoots_subset : smallRoots g B ⊆ z.domain
  eq_zero_of_map_eq_zero ⦃a : K⦄ (ha : a ∈ smallPolyValues g B) (zero : z a = 0) : a = 0

end FunctionField.Specialization
