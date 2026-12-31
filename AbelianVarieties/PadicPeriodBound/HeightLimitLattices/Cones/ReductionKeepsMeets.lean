import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.TightFamilies
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem
namespace Gr
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem cast_add (F : Type) [CommRing F] : intCastMatrix₂ F (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
  ext a (b | b) <;> by_cases e : a = b <;> simp [intCastMatrix₂, one_apply, e]
end Gr
end HeightLimitLattices
