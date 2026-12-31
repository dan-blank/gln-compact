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
variable {A : Arith} {dg : Degree A} {R : Reg}

instance (R : Reg) (j : ℕ) : Nonempty (R.Pm j) := (R.Pm_ne j).to_subtype
end Gr
end HeightLimitLattices
