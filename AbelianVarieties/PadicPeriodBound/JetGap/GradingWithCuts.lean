import AbelianVarieties.PadicPeriodBound.JetGap.Ground
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Barycentres

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
namespace Up
section
open FiniteLengthSystem PP Classical HeightLimitLattices.Gr
variable {A : Arith} {dg : Degree A} {T : Tower} (W : LatW dg T)
theorem e_le {j} {x y : W.Tj j} (l : W.e j x ≤ W.e j y) : x ≤ y := inf_eq_left.1
  (ValLat.eq_of_le_of_val_le inf_le_left (by rw [W.val_e, W.val_e, InfHomClass.map_inf, inf_eq_left.2 l]))
end

open WF ValLat HeightLimitLattices.Gr
end Up
end PeriodBoundGradedLattices
