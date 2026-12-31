import ForMathlib.Lie.CompactGroups.Proof.Basic
import ForMathlib.Lie.MatrixGroups.Theorems
import ForMathlib.Operators.QuantumControl.UnitaryGroups

open Matrix Filter Topology

namespace Science.CompactGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Science.CompactGroups
