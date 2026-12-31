import ForMathlib.Lie.CompactGroups.Proof.Defs
import ForMathlib.Operators.QuantumControl.ClosedGroup
import Mathlib

open NormedSpace
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {n : Type*} [Fintype n]

variable [DecidableEq n] {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)}

end Science.CompactGroups
