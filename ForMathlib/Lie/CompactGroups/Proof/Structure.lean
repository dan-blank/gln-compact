import ForMathlib.Lie.CompactGroups.Proof.Averaging
import ForMathlib.Lie.MatrixGroups.Theorems
import ForMathlib.Operators.QuantumControl.UnitaryGroups
import ForMathlib.Lie.CompactGroups.Proof.Exponential
import ForMathlib.Lie.CompactGroups.Proof.Roots

open NormedSpace
open scoped Matrix commutatorElement

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  (ρ : G →* Matrix n n ℝ) (hρ : Continuous ρ)

include hρ

end Science.CompactGroups
