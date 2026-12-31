import ForMathlib.Lie.CompactGroups.Structure.Proof.LieAlgebra
import Mathlib.Order.Minimal
import Mathlib.Topology.Algebra.ContinuousMonoidHom

open NormedSpace
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {G n : Type*} [Fintype n] [DecidableEq n]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {σ : G →* Matrix n n ℝ}
  (hσ : Continuous σ) {H S T : Subgroup G} {X : Matrix n n ℝ}

include hσ

variable (inj : Function.Injective σ)

include inj

variable (orth : ∀ g, σ g ∈ Matrix.orthogonalGroup n ℝ)

include orth

end Science.CompactGroups
