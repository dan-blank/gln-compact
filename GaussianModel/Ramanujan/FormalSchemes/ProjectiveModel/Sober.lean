import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.Sober

namespace RamanujanBound.Formal
open Topology Set
variable {Z Y W : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace W] {j : Z → Y} {f : Z → W}

structure VeryDense (j : Z → Y) : Prop where
  isInducing : IsInducing j
  subset {C D : Set Y} : IsClosed C → IsClosed D → j ⁻¹' C ⊆ j ⁻¹' D → C ⊆ D

end RamanujanBound.Formal
