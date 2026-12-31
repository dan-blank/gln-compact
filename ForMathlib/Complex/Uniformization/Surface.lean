import ForMathlib.Complex.Holomorphic.Montel
import ForMathlib.Topology.ProperCovering
later_mathlib

open Complex Filter Set Topology
open scoped Manifold

variable {S E T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace E]
    [ChartedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) 1 S] {s : S} {f : S → T} {V : Set S}

variable [IsManifold 𝓘(ℂ) 1 T]
