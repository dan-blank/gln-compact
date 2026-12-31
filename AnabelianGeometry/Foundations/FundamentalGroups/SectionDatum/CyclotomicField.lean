import Mathlib
noncomputable section
open Classical Finset
namespace PadicSections.G.CyclotomicNodeFunctions
structure Cy (l : ℕ) [Fact l.Prime] (C : Type) [NormedField C] where
  ε : ℕ → C
  um : IsUltrametricDist C
  nl : ‖(l : C)‖ = (l : ℝ)⁻¹
  prim : ∀ m, IsPrimitiveRoot (ε m) (l ^ m)
  pow : ∀ m, ε (m + 1) ^ l = ε m
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
end PadicSections.G.CyclotomicNodeFunctions
