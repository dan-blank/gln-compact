import Motives.AbelianVarieties.Shtukas.Basic.AlmostAll

noncomputable section
namespace ShtukaTheory.Index
open Filter Topology MeasureTheory Real

@[reducible] def ofFilter {α : Type} (l : Filter α) [l.NeBot] (U : α → ℝ) (h : ∀ i, 1 ≤ U i) (t : Tendsto U l atTop) : Index :=
  ⟨α, .of l, U, h, t.mono_left (Ultrafilter.of_le l)⟩

variable {I J : Index} {f : I → J} {a c : ℝ}

end ShtukaTheory.Index
