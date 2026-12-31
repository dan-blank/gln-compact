import Motives.AbelianVarieties.Shtukas.Basic.AlmostAll

noncomputable section
namespace ShtukaTheory.Index
open Filter Topology MeasureTheory Real

@[reducible] def ofFilter {α : Type} (l : Filter α) [l.NeBot] (U : α → ℝ) (h : ∀ i, 1 ≤ U i) (t : Tendsto U l atTop) : Index :=
  ⟨α, .of l, U, h, t.mono_left (Ultrafilter.of_le l)⟩

structure Maps (I J : Index) (f : I → J) (c : ℝ) : Prop where
  tendsto : Tendsto f I.𝒰 J.𝒰
  pos : 0 < c
  unit : Tendsto (fun i => J.U (f i) / I.U i) I.𝒰 (𝓝 c)

variable {I J : Index} {f : I → J} {a c : ℝ}

end ShtukaTheory.Index
