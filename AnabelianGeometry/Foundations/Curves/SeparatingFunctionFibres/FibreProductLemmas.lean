import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem transcendental_adjoinSimple_gen₂ {f : L} (hf : Transcendental k f) :
    Transcendental k (IntermediateField.AdjoinSimple.gen k f) := by
  intro h
  apply hf
  have := h.algHom (IntermediateField.val (IntermediateField.adjoin k {f}))
  simpa using this

theorem adjoin_adjoinSimple_gen_eq_top (f : L) :
    IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f} = ⊤ := by
  have hm : (IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f}).map
      (IntermediateField.val (IntermediateField.adjoin k {f})) = IntermediateField.adjoin k {f} := by
    rw [IntermediateField.adjoin_map]; simp
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : L) ∈ (IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f}).map
      (IntermediateField.val (IntermediateField.adjoin k {f})) := by rw [hm]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

end G
end PadicSections
