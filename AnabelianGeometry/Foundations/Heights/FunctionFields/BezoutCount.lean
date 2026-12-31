import AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.FibreProductLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Heights.FunctionFields.Defs

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B Sa IntermediateField Classical

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem isFunField_adjoin_transcendental₂ (hk : ∀ a : L, IsAlgebraic k a → a ∈ Set.range (algebraMap k L)) {f : L}
    (hf : Transcendental k f) : B.IsFunField k (adjoin k {f}) := by
  refine ⟨?_, ⟨_, transcendental_adjoinSimple_gen₂ hf, ?_⟩, ?_⟩
  · rw [← adjoin_adjoinSimple_gen_eq_top f]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_singleton _)
  · refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f} := by
      rw [adjoin_adjoinSimple_gen_eq_top f]; trivial
    have := isAlgebraic_algebraMap (R := IntermediateField.adjoin k {IntermediateField.AdjoinSimple.gen k f})
      (A := IntermediateField.adjoin k {f}) ⟨x, hx⟩
    simpa using this
  · intro a ha
    obtain ⟨c, hc⟩ := hk (a : L) (ha.algHom (IntermediateField.val _))
    exact ⟨c, Subtype.ext (by simpa using hc)⟩

end

end MarkedLineValuations
end G
end PadicSections
