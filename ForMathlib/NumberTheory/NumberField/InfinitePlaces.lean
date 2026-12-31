import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open NumberField Complex
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem eq_of_embedding_of_isReal_eq {w w' : InfinitePlace K} (hw : w.IsReal) (hw' : w'.IsReal)
    (h : InfinitePlace.embedding_of_isReal hw = InfinitePlace.embedding_of_isReal hw') : w = w' := by
  rw [← w.mk_embedding, ← w'.mk_embedding]
  congr 1
  ext x
  rw [← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.embedding_of_isReal_apply hw', h]

omit [NumberField K] in
theorem exists_embedding_of_isReal_eq (φ : K →+* ℝ) :
    ∃ (w : InfinitePlace K) (hw : w.IsReal), InfinitePlace.embedding_of_isReal hw = φ := by
  have h : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ) := by
    rw [ComplexEmbedding.isReal_iff]; ext x; simp
  refine ⟨_, InfinitePlace.isReal_mk_iff.mpr h, ?_⟩
  ext x
  apply Complex.ofReal_injective
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal h]
  rfl

end AlgebraicNumberTheory
