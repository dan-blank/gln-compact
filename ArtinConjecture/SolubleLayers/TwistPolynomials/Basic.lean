import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import ForMathlib.Compatibility.Lemmas
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic
namespace ArtinSoluble.G
open Matrix Charts
variable {σ σ' ι κ R R' R'' K K' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Field K] [Field K']

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem le_rank_iff (M : Matrix ι κ K) (n : ℕ) : n ≤ M.rank ↔ ∃ (a : Fin n → ι) (b : Fin n → κ), (M.submatrix a b).det ≠ 0 := by
  have rows : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ K), n ≤ M.rank → ∃ a : Fin n → ι, LinearIndependent K (M.submatrix a id).row := by
    intro ι κ _ _ M h
    obtain ⟨σ, a, inj, sp, li⟩ := exists_linearIndependent' K M.row
    have := Fintype.ofInjective a inj
    rw [rank_eq_finrank_span_row, ← sp, finrank_span_eq_card li, ← Fintype.card_fin n] at h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨a ∘ e, li.comp e e.2⟩
  constructor
  · intro h
    obtain ⟨a, ha⟩ := rows M h
    obtain ⟨b, hb⟩ := rows (M.submatrix a id)ᵀ (by rw [rank_transpose, ha.rank_matrix, Fintype.card_fin])
    exact ⟨a, b, ((isUnit_iff_isUnit_det _).1 ((linearIndependent_cols_iff_isUnit (A := M.submatrix a b)).1 hb)).ne_zero⟩
  · rintro ⟨a, b, h⟩
    simpa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 h.isUnit)] using rank_submatrix_le M a b
end ArtinSoluble.G
