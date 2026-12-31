import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (chi EmbeddingDecompositionGroup IsEmbeddingOverBase)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem exists_padic_lift_of_mem_Dcp (ι : Kb ℚ →+* Qb l) {σ : AbsGaloisGroup₂ ℚ} (hσ : σ ∈ EmbeddingDecompositionGroup ℚ_[l] ι) :
    ∃ τ : padicAbsGaloisGroup l, ∀ z : Kb ℚ, ι (σ z) = τ (ι z) := by
  let Ω : Type := AlgebraicClosure (RatFunc ℚ_[l])
  let j : Qb l →ₐ[ℚ_[l]] Ω := IsAlgClosed.lift
  have hj : IsEmbeddingOverBase ℚ_[l] (k := ℚ_[l]) (j : Kb ℚ_[l] →+* Ω) := fun c => j.commutes c
  have hι : IsEmbeddingOverBase ℚ_[l] ((j : Qb l →+* Ω).comp ι) := fun c => by simp only [eq_ratCast, map_ratCast]
  have hσ' : σ ∈ EmbeddingDecompositionGroup ℚ_[l] ((j : Qb l →+* Ω).comp ι) := fun z c hz =>
    hσ z c ((j : Qb l →+* Ω).injective (hz.trans (j.commutes c).symm))
  obtain ⟨γ, hγ⟩ := AbsoluteGrothendieck.GenusZeroProLGluing.decompositionGroup_eq_closure_group_image ℚ ℚ_[l] Ω _ hι σ hσ'
  refine ⟨AbsoluteGrothendieck.GenusZeroProLGluing.dn_res hj γ, fun z => (j : Qb l →+* Ω).injective ?_⟩
  exact (hγ z).trans (AbsoluteGrothendieck.GenusZeroProLGluing.dn_res_spec hj γ (ι z)).symm

end
end AbsoluteGrothendieck.ThricePuncturedLine
