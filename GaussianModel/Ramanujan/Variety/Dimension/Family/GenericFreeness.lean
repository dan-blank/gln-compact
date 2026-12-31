import GaussianModel.Ramanujan.Variety.Dimension.Family.RegularSequences

namespace RamanujanBound.Variety
open Function MvPolynomial
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

variable (R M) in
def GenericFree : Prop := ∃ (r : R) (σ : Type) (v : σ → M), r ≠ 0 ∧ LinearIndependent R v ∧ ∀ m, ∃ n : ℕ, r ^ n • m ∈ Submodule.span R (.range v)

theorem GenericFree.of_equiv (h : GenericFree R M) (e : M ≃ₗ[R] N) : GenericFree R N := by
  obtain ⟨r, σ, v, hr, i, s⟩ := h
  refine ⟨r, σ, e.1 ∘ v, hr, i.map' _ e.ker, e.surjective.forall.2 fun m => (s m).imp fun n h => ?_⟩
  rw [Set.range_comp, Submodule.span_image]
  exact ⟨_, h, map_smul ..⟩

variable [IsDomain R]

end RamanujanBound.Variety
