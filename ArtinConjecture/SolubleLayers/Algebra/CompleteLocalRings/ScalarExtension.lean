import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.CA
open IsLocalRing Filter Topology TensorProduct
variable {σ O W T U K R : Type} [CommRing O] [CommRing W] [CommRing T] [CommRing U]

theorem exists_poly_near [Finite σ] (f : MvPowerSeries σ O) (n : ℕ) : ∃ g : MvPolynomial σ O,
    ∀ (F : MvPowerSeries σ O →+* T) (J : Ideal T), (∀ i, F (.X i) ∈ J) → F f - F g ∈ J ^ n := by
  classical
  refine ⟨MvPowerSeries.trunc' O (Finsupp.equivFunOnFinite.symm fun _ => n) f, fun F J h => ?_⟩
  rw [← map_sub]
  refine Ideal.le_comap_pow F n (Ideal.pow_right_mono ?_ n (mem_pow_of_coeff ⊥ n fun d hd => by simp [MvPowerSeries.coeff_trunc', hd]))
  simpa [comap_constantCoeff, Ideal.span_le, Set.range_subset_iff] using h

theorem exists_tensor_lift [Algebra O T] [Algebra O W] (f : T →+* U) (g : W →+* U) (h : ∀ s : O, f (algebraMap _ _ s) = g (algebraMap _ _ s)) :
    ∃ r : T ⊗[O] W →+* U, (∀ x, r (x ⊗ₜ 1) = f x) ∧ ∀ x, r (1 ⊗ₜ x) = g x := by
  let _ := (g.comp (algebraMap O W)).toAlgebra
  obtain ⟨f', hf⟩ : ∃ f' : T →ₐ[O] U, ∀ x, f' x = f x := ⟨⟨f, h⟩, fun _ => rfl⟩
  obtain ⟨g', hg⟩ : ∃ g' : W →ₐ[O] U, ∀ x, g' x = g x := ⟨⟨g, fun _ => rfl⟩, fun _ => rfl⟩
  exact ⟨(Algebra.TensorProduct.productMap f' g').toRingHom, by simp [hf, hg]⟩

variable [IsLocalRing T] [IsLocalRing U]

end ArtinSoluble.CA
