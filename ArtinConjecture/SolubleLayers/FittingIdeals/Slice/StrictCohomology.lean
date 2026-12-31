import ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
namespace ArtinSoluble.R.Nine
open Matrix IsLocalRing

variable {A R κ G Ω ι : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] [IsLocalRing R] [Field κ] [Algebra A R]
  [Algebra R κ] [Algebra A κ] [IsScalarTower A R κ] [IsLocalHom (algebraMap R κ)] [Group G] [TopologicalSpace G]
  [MulAction G Ω] [Fintype ι] [DecidableEq ι] {ρ : MatRep G ι R} {J : Set G} {Z : Set Ω}
  {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]

variable (R κ M) in
theorem exists_linear_ne_zero [Module.Finite R M] [Nontrivial M] : ∃ l : M →ₗ[R] κ, l ≠ 0 := by
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule R M)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
  have hle : I ≤ LinearMap.ker (Algebra.linearMap R κ) := fun r hr => by
    by_contra h
    exact hI.ne_top (I.eq_top_of_isUnit_mem hr (isUnit_of_map_unit (algebraMap R κ) r (Ne.isUnit h)))
  refine ⟨I.liftQ _ hle ∘ₗ e.toLinearMap ∘ₗ N.mkQ, fun h => ?_⟩
  obtain ⟨x, hx⟩ := N.mkQ_surjective (e.symm (Submodule.Quotient.mk 1))
  have := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, LinearEquiv.coe_coe, e.apply_symm_apply,
    Submodule.liftQ_apply] at this
  simp at this

theorem mulVec_sub_one_module (D : Matrix ι ι R) (x : ι → M) : mvec (D - 1) x = mvec D x - x := by
  conv_rhs => rhs; rw [← matVec_one (R := R) x]
  ext i; simp only [mvec, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply]

end ArtinSoluble.R.Nine
