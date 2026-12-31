import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_surf {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)} (ψ : (⊤ : Subgroup F) ≃* (⊤ : Subgroup F')) (c1 : Continuous ψ)
    (c2 : Continuous ψ.symm) (hS : SurfSys p ⊤ g a b) : SurfSys p ⊤ g (fun i => ψ (a i)) fun i => ψ (b i) := by
  refine ⟨hS.1, ?_, fun P _ _ hP α β h => ?_⟩
  · have h1 := congrArg ψ hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h1
    simpa [Function.comp_def] using h1
  · obtain ⟨t, ⟨t1, t2, t3⟩, hu⟩ := hS.2.2 P hP α β h
    refine ⟨t.comp ψ.symm.toMonoidHom, ⟨t1.comp_continuous c2, fun i => by simp [t2], fun i => by simp [t3]⟩,
      fun t' ⟨s1, s2, s3⟩ => ?_⟩
    rw [← hu (t'.comp ψ.toMonoidHom) ⟨s1.comp_continuous c1, s2, s3⟩]
    ext y
    simp

theorem tr_g {X X' : Base p} (φ : X.F ≃* X'.F) (c1 : Continuous φ) (c2 : Continuous φ.symm) : X'.g = X.g := by
  have h := tr_surf (Subgroup.topEquiv.trans (φ.trans Subgroup.topEquiv.symm))
    ((c1.comp continuous_subtype_val).subtype_mk _) ((c2.comp continuous_subtype_val).subtype_mk _) X.hyp.2.1
  have h1 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ h
  have h2 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ X'.hyp.2.1
  omega

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
