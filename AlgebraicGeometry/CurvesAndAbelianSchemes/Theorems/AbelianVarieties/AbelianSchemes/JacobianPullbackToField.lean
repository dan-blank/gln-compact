import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_field


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (k : Type) [Field k] (φ : R →+* k)
    {A' : Scheme.{0}} (f' : A' ⟶ Spec (CommRingCat.of k)) (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) (L' : RelativeGroupLaw k f') :
    AbelianSchemePropertyBundle k f' := by
  have hB := GoodReductionJacobian.AbelianSchemePropertyBundle.baseChange_of_field hA
    (Spec.map (CommRingCat.ofHom φ))
  have hf' : f' = hg.isoPullback.hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom φ)) :=
    hg.isoPullback_hom_snd.symm
  have := hB.smooth
  have := hB.proper
  refine ⟨?_, ?_, fun s => ?_, ⟨L'⟩⟩
  · rw [hf']; infer_instance
  · rw [hf']; infer_instance
  ·
    have hset : f'.base ⁻¹' {s} = (Scheme.homeoOfIso hg.isoPullback) ⁻¹'
        ((pullback.snd f (Spec.map (CommRingCat.ofHom φ))).base ⁻¹' {s}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have hx : f' x = (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (hg.isoPullback.hom x) := by
        rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_snd]
      rw [hx]
      rfl
    rw [hset, Homeomorph.isConnected_preimage]
    exact hB.connectedFibres s
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_field
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_field
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (k : Type) [Field k] (φ : R →+* k)
    {A' : Scheme.{0}} (f' : A' ⟶ Spec (CommRingCat.of k)) (g : A' ⟶ A)
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ))) (L' : RelativeGroupLaw k f') :
    AbelianSchemePropertyBundle k f' := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback_of_field.solution
end
