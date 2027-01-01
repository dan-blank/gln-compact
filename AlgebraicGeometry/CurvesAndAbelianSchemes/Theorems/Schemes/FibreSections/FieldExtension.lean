import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.TwoTermComplex
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace K63

open TensorProduct in

theorem finrank_H0_eq {k : Type u} [Field k] (G : CoherentBaseChange.TwoTermComplex.{u, u} k)
    (A : Type u) [Field A] [Algebra k A] :
    Module.finrank A (G.H0 A) = Module.finrank k (LinearMap.ker G.d) := by
  have hinj : Function.Injective ((LinearMap.ker G.d).subtype.baseChange A) := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := A) (LinearMap.ker G.d).subtype
      (LinearMap.ker G.d).injective_subtype
    intro x y hxy
    exact this hxy
  have hexact : Function.Exact ((LinearMap.ker G.d).subtype.baseChange A) (G.d.baseChange A) := by
    have := Module.Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map G.d)
    intro y
    exact this y
  have hbij : Function.Bijective (G.kerBaseChangeHom A) := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply hinj
      have h := congrArg Subtype.val hxy
      simpa only [CoherentBaseChange.TwoTermComplex.kerBaseChangeHom_apply_coe] using h
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := (hexact y).mp hy
      exact ⟨x, Subtype.ext (by
        simpa only [CoherentBaseChange.TwoTermComplex.kerBaseChangeHom_apply_coe] using hx)⟩
  rw [← (LinearEquiv.ofBijective (G.kerBaseChangeHom A) hbij).finrank_eq, Module.finrank_baseChange]

theorem geomFibreH0Finrank_field {k : Type u} [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (N : X.Modules) (hN : Scheme.Modules.IsInvertible N) (K : Type u) [Field K] (j : k →+* K) :
    Scheme.Modules.geomFibreH0Finrank g N K j =
      Scheme.Modules.geomFibreH0Finrank g N k (RingHom.id k) := by
  let : Algebra k K := j.toAlgebra
  obtain ⟨G, ε₀, ε, -⟩ :=
    Scheme.Modules.exists_twoTermComplex_sectionsEquiv_forall_baseChange g N hN.exists_trivialization
  let instK := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
    (pullback.snd g (Scheme.TwoAffineOpenCover.specMap k K))
    ((Scheme.Modules.pullback (pullback.fst g (Scheme.TwoAffineOpenCover.specMap k K))).obj N) ⊤
  let instk := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
    (pullback.snd g (Scheme.TwoAffineOpenCover.specMap k k))
    ((Scheme.Modules.pullback (pullback.fst g (Scheme.TwoAffineOpenCover.specMap k k))).obj N) ⊤
  have eK : Γ((Scheme.Modules.pullback (pullback.fst g (Scheme.TwoAffineOpenCover.specMap k K))).obj N, ⊤)
      ≃ₗ[K] G.H0 K := ε K
  have ek : Γ((Scheme.Modules.pullback (pullback.fst g (Scheme.TwoAffineOpenCover.specMap k k))).obj N, ⊤)
      ≃ₗ[k] G.H0 k := ε k
  have hK : Scheme.Modules.geomFibreH0Finrank g N K j = Module.finrank K (G.H0 K) := by
    unfold Scheme.Modules.geomFibreH0Finrank
    exact eK.finrank_eq
  have hk : Scheme.Modules.geomFibreH0Finrank g N k (RingHom.id k) = Module.finrank k (G.H0 k) := by
    unfold Scheme.Modules.geomFibreH0Finrank
    exact ek.finrank_eq
  rw [hK, hk, finrank_H0_eq G K, finrank_H0_eq G k]

end K63

open K63 in

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) [IsProper f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (k K : Type u) [Field k] [Field K] (sk : S →+* k) (j : k →+* K) :
    Scheme.Modules.geomFibreH0Finrank f M K (j.comp sk) = Scheme.Modules.geomFibreH0Finrank f M k sk := by
  have hc : IsPullback (pullback.fst f (Spec.map (CommRingCat.ofHom sk)))
      (pullback.snd f (Spec.map (CommRingCat.ofHom sk))) f (Spec.map (CommRingCat.ofHom sk)) :=
    IsPullback.of_hasPullback _ _
  have h1 := Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback sk f
    (pullback.snd f (Spec.map (CommRingCat.ofHom sk))) (pullback.fst f (Spec.map (CommRingCat.ofHom sk))) hc
    M _ (Iso.refl _) K j
  have h2 := Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback sk f
    (pullback.snd f (Spec.map (CommRingCat.ofHom sk))) (pullback.fst f (Spec.map (CommRingCat.ofHom sk))) hc
    M _ (Iso.refl _) k (RingHom.id k)
  rw [RingHom.id_comp] at h2
  rw [← h1, ← h2]
  exact K63.geomFibreH0Finrank_field _ _ (hM.pullback _) K j
end S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_comp_eq
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) [IsProper f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (k K : Type u) [Field k] [Field K] (sk : S →+* k) (j : k →+* K) :
    Scheme.Modules.geomFibreH0Finrank f M K (j.comp sk) = Scheme.Modules.geomFibreH0Finrank f M k sk := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq.solution
end
