import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianGeometricFibrePullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.SmoothIrreducibleFibresOpen
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianGroupLawLocusOpen
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_smooth_irreducibleSpace_geometricFibre_iff_of_ker_eq_ker

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

namespace L2Sol

p2m_open "CategoryTheory.MorphismProperty"

variable {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))

theorem specMap_base_eq {k : Type} [Field k] (x : R →+* k) (p : ↥(Spec (CommRingCat.of k))) :
    (Spec.map (CommRingCat.ofHom x)).base p = (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  show (PrimeSpectrum.comap (CommRingCat.ofHom x).hom p).asIdeal = RingHom.ker x
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal, ← RingHom.ker_eq_comap_bot]
  rfl

theorem exists_isPullback_fiber (s : ↥(Spec (CommRingCat.of R))) {k : Type} [Field k] (x : R →+* k)
    (hx : RingHom.ker x = s.asIdeal) :
    ∃ (φ : ↑((Spec (CommRingCat.of R)).residueField s) →+* k)
      (t : pullback f (Spec.map (CommRingCat.ofHom x)) ⟶ f.fiber s),
      IsPullback t (pullback.snd f (Spec.map (CommRingCat.ofHom x))) (f.fiberToSpecResidueField s)
        (Spec.map (CommRingCat.ofHom φ)) := by
  have hs : (Spec.map (CommRingCat.ofHom x)).base (IsLocalRing.closedPoint k) = s := by
    rw [specMap_base_eq]; exact PrimeSpectrum.ext hx
  subst hs
  let g := Spec.map (CommRingCat.ofHom x)
  let φ := (Spec (CommRingCat.of R)).descResidueField (Scheme.stalkClosedPointTo g)
  let y : Spec (CommRingCat.of k) ⟶ Spec ((Spec (CommRingCat.of R)).residueField (g.base (IsLocalRing.closedPoint k))) :=
    Spec.map φ
  have hy : y ≫ (Spec (CommRingCat.of R)).fromSpecResidueField _ = g :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k _ g
  have houter : IsPullback (pullback.fst f g) (pullback.snd f g) f (y ≫ (Spec (CommRingCat.of R)).fromSpecResidueField _) := by
    rw [hy]; exact IsPullback.of_hasPullback f g
  let t : pullback f g ⟶ f.fiber (g.base (IsLocalRing.closedPoint k)) :=
    pullback.lift (pullback.fst f g) (pullback.snd f g ≫ y) (by rw [houter.w, Category.assoc])
  have ht : t ≫ pullback.fst f _ = pullback.fst f g := pullback.lift_fst _ _ _
  have hsq : IsPullback t (pullback.snd f g) (f.fiberToSpecResidueField _) y :=
    IsPullback.of_right (by rw [ht]; exact houter) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f ((Spec (CommRingCat.of R)).fromSpecResidueField _))
  exact ⟨φ.hom, t, hsq⟩

theorem fpqc_specMap {K k : Type} [Field K] [Field k] (φ : K →+* k) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (Spec.map (CommRingCat.ofHom φ)) := by
  refine ⟨⟨⟨fun p => ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩, ?_⟩, inferInstance⟩
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  show φ.Flat
  let : Algebra K k := φ.toAlgebra
  have : Module.Free K k := Module.Free.of_divisionRing K k
  exact (inferInstance : Module.Flat K k)

theorem smooth_descendsAlong :
    MorphismProperty.DescendsAlong (@Smooth : MorphismProperty Scheme.{0}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  HasRingHomProperty.descendsAlong_flat (P := @Smooth) RingHom.Smooth.codescendsAlong_faithfullyFlat

theorem topologicalKrullDim_preimage_eq {X Y : Scheme.{0}} (p : X ⟶ Y) [Subsingleton ↥Y] (q : ↥Y) :
    topologicalKrullDim ↥(p.base ⁻¹' {q}) = topologicalKrullDim ↥X := by
  have : p.base ⁻¹' {q} = Set.univ := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact Subsingleton.elim _ _
  rw [this]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ ↥X).isHomeomorph

theorem isConnected_preimage {X Y : Scheme.{0}} (p : X ⟶ Y) [Subsingleton ↥Y]
    [IrreducibleSpace ↥X] (q : ↥Y) : _root_.IsConnected (p.base ⁻¹' {q}) := by
  have : p.base ⁻¹' {q} = Set.univ := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact Subsingleton.elim _ _
  rw [this]; exact isConnected_univ

theorem abelian_geometricFibre_imp [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ)
    (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (x₁ : R →+* k₁)
    (k₂ : Type) [Field k₂] [IsAlgClosed k₂] (x₂ : R →+* k₂)
    (hker : RingHom.ker x₁ = RingHom.ker x₂) :
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₁))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))) = g ∧
        Nonempty (RelativeGroupLaw k₁ (pullback.snd f (Spec.map (CommRingCat.ofHom x₁))))) →
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) = g ∧
        Nonempty (RelativeGroupLaw k₂ (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))))) := by
  rintro ⟨hsm₁, hirr₁, hdim₁, hlaw₁⟩
  let s : ↥(Spec (CommRingCat.of R)) := ⟨RingHom.ker x₁, RingHom.ker_isPrime x₁⟩
  have hx₁ : RingHom.ker x₁ = s.asIdeal := rfl
  have hx₂ : RingHom.ker x₂ = s.asIdeal := hker.symm
  obtain ⟨φ₁, t₁, sq₁⟩ := exists_isPullback_fiber f s x₁ hx₁
  obtain ⟨φ₂, t₂, sq₂⟩ := exists_isPullback_fiber f s x₂ hx₂

  have := smooth_descendsAlong
  have hsmF : Smooth (f.fiberToSpecResidueField s) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      sq₁.flip (fpqc_specMap φ₁) hsm₁
  have hsm₂ : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))) :=
    MorphismProperty.of_isPullback (P := @Smooth) sq₂ hsmF

  have : IrreducibleSpace ↥(pullback (f.fiberToSpecResidueField s) (Spec.map (CommRingCat.ofHom φ₁))) :=
    (Scheme.homeoOfIso sq₁.isoPullback).irreducibleSpace_iff.mp hirr₁
  have hgi : GeometricallyIrreducible (f.fiberToSpecResidueField s) :=
    @AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_pullback_of_isAlgClosed
      ↑((Spec (CommRingCat.of R)).residueField s) _ _ (f.fiberToSpecResidueField s) k₁ _ φ₁.toAlgebra _ ‹_›
  have hirr₂ : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) :=
    (AlgebraicGeometry.forall_irreducibleSpace_pullback_iff_geometricallyIrreducible_fiberToSpecResidueField f s).mpr
      hgi k₂ x₂ hx₂

  have hirrF : IrreducibleSpace ↥(f.fiber s) := by
    have hsurj : Surjective t₁ :=
      MorphismProperty.of_isPullback (P := @Surjective) sq₁.flip (fpqc_specMap φ₁).1.1
    have h := (IrreducibleSpace.isIrreducible_univ (X := ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))))).image
      t₁.base t₁.base.hom.continuous.continuousOn
    rw [Set.image_univ, hsurj.1.range_eq] at h
    exact (irreducibleSpace_def _).mpr h

  have hd₁ := AlgebraicGeometry.topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected
    (f.fiberToSpecResidueField s) hsmF (Spec.map (CommRingCat.ofHom φ₁)) _ t₁ sq₁ (IsLocalRing.closedPoint k₁)
    (isConnected_preimage _ _)
  have hd₂ := AlgebraicGeometry.topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected
    (f.fiberToSpecResidueField s) hsmF (Spec.map (CommRingCat.ofHom φ₂)) _ t₂ sq₂ (IsLocalRing.closedPoint k₂)
    (isConnected_preimage _ _)
  rw [topologicalKrullDim_preimage_eq, topologicalKrullDim_preimage_eq] at hd₁ hd₂
  have hdim₂ : topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) = g := by
    rw [hd₂, ← hd₁, hdim₁]

  have hlaw₂ := GoodReductionJacobian.nonempty_relativeGroupLaw_geometricFibre_of_nonempty_of_ker_eq
    f hproj s k₁ x₁ hx₁ k₂ x₂ hx₂ hlaw₁
  exact ⟨hsm₂, hirr₂, hdim₂, hlaw₂⟩

end L2Sol

theorem solution
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) (g : ℕ)
    (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (x₁ : R →+* k₁)
    (k₂ : Type) [Field k₂] [IsAlgClosed k₂] (x₂ : R →+* k₂)
    (hker : RingHom.ker x₁ = RingHom.ker x₂) :
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₁))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))) = g ∧
        Nonempty (RelativeGroupLaw k₁ (pullback.snd f (Spec.map (CommRingCat.ofHom x₁))))) ↔
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) = g ∧
        Nonempty (RelativeGroupLaw k₂ (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))))) := by
  exact ⟨L2Sol.abelian_geometricFibre_imp f hproj g k₁ x₁ k₂ x₂ hker, L2Sol.abelian_geometricFibre_imp f hproj g k₂ x₂ k₁ x₁ hker.symm⟩
end S_GoodReductionJacobian_RelativeGroupLaw_smooth_irreducibleSpace_geometricFibre_iff_of_ker_eq_ker
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra open GoodReductionJacobian hiding nonempty_relativeGroupLaw_geometricFibre_of_nonempty_of_ker_eq
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_ker_eq_ker
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) (g : ℕ)
    (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (x₁ : R →+* k₁)
    (k₂ : Type) [Field k₂] [IsAlgClosed k₂] (x₂ : R →+* k₂)
    (hker : RingHom.ker x₁ = RingHom.ker x₂) :
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₁))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₁))) = g ∧
        Nonempty (RelativeGroupLaw k₁ (pullback.snd f (Spec.map (CommRingCat.ofHom x₁))))) ↔
    (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x₂))) = g ∧
        Nonempty (RelativeGroupLaw k₂ (pullback.snd f (Spec.map (CommRingCat.ofHom x₂))))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_smooth_irreducibleSpace_geometricFibre_iff_of_ker_eq_ker.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_not_mem_and_abelian_geometricFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

namespace L3Sol

universe u

theorem transport3 {k : Type u} [CommRing k] {F F' : Scheme.{u}}
    (p : F ⟶ Spec (CommRingCat.of k)) (p' : F' ⟶ Spec (CommRingCat.of k)) (e : F' ≅ F) (he : e.hom ≫ p = p') (g : ℕ) :
    (Smooth p' ∧ IrreducibleSpace ↥F' ∧ topologicalKrullDim ↥F' = g) →
    (Smooth p ∧ IrreducibleSpace ↥F ∧ topologicalKrullDim ↥F = g) := by
  rintro ⟨hs, hirr, hdim⟩
  have he' : e.inv ≫ p' = p := by rw [← he, Iso.inv_hom_id_assoc]
  have hhomeo : IsHomeomorph e.hom.base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  refine ⟨?_, ?_, ?_⟩
  · rw [← he']; infer_instance
  · have hsurj : Function.Surjective e.hom.base := hhomeo.surjective
    have hirr' : IsIrreducible (Set.univ : Set ↥F) := by
      have := (IrreducibleSpace.isIrreducible_univ (X := ↥F')).image e.hom.base e.hom.base.hom.continuous.continuousOn
      rwa [Set.image_univ, hsurj.range_eq] at this
    exact (irreducibleSpace_def _).mpr hirr'
  · rw [← hdim]; exact (IsHomeomorph.topologicalKrullDim_eq _ hhomeo).symm

theorem exists_fibreIso {R R' : Type u} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (CommRingCat.of R)) (f' : Z' ⟶ Spec (CommRingCat.of R'))
    (gZ : Z' ⟶ Z) (hpb : IsPullback gZ f' f (Spec.map (CommRingCat.ofHom ψ)))
    (k : Type u) [CommRing k] (x' : R' →+* k) :
    ∃ e : pullback f' (Spec.map (CommRingCat.ofHom x')) ≅ pullback f (Spec.map (CommRingCat.ofHom (x'.comp ψ))),
      e.hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (x'.comp ψ))) = pullback.snd f' (Spec.map (CommRingCat.ofHom x')) := by
  have hsq : IsPullback (pullback.fst f' (Spec.map (CommRingCat.ofHom x')) ≫ gZ)
      (pullback.snd f' (Spec.map (CommRingCat.ofHom x'))) f (Spec.map (CommRingCat.ofHom (x'.comp ψ))) := by
    have : Spec.map (CommRingCat.ofHom (x'.comp ψ)) = Spec.map (CommRingCat.ofHom x') ≫ Spec.map (CommRingCat.ofHom ψ) := by
      rw [← Spec.map_comp]; rfl
    rw [this]
    exact (IsPullback.of_hasPullback f' (Spec.map (CommRingCat.ofHom x'))).paste_horiz hpb
  exact ⟨hsq.isoPullback, hsq.isoPullback_hom_snd⟩

end L3Sol

theorem solution
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) (r : R)
    (hr : ∀ s : ↥(Spec (CommRingCat.of R)), r ∉ s.asIdeal → ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g) :
    IsOpen {s : ↥(Spec (CommRingCat.of R)) | r ∉ s.asIdeal ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} := by
  classical
  obtain ⟨N, ι, hι, hιf⟩ := hproj

  set Zr := pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) with hZr
  set fr : Zr ⟶ Spec (CommRingCat.of (Localization.Away r)) := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) with hfr
  set gZ : Zr ⟶ Z := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) with hgZ
  have hpb : IsPullback gZ fr f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) := IsPullback.of_hasPullback _ _
  have : IsProper fr := inferInstance
  have : Flat fr := inferInstance
  have : LocallyOfFinitePresentation fr := inferInstance

  have hcomap : ∀ t : ↥(Spec (CommRingCat.of (Localization.Away r))), r ∉ ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base t).asIdeal := by
    intro t
    have : (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base t ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := ⟨t, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r] at this
    exact (PrimeSpectrum.mem_basicOpen r _).mp this

  have h3 : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : (Localization.Away r) →+* k),
      Smooth (pullback.snd fr (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback fr (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback fr (Spec.map (CommRingCat.ofHom x))) = g := by
    intro k _ _ x
    obtain ⟨e, he⟩ := L3Sol.exists_fibreIso (algebraMap R (Localization.Away r)) f fr gZ hpb k x
    have hx : RingHom.ker (x.comp (algebraMap R (Localization.Away r))) = ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base ⟨RingHom.ker x, RingHom.ker_isPrime x⟩).asIdeal := by
      rw [← RingHom.comap_ker]; rfl
    exact L3Sol.transport3 _ _ e.symm (by rw [← he, Iso.symm_hom, Iso.inv_hom_id_assoc]) g
      (hr _ (hcomap _) k (x.comp (algebraMap R (Localization.Away r))) hx)

  have hsm : Smooth fr := by
    obtain ⟨-, hV⟩ := AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat fr g
    have htop : Smooth (fr ∣_ ⊤) := hV ⊤ (fun t _ k _ _ x _ => h3 k x)
    exact AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth)
      (f := fr) (fun _ : Unit => ⊤) (by simp) (fun _ => htop)

  have hprojr : ∃ (N : ℕ) (ι : Zr ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (Localization.Away r))),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π (Localization.Away r) N = fr := by
    have hP := AlgebraicGeometry.ProjSpace.isPullback_map R (Localization.Away r) N
    have := hι
    let ιr := hP.lift (gZ ≫ ι) fr (by rw [Category.assoc, hιf]; exact hpb.w)
    have h1 : ιr ≫ ProjSpace.map R (Localization.Away r) N = gZ ≫ ι := hP.lift_fst _ _ _
    have h2 : ιr ≫ ProjSpace.π (Localization.Away r) N = fr := hP.lift_snd _ _ _
    refine ⟨N, ιr, ?_, h2⟩
    have big : IsPullback gZ (ιr ≫ ProjSpace.π (Localization.Away r) N) (ι ≫ ProjSpace.π R N) (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) := by
      rw [h2, hιf]; exact hpb
    have sq : IsPullback gZ ιr ι (ProjSpace.map R (Localization.Away r) N) := IsPullback.of_bot big h1.symm hP
    exact MorphismProperty.of_isPullback sq hι

  have hconn : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : (Localization.Away r) →+* k),
      ConnectedSpace ↥(pullback fr (Spec.map (CommRingCat.ofHom x))) := by
    intro k _ _ x
    have := (h3 k x).2.1
    infer_instance
  let εr : SchemeHomOver (𝟙 (Spec (CommRingCat.of (Localization.Away r)))) fr :=
    ⟨pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ ε.1) (𝟙 _) (by rw [Category.assoc, ε.2, Category.comp_id, Category.id_comp]),
      by rw [pullback.lift_snd]⟩

  have hG := GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_nonempty_relativeGroupLaw_geometricFibre fr hsm
    inferInstance hprojr hconn εr

  have himage : {s : ↥(Spec (CommRingCat.of R)) | r ∉ s.asIdeal ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} =
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).base '' {t : ↥(Spec (CommRingCat.of (Localization.Away r))) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : (Localization.Away r) →+* k),
        RingHom.ker x = t.asIdeal → Nonempty (RelativeGroupLaw k (pullback.snd fr (Spec.map (CommRingCat.ofHom x))))} := by
    ext s
    constructor
    · rintro ⟨hrs, hPs⟩
      have hs : s ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]; exact (PrimeSpectrum.mem_basicOpen r s).mpr hrs
      obtain ⟨t, ht⟩ := hs
      refine ⟨t, fun k _ _ x hx => ?_, ht⟩
      have hx' : RingHom.ker (x.comp (algebraMap R (Localization.Away r))) = s.asIdeal := by
        rw [← RingHom.comap_ker, hx, ← ht]; rfl
      exact ((GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_isPullback
        (algebraMap R (Localization.Away r)) f fr gZ hpb g k x).mpr (hPs k (x.comp (algebraMap R (Localization.Away r))) hx')).2.2.2
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hcomap t, fun k _ _ x hx => ?_⟩
      have hunit : IsUnit (x r) := by
        rw [isUnit_iff_ne_zero, Ne, ← RingHom.mem_ker, hx]
        exact hcomap t
      let xr : (Localization.Away r) →+* k := IsLocalization.Away.lift r hunit
      have hxr : xr.comp (algebraMap R (Localization.Away r)) = x := IsLocalization.Away.lift_comp r hunit
      have hker : RingHom.ker xr = t.asIdeal := by
        have hc : (RingHom.ker xr).under R = t.asIdeal.under R := by
          change (RingHom.ker xr).comap (algebraMap R (Localization.Away r)) = t.asIdeal.comap (algebraMap R (Localization.Away r))
          rw [RingHom.comap_ker, hxr, hx]; rfl
        rw [← IsLocalization.map_under (Submonoid.powers r) (S := (Localization.Away r)) (RingHom.ker xr), hc,
          IsLocalization.map_under (Submonoid.powers r) (S := (Localization.Away r))]
      have h4 : Smooth (pullback.snd fr (Spec.map (CommRingCat.ofHom xr))) ∧
          IrreducibleSpace ↥(pullback fr (Spec.map (CommRingCat.ofHom xr))) ∧
          topologicalKrullDim ↥(pullback fr (Spec.map (CommRingCat.ofHom xr))) = g ∧
          Nonempty (RelativeGroupLaw k (pullback.snd fr (Spec.map (CommRingCat.ofHom xr)))) :=
        ⟨(h3 k xr).1, (h3 k xr).2.1, (h3 k xr).2.2, ht k xr hker⟩
      have := (GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_isPullback
        (algebraMap R (Localization.Away r)) f fr gZ hpb g k xr).mp h4
      rwa [hxr] at this
  rw [himage]
  exact (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).isOpenEmbedding.isOpenMap _ hG
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_not_mem_and_abelian_geometricFibre
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_not_mem_and_abelian_geometricFibre
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) (r : R)
    (hr : ∀ s : ↥(Spec (CommRingCat.of R)), r ∉ s.asIdeal → ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g) :
    IsOpen {s : ↥(Spec (CommRingCat.of R)) | r ∉ s.asIdeal ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_not_mem_and_abelian_geometricFibre.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

namespace AbLocSol

theorem ker_comp_eq_comap {R R' k : Type} [CommRing R] [CommRing R'] [CommRing k] (ψ : R →+* R') (x : R' →+* k) :
    RingHom.ker (x.comp ψ) = (RingHom.ker x).comap ψ := (RingHom.comap_ker x ψ).symm

theorem specMap_base_asIdeal {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R') (s' : ↥(Spec (CommRingCat.of R'))) :
    ((Spec.map (CommRingCat.ofHom ψ)).base s').asIdeal = s'.asIdeal.comap ψ := rfl

theorem exists_geometricPoint {R : Type} [CommRing R] (s : ↥(Spec (CommRingCat.of R))) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : R →+* k), RingHom.ker x = s.asIdeal := by
  refine ⟨AlgebraicClosure s.asIdeal.ResidueField, inferInstance, inferInstance,
    (algebraMap s.asIdeal.ResidueField (AlgebraicClosure s.asIdeal.ResidueField)).comp (algebraMap R s.asIdeal.ResidueField), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (algebraMap s.asIdeal.ResidueField _).injective, Ideal.ker_algebraMap_residueField]

end AbLocSol

theorem solution
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    IsOpen {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} ∧
    ∀ (R' : Type) [CommRing R'] (ψ : R →+* R') (Z' : Scheme.{0}) (f' : Z' ⟶ Spec (CommRingCat.of R'))
      (gZ : Z' ⟶ Z) (_hpb : IsPullback gZ f' f (Spec.map (CommRingCat.ofHom ψ))),
      {s : ↥(Spec (CommRingCat.of R')) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R' →+* k),
          RingHom.ker x = s.asIdeal →
          Smooth (pullback.snd f' (Spec.map (CommRingCat.ofHom x))) ∧
          IrreducibleSpace ↥(pullback f' (Spec.map (CommRingCat.ofHom x))) ∧
          topologicalKrullDim ↥(pullback f' (Spec.map (CommRingCat.ofHom x))) = g ∧
          Nonempty (RelativeGroupLaw k (pullback.snd f' (Spec.map (CommRingCat.ofHom x))))} =
        (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
            RingHom.ker x = s.asIdeal →
            Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
            IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
            topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
            Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} := by
  classical

  have partII : ∀ (R' : Type) [CommRing R'] (ψ : R →+* R') (Z' : Scheme.{0}) (f' : Z' ⟶ Spec (CommRingCat.of R'))
      (gZ : Z' ⟶ Z) (_hpb : IsPullback gZ f' f (Spec.map (CommRingCat.ofHom ψ))) (s' : ↥(Spec (CommRingCat.of R'))),
      (∀ (k : Type) [Field k] [IsAlgClosed k] (x : R' →+* k), RingHom.ker x = s'.asIdeal → (Smooth (pullback.snd f' (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f' (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f' (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f' (Spec.map (CommRingCat.ofHom x)))))) ↔
      (∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = ((Spec.map (CommRingCat.ofHom ψ)).base s').asIdeal → (Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x)))))) := by
    intro R' _ ψ Z' f' gZ hpb s'
    constructor
    · intro hs' k _ _ x hx
      obtain ⟨k', _, _, x', hx'⟩ := AbLocSol.exists_geometricPoint s'
      have h1 := (GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_isPullback
        ψ f f' gZ hpb g k' x').mp (hs' k' x' hx')
      have hker : RingHom.ker (x'.comp ψ) = RingHom.ker x := by
        rw [AbLocSol.ker_comp_eq_comap, hx', hx, AbLocSol.specMap_base_asIdeal]
      exact (GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_ker_eq_ker
        f hproj ε g k' (x'.comp ψ) k x hker).mp h1
    · intro hs k _ _ x' hx'
      refine (GoodReductionJacobian.RelativeGroupLaw.smooth_irreducibleSpace_geometricFibre_iff_of_isPullback
        ψ f f' gZ hpb g k x').mpr (hs k (x'.comp ψ) ?_)
      rw [AbLocSol.ker_comp_eq_comap, hx', AbLocSol.specMap_base_asIdeal]
  refine ⟨?_, fun R' _ ψ Z' f' gZ hpb => Set.ext fun s' => partII R' ψ Z' f' gZ hpb s'⟩

  obtain ⟨hA, -⟩ := AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat f g
  rw [isOpen_iff_forall_mem_open]
  intro s hs
  have hsA : s ∈ {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} :=
    fun k _ _ x hx => let h := hs k x hx; ⟨h.1, h.2.1, h.2.2.1⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hsr, hrA⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hsA hA
  obtain ⟨r, rfl⟩ := hU
  refine ⟨{t : ↥(Spec (CommRingCat.of R)) | r ∉ t.asIdeal ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = t.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))}, ?_, ?_, ?_⟩
  · exact fun t ht => ht.2
  · refine GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_not_mem_and_abelian_geometricFibre f hproj g ε r ?_
    intro t ht
    exact hrA ((PrimeSpectrum.mem_basicOpen r t).mpr ht)
  · exact ⟨(PrimeSpectrum.mem_basicOpen r s).mp hsr, hs⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    IsOpen {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} ∧
    ∀ (R' : Type) [CommRing R'] (ψ : R →+* R') (Z' : Scheme.{0}) (f' : Z' ⟶ Spec (CommRingCat.of R'))
      (gZ : Z' ⟶ Z) (_hpb : IsPullback gZ f' f (Spec.map (CommRingCat.ofHom ψ))),
      {s : ↥(Spec (CommRingCat.of R')) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R' →+* k),
          RingHom.ker x = s.asIdeal →
          Smooth (pullback.snd f' (Spec.map (CommRingCat.ofHom x))) ∧
          IrreducibleSpace ↥(pullback f' (Spec.map (CommRingCat.ofHom x))) ∧
          topologicalKrullDim ↥(pullback f' (Spec.map (CommRingCat.ofHom x))) = g ∧
          Nonempty (RelativeGroupLaw k (pullback.snd f' (Spec.map (CommRingCat.ofHom x))))} =
        (Spec.map (CommRingCat.ofHom ψ)).base ⁻¹' {s : ↥(Spec (CommRingCat.of R)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
            RingHom.ker x = s.asIdeal →
            Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
            IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
            topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
            Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))} := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback.solution
end
