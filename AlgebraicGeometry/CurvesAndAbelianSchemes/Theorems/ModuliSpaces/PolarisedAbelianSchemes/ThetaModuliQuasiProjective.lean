import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.QuasiProjectiveRepresentability
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.PolarisedAbelianSchemes.ThetaModuliOfFramed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.PolarisedAbelianSchemes.FineModuliPrimitiveRootDescent
namespace FermatProofs.S_AlgebraicGeometry_exists_isAffineOpen_forall_mem_of_isImmersion_proj

universe u v

open CategoryTheory

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom IsAffine.of_isIso Scheme.Hom.image_preimage_eq_opensRange_inf IsAffine Scheme Proj.mem_basicOpen Proj IsImmersion Proj.isAffineOpen_basicOpen Proj.basicOpen IsAffineOpen Scheme.Opens Scheme.Opens.opensRange_ι"
p2m_open "AlgebraicGeometry"

section ProjOpen

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

namespace Proj p2m_export "AlgebraicGeometry.Proj" "mem_basicOpen isAffineOpen_basicOpen basicOpen" end Proj
p2m_open_scoped "AlgebraicGeometry.Proj" in

theorem Proj.exists_basicOpen_le_forall_mem_of_finset (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (hS : ∀ x ∈ S, x ∈ U) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ Proj.basicOpen 𝒜 f ≤ U ∧ ∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 f := by
  classical
  set Z : Set (Proj 𝒜) := (U : Set (Proj 𝒜))ᶜ with hZdef
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  set J : HomogeneousIdeal 𝒜 := ProjectiveSpectrum.vanishingIdeal Z with hJdef
  have hZJ : ProjectiveSpectrum.zeroLocus 𝒜 (J : Set A) = Z := by
    rw [hJdef, ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hZ.closure_eq
  have havoid : ∀ p ∈ S.image (fun x : Proj 𝒜 => x.asHomogeneousIdeal),
      ¬ (J ⊓ HomogeneousIdeal.irrelevant 𝒜 ≤ p) := by
    intro p hp hle
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
    change (J ⊓ HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ x.asHomogeneousIdeal.toIdeal at hle
    rw [HomogeneousIdeal.toIdeal_inf, x.isPrime.inf_le] at hle
    rcases hle with hle | hle
    ·
      have hxZ : x ∈ Z := by
        rw [← hZJ]
        exact (ProjectiveSpectrum.mem_zeroLocus 𝒜 x _).mpr hle
      exact hxZ (hS x hxS)
    · exact x.not_irrelevant_le hle
  obtain ⟨n, f, hn, hfn, hfI, hf⟩ :=
    (J ⊓ HomogeneousIdeal.irrelevant 𝒜).exists_homogeneous_pos_mem_forall_notMem inf_le_right
      (S.image fun x : Proj 𝒜 => x.asHomogeneousIdeal)
      (fun p hp => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
        exact x.isPrime)
      havoid
  refine ⟨n, f, hn, hfn, ?_, ?_⟩
  · intro y hy
    by_contra hyU
    have hyZ : y ∈ Z := hyU
    rw [← hZJ] at hyZ
    have hfJ : f ∈ J := (inf_le_left : J ⊓ HomogeneousIdeal.irrelevant 𝒜 ≤ J) hfI
    exact (Proj.mem_basicOpen 𝒜 f y).mp hy ((ProjectiveSpectrum.mem_zeroLocus 𝒜 y _).mp hyZ hfJ)
  · intro x hx
    rw [Proj.mem_basicOpen]
    exact hf _ (Finset.mem_image_of_mem _ hx)

p2m_open_scoped "AlgebraicGeometry.Proj" in

theorem Proj.exists_isAffineOpen_le_forall_mem_of_finset (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (hS : ∀ x ∈ S, x ∈ U) :
    ∃ V : (Proj 𝒜).Opens, IsAffineOpen V ∧ V ≤ U ∧ ∀ x ∈ S, x ∈ V := by
  obtain ⟨n, f, hn, hfn, hle, hmem⟩ := Proj.exists_basicOpen_le_forall_mem_of_finset 𝒜 U S hS
  exact ⟨_, Proj.isAffineOpen_basicOpen 𝒜 f hfn hn, hle, hmem⟩

end ProjOpen

namespace IsAffineOpen p2m_export "AlgebraicGeometry.IsAffineOpen" "preimage basicOpen" end IsAffineOpen
namespace IsAffineOpen
p2m_open_scoped "AlgebraicGeometry.IsAffineOpen" in

private theorem _root_.AlgebraicGeometry.IsAffineOpen.ι_preimage_of_le {Y : Scheme.{u}} {U V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ U) :
    IsAffineOpen (U.ι ⁻¹ᵁ V) := by
  have himg : IsAffineOpen (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
    exact hV
  have : IsAffine (U.ι ''ᵁ U.ι ⁻¹ᵁ V) := himg
  exact IsAffine.of_isIso (U.ι.isoImage (U.ι ⁻¹ᵁ V)).hom

end IsAffineOpen
p2m_export "AlgebraicGeometry" "IsAffineOpen.ι_preimage_of_le"

theorem exists_isAffineOpen_forall_mem_of_isImmersion {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsImmersion ι]
    (hY : ∀ (U : Y.Opens) (T : Finset Y), (∀ y ∈ T, y ∈ U) →
      ∃ V : Y.Opens, IsAffineOpen V ∧ V ≤ U ∧ ∀ y ∈ T, y ∈ V)
    (S : Finset X) : ∃ W : X.Opens, IsAffineOpen W ∧ ∀ x ∈ S, x ∈ W := by
  classical

  set U := ι.coborderRange
  set g := ι.liftCoborder
  have hg : g ≫ U.ι = ι := ι.liftCoborder_ι
  obtain ⟨V, hV, hVU, hmem⟩ := hY U (S.image ι.base) (by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    rw [← hg]
    exact (g.base x).2)
  refine ⟨g ⁻¹ᵁ (U.ι ⁻¹ᵁ V), (hV.ι_preimage_of_le hVU).preimage g, fun x hx => ?_⟩
  change x ∈ (g ≫ U.ι) ⁻¹ᵁ V
  rw [hg]
  exact hmem _ (Finset.mem_image_of_mem _ hx)

end AlgebraicGeometry

theorem solution
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : AlgebraicGeometry.Scheme.{u}} (ι : X ⟶ AlgebraicGeometry.Proj 𝒜) [AlgebraicGeometry.IsImmersion ι]
    (S : Finset X) :
    ∃ W : X.Opens, AlgebraicGeometry.IsAffineOpen W ∧ ∀ x ∈ S, x ∈ W :=
  AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isImmersion ι
    (fun U T hT => AlgebraicGeometry.Proj.exists_isAffineOpen_le_forall_mem_of_finset 𝒜 U T hT) S
end S_AlgebraicGeometry_exists_isAffineOpen_forall_mem_of_isImmersion_proj
end FermatProofs
section

universe u v

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isImmersion_proj
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{u}} (ι : X ⟶ Proj 𝒜) [IsImmersion ι] (S : Finset X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ ∀ x ∈ S, x ∈ W := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isAffineOpen_forall_mem_of_isImmersion_proj.solution
end
namespace FermatProofs.S_AlgebraicGeometry_isSeparated_and_quasiCompact_and_locallyOfFinitePresentation_and_forall_finset_exists_isAffineOpen_of_isPullback_of_isImmersion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R] {M : ℕ} {H : Scheme.{0}}
    (j : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    [IsImmersion j] [LocallyOfFiniteType j] [QuasiCompact j]
    (𝒪 : Type) [CommRing 𝒪] [Algebra R 𝒪]
    {H' : Scheme.{0}} (π' : H' ⟶ Spec (CommRingCat.of 𝒪)) (g : H' ⟶ H)
    (hg : IsPullback g π' (j ≫ ProjSpace.π R M) (Spec.map (CommRingCat.ofHom (algebraMap R 𝒪)))) :
    IsSeparated π' ∧ QuasiCompact π' ∧ LocallyOfFinitePresentation π' ∧
      (∀ F : Finset H', ∃ V : H'.Opens, IsAffineOpen V ∧ ∀ x ∈ F, x ∈ V) := by
  have hsep : IsSeparated (j ≫ ProjSpace.π R M) := inferInstance
  have hqc : QuasiCompact (j ≫ ProjSpace.π R M) := inferInstance
  have hft : LocallyOfFiniteType (j ≫ ProjSpace.π R M) := inferInstance
  have hlfp : LocallyOfFinitePresentation (j ≫ ProjSpace.π R M) := inferInstance
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsSeparated) hg hsep
  · exact MorphismProperty.of_isPullback (P := @QuasiCompact) hg hqc
  · exact MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hg hlfp
  · intro F
    have hsq := ProjSpace.isPullback_map R 𝒪 M
    have w : (g ≫ j) ≫ ProjSpace.π R M = π' ≫ Spec.map (CommRingCat.ofHom (algebraMap R 𝒪)) := by
      simpa only [Category.assoc] using hg.w
    let j' : H' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) 𝒪) := hsq.lift (g ≫ j) π' w
    have hj₁ : j' ≫ ProjSpace.map R 𝒪 M = g ≫ j := hsq.lift_fst _ _ w
    have hj₂ : j' ≫ ProjSpace.π 𝒪 M = π' := hsq.lift_snd _ _ w
    have big : IsPullback g (j' ≫ ProjSpace.π 𝒪 M) (j ≫ ProjSpace.π R M)
        (Spec.map (CommRingCat.ofHom (algebraMap R 𝒪))) := by
      rw [hj₂]; exact hg
    have top : IsPullback g j' j (ProjSpace.map R 𝒪 M) := IsPullback.of_bot big (by rw [hj₁]) hsq
    have : IsImmersion j' := MorphismProperty.of_isPullback (P := @IsImmersion) top inferInstance
    exact AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isImmersion_proj _ j' F
end S_AlgebraicGeometry_isSeparated_and_quasiCompact_and_locallyOfFinitePresentation_and_forall_finset_exists_isAffineOpen_of_isPullback_of_isImmersion
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.isSeparated_and_quasiCompact_and_locallyOfFinitePresentation_and_forall_finset_exists_isAffineOpen_of_isPullback_of_isImmersion
    {R : Type} [CommRing R] [IsNoetherianRing R] {M : ℕ} {H : Scheme.{0}}
    (j : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    [IsImmersion j] [LocallyOfFiniteType j] [QuasiCompact j]
    (𝒪 : Type) [CommRing 𝒪] [Algebra R 𝒪]
    {H' : Scheme.{0}} (π' : H' ⟶ Spec (CommRingCat.of 𝒪)) (g : H' ⟶ H)
    (hg : IsPullback g π' (j ≫ ProjSpace.π R M) (Spec.map (CommRingCat.ofHom (algebraMap R 𝒪)))) :
    IsSeparated π' ∧ QuasiCompact π' ∧ LocallyOfFinitePresentation π' ∧
      (∀ F : Finset H', ∃ V : H'.Opens, IsAffineOpen V ∧ ∀ x ∈ F, x ∈ V) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isSeparated_and_quasiCompact_and_locallyOfFinitePresentation_and_forall_finset_exists_isAffineOpen_of_isPullback_of_isImmersion.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective_of_trunk


open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (g N n : ℕ) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hH1B : ∀ (n : ℕ) (P : Polynomial ℚ)
      (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)),
      ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      ∃ (Hilb : Scheme.{0}) (p : Hilb ⟶ Spec (CommRingCat.of ℤ))
      (pt : ∀ (A : Type) [CommRing A],
      Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
      (x : Point A n (hilbertFunctionOf n P m)),
      ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
      (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
      y.I = Ideal.map (MvPolynomial.map φ) x.I ↔
      pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
      (∀ (A : Type) [CommRing A] (x : Point A n (hilbertFunctionOf n P m)),
      pt A x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) ∧
      IsProper p ∧ LocallyOfFinitePresentation p ∧
      (∀ F : Finset Hilb, ∃ U : Hilb.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π ℤ N = p)
    (hCBC : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
      (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f),
      (letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
      Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤)) ∧
      (∀ s : ↥(Spec (CommRingCat.of S)), ∃ r : S, r ∉ s.asIdeal ∧
      ∀ (S' : Type) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S']
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
      CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) →
      ∃ (m : ℕ) (σ' : Fin m → Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤)),
      Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤) σ') ∧
      (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
      CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
      Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
      (fun i => Scheme.Modules.pullbackLocalSection gA (σ i))) ∧
      (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k), Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk = m))
    (hH2a : ∀ {S : Type} [CommRing S] {Z : Scheme} (f : Z ⟶ Spec (CommRingCat.of S))
      [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ),
      IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      RingHom.ker x = s.asIdeal →
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} ∧
      ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      RingHom.ker x = s.asIdeal →
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} →
      Smooth (f ∣_ V))
    (hH2b : ∀ {R : Type} [CommRing R] [IsNoetherianRing R] {A : Scheme} (f : A ⟶ Spec (CommRingCat.of R))
      (hs : Smooth f) (hp : IsProper f) (hc : ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}))
      (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
      (hιf : ι ≫ ProjSpace.π R N = f)
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
      (exists_place_above₆ : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      AbelianSchemePropertyBundle k (pullback.snd f s)),
      ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e ∧ L.IsCommutative ∧
      ∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = e → L' = L)
    (hyp173 : ∀ {S : Type} [CommRing S] {Z : Scheme} (f : Z ⟶ Spec (CommRingCat.of S))
      (hsm : Smooth f) (hpr : IsProper f)
      (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π S N = f)
      (hconn : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
      (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f),
      IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      RingHom.ker x = s.asIdeal →
      Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))})
    (hTORS : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f) (n : ℕ)
      (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f),
      ∃ I : Ideal S, ∀ (S' : Type) [CommRing S'] (φ : S →+* S'),
      L.nsmul (Spec.map (CommRingCat.ofHom φ)) n
      (schemeHomOverComp (Spec.map (CommRingCat.ofHom φ)) (Category.comp_id _) P) =
      L.one (Spec.map (CommRingCat.ofHom φ)) ↔ I ≤ RingHom.ker φ)
    (hyp204 : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
      (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
      (n : ℕ) (hn : IsUnit ((n : ℕ) : S))
      (P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f)
      (hP : ∀ i, L.nsmul (𝟙 (Spec (CommRingCat.of S))) n (P i) = L.one (𝟙 (Spec (CommRingCat.of S)))),
      IsClopen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k),
      RingHom.ker sk = s.asIdeal →
      (∀ c c' : Fin (2 * g) → Fin n,
      L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c i : ℕ)) =
      L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c' i : ℕ)) →
      c = c') ∧
      (∀ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f,
      L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
      ∃ c : Fin (2 * g) → Fin n,
      L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c i : ℕ)) = Q)})
    (hyp206 : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
      (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
      {m : ℕ} (τ : Fin m → Γ(𝓛, ⊤)),
      ∃ U : Set ↥(Spec (CommRingCat.of S)), IsOpen U ∧
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
      CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
      (Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
      (fun i => Scheme.Modules.pullbackLocalSection gA (τ i)) ↔
      Set.range (PrimeSpectrum.comap φ) ⊆ U))
    (hFBC : ∀ {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (hD2 : ∀ {S : Type} [CommRing S] {X : Scheme} {f : X ⟶ Spec (CommRingCat.of S)} {𝓛 : X.Modules}
      (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
      {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation 𝓛 f N) (hσ : Scheme.Modules.IsSectionBasis f 𝓛 𝔓.σ),
      IsClosedImmersion 𝔓.toProj) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of 𝒪))
      (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH),
      FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH ∧
      IsSeparated πH ∧ QuasiCompact πH ∧ LocallyOfFinitePresentation πH ∧
      (∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πH) := by
  classical
  have hrep : ∀ (B : Type) [CommRing B], IsUnit ((n : ℕ) : B) →
      ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
        (pt : ∀ (R : Type) [CommRing R] [Algebra B R],
          FramedPolarisedAbelianScheme g N n R →
            {h : Spec (CommRingCat.of R) ⟶ H // h ≫ πH = Spec.map (CommRingCat.ofHom (algebraMap B R))}),

        (∀ (R : Type) [CommRing R] [Algebra B R] (h : Spec (CommRingCat.of R) ⟶ H)
            (_ : h ≫ πH = Spec.map (CommRingCat.ofHom (algebraMap B R))),
            ∃ X : FramedPolarisedAbelianScheme g N n R, (pt R X).1 = h) ∧

        (∀ (R : Type) [CommRing R] [Algebra B R] (X X' : FramedPolarisedAbelianScheme g N n R),
            (pt R X).1 = (pt R X').1 ↔
              ∃ (e₀ : X.A ≅ X'.A), e₀.hom ≫ X'.f = X.f ∧ e₀.hom ≫ X'.frame.toProj = X.frame.toProj ∧
                (X.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X.frame.toProj =
                  (X'.L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ X'.frame.toProj ∧
                ∀ i, (X.P i).1 ≫ X.frame.toProj = (X'.P i).1 ≫ X'.frame.toProj) ∧

        (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra B R] [Algebra B R'] (φ : R →ₐ[B] R')
            (X : FramedPolarisedAbelianScheme g N n R) (X' : FramedPolarisedAbelianScheme g N n R'),
            FramedPolarisedAbelianScheme.IsPullback φ.toRingHom X X' →
              (pt R' X').1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt R X).1) ∧

        IsSeparated πH ∧ QuasiCompact πH ∧ LocallyOfFinitePresentation πH ∧
        (∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        (∃ (qpn : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
          IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πH) := by
    intro B _ hn
    classical

    let R₀ : Type := Localization.Away ((n : ℕ) : ℤ)
    have hn₀ : IsUnit ((n : ℕ) : R₀) := by
      have := IsLocalization.Away.algebraMap_isUnit (S := R₀) ((n : ℕ) : ℤ)
      simpa using this
    have hnB : IsUnit (Int.castRingHom B ((n : ℕ) : ℤ)) := by simpa using hn
    let ψ : R₀ →+* B := IsLocalization.Away.lift ((n : ℕ) : ℤ) hnB
    let iB : Algebra R₀ B := ψ.toAlgebra
    obtain ⟨H, M, j, hj₁, hj₂, hj₃, pt, hsurj, hinj, hnat⟩ :=
      AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isImmersion_proj_represents_embedded_of_isNoetherianRing g N n R₀ hn₀
    have := hj₁; have := hj₂; have := hj₃

    let HB : Scheme.{0} := pullback (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom ψ))
    let πH : HB ⟶ Spec (CommRingCat.of B) := pullback.snd _ _
    have hgpb : IsPullback (pullback.fst (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom ψ))) πH (j ≫ ProjSpace.π R₀ M)
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))) := IsPullback.of_hasPullback _ _
    obtain ⟨hsep, hqc, hlfp, hAF⟩ :=
      AlgebraicGeometry.isSeparated_and_quasiCompact_and_locallyOfFinitePresentation_and_forall_finset_exists_isAffineOpen_of_isPullback_of_isImmersion
        j B πH (pullback.fst _ _) hgpb

    let alg₀ : ∀ (R : Type) [CommRing R] [Algebra B R], Algebra R₀ R := fun R _ _ => ((algebraMap B R).comp ψ).toAlgebra
    have halg₀ : ∀ (R : Type) [CommRing R] [Algebra B R],
        Spec.map (CommRingCat.ofHom (@algebraMap R₀ R _ _ (alg₀ R))) =
          Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫ Spec.map (CommRingCat.ofHom ψ) := by
      intro R _ _
      show Spec.map (CommRingCat.ofHom ((algebraMap B R).comp ψ)) = _
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
    let ptB : ∀ (R : Type) [CommRing R] [Algebra B R], FramedPolarisedAbelianScheme g N n R →
        {h : Spec (CommRingCat.of R) ⟶ HB // h ≫ πH = Spec.map (CommRingCat.ofHom (algebraMap B R))} :=
      fun R _ _ X => ⟨pullback.lift (@pt R _ (alg₀ R) X).1 (Spec.map (CommRingCat.ofHom (algebraMap B R)))
          (by rw [(@pt R _ (alg₀ R) X).2, halg₀]), pullback.lift_snd _ _ _⟩

    have hsq := ProjSpace.isPullback_map R₀ B M
    have wq : (pullback.fst (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom ψ)) ≫ j) ≫ ProjSpace.π R₀ M =
        πH ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) := by
      simpa only [Category.assoc] using hgpb.w
    let jq : HB ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) B) :=
      hsq.lift (pullback.fst _ _ ≫ j) πH wq
    have hjq₁ : jq ≫ ProjSpace.map R₀ B M = pullback.fst _ _ ≫ j := hsq.lift_fst _ _ wq
    have hjq₂ : jq ≫ ProjSpace.π B M = πH := hsq.lift_snd _ _ wq
    have bigq : IsPullback (pullback.fst (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom ψ))) (jq ≫ ProjSpace.π B M)
        (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))) := by
      rw [hjq₂]; exact hgpb
    have topq : IsPullback (pullback.fst (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom ψ))) jq j (ProjSpace.map R₀ B M) :=
      IsPullback.of_bot bigq (by rw [hjq₁]) hsq
    have himm : IsImmersion jq := MorphismProperty.of_isPullback (P := @IsImmersion) topq inferInstance
    refine ⟨HB, πH, ptB, ?_, ?_, ?_, hsep, hqc, hlfp, hAF, ⟨M, jq, himm, hjq₂⟩⟩
    ·
      intro R _ _ h hh
      have hh' : (h ≫ pullback.fst _ _) ≫ j ≫ ProjSpace.π R₀ M = Spec.map (CommRingCat.ofHom (@algebraMap R₀ R _ _ (alg₀ R))) := by
        rw [halg₀ R, Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (fun z => z ≫ Spec.map (CommRingCat.ofHom ψ)) hh
      obtain ⟨X, hX⟩ := @hsurj R _ (alg₀ R) (h ≫ pullback.fst _ _) hh'
      refine ⟨X, ?_⟩
      show pullback.lift (@pt R _ (alg₀ R) X).1 (Spec.map (CommRingCat.ofHom (algebraMap B R))) _ = h
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hX]
      · rw [pullback.lift_snd, hh]
    ·
      intro R _ _ X X'
      rw [← @hinj R _ (alg₀ R) X X']
      constructor
      · intro h
        have := congrArg (fun z => z ≫ pullback.fst (j ≫ ProjSpace.π R₀ M) (Spec.map (CommRingCat.ofHom ψ))) h
        simpa only [ptB, pullback.lift_fst] using this
      · intro h
        show pullback.lift _ _ _ = pullback.lift _ _ _
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst, h]
        · rw [pullback.lift_snd, pullback.lift_snd]
    ·
      intro R R' _ _ _ _ φ X X' hpb
      have hcomm : ∀ r : R₀, φ (@algebraMap R₀ R _ _ (alg₀ R) r) = @algebraMap R₀ R' _ _ (alg₀ R') r := by
        intro r
        show φ (algebraMap B R (ψ r)) = algebraMap B R' (ψ r)
        exact φ.commutes (ψ r)
      let φ₀ : @AlgHom R₀ R R' _ _ _ (alg₀ R) (alg₀ R') :=
        @AlgHom.mk R₀ R R' _ _ _ (alg₀ R) (alg₀ R') φ.toRingHom hcomm
      have key := @hnat R R' _ _ (alg₀ R) (alg₀ R') φ₀ X X' hpb
      show pullback.lift _ _ _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ pullback.lift _ _ _
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
        exact key
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext r
        exact (φ.commutes r).symm

  obtain ⟨H, πH, pt, hsurj, hinj, hnat, hsep, hqc, hlfp, hAF, hQP⟩ := hrep 𝒪 hn'

  let alg : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) → Algebra 𝒪 S :=
    fun S _ s => (Spec.preimage s).hom.toAlgebra
  have halg : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom (@algebraMap 𝒪 S _ _ (alg S s))) = s := by
    intro S _ s
    show Spec.map (CommRingCat.ofHom (Spec.preimage s).hom) = s
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH :=
    fun S _ s X => ⟨(@pt S _ (alg S s) X).1, by rw [(@pt S _ (alg S s) X).2, halg]⟩
  refine ⟨H, πH, ptH, ⟨?_, ?_, ?_, ?_⟩, hsep, hqc, hlfp, hAF, hQP⟩
  ·
    intro S _ s X X' hIso
    apply Subtype.ext
    show (@pt S _ (alg S s) X).1 = (@pt S _ (alg S s) X').1
    apply (@hinj S _ (alg S s) X X').mpr
    obtain ⟨e, he, hι, hmul, hPi, -⟩ := hIso

    let a : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) X'.f :=
      ⟨(X.L.one (𝟙 _)).1 ≫ e.hom, by rw [Category.assoc, he]; exact (X.L.one (𝟙 _)).2⟩
    have key : a = X'.L.mul (𝟙 _) a a := by
      apply Subtype.ext
      have := hmul (𝟙 _) (X.L.one (𝟙 _)) (X.L.one (𝟙 _))
      rw [X.L.mul_one] at this
      exact this
    have ha : a = X'.L.one (𝟙 _) := by
      have h2 := congrArg (fun z => X'.L.mul (𝟙 _) (X'.L.inv (𝟙 _) a) z) key
      rw [← X'.L.mul_assoc, X'.L.inv_mul_cancel, X'.L.one_mul] at h2
      exact h2.symm
    refine ⟨e, he, hι, ?_, fun i => ?_⟩
    · rw [← hι, ← Category.assoc]
      exact congrArg (fun z : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) X'.f => z.1 ≫ X'.frame.toProj) ha
    · rw [← hPi i, Category.assoc, hι]
  ·
    intro S S' _ _ φ s s' hss' X X' hpb
    show (@pt S' _ (alg S' s') X').1 = Spec.map (CommRingCat.ofHom φ) ≫ (@pt S _ (alg S s) X).1
    have hcomp : Spec.preimage s ≫ CommRingCat.ofHom φ = Spec.preimage s' := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hss']
    let i1 : Algebra 𝒪 S := alg S s
    let i2 : Algebra 𝒪 S' := alg S' s'
    let φa : S →ₐ[𝒪] S' :=
      { φ with
        commutes' := fun r => by
          show φ ((Spec.preimage s).hom r) = (Spec.preimage s').hom r
          rw [← hcomp]; rfl }
    exact @hnat S S' _ _ (alg S s) (alg S' s') φa X X' hpb
  ·
    intro S _ s x
    obtain ⟨X, hX⟩ := @hsurj S _ (alg S s) x.1 (by rw [halg]; exact x.2)
    exact ⟨X, Subtype.ext hX⟩
  ·
    intro S _ s X X' h
    have h1 : (@pt S _ (alg S s) X).1 = (@pt S _ (alg S s) X').1 := by
      have h' := congrArg Subtype.val h
      exact h'
    obtain ⟨e₀, hf, hι, hone, hP⟩ := (@hinj S _ (alg S s) X X').mp h1
    exact AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_iso_comp_toProj_eq_of_one_comp_toProj_eq_of_forall_comp_toProj_eq
      X X' e₀ hf hι hone hP
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective_of_trunk
end FermatProofs
section


open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective_of_trunk
    (g N n : ℕ) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (hH1B : ∀ (n : ℕ) (P : Polynomial ℚ)
      (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)),
      ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      ∃ (Hilb : Scheme.{0}) (p : Hilb ⟶ Spec (CommRingCat.of ℤ))
      (pt : ∀ (A : Type) [CommRing A],
      Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
      (x : Point A n (hilbertFunctionOf n P m)),
      ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
      (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
      y.I = Ideal.map (MvPolynomial.map φ) x.I ↔
      pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
      (∀ (A : Type) [CommRing A] (x : Point A n (hilbertFunctionOf n P m)),
      pt A x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) ∧
      IsProper p ∧ LocallyOfFinitePresentation p ∧
      (∀ F : Finset Hilb, ∃ U : Hilb.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π ℤ N = p)
    (hCBC : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
      (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f),
      (letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
      Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤)) ∧
      (∀ s : ↥(Spec (CommRingCat.of S)), ∃ r : S, r ∉ s.asIdeal ∧
      ∀ (S' : Type) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S']
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
      CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) →
      ∃ (m : ℕ) (σ' : Fin m → Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤)),
      Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤) σ') ∧
      (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
      CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
      Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
      (fun i => Scheme.Modules.pullbackLocalSection gA (σ i))) ∧
      (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k), Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk = m))
    (hH2a : ∀ {S : Type} [CommRing S] {Z : Scheme} (f : Z ⟶ Spec (CommRingCat.of S))
      [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ),
      IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      RingHom.ker x = s.asIdeal →
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} ∧
      ∀ V : (Spec (CommRingCat.of S)).Opens,
      (V : Set ↥(Spec (CommRingCat.of S))) ⊆ {s | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      RingHom.ker x = s.asIdeal →
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g} →
      Smooth (f ∣_ V))
    (hH2b : ∀ {R : Type} [CommRing R] [IsNoetherianRing R] {A : Scheme} (f : A ⟶ Spec (CommRingCat.of R))
      (hs : Smooth f) (hp : IsProper f) (hc : ∀ s : Spec (CommRingCat.of R), _root_.IsConnected (f.base ⁻¹' {s}))
      (N : ℕ) (ι : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (hι : IsClosedImmersion ι)
      (hιf : ι ≫ ProjSpace.π R N = f)
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
      (exists_place_above₆ : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      AbelianSchemePropertyBundle k (pullback.snd f s)),
      ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = e ∧ L.IsCommutative ∧
      ∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = e → L' = L)
    (hyp173 : ∀ {S : Type} [CommRing S] {Z : Scheme} (f : Z ⟶ Spec (CommRingCat.of S))
      (hsm : Smooth f) (hpr : IsProper f)
      (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π S N = f)
      (hconn : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))))
      (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f),
      IsOpen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S →+* k),
      RingHom.ker x = s.asIdeal →
      Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))})
    (hTORS : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f) (n : ℕ)
      (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f),
      ∃ I : Ideal S, ∀ (S' : Type) [CommRing S'] (φ : S →+* S'),
      L.nsmul (Spec.map (CommRingCat.ofHom φ)) n
      (schemeHomOverComp (Spec.map (CommRingCat.ofHom φ)) (Category.comp_id _) P) =
      L.one (Spec.map (CommRingCat.ofHom φ)) ↔ I ≤ RingHom.ker φ)
    (hyp204 : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
      (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
      (n : ℕ) (hn : IsUnit ((n : ℕ) : S))
      (P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f)
      (hP : ∀ i, L.nsmul (𝟙 (Spec (CommRingCat.of S))) n (P i) = L.one (𝟙 (Spec (CommRingCat.of S)))),
      IsClopen {s : ↥(Spec (CommRingCat.of S)) | ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k),
      RingHom.ker sk = s.asIdeal →
      (∀ c c' : Fin (2 * g) → Fin n,
      L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c i : ℕ)) =
      L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c' i : ℕ)) →
      c = c') ∧
      (∀ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f,
      L.nsmul (Spec.map (CommRingCat.ofHom sk)) n Q = L.one (Spec.map (CommRingCat.ofHom sk)) →
      ∃ c : Fin (2 * g) → Fin n,
      L.finComb (Spec.map (CommRingCat.ofHom sk))
      (fun i => schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P i)) (fun i => (c i : ℕ)) = Q)})
    (hyp206 : ∀ {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
      (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
      (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
      {m : ℕ} (τ : Fin m → Γ(𝓛, ⊤)),
      ∃ U : Set ↥(Spec (CommRingCat.of S)), IsOpen U ∧
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
      (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
      CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
      (Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
      (fun i => Scheme.Modules.pullbackLocalSection gA (τ i)) ↔
      Set.range (PrimeSpectrum.comap φ) ⊆ U))
    (hFBC : ∀ {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (hD2 : ∀ {S : Type} [CommRing S] {X : Scheme} {f : X ⟶ Spec (CommRingCat.of S)} {𝓛 : X.Modules}
      (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
      {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation 𝓛 f N) (hσ : Scheme.Modules.IsSectionBasis f 𝓛 𝔓.σ),
      IsClosedImmersion 𝔓.toProj) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of 𝒪))
      (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH),
      FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH ∧
      IsSeparated πH ∧ QuasiCompact πH ∧ LocallyOfFinitePresentation πH ∧
      (∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πH) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective_of_trunk.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (g N n : ℕ) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of 𝒪))
      (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH),
      FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH ∧
      IsSeparated πH ∧ QuasiCompact πH ∧ LocallyOfFinitePresentation πH ∧
      (∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πH) :=
  AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective_of_trunk g N n 𝒪 hn'
    @AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf @GoodReductionJacobian.AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero @AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat @GoodReductionJacobian.exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing @GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_nonempty_relativeGroupLaw_geometricFibre
    @GoodReductionJacobian.RelativeGroupLaw.exists_ideal_nsmul_eq_one_iff_le_ker @GoodReductionJacobian.RelativeGroupLaw.isClopen_setOf_finComb_injective_and_forall_torsion_exists @GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isOpen_forall_isSectionBasisOn_pullback_iff @AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback @AlgebraicGeometry.Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_isSectionBasis_of_closedImmersionBySections
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective
    (g N n : ℕ) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of 𝒪))
      (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH),
      FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH ∧
      IsSeparated πH ∧ QuasiCompact πH ∧ LocallyOfFinitePresentation πH ∧
      (∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πH) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isFineModuli_quasiProjective.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) (hd : IsUnit ((N + 1 : ℕ) : 𝒪)) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πM) := by
  obtain ⟨m, hm, hmu, hroot⟩ : ∃ m : ℕ, 0 < m ∧ IsUnit ((m : ℕ) : 𝒪) ∧
      ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (ζ' : B), ζ' ^ m = 1 →
        (∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ' ^ j)) →
        ∃ ζ ω : B, ζ ^ (N + 1) = 1 ∧ (∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) ∧ ω ^ 2 = ζ := by
    rcases Nat.even_or_odd (N + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨2 * (N + 1), by omega, ?_, ?_⟩
      · have h2 : IsUnit ((2 : ℕ) : 𝒪) :=
          isUnit_of_dvd_unit (Nat.cast_dvd_cast (⟨k, by omega⟩ : 2 ∣ N + 1)) hd
        rw [Nat.cast_mul]
        exact h2.mul hd
      · intro B _ _ ζ' hζ' hζ'u
        refine ⟨ζ' ^ 2, ζ', ?_, ?_, rfl⟩
        · rw [← pow_mul]
          exact hζ'
        · intro j hj hj'
          rw [← pow_mul]
          exact hζ'u (2 * j) (by omega) (by omega)
    · refine ⟨N + 1, Nat.succ_pos N, hd, ?_⟩
      intro B _ _ ζ' hζ' hζ'u
      refine ⟨ζ', ζ' ^ (k + 1), hζ', hζ'u, ?_⟩
      rw [← pow_mul]
      have hk2 : (k + 1) * 2 = (N + 1) + 1 := by omega
      rw [hk2, pow_succ, hζ', one_mul]
  refine AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_of_forall_exists_isFineModuli_of_primitiveRoot
    g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ)
    (fun φ u u' h hu => AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ u u' h hu)
    (fun S' _ _ _ _ u u' h hu' =>
      AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale δ S' u u' h hu')
    hn 𝒪 hn' m hm hmu ?_
  intro B _ _ ζ' hζ' hζ'u
  obtain ⟨ζ, ω, hζ, hζu, hω⟩ := hroot B ζ' hζ' hζ'u
  have hn'B : IsUnit ((n : ℕ) : B) := by simpa only [map_natCast] using hn'.map (algebraMap 𝒪 B)
  have hdB : IsUnit ((N + 1 : ℕ) : B) := by simpa only [map_natCast] using hd.map (algebraMap 𝒪 B)
  obtain ⟨H, πH, ptH, hH, hsep, hqc, hfp, hAF, hQP⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective g N n B hn'B
  exact AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_of_isFineModuli_framed_quasiProjective_of_sq_eq
    g N n δ hδd hn B hn'B hdB ζ hζ hζu ω hω H πH ptH hH hsep hqc hfp hAF hQP
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) (hd : IsUnit ((N + 1 : ℕ) : 𝒪)) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
      (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
      (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
        IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πM) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective.solution
end
