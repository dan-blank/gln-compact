import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.KrullFibreConnectedDimension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianAbelianFibreLocusOpen
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianGroupLawOfSmoothProjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianPullbackGroupLaw
namespace FermatProofs.S_Subalgebra_exists_fg_le_forall_comap_inclusion_mem_of_isOpen


universe u

theorem solution
    {S : Type u} [CommRing S] (S₀ : Subalgebra ℤ S) (h₀ : S₀.FG)
    (U : Set (PrimeSpectrum ↥S₀)) (hU : IsOpen U)
    (hUS : ∀ p : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap ↥S₀ S) p ∈ U) :
    ∃ (S₁ : Subalgebra ℤ S) (h : S₀ ≤ S₁), S₁.FG ∧
      ∀ q : PrimeSpectrum ↥S₁, PrimeSpectrum.comap (Subalgebra.inclusion h).toRingHom q ∈ U := by
  classical
  set φ : ↥S₀ →+* S := algebraMap ↥S₀ S with hφ

  have hx : ∀ p : PrimeSpectrum S, ∃ x : ↥S₀, ((PrimeSpectrum.basicOpen x : Set (PrimeSpectrum ↥S₀)) ⊆ U) ∧ φ x ∉ p.asIdeal := by
    intro p
    obtain ⟨v, ⟨x, rfl⟩, hxv, hvU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (hUS p) hU
    exact ⟨x, hvU, hxv⟩
  choose x hxU hxp using hx

  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : PrimeSpectrum S => ((PrimeSpectrum.basicOpen (φ (x p)) : TopologicalSpace.Opens (PrimeSpectrum S)) : Set (PrimeSpectrum S)))
    (fun p => (PrimeSpectrum.basicOpen (φ (x p))).isOpen)
    (fun p _ => Set.mem_iUnion_of_mem p (hxp p))

  have hspan : Ideal.span (Set.range fun i : ↥t => φ (x i)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmem := ht (Set.mem_univ (⟨M, hM.isPrime⟩ : PrimeSpectrum S))
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i, hi, hiM⟩ := hmem
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hiM
    exact hle (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hspan.symm ▸ (Submodule.mem_top : (1 : S) ∈ ⊤))

  obtain ⟨t₀, ht₀⟩ := h₀
  let S₁ : Subalgebra ℤ S := Algebra.adjoin ℤ (↑t₀ ∪ Set.range a)
  have h01 : S₀ ≤ S₁ := by
    rw [← ht₀]
    exact Algebra.adjoin_mono Set.subset_union_left
  have haS₁ : ∀ i, a i ∈ S₁ := fun i => Algebra.subset_adjoin (Set.subset_union_right (Set.mem_range_self i))
  have hfg : S₁.FG := by
    refine ⟨t₀ ∪ (Finset.univ.image a), ?_⟩
    show Algebra.adjoin ℤ ↑(t₀ ∪ Finset.univ.image a) = Algebra.adjoin ℤ (↑t₀ ∪ Set.range a)
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨S₁, h01, hfg, fun q => ?_⟩

  set ψ : ↥S₀ →+* ↥S₁ := (Subalgebra.inclusion h01).toRingHom with hψ
  have hsum : ∑ i, (⟨a i, haS₁ i⟩ : ↥S₁) * ψ (x i) = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_one]
    rw [← ha]
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
    rfl
  have hex : ∃ i : ↥t, ψ (x i) ∉ q.asIdeal := by
    by_contra hall
    push Not at hall
    apply q.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hall i)
  obtain ⟨i, hi⟩ := hex
  apply hxU i
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  exact hi
end S_Subalgebra_exists_fg_le_forall_comap_inclusion_mem_of_isOpen
end FermatProofs
section


universe u

theorem Subalgebra.exists_fg_le_forall_comap_inclusion_mem_of_isOpen
    {S : Type u} [CommRing S] (S₀ : Subalgebra ℤ S) (h₀ : S₀.FG)
    (U : Set (PrimeSpectrum ↥S₀)) (hU : IsOpen U)
    (hUS : ∀ p : PrimeSpectrum S, PrimeSpectrum.comap (algebraMap ↥S₀ S) p ∈ U) :
    ∃ (S₁ : Subalgebra ℤ S) (h : S₀ ≤ S₁), S₁.FG ∧
      ∀ q : PrimeSpectrum ↥S₁, PrimeSpectrum.comap (Subalgebra.inclusion h).toRingHom q ∈ U := by p2m_exact_reverting @_root_.FermatProofs.S_Subalgebra_exists_fg_le_forall_comap_inclusion_mem_of_isOpen.solution
end
namespace FermatProofs.S_GoodReductionJacobian_smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ)
    (hab : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))) :
    Smooth f ∧
    (∀ s : ↥(Spec (CommRingCat.of R)), _root_.IsConnected (f.base ⁻¹' {s})) ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      AbelianSchemePropertyBundle k (pullback.snd f s)) := by
  classical
  have h3 : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
      RingHom.ker x = s.asIdeal →
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
      IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
      topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g := by
    intro s k _ _ x hx
    obtain ⟨h₁, h₂, h₃, -⟩ := hab s k x hx
    exact ⟨h₁, h₂, h₃⟩

  have hfs : Smooth f := by
    obtain ⟨-, hV⟩ := AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat f g
    have htop : Smooth (f ∣_ ⊤) := hV ⊤ (fun t _ k _ _ x hx => h3 t k x hx)
    exact AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth) (f := f) (fun _ : Unit => ⊤) (by simp) (fun _ => htop)
  have hconn : ∀ s : ↥(Spec (CommRingCat.of R)), _root_.IsConnected (f.base ⁻¹' {s}) := fun s =>
    (AlgebraicGeometry.isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre f g h3 s).1
  refine ⟨hfs, hconn, ?_, ?_⟩
  · intro k _ _ x
    obtain ⟨-, hirr, -, -⟩ := hab ⟨RingHom.ker x, RingHom.ker_isPrime x⟩ k x rfl
    infer_instance
  · intro k _ _ s
    obtain ⟨φ, rfl⟩ : ∃ φ : R →+* k, s = Spec.map (CommRingCat.ofHom φ) :=
      ⟨(Spec.preimage s).hom, (Spec.map_preimage s).symm⟩
    obtain ⟨hsm, hirr, -, ⟨L⟩⟩ := hab ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ k φ rfl
    refine ⟨hsm, inferInstance, fun t => ?_, ⟨L⟩⟩
    have huniv : (pullback.snd f (Spec.map (CommRingCat.ofHom φ))).base ⁻¹' {t} = Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [huniv]
    exact isConnected_univ
end S_GoodReductionJacobian_smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre

theorem GoodReductionJacobian.smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ)
    (hab : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))) :
    Smooth f ∧
    (∀ s : ↥(Spec (CommRingCat.of R)), _root_.IsConnected (f.base ⁻¹' {s})) ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x)))) ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      AbelianSchemePropertyBundle k (pullback.snd f s)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre.solution
end
namespace FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (hab : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))) :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = ε ∧ L.IsCommutative ∧
      ∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = ε → L' = L := by
  classical

  obtain ⟨hsm, hconnR, hgeoR, -⟩ :=
    GoodReductionJacobian.smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre f g hab

  obtain ⟨S₀, hS₀fg, Z₀, f₀, gg, hpb, hsm₀, hpr₀, ⟨N₀, ι₀, hι₀, hι₀f⟩, -, ε₀, hε₀⟩ :=
    AlgebraicGeometry.exists_fg_subalgebra_isPullback_smooth_isProper_of_isClosedImmersion_proj f hsm inferInstance hproj
      (fun k _ _ x => hgeoR k x) ε
  have : Smooth f₀ := hsm₀
  have : IsProper f₀ := hpr₀
  have : IsClosedImmersion ι₀ := hι₀

  obtain ⟨hU₀, hU₀bc⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.isOpen_setOf_abelian_geometricFibre_and_preimage_eq_of_isPullback
      f₀ ⟨N₀, ι₀, hι₀, hι₀f⟩ g ε₀
  have hlocR := hU₀bc R (algebraMap ↥S₀ R) Z f gg hpb

  obtain ⟨S₁, h01, hS₁fg, hS₁U⟩ :=
    Subalgebra.exists_fg_le_forall_comap_inclusion_mem_of_isOpen S₀ hS₀fg _ hU₀ (fun p => by
      have hp := (Set.ext_iff.mp hlocR p).mp (hab p)
      exact hp)
  let alg01 : Algebra ↥S₀ ↥S₁ := (Subalgebra.inclusion h01).toRingHom.toAlgebra
  have halg01 : algebraMap ↥S₀ ↥S₁ = (Subalgebra.inclusion h01).toRingHom := rfl
  have hcomp : (algebraMap ↥S₁ R).comp (algebraMap ↥S₀ ↥S₁) = algebraMap ↥S₀ R := RingHom.ext fun _ => rfl
  have hbb : Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ R)) =
      Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ ↥S₁)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
  have : Algebra.FiniteType ℤ ↥S₁ := (Subalgebra.fg_iff_finiteType S₁).mp hS₁fg
  have : IsNoetherianRing ↥S₁ := Algebra.FiniteType.isNoetherianRing ℤ ↥S₁

  obtain ⟨Z₁, ι₁, hι₁, e₁, hpb₁, he₁⟩ :=
    AlgebraicGeometry.ProjSpace.exists_isClosedImmersion_isPullback_comp_eq_map ι₀ ↥S₁
  rw [hι₀f] at hpb₁
  set f₁ : Z₁ ⟶ Spec (CommRingCat.of ↥S₁) := ι₁ ≫ ProjSpace.π ↥S₁ N₀ with hf₁
  have : IsClosedImmersion ι₁ := hι₁
  have : IsProper f₁ := MorphismProperty.of_isPullback hpb₁ hpr₀
  have : Smooth f₁ := MorphismProperty.of_isPullback hpb₁ hsm₀
  have hloc₁ := hU₀bc ↥S₁ (algebraMap ↥S₀ ↥S₁) Z₁ f₁ e₁ hpb₁
  have hab₁ : ∀ (s : ↥(Spec (CommRingCat.of ↥S₁))) (k : Type) [Field k] [IsAlgClosed k] (x : ↥S₁ →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f₁ (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f₁ (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f₁ (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f₁ (Spec.map (CommRingCat.ofHom x)))) := by
    intro s
    exact (Set.ext_iff.mp hloc₁ s).mpr (hS₁U s)
  obtain ⟨hsm₁, hconn₁, -, hbund₁⟩ :=
    GoodReductionJacobian.smooth_and_isConnected_preimage_and_abelianSchemePropertyBundle_of_forall_geometricFibre f₁ g hab₁

  let ε₁ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ↥S₁))) f₁ :=
    ⟨hpb₁.lift (Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ ↥S₁)) ≫ ε₀.1) (𝟙 _)
        (by rw [Category.assoc, ε₀.2, Category.comp_id, Category.id_comp]),
      hpb₁.lift_snd _ _ _⟩
  have hε₁ : ε₁.1 ≫ e₁ = Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ ↥S₁)) ≫ ε₀.1 := hpb₁.lift_fst _ _ _
  obtain ⟨L₁, hone₁, hcomm₁, -⟩ :=
    GoodReductionJacobian.exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
      f₁ hsm₁ inferInstance hconn₁ N₀ ι₁ hι₁ rfl ε₁ hbund₁

  let g₁ : Z ⟶ Z₁ := hpb₁.lift gg (f ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R)))
    (by rw [hpb.w, Category.assoc, ← hbb])
  have hg₁e : g₁ ≫ e₁ = gg := hpb₁.lift_fst _ _ _
  have hg₁f : g₁ ≫ f₁ = f ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R)) := hpb₁.lift_snd _ _ _
  have norms_le_uniformBound : IsPullback (g₁ ≫ e₁) f f₀
      (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S₀ ↥S₁))) := by
    rw [hg₁e, ← hbb]; exact hpb
  have hg₁ : IsPullback g₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R))) :=
    IsPullback.of_right norms_le_uniformBound hg₁f hpb₁

  obtain ⟨L, -, hLone, hLcomm⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_forall_mul_comp_eq_of_isPullback f₁ f g₁ hg₁ L₁

  have hone : L.one (𝟙 _) = ε := by
    apply Subtype.ext
    apply hg₁.hom_ext
    · rw [hLone]

      have h1 := congrArg Subtype.val (L₁.one_natural (𝟙 _) (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R)))
        (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R))) (by simp))
      rw [GoodReductionJacobian.schemeHomOverComp_coe, hone₁] at h1
      rw [← h1]
      apply hpb₁.hom_ext
      · rw [Category.assoc, hε₁, Category.assoc, hg₁e, hε₀, ← Category.assoc, ← hbb]
      · rw [Category.assoc, ε₁.2, Category.assoc, hg₁f, ← Category.assoc, ε.2, Category.comp_id, Category.id_comp]
    · rw [(L.one (𝟙 _)).2, ε.2]
  refine ⟨L, hone, hLcomm hcomm₁, fun L' hL' => ?_⟩

  have hA : AbelianSchemePropertyBundle R f := ⟨hsm, inferInstance, hconnR, ⟨L⟩⟩
  exact GoodReductionJacobian.RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle hA L' L (hL'.trans hone.symm)
end S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits NeronModelInfra open AlgebraicGeometry hiding FramedPolarisedAbelianScheme open GoodReductionJacobian hiding exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hproj : ∃ (N : ℕ) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.π R N = f)
    (g : ℕ) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f)
    (hab : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g ∧
        Nonempty (RelativeGroupLaw k (pullback.snd f (Spec.map (CommRingCat.ofHom x))))) :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = ε ∧ L.IsCommutative ∧
      ∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = ε → L' = L := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_forall_abelian_geometricFibre.solution
end
