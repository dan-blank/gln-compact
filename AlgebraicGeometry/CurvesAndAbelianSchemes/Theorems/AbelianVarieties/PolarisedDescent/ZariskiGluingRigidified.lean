import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Gluing.SectionFromBasicOpens
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.LevelStructureLocal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionLocalOnBase
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.LocalOnBase
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianGluingOverOpenCover
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackUnique
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.ZariskiGluingCharts
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianCommutativeLawFromCharts
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafDescent.GluingRigidifiedCharts
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_forall_isPullback_away


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

namespace AbelianSchemeZariskiLocal

variable {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
  (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]

include hr in

theorem exists_not_mem (x : PrimeSpectrum S) : ∃ i, r i ∉ x.asIdeal := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range r) ≤ x.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hr, top_le_iff] at hle
  exact x.isPrime.ne_top hle

include hr in

noncomputable def cov : (Spec (CommRingCat.of S)).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin k) (fun i => Spec (CommRingCat.of (B i)))
    (fun i => Spec.map (CommRingCat.ofHom (algebraMap S (B i))))
    (by
      intro x
      obtain ⟨i, hi⟩ := exists_not_mem r hr x
      have hx : x ∈ Set.range (PrimeSpectrum.comap (algebraMap S (B i))) := by
        rw [PrimeSpectrum.localization_away_comap_range (B i) (r i)]; exact hi
      obtain ⟨y, hy⟩ := hx
      exact ⟨i, y, hy⟩)
    (fun i => IsOpenImmersion.of_isLocalization (r i))

variable {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
  {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (g : ∀ i, A' i ⟶ A)
  (hg : ∀ i, IsPullback (g i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))

include r hr hg in
theorem isOpenImmersion_g (i : Fin k) : IsOpenImmersion (g i) :=
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))) := IsOpenImmersion.of_isLocalization (r i)
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hg i).flip inferInstance

include r hr hg in

theorem of_pieces (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] (h : ∀ i, P (f' i)) : P f := by
  refine IsZariskiLocalAtTarget.of_openCover (P := P) (cov r hr B) fun i => ?_
  dsimp only [Scheme.Cover.pullbackHom, cov, Scheme.Cover.mkOfCovers_X, Scheme.Cover.mkOfCovers_f]
  erw [← (hg i).isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso P _ _).mpr (h i)

include r hr hg in

theorem fibre_eq_image (i : Fin k) (s' : ↥(Spec (CommRingCat.of (B i)))) :
    f.base ⁻¹' {(Spec.map (CommRingCat.ofHom (algebraMap S (B i)))).base s'} = (g i).base '' ((f' i).base ⁻¹' {s'}) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))) := IsOpenImmersion.of_isLocalization (r i)
  have hinj := (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))).isOpenEmbedding.injective
  have hw : ∀ x, f.base ((g i).base x) = (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))).base ((f' i).base x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (hg i).w]
  ext y
  constructor
  · intro hy
    have hy' : y ∈ Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (B i))))).base := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨s', hy.symm⟩
    obtain ⟨z, hz⟩ := hy'
    have hy'' : y ∈ Set.range (g i).base := by
      refine ⟨(hg i).isoPullback.inv.base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, (hg i).isoPullback_inv_fst]
      exact hz
    obtain ⟨x, rfl⟩ := hy''
    refine ⟨x, ?_, rfl⟩
    show (f' i).base x ∈ ({s'} : Set _)
    rw [Set.mem_singleton_iff]
    apply hinj
    rw [← hw]; exact hy
  · rintro ⟨x, hx, rfl⟩
    show f.base ((g i).base x) ∈ ({_} : Set _)
    rw [Set.mem_singleton_iff, hw, Set.mem_singleton_iff.mp hx]

include r hr hg in

theorem topologicalKrullDim_fibre_eq (i : Fin k) (s' : ↥(Spec (CommRingCat.of (B i)))) :
    topologicalKrullDim ↥(f.base ⁻¹' {(Spec.map (CommRingCat.ofHom (algebraMap S (B i)))).base s'}) =
      topologicalKrullDim ↥((f' i).base ⁻¹' {s'}) := by
  have := isOpenImmersion_g r hr B f f' g hg i
  have himg := fibre_eq_image r hr B f f' g hg i s'
  let φ : ↥((f' i).base ⁻¹' {s'}) → ↥(f.base ⁻¹' {(Spec.map (CommRingCat.ofHom (algebraMap S (B i)))).base s'}) :=
    fun x => ⟨(g i).base x.1, by rw [himg]; exact ⟨x.1, x.2, rfl⟩⟩
  have hemb : Topology.IsEmbedding φ :=
    ((g i).isOpenEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (IsHomeomorph.topologicalKrullDim_eq φ (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hemb, hsurj⟩)).symm

end AbelianSchemeZariskiLocal

open AbelianSchemeZariskiLocal in
theorem solution
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (g : ∀ i, A' i ⟶ A)
    (hg : ∀ i, IsPullback (g i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (h : ∀ i, AbelianSchemePropertyBundle (B i) (f' i)) (g₀ : ℕ)
    (hdim : ∀ (i : Fin k) (s' : ↥(Spec (CommRingCat.of (B i)))), topologicalKrullDim ↥((f' i).base ⁻¹' {s'}) = g₀)
    (hL : Nonempty (RelativeGroupLaw S f)) :
    AbelianSchemePropertyBundle S f ∧
      ∀ s : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g₀ := by
  have hsm : Smooth f := of_pieces r hr B f f' g hg @Smooth fun i => (h i).smooth
  have hpr : IsProper f := of_pieces r hr B f f' g hg @IsProper fun i => (h i).proper

  have hpt : ∀ s : ↥(Spec (CommRingCat.of S)), ∃ (i : Fin k) (s' : ↥(Spec (CommRingCat.of (B i)))),
      (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))).base s' = s := by
    intro s
    obtain ⟨i, hi⟩ := exists_not_mem r hr s
    have hx : s ∈ Set.range (PrimeSpectrum.comap (algebraMap S (B i))) := by
      rw [PrimeSpectrum.localization_away_comap_range (B i) (r i)]; exact hi
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, hy⟩
  refine ⟨⟨hsm, hpr, fun s => ?_, hL⟩, fun s => ?_⟩
  · obtain ⟨i, s', rfl⟩ := hpt s
    rw [fibre_eq_image r hr B f f' g hg i s']
    exact ((h i).connectedFibres s').image _ (g i).base.hom.continuous.continuousOn
  · obtain ⟨i, s', rfl⟩ := hpt s
    rw [topologicalKrullDim_fibre_eq r hr B f f' g hg i s', hdim i s']
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_forall_isPullback_away
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.of_forall_isPullback_away
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (g : ∀ i, A' i ⟶ A)
    (hg : ∀ i, IsPullback (g i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (h : ∀ i, AbelianSchemePropertyBundle (B i) (f' i)) (g₀ : ℕ)
    (hdim : ∀ (i : Fin k) (s' : ↥(Spec (CommRingCat.of (B i)))), topologicalKrullDim ↥((f' i).base ⁻¹' {s'}) = g₀)
    (hL : Nonempty (RelativeGroupLaw S f)) :
    AbelianSchemePropertyBundle S f ∧
      ∀ s : ↥(Spec (CommRingCat.of S)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g₀ := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_forall_isPullback_away.solution
end


namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_forall_isPullback_iso_of_forall_iso_localizationAway_of_three_le_of_rigidified

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp_coe GoodReductionJacobian"
open scoped TensorProduct

theorem solution
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)] :
    (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ i, Nonempty ((Scheme.Modules.pullback ((u i).L.one (𝟙 (Spec (CommRingCat.of (B i))))).1).obj (u i).pol ≅
          SheafOfModules.unit (Spec (CommRingCat.of (B i))).ringCatSheaf)) →
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
          (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
          PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
          PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
          PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) := by
  intro u hrig hover
  classical

  obtain ⟨Y, f, ι, hιopen, hsq, hιsurj, hPagree, hLagree, hpolagree⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_charts_forall_locIso_of_forall_iso_localizationAway_of_three_le hn hn' r hr B u hover
  have : ∀ i, IsOpenImmersion (ι i) := hιopen

  have hL : ∃ L : RelativeGroupLaw S f, L.IsCommutative ∧
      ∀ (i : Fin k) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B i))) (x y : SchemeHomOver t' (u i).f),
        ((u i).L.mul t' x y).1 ≫ ι i =
          (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))))
            ⟨x.1 ≫ ι i, by rw [Category.assoc, (hsq i).w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ ι i, by rw [Category.assoc, (hsq i).w, ← Category.assoc, y.2]⟩).1 := by
    exact GoodReductionJacobian.RelativeGroupLaw.exists_isCommutative_forall_mul_comp_eq_of_charts r hr B f (fun i => (u i).f) ι hsq hιsurj
      (fun i => (u i).L) (fun i => (u i).comm) hLagree
  obtain ⟨L, hLcomm, hLmul⟩ := hL

  have hPex : ∀ j : Fin (2 * g), ∃ σ₀ : Spec (CommRingCat.of S) ⟶ Y, σ₀ ≫ f = 𝟙 _ ∧
      ∀ i, Spec.map (CommRingCat.ofHom (algebraMap S (B i))) ≫ σ₀ = ((u i).P j).1 ≫ ι i := by
    intro j
    obtain ⟨σ₀, h₀, h₁, -⟩ := AlgebraicGeometry.Scheme.existsUnique_section_of_forall_away r hr B f
      (fun i => ((u i).P j).1 ≫ ι i)
      (fun i => by
        rw [Category.assoc, (hsq i).w, ← Category.assoc, ((u i).P j).2, Category.id_comp])
      (fun i i' C _ _ _ ρ₁ ρ₂ => hPagree i i' C ρ₁ ρ₂ j)
    exact ⟨σ₀, h₀, h₁⟩
  choose P₀ hP₀f hP₀ using hPex
  let P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f := fun j => ⟨P₀ j, hP₀f j⟩
  have hP : ∀ (i : Fin k) (j : Fin (2 * g)), ((u i).P j).1 ≫ ι i = Spec.map (CommRingCat.ofHom (algebraMap S (B i))) ≫ (P j).1 :=
    fun i j => (hP₀ j i).symm
  obtain ⟨hPtors, hPindep, hPspan⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.level_clauses_of_forall_isPullback_away r hr B f L (fun i => (u i).f) ι hsq
      (fun i => (u i).L) hLmul P (fun i => (u i).P) hP (fun i => ⟨(u i).P_torsion, (u i).P_indep, (u i).P_span⟩)

  obtain ⟨hbundle, hdim⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.of_forall_isPullback_away r hr B f (fun i => (u i).f) ι hsq
      (fun i => (u i).bundle) g (fun i => (u i).dim_fibre) ⟨L⟩

  have polarization_condition : ∃ pol : Y.Modules, Scheme.Modules.IsInvertible pol ∧
      ∀ i, Nonempty ((Scheme.Modules.pullback (ι i)).obj pol ≅ (u i).pol) := by

    have hone : ∀ (i : Fin k) {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (B i))),
        ((u i).L.one t').1 ≫ ι i = (L.one (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))))).1 := by
      intro i T t'
      let := L.pointGroup (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))))
      let Φ : SchemeHomOver t' (u i).f → SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i)))) f :=
        fun x => ⟨x.1 ≫ ι i, by rw [Category.assoc, (hsq i).w, ← Category.assoc, x.2]⟩
      have hΦ : ∀ x y, Φ ((u i).L.mul t' x y) = L.mul _ (Φ x) (Φ y) := fun x y => Subtype.ext (hLmul i t' x y)
      let := (u i).L.pointGroup t'
      exact congrArg Subtype.val ((MonoidHom.mk' Φ hΦ).map_one)
    have heagree : ∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ ((u i).L.one (𝟙 _)).1 ≫ ι i =
          Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ ((u j).L.one (𝟙 _)).1 ≫ ι j := by
      intro i j C _ _ _ ρ₁ ρ₂
      have e1 := congrArg Subtype.val ((u i).L.one_natural (𝟙 _) _ (Spec.map (CommRingCat.ofHom ρ₁.toRingHom)) (Category.comp_id _))
      have e2 := congrArg Subtype.val ((u j).L.one_natural (𝟙 _) _ (Spec.map (CommRingCat.ofHom ρ₂.toRingHom)) (Category.comp_id _))
      simp only [schemeHomOverComp_coe] at e1 e2
      rw [← Category.assoc, e1, hone, ← Category.assoc, e2, hone]
      have hb : Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))) =
          Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B j))) := by
        have h₁ : ρ₁.toRingHom.comp (algebraMap S (B i)) = algebraMap S C := RingHom.ext fun x => ρ₁.commutes x
        have h₂ : ρ₂.toRingHom.comp (algebraMap S (B j)) = algebraMap S C := RingHom.ext fun x => ρ₂.commutes x
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h₁, h₂]
      exact congrArg (fun t₀ => (L.one t₀).1) hb
    exact AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_pullback_iso_of_charts_of_rigidified_of_surjective_appTop r hr B f (fun i => (u i).f) ι
      hsq hιsurj (fun i => GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away (u i).bundle) (fun i => ((u i).L.one (𝟙 _)).1) (fun i => ((u i).L.one (𝟙 _)).2) heagree
      (fun i => (u i).pol) (fun i => (u i).pol_isInvertible) hrig hpolagree
  obtain ⟨pol, hpolinv, hpoli⟩ := polarization_condition
  have hva : Scheme.Modules.ClosedImmersionBySections pol f :=
    AlgebraicGeometry.Scheme.Modules.closedImmersionBySections_of_forall_isPullback_away r hr B f (fun i => (u i).f) ι hsq
      hbundle.proper pol hpolinv (fun i => (u i).pol) (fun i => (hpoli i).some) (fun i => (u i).pol_veryAmple)
  have hfin : ∀ (K : Type) [Field K] [IsAlgClosed K] (sK : S →+* K), Scheme.Modules.geomFibreH0Finrank f pol K sK = d :=
    fun K _ _ sK => AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_eq_of_forall_isPullback_away r hr B f (fun i => (u i).f) ι hsq
      pol (fun i => (u i).pol) (fun i => (hpoli i).some) d (fun i => (u i).pol_finrank) K sK

  let u₀ : PolarisedAbelianScheme g d n S :=
    { A := Y, f := f, L := L, comm := hLcomm, bundle := hbundle, dim_fibre := hdim,
      P := P, P_torsion := hPtors, P_indep := hPindep, P_span := hPspan,
      pol := pol, pol_isInvertible := hpolinv, pol_veryAmple := hva, pol_finrank := hfin }
  refine ⟨u₀, fun i v hv => ?_⟩
  have hui : PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ (u i) :=
    ⟨ι i, hsq i, fun t' x y => hLmul i t' x y, hP i, hpoli i⟩
  exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback (algebraMap S (B i)) u₀ v (u i) hv hui
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_forall_isPullback_iso_of_forall_iso_localizationAway_of_three_le_of_rigidified
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_forall_isPullback_iso_of_forall_iso_localizationAway_of_three_le_of_rigidified
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)] :
    (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ i, Nonempty ((Scheme.Modules.pullback ((u i).L.one (𝟙 (Spec (CommRingCat.of (B i))))).1).obj (u i).pol ≅
          SheafOfModules.unit (Spec (CommRingCat.of (B i))).ringCatSheaf)) →
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
          (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
          PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
          PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
          PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
        PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_forall_isPullback_iso_of_forall_iso_localizationAway_of_three_le_of_rigidified.solution
end
